//! The mod's SD folder as a few big files on the disc (ex0.pak, ex1.pak, ... each under 2 GiB: DVD read offsets are signed 32-bit),
//! so the FST (which lives at the top of MEM1) stays about vanilla-sized. ex0.pak starts with the index:
//!   0x00  "EXPK", count, size of the index, pack count
//!   0x20  h1[count]                               sorted
//!   then  offset | pack[count]                    same order; all of the index is loaded into memory (Shims ex_init)
//! then the files, each a header of 32 bytes {size, h2} and the data, 32-aligned, in path order (files of one folder stay together on the disc).
//! Folders have a listing, for the shims' FAFsfirst / FAFsnext: a file whose key is "<folder>/*" (no real name has a '*'), with one
//! record of LIST_RECORD bytes for each file directly in the folder: its size, 4 bytes of 0, its name (ended by a 0).
//! Key: the path below the SD root's parent ("ex_remix/pf/menu/boot/boot.pac"), ASCII lower case, as the shims hash it.

use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, BufWriter, Seek, Write};
use std::path::{Path, PathBuf};

use crate::bin::{put32, require, Result};
use crate::fsutil;

pub const MAX_PACK: u64 = 0x7FF00000;
pub const LIST_RECORD: usize = 0x40;
/// in front of every file's data: its size, h2. Beside the data, not in a table at the pack's start: a drive doesn't have to go there and back
const HEADER: u64 = 0x20;

/// where the packs are, where their hash table goes
#[derive(Clone, Debug)]
pub struct PackInfo {
    pub paths: Vec<String>,
    pub count: u32,
    pub index_load: u32,
}

pub fn hash(key: &str) -> (u32, u32) {
    let (mut h1, mut h2) = (0x811C9DC5u32, 5381u32);
    for ch in key.chars() {
        let c = if ch.is_ascii_uppercase() { ch as u32 + 0x20 } else { ch as u32 };
        h1 = (h1 ^ c).wrapping_mul(0x01000193);
        h2 = h2.wrapping_mul(33) ^ c;
    }
    (h1, h2)
}

pub fn index_load(count: usize) -> u32 {
    ((0x20 + 8 * count + 0x1F) & !0x1F) as u32
}

pub fn pack_name(i: usize) -> String {
    format!("ex{i}.pak")
}

enum Source {
    File(PathBuf),
    Listing(Vec<u8>),
}

struct Item {
    source: Source,
    key: String,
    h1: u32,
    h2: u32,
    len: u64,
    off: u64,
    pack: usize,
}

/// a folder's listing. A name that doesn't fit its record (or the search result's field for it, as long) is left out
fn listing(names: &[(String, u64)]) -> Vec<u8> {
    let mut o = Vec::new();
    for (name, len) in names.iter().filter(|x| x.0.len() < LIST_RECORD - 8) {
        let mut r = vec![0u8; LIST_RECORD];
        put32(&mut r, 0, *len as u32);
        r[8..8 + name.len()].copy_from_slice(name.as_bytes());
        o.extend_from_slice(&r);
    }
    o
}

fn plan(files: &Path, root: &str) -> Result<(Vec<Item>, usize, u32)> {
    let dir = files.join(root);
    let mut items: Vec<Item> = fsutil::files_recursive(&dir).into_iter().map(|f| {
        let key = format!("{root}/{}", fsutil::rel(&dir, &f));
        let (h1, h2) = hash(&key);
        let len = fsutil::file_len(&f);
        Item { source: Source::File(f), key, h1, h2, len, off: 0, pack: 0 }
    }).collect();
    let mut lists: BTreeMap<String, Vec<(String, u64)>> = BTreeMap::new();
    for it in &items {
        let (folder, name) = it.key.rsplit_once('/').unwrap_or(("", &it.key));
        lists.entry(folder.to_string()).or_default().push((name.to_string(), it.len));
    }
    for (folder, mut names) in lists {
        names.sort_by(|a, b| fsutil::cmp_ignore_case(&a.0, &b.0));
        let data = listing(&names);
        let key = format!("{folder}/*");
        let (h1, h2) = hash(&key);
        items.push(Item { len: data.len() as u64, source: Source::Listing(data), key, h1, h2, off: 0, pack: 0 });
    }
    items.sort_by(|a, b| fsutil::cmp_ignore_case(&a.key, &b.key));
    require(items.len() > 0, "the mod folder is empty")?;
    let records = index_load(items.len());
    let mut off = records as u64;
    let mut p = 0;
    for it in items.iter_mut() {
        require(it.len < MAX_PACK, format!("{} is too big for a disc file", it.key))?;
        off += HEADER;
        if off + it.len > MAX_PACK {
            p += 1;
            off = HEADER;
        }
        it.pack = p;
        it.off = off;
        off = (off + it.len + 0x1F) & !0x1F;
    }
    require(p < 0x20, "too many pack files")?;
    Ok((items, p + 1, records))
}

/// file count and pack file names the folder will need (for the FST size, before anything is written)
pub fn layout(files: &Path, root: &str) -> Result<(usize, Vec<String>)> {
    let (items, packs, _) = plan(files, root)?;
    Ok((items.len(), (0..packs).map(pack_name).collect()))
}

/// packs files/<root>/ into files/ex*.pak and deletes the folder
pub fn write(files: &Path, root: &str) -> Result<PackInfo> {
    let (items, packs, records) = plan(files, root)?;
    let mut by_hash: Vec<&Item> = items.iter().collect();
    by_hash.sort_by(|a, b| a.h1.cmp(&b.h1).then(a.h2.cmp(&b.h2)));
    for w in by_hash.windows(2) {
        require(w[1].h1 != w[0].h1 || w[1].h2 != w[0].h2, format!("hash collision: {} / {}", w[1].key, w[0].key))?;
    }
    let n = items.len() as u32;
    let mut head = vec![0u8; records as usize];
    head[0..4].copy_from_slice(b"EXPK");
    put32(&mut head, 4, n);
    put32(&mut head, 8, records);
    put32(&mut head, 12, packs as u32);
    for (i, it) in by_hash.iter().enumerate() {
        put32(&mut head, 0x20 + 4 * i, it.h1);
        put32(&mut head, 0x20 + 4 * (n as usize + i), it.off as u32 | it.pack as u32); // (offsets are 32-aligned)
    }
    let pad = [0u8; 0x20];
    for p in 0..packs {
        let mut o = BufWriter::with_capacity(1 << 20, File::create(files.join(pack_name(p)))?);
        if p == 0 {
            o.write_all(&head)?;
        }
        for it in items.iter().filter(|x| x.pack == p) {
            let mut fh = [0u8; HEADER as usize];
            put32(&mut fh, 0, it.len as u32);
            put32(&mut fh, 4, it.h2);
            o.write_all(&fh)?;
            let pos = o.stream_position()?;
            require(pos == it.off, "pack layout mismatch")?;
            match &it.source {
                Source::File(f) => {
                    io::copy(&mut File::open(f)?, &mut o)?;
                }
                Source::Listing(data) => o.write_all(data)?,
            }
            let r = (o.stream_position()? & 0x1F) as usize;
            if r != 0 {
                o.write_all(&pad[..0x20 - r])?;
            }
        }
        o.flush()?;
    }
    fs::remove_dir_all(files.join(root))?;
    Ok(PackInfo { paths: (0..packs).map(|i| format!("/{}", pack_name(i))).collect(), count: n, index_load: index_load(items.len()) })
}
