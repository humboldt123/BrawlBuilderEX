//! Gecko code list helpers: parsing, splitting into codes, the static pre-pass (what a launcher applied before the game ran),
//! and the BrawlX-heap / vanilla-FST pointer fix-ups.

use crate::bin::{get32, put32, require, Result};
use crate::ppc;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Line {
    pub a: u32,
    pub b: u32,
}

impl Line {
    pub fn new(a: u32, b: u32) -> Self { Line { a, b } }
}

#[derive(Clone, Debug)]
pub struct GeckoCode {
    pub name: String,
    pub lines: Vec<Line>,
}

pub const HEAP_OLD: u32 = 0x817BA5A0;
pub const HEAP_SIZE: u32 = 0x20000;
pub const VAN_ARENA_HI: u32 = 0x817DA5A0;
pub const MEM_TOP: u32 = 0x81800000;

/// Where Gecko code handlers are assembled for (and where launchers put them).
pub const HANDLER_STD: u32 = 0x80001800;
/// Where the builds put the handler instead. Loaders own 0x80001800: RVLoader's Hiidra copies its PADRead wrapper to
/// 0x80001800-0x800018D0 and keeps pad data up to 0x80001900 after main.dol is loaded (in every PADRead mode, for any game
/// that calls PADRead), so a handler there is overwritten and the game crashes the first time the hook runs it. Right past
/// that, the handler still sits in low memory the game never uses (RVLoader's own cheat handler also starts here, but only
/// with its cheats on, which a mod's codes rule out anyway).
pub const HANDLER_ADDR: u32 = 0x80001900;
/// the handler's entry, after its data block
pub const HANDLER_ENTRY_OFF: u32 = 0xA8;

pub fn parse(gct: &[u8]) -> Result<Vec<Line>> {
    require(gct.len() >= 16 && get32(gct, 0) == 0x00D0C0DE && get32(gct, 4) == 0x00D0C0DE, "not a GCT (missing 00D0C0DE header)")?;
    let mut l = Vec::new();
    let mut i = 8;
    while i + 8 <= gct.len() {
        let (a, b) = (get32(gct, i), get32(gct, i + 4));
        if a == 0xF0000000 && b == 0 {
            break;
        }
        l.push(Line::new(a, b));
        i += 8;
    }
    Ok(l)
}

pub fn build(codes: &[GeckoCode]) -> Vec<u8> {
    let lines: Vec<Line> = codes.iter().flat_map(|c| c.lines.iter().copied()).collect();
    let mut o = vec![0u8; 16 + 8 * lines.len()];
    put32(&mut o, 0, 0x00D0C0DE);
    put32(&mut o, 4, 0x00D0C0DE);
    for (i, l) in lines.iter().enumerate() {
        put32(&mut o, 8 + 8 * i, l.a);
        put32(&mut o, 12 + 8 * i, l.b);
    }
    let n = o.len();
    put32(&mut o, n - 8, 0xF0000000);
    o
}

/// number of lines the op starting at `i` occupies
pub fn op_length(l: &[Line], i: usize) -> usize {
    let t = (l[i].a >> 24) & 0xFE;
    let b = l[i].b;
    if t == 0x06 || t == 0x16 {
        return 1 + (b.wrapping_add(7) / 8) as usize;
    }
    if t == 0x08 {
        return 2;
    }
    if matches!(t, 0xC0 | 0xC2 | 0xD2 | 0xD0 | 0xD4 | 0xD6 | 0xF2 | 0xF4) && b < 3000 {
        return 1 + b as usize;
    }
    let a = l[i].a;
    if t == 0x66 && ((a >> 20) & 0xF) == 2 && (a & 0xFFFF) > 0 && (a & 0xFFFF) < 0x8000 {
        return 1 + (a & 0xFFFF) as usize; // unconditional goto over data
    }
    1
}

/// byte ranges the list may write in [lo, hi) with absolute (ba = 0x80000000) addresses - conservative, conditions ignored
pub fn writes_in(l: &[Line], lo: u32, hi: u32) -> Vec<(u32, u32)> {
    let mut o = Vec::new();
    let mut i = 0;
    while i < l.len() {
        let step = op_length(l, i).max(1);
        let t = (l[i].a >> 24) & 0xFE;
        let a = 0x80000000 | (l[i].a & 0x1FFFFFF);
        let n = match t {
            0x00 | 0x02 => Some(((l[i].b >> 16) + 1).wrapping_mul(4)),
            0x04 | 0xC6 | 0xC2 => Some(4),
            0x06 => Some(l[i].b),
            _ => None,
        };
        if let Some(n) = n {
            if a < hi && a.wrapping_add(n) > lo {
                o.push((a, a.wrapping_add(n)));
            }
        }
        i += step;
    }
    // ASM in the payloads addresses low memory itself: "lis rX,0x8000" + a load/store/addi/ori with a displacement in range
    // (Legacy TE's Tags Controls keeps a flag at 0x80002800), or a plain pointer word - conservative, the whole list as words
    let w: Vec<u32> = l.iter().flat_map(|x| [x.a, x.b]).collect();
    for i in 0..w.len() {
        if w[i] >= lo && w[i] < hi {
            o.push((w[i] & !3, (w[i] & !3) + 4));
        }
        if (w[i] & 0xFC1FFFFF) != 0x3C008000 {
            continue; // lis rX, 0x8000
        }
        let rx = (w[i] >> 21) & 31;
        for k in i + 1..w.len().min(i + 24) {
            let (op, rs, ra, d) = (w[k] >> 26, (w[k] >> 21) & 31, (w[k] >> 16) & 31, w[k] & 0xFFFF);
            let uses = if (32..=47).contains(&op) || op == 14 { ra == rx } else if op == 24 { rs == rx } else { false };
            if !uses || d >= 0x8000 {
                continue;
            }
            let a = 0x80000000 | d;
            if a >= lo && a < hi {
                o.push((a, a + if op == 46 || op == 47 { 0x80 } else { 0x20 }));
            }
        }
    }
    o
}

/// split a code list into pseudo-codes after each full terminator (E0): no names needed, but boundaries for the pre-pass
pub fn split_at_terminators(l: &[Line]) -> Vec<GeckoCode> {
    let mut o = Vec::new();
    let mut cur = GeckoCode { name: "code 0".into(), lines: Vec::new() };
    let mut i = 0;
    while i < l.len() {
        let n = op_length(l, i);
        for k in 0..n {
            if i + k < l.len() {
                cur.lines.push(l[i + k]);
            }
        }
        let e0 = (l[i].a >> 24) == 0xE0;
        i += n;
        if e0 {
            o.push(cur);
            cur = GeckoCode { name: format!("code {}", o.len()), lines: Vec::new() };
        }
    }
    if !cur.lines.is_empty() {
        o.push(cur);
    }
    o
}

/// Remove a code's tests "if the word at `flag` isn't 0" when all that follows them, up to the code's full terminator, depends on them.
/// The line stays, as one that ends no ifs: lists point into themselves. Returns how many were removed.
pub fn drop_flag_tests(c: &mut GeckoCode, flag: u32) -> usize {
    let l = &mut c.lines;
    let (mut n, mut i, mut depth) = (0, 0, 0);
    while i < l.len() {
        let step = op_length(l, i).max(1);
        let t = (l[i].a >> 24) & 0xFE;
        if t == 0xE0 {
            depth = 0;
        } else if t == 0xE2 {
            depth = 0i64.max(depth - (l[i].a & 0xFF) as i64);
        } else if (0x20..=0x3E).contains(&t) {
            if depth == 0 && l[i] == Line::new(0x2200_0000 | (flag & 0x01FF_FFFF), 0) {
                let mut k = i + step;
                while k < l.len() && !matches!((l[k].a >> 24) & 0xFE, 0xE0 | 0xE2) {
                    k += op_length(l, k).max(1);
                }
                if k >= l.len() || (l[k].a >> 24) & 0xFE == 0xE0 {
                    l[i] = Line::new(0xE200_0000, 0);
                    n += 1;
                    i += step;
                    continue;
                }
            }
            depth += 1;
        }
        i += step;
    }
    n
}

fn is_hex(s: &str) -> bool {
    s.chars().all(|c| c.is_ascii_hexdigit())
}

/// try to name codes from a GCTRealMate codeset.txt ("name" line, then "* XXXXXXXX XXXXXXXX" lines); None if it does not match
pub fn from_codeset(text: &str, gct: &[Line]) -> Option<Vec<GeckoCode>> {
    let mut codes: Vec<GeckoCode> = Vec::new();
    let mut have = false;
    for raw in text.replace('\r', "").split('\n') {
        let s = raw.trim();
        if s.is_empty() {
            continue;
        }
        let p: Vec<&str> = s.trim_start_matches('*').trim().split([' ', '\t']).filter(|x| !x.is_empty()).collect();
        if have && p.len() == 2 && p[0].len() == 8 && p[1].len() == 8 && is_hex(p[0]) && is_hex(p[1]) {
            let line = Line::new(u32::from_str_radix(p[0], 16).ok()?, u32::from_str_radix(p[1], 16).ok()?);
            codes.last_mut().unwrap().lines.push(line);
            continue;
        }
        if !have && s == "RSBE01" {
            continue;
        }
        if s.starts_with('*') {
            continue;
        }
        codes.push(GeckoCode { name: s.to_string(), lines: Vec::new() });
        have = true;
    }
    let codes: Vec<GeckoCode> = codes.into_iter().filter(|c| !c.lines.is_empty()).collect();
    let flat: Vec<Line> = codes.iter().flat_map(|c| c.lines.iter().copied()).collect();
    if flat.len() != gct.len() || flat.iter().zip(gct).any(|(a, b)| a != b) {
        return None;
    }
    Some(codes)
}

/// ASM blocks (C2/D2 hooks with their address, C0 without) as (header index, address or 0, payload lines)
pub fn asm_blocks(l: &[Line]) -> Vec<(usize, u32, usize)> {
    let mut o = Vec::new();
    let mut i = 0;
    while i < l.len() {
        let t = (l[i].a >> 24) & 0xFE;
        let b = l[i].b;
        if (t == 0xC2 || t == 0xD2) && b > 0 && b < 3000 {
            o.push((i, 0x80000000 | (l[i].a & 0x1FFFFFF), b as usize));
            i += 1 + b as usize;
        } else if t == 0xC0 && b > 0 && b < 3000 {
            o.push((i, 0, b as usize));
            i += 1 + b as usize;
        } else {
            i += op_length(l, i);
        }
    }
    o
}

/// The launcher's pre-pass: plain RAM writes (00/02/04/06) and C2 hooks that are not under a condition, a pointer/register op or a
/// flow op of their code. A full terminator (E0) starts a new code (resets the state).
pub fn static_ops(l: &[Line], writes: &mut Vec<(u32, Vec<u8>)>, hooks: &mut Vec<(usize, u32, usize)>) {
    let mut depth: i64 = 0;
    let mut tainted = false;
    let mut i = 0;
    while i < l.len() {
        let step = op_length(l, i);
        let (a, b) = (l[i].a, l[i].b);
        let t = (a >> 24) & 0xFE;
        let full = 0x80000000 | (a & 0x1FFFFFF);
        let next = i + step;
        if (0x20..=0x3E).contains(&t) {
            depth += 1;
            i = next;
            continue;
        }
        if t == 0xE0 {
            depth = 0;
            tainted = false;
            i = next;
            continue;
        }
        if t == 0xE2 {
            // E2T000VV: close VV ifs (T=1: else)
            if ((a >> 20) & 0xF) != 0 {
                tainted = true;
            }
            depth = (depth - (a & 0xFF).max(1) as i64).max(0);
            i = next;
            continue;
        }
        if t == 0xF0 {
            break;
        }
        let plain = matches!(t, 0x00 | 0x02 | 0x04 | 0x06 | 0xC0 | 0xC2 | 0xD2 | 0xD0 | 0xD4 | 0xD6);
        // po writes, serial, Gecko registers, po/store ops, repeat: ba-relative writes unaffected
        let neutral = (0x10..=0x16).contains(&t) || t == 0x08 || (0x80..=0xAE).contains(&t) || matches!(t, 0x44 | 0x48 | 0x4A | 0x4C | 0x4E | 0x60 | 0x62);
        if neutral {
            i = next;
            continue;
        }
        if !plain {
            // base-address, flow, switch, checksum and unknown ops
            tainted = true;
            i = next;
            continue;
        }
        if depth > 0 || tainted {
            i = next;
            continue;
        }
        match t {
            0x00 => {
                for k in 0..=(b >> 16) {
                    writes.push((full + k, vec![b as u8]));
                }
            }
            0x02 => {
                for k in 0..=(b >> 16) {
                    writes.push((full + 2 * k, vec![(b >> 8) as u8, b as u8]));
                }
            }
            0x04 => writes.push((full, b.to_be_bytes().to_vec())),
            0x06 => {
                let mut d = vec![0u8; b as usize];
                for (k, byte) in d.iter_mut().enumerate() {
                    let Some(ln) = l.get(i + 1 + k / 8) else { break };
                    let w = if k % 8 < 4 { ln.a } else { ln.b };
                    *byte = (w >> (24 - 8 * (k % 4))) as u8;
                }
                writes.push((full, d));
            }
            0xC2 => {
                if b > 0 && b < 3000 {
                    hooks.push((i, full, b as usize));
                }
            }
            _ => {}
        }
        i = next;
    }
}

const D_FORM: [u32; 25] = [14, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55];
const STORE_LIKE: [u32; 11] = [36, 37, 38, 39, 44, 45, 47, 52, 53, 54, 55];

/// (index, ori, low half) of the instruction completing a lis into `reg`
fn find_pair(words: &[u32], reg: u32) -> Option<(usize, bool, u32)> {
    for (r, &u) in words.iter().enumerate() {
        let (op, ra, rs) = (u >> 26, (u >> 16) & 0x1F, (u >> 21) & 0x1F);
        if op == 24 && rs == reg {
            return Some((r, true, u & 0xFFFF));
        }
        if D_FORM.contains(&op) && ra == reg {
            return Some((r, false, u & 0xFFFF));
        }
        if rs == reg && !STORE_LIKE.contains(&op) {
            return None;
        }
    }
    None
}

/// Move every hard-coded address into the vanilla BrawlX heap by `delta` and point every hard-coded address into the
/// vanilla FST name table at our own copy of the string. Returns notes (empty: nothing found).
pub fn fix_heap_and_fst(
    c: &mut GeckoCode,
    delta: i32,
    fst_name: &mut dyn FnMut(u32) -> Option<Vec<u8>>,
    string_addr: &mut dyn FnMut(&[u8]) -> u32,
    dol_word: &dyn Fn(u32) -> u32,
) -> Result<Vec<String>> {
    let mut notes = Vec::new();
    let l = &mut c.lines;
    // flatten ASM payload words with their position: (line, slot, hook address, header)
    let mut wv: Vec<(usize, usize, u32, usize)> = Vec::new();
    for (hdr, addr, n) in asm_blocks(l) {
        for j in 0..n {
            for s in 0..2 {
                wv.push((hdr + 1 + j, s, addr, hdr));
            }
        }
    }
    let word = |l: &Vec<Line>, q: usize| -> u32 {
        let (li, s, _, _) = wv[q];
        if s == 0 { l[li].a } else { l[li].b }
    };
    let set = |l: &mut Vec<Line>, q: usize, v: u32| {
        let (li, s, _, _) = wv[q];
        if s == 0 { l[li].a = v } else { l[li].b = v }
    };
    for q in 0..wv.len() {
        let w = word(l, q);
        if w >> 26 != 15 || ((w >> 16) & 0x1F) != 0 {
            continue; // lis rX, hi
        }
        let hi = w & 0xFFFF;
        if !(0x817B..=0x817F).contains(&hi) {
            continue;
        }
        let reg = (w >> 21) & 0x1F;
        let mut rest = Vec::new();
        let mut k = q + 1;
        while k < wv.len() && rest.len() < 7 && wv[k].3 == wv[q].3 {
            rest.push(k);
            k += 1;
        }
        let rest_words: Vec<u32> = rest.iter().map(|&k| word(l, k)).collect();
        let mut f = find_pair(&rest_words, reg);
        let mut in_dol = false;
        if f.is_none() && wv[q].2 != 0 && rest_words.iter().all(|&x| x == 0 || x == ppc::NOP) {
            let dw: Vec<u32> = (1..=7u32).map(|k| dol_word(wv[q].2.wrapping_add(4 * k))).collect();
            f = find_pair(&dw, reg);
            in_dol = true;
        }
        let Some((fi, ori, lo)) = f else {
            notes.push(format!("lis {hi:x} without a pair (left)"));
            continue;
        };
        let addr = (hi << 16).wrapping_add(if ori { lo } else { lo as u16 as i16 as i32 as u32 });
        let mut moved = |addr: u32, notes: &mut Vec<String>| -> Option<u32> {
            if addr >= HEAP_OLD && addr < HEAP_OLD + HEAP_SIZE {
                return Some(addr.wrapping_add(delta as u32));
            }
            if addr < VAN_ARENA_HI || addr >= MEM_TOP {
                return None;
            }
            let name = fst_name(addr);
            if name.is_none() {
                notes.push(format!("FST pointer {addr:x} not on a name (left)"));
            }
            name.map(|s| string_addr(&s))
        };
        let Some(neu) = moved(addr, &mut notes) else { continue };
        let nh = if ori { neu >> 16 } else { (neu.wrapping_add(0x8000) >> 16) & 0xFFFF };
        let nl = neu & 0xFFFF;
        if neu == addr {
            continue;
        }
        if in_dol {
            require(nl == lo, format!("a lis completed in main.dol needs a different low half ({addr:08X})"))?;
            set(l, q, (w & 0xFFFF0000) | nh);
            notes.push(format!("{addr:x} -> {neu:x} (pair in main.dol)"));
            continue;
        }
        let r = rest[fi];
        set(l, q, (w & 0xFFFF0000) | nh);
        let wr = word(l, r);
        set(l, r, (wr & 0xFFFF0000) | nl);
        notes.push(format!("{addr:x} -> {neu:x}"));
        // the lis can be the base of more than one address (Project+'s music code: "strm", ".brstm" and "000.brstm" from one): they move too,
        // up to where the register gets another value or may have (a call)
        let redefines = |u: u32| {
            let (op, ra, rs) = (u >> 26, (u >> 16) & 0x1F, (u >> 21) & 0x1F);
            if op == 24 { ra == reg } else { matches!(op, 14 | 15 | 32..=35 | 40..=43) && rs == reg }
        };
        if redefines(wr) {
            continue;
        }
        let mut k = r + 1;
        while k < wv.len() && wv[k].3 == wv[q].3 {
            let u = word(l, k);
            let (op, ra, rs) = (u >> 26, (u >> 16) & 0x1F, (u >> 21) & 0x1F);
            if (matches!(op, 16 | 18 | 19) && u & 1 != 0) || u == ppc::BLR {
                break;
            }
            let or2 = op == 24 && rs == reg;
            if or2 || (D_FORM.contains(&op) && ra == reg) {
                let lo2 = u & 0xFFFF;
                let addr2 = (hi << 16).wrapping_add(if or2 { lo2 } else { lo2 as u16 as i16 as i32 as u32 });
                match moved(addr2, &mut notes) {
                    Some(n2) => {
                        let h2 = if or2 { n2 >> 16 } else { (n2.wrapping_add(0x8000) >> 16) & 0xFFFF };
                        require(h2 == nh, format!("{addr:08X} and {addr2:08X} share a lis but moved too far apart"))?;
                        set(l, k, (u & 0xFFFF0000) | (n2 & 0xFFFF));
                        notes.push(format!("{addr2:x} -> {n2:x} (same lis)"));
                    }
                    None => notes.push(format!("{addr2:x} shares the lis of {addr:x}, which moved (left)")),
                }
            }
            if redefines(u) || (op == 31 && ((matches!((u >> 1) & 0x3FF, 23 | 87 | 279 | 343 | 266 | 40 | 235) && rs == reg) || ((u >> 1) & 0x3FF == 444 && ra == reg))) {
                break;
            }
            k += 1;
        }
    }
    if delta == 0 {
        return Ok(notes);
    }
    // 32-byte-aligned data words inside ASM payloads that hold a heap address (e.g. Syringe's 'word 0x817ba5a0')
    for q in 0..wv.len() {
        let w = word(l, q);
        if w >= HEAP_OLD && w <= VAN_ARENA_HI && (w & 0x1F) == 0 {
            set(l, q, w.wrapping_add(delta as u32));
            notes.push(format!("data word {w:x} moved"));
        }
    }
    // plain writes into the heap, and the prefab heap header blob (pointers inside it move too)
    let mut i = 0;
    while i < l.len() {
        let step = op_length(l, i);
        let (a, b) = (l[i].a, l[i].b);
        let t = (a >> 24) & 0xFE;
        let ad = 0x80000000 | (a & 0x1FFFFFF);
        if ad < HEAP_OLD || ad >= HEAP_OLD + HEAP_SIZE || (a & 0x10000000) != 0 {
            i += step;
            continue;
        }
        if t == 0 || t == 2 || t == 4 {
            l[i] = Line::new((a & 0xFE000000) | (ad.wrapping_add(delta as u32) & 0x01FFFFFF), b);
            notes.push(format!("write {ad:x} moved"));
        } else if t == 6 {
            let mut k = 0u32;
            while k + 4 <= b {
                let li = i + 1 + (k / 8) as usize;
                let hiw = k % 8 == 0;
                if li < l.len() {
                    let v = if hiw { l[li].a } else { l[li].b };
                    if v >= HEAP_OLD && v <= HEAP_OLD + HEAP_SIZE {
                        if hiw { l[li].a = v.wrapping_add(delta as u32) } else { l[li].b = v.wrapping_add(delta as u32) }
                    }
                }
                k += 4;
            }
            l[i] = Line::new((a & 0xFE000000) | (ad.wrapping_add(delta as u32) & 0x01FFFFFF), b);
            notes.push(format!("heap blob {ad:x} moved"));
        }
        i += step;
    }
    Ok(notes)
}

/// Move a handler image assembled for `from` to `to`: the pointer words in its data block and the addresses its code builds
/// with "lis rX,0x8000" + ori / addi / a load-store displacement, when they point inside the handler. Returns how many moved.
pub fn relocate_handler(h: &mut [u8], from: u32, to: u32) -> Result<usize> {
    let end = from + h.len() as u32;
    let inside = |a: u32| a >= from && a < end;
    let delta = to.wrapping_sub(from);
    let entry = (HANDLER_ENTRY_OFF as usize).min(h.len() & !3);
    let mut n = 0;
    for k in (0..entry).step_by(4) {
        let w = get32(h, k);
        if inside(w) {
            put32(h, k, w.wrapping_add(delta));
            n += 1;
        }
    }
    // registers known to hold 0x80000000 at each instruction, following control flow: the classic handler sets r31 once on
    // entry and builds its variables' addresses from it much later, in subroutines it calls ("ori r7,r31,0x1808")
    let base = base_regs(h, entry);
    let mut i = entry;
    while i + 4 <= h.len() {
        let v = get32(h, i);
        let (op, rd, ra, d) = (v >> 26, (v >> 21) & 31, (v >> 16) & 31, v & 0xFFFF);
        let b = base[(i - entry) / 4];
        let signed = op != 24;
        // ori from such a register, a load / store off one, or a load / store at an absolute (real-mode) address: the
        // debugger exception path saves SRR1 with "stw r3,0x27B0(0)" before turning translation back on
        let uses = match op {
            24 => b & 1 << rd != 0,
            14 => ra != 0 && b & 1 << ra != 0,
            _ => D_FORM.contains(&op) && (ra == 0 || b & 1 << ra != 0),
        };
        if uses && (!signed || d < 0x8000) && inside(0x8000_0000 | d) {
            let nd = d + delta;
            require(nd <= if signed { 0x7FFF } else { 0xFFFF }, format!("handler address 0x8000{d:04X} cannot move by 0x{delta:X}"))?;
            put32(h, i, (v & 0xFFFF_0000) | nd);
            n += 1;
        }
        i += 4;
    }
    Ok(n)
}

/// For each instruction from `entry` on, the registers that hold 0x80000000 on every path reaching it ("lis rX,0x8000").
/// A call's target starts with the caller's registers and the caller is assumed to get them back. Code reached no other
/// way (an rfi's target, say) starts afresh with none known.
fn base_regs(h: &[u8], entry: usize) -> Vec<u32> {
    let count = h.len().saturating_sub(entry) / 4;
    let mut at: Vec<Option<u32>> = vec![None; count];
    while let Some(seed) = at.iter().position(|s| s.is_none()) {
        at[seed] = Some(0);
        let mut work = vec![seed];
        while let Some(k) = work.pop() {
            let pc = entry + 4 * k;
            let v = get32(h, pc);
            let mut out = at[k].unwrap() & !gpr_writes(v);
            if v & 0xFC1F_FFFF == 0x3C00_8000 {
                out |= 1 << ((v >> 21) & 31);
            }
            let rel = |disp: u32, bits: u32| (pc as i64 + ((disp << (32 - bits)) as i32 >> (32 - bits)) as i64) as usize;
            let (link, always) = (v & 1 != 0, (v >> 21) & 0x14 == 0x14);
            let mut next = Vec::new();
            match v >> 26 {
                18 => {
                    if v & 2 == 0 {
                        next.push(rel(v & 0x03FF_FFFC, 26));
                    }
                    if link {
                        next.push(pc + 4);
                    }
                }
                16 => {
                    if v & 2 == 0 {
                        next.push(rel(v & 0xFFFC, 16));
                    }
                    if !always || link {
                        next.push(pc + 4);
                    }
                }
                19 if matches!((v >> 1) & 0x3FF, 16 | 528) => {
                    if !always || link {
                        next.push(pc + 4); // conditional blr / bctr, or a call through lr / ctr
                    }
                }
                19 if (v >> 1) & 0x3FF == 50 => {} // rfi
                _ => next.push(pc + 4),
            }
            for t in next {
                if t < entry || t % 4 != 0 || (t - entry) / 4 >= count {
                    continue;
                }
                let j = (t - entry) / 4;
                let merged = at[j].map_or(out, |s| s & out);
                if at[j] != Some(merged) {
                    at[j] = Some(merged);
                    work.push(j);
                }
            }
        }
    }
    at.into_iter().map(|s| s.unwrap_or(0)).collect()
}

/// the general registers `insn` may write, as a mask (conservative: when unsure, more)
fn gpr_writes(insn: u32) -> u32 {
    let (op, rd, ra) = (insn >> 26, (insn >> 21) & 31, (insn >> 16) & 31);
    let update = matches!(op, 33 | 35 | 37 | 39 | 41 | 43 | 45 | 49 | 51 | 53 | 55); // lwzu, stwu, lfsu... also write rA
    match op {
        7 | 8 | 12..=15 => 1 << rd,
        20 | 21 | 23..=29 => 1 << ra,
        31 => 1 << rd | 1 << ra,
        46 => !0u32 << rd, // lmw rD..r31
        48..=55 => if update { 1 << ra } else { 0 }, // floating-point loads / stores
        _ if D_FORM.contains(&op) => (if STORE_LIKE.contains(&op) { 0 } else { 1 << rd }) | if update { 1 << ra } else { 0 },
        _ => 0,
    }
}

/// where `insn` at `at` branches to, if it is a relative b / bl
fn branch_target(at: u32, insn: u32) -> Option<u32> {
    (insn >> 26 == 18 && insn & 2 == 0).then(|| at.wrapping_add((((insn & 0x03FF_FFFC) << 6) as i32 >> 6) as u32))
}

/// Point a code's own calls of the handler at its new entry (P+ also runs the handler from loading hooks:
/// "lis r12,0x8000 ; ori r12,r12,0x18A8 ; mtctr r12 ; bctrl"): lis pairs building `from` in ASM payloads, C6 / 04 writes of a
/// branch to it, and 20 / 22 tests for such a branch. Returns how many were changed.
pub fn retarget_handler(c: &mut GeckoCode, from: u32, to: u32) -> usize {
    let l = &mut c.lines;
    let mut n = 0;
    for (hdr, _, cnt) in asm_blocks(l) {
        let lines = hdr + 1..(hdr + 1 + cnt).min(l.len());
        let mut w: Vec<u32> = l[lines.clone()].iter().flat_map(|x| [x.a, x.b]).collect();
        let mut changed = false;
        for q in 0..w.len() {
            let x = w[q];
            if x >> 26 != 15 || (x >> 16) & 0x1F != 0 {
                continue; // lis rX, hi
            }
            let end = (q + 8).min(w.len());
            let Some((r, ori, lo)) = find_pair(&w[q + 1..end], (x >> 21) & 0x1F) else { continue };
            let addr = ((x & 0xFFFF) << 16).wrapping_add(if ori { lo } else { lo as u16 as i16 as i32 as u32 });
            if addr != from {
                continue;
            }
            let nh = if ori { to >> 16 } else { (to.wrapping_add(0x8000) >> 16) & 0xFFFF };
            w[q] = (x & 0xFFFF_0000) | nh;
            w[q + 1 + r] = (w[q + 1 + r] & 0xFFFF_0000) | (to & 0xFFFF);
            changed = true;
            n += 1;
        }
        if changed {
            for (k, li) in lines.enumerate() {
                l[li] = Line::new(w[2 * k], w[2 * k + 1]);
            }
        }
    }
    let mut i = 0;
    while i < l.len() {
        let step = op_length(l, i).max(1);
        let (a, b) = (l[i].a, l[i].b);
        let t = (a >> 24) & 0xFE;
        let ad = 0x8000_0000 | (a & 0x1FF_FFFF);
        if a & 0x1000_0000 == 0 {
            if t == 0xC6 && b == from {
                l[i].b = to;
                n += 1;
            } else if matches!(t, 0x04 | 0x20 | 0x22) && branch_target(ad, b) == Some(from) {
                // a hook written as a branch, or tested for: P+ moves its hook between 0x80200984 and 0x801E9A2C with
                // "if [0x80200984] == b handler" / "write b handler" pairs
                l[i].b = ppc::b(ad, to, b & 1 != 0);
                n += 1;
            }
        }
        i += step;
    }
    n
}

/// Codes that patch the handler itself follow it (PM 3.6 hooks BrawlBuilder's handler where it loads the code-list address,
/// C2 0x80001CE0, and stores the hook's return address in its variable at 0x80002778): writes, hooks and tests at a
/// ba-relative address in [lo, hi) move by `delta`. Returns how many moved.
pub fn move_handler_patches(c: &mut GeckoCode, lo: u32, hi: u32, delta: u32) -> usize {
    let l = &mut c.lines;
    let mut n = 0;
    let mut i = 0;
    while i < l.len() {
        let step = op_length(l, i).max(1);
        let a = l[i].a;
        let t = (a >> 24) & 0xFE;
        let ad = 0x8000_0000 | (a & 0x1FF_FFFF);
        let kind = matches!(t, 0x00 | 0x02 | 0x04 | 0x06 | 0x08 | 0xC2 | 0xC6 | 0xF2) || (0x20..=0x2E).contains(&t);
        if kind && a & 0x1000_0000 == 0 && ad >= lo && ad < hi {
            l[i].a = (a & 0xFE00_0000) | (ad.wrapping_add(delta) & 0x01FF_FFFF);
            n += 1;
        }
        i += step;
    }
    n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn classic_handler_moves() {
        let orig = include_bytes!("../../Resources/patch/codehandler.bin");
        let mut h = orig.to_vec();
        let n = relocate_handler(&mut h, HANDLER_STD, HANDLER_ADDR).unwrap();
        // data-block pointer, its variables (mostly built from r31 = 0x80000000, set once on entry, some in subroutines),
        // the SRR0 return and SRR1 save of the debugger path, the exit path and the default code list (twice)
        let moved: Vec<usize> = (0..h.len()).step_by(4).filter(|&k| get32(&h, k) != get32(orig, k)).collect();
        let want = [
            0x8, 0x114, 0x1E8, 0x1F4, 0x208, 0x228, 0x238, 0x29C, 0x2C8, 0x2DC, 0x2EC, 0x350, 0x388, 0x428, 0x44C, 0x490, 0x4D0,
            0x4E0, 0x4F0, 0x500, 0x638, 0x648, 0x6B0, 0x75C, 0x760,
        ];
        assert_eq!(moved, want, "{:x?}", moved);
        assert_eq!(n, moved.len());
        assert_eq!(get32(&h, 0x8), 0x80002874);
        assert_eq!(get32(&h, 0x114), 0x63F22874); // ori r18,r31,0x2874: where it keeps its caller's return address
        assert_eq!(get32(&h, 0x2C8), 0x906028B0);
        assert_eq!(get32(&h, 0x4E0), 0x618C29B8);
        assert_eq!(get32(&h, 0x760), 0x63E71908); // in the subroutine called at +0x100
    }

    #[test]
    fn shared_lis_moves() {
        // CSE.asm: r5 = "strm", r7 = ".brstm", r8 = "000.brstm", then another use of r8 as a plain register
        let w = [0x3D00817Fu32, 0x61057E23, 0x3D808054, 0x80CCEFD0, 0x61077E2B, 0x61087E28, 0x7C064000, 0x38E80009];
        let mut lines = vec![Line::new(0xC2000000 | 0x1CDF84, 4)];
        lines.extend(w.chunks(2).map(|x| Line::new(x[0], x[1])));
        let mut c = GeckoCode { name: "t".into(), lines };
        let table = b"strm\x00000.brstm\0";
        let mut name = |a: u32| table.get((a - 0x817F7E23) as usize..).map(|t| t[..=t.iter().position(|&b| b == 0).unwrap()].to_vec());
        let mut blob: Vec<u8> = Vec::new();
        let mut place = |s: &[u8]| {
            blob.extend_from_slice(s);
            0x8057F420 + (blob.len() - s.len()) as u32
        };
        fix_heap_and_fst(&mut c, 0, &mut name, &mut place, &|_| 0).unwrap();
        let o: Vec<u32> = c.lines[1..].iter().flat_map(|l| [l.a, l.b]).collect();
        assert_eq!(o, [0x3D008057, 0x6105F420, 0x3D808054, 0x80CCEFD0, 0x6107F425, 0x6108F42C, 0x7C064000, 0x38E80009]);
        assert_eq!(blob, b"strm\0.brstm\x00000.brstm\0");
    }

    #[test]
    fn sd_tests_go() {
        let test = Line::new(0x225664EC, 0);
        let hook = [Line::new(0xC201BF38, 1), Line::new(0x60000000, 0)];
        let end = Line::new(0xE0000000, 0x80008000);
        let run = |lines: Vec<Line>| {
            let mut c = GeckoCode { name: "t".into(), lines };
            let n = drop_flag_tests(&mut c, 0x805664EC);
            let (mut w, mut h) = (Vec::new(), Vec::new());
            static_ops(&c.lines, &mut w, &mut h);
            (n, c.lines.len(), h.len())
        };
        assert_eq!(run(vec![test, hook[0], hook[1], end]), (1, 4, 1));
        // ended by its own terminator, under another test, or another address: left
        assert_eq!(run(vec![test, hook[0], hook[1], Line::new(0xE2000001, 0), end]), (0, 5, 0));
        assert_eq!(run(vec![Line::new(0x20497ED0, 0), test, hook[0], hook[1], end]), (0, 5, 0));
        assert_eq!(run(vec![Line::new(0x225664E8, 0), hook[0], hook[1], end]), (0, 4, 0));
    }

    #[test]
    fn handler_calls_retarget() {
        let mut c = GeckoCode {
            name: "t".into(),
            lines: vec![
                Line::new(0xC2016C30, 2),
                Line::new(0x3D808000, 0x618C18A8),
                Line::new(0x7D8903A6, 0x4E800421),
                Line::new(0xC6200984, 0x800018A8),
                Line::new(0x04200984, ppc::b(0x80200984, 0x800018A8, false)),
                Line::new(0x20200984, 0x4BE00F24),
                Line::new(0x201E9A2C, 0x4BE17E7C),
                Line::new(0x20497ED0, 0x00000001),
            ],
        };
        assert_eq!(retarget_handler(&mut c, 0x800018A8, 0x800019A8), 5);
        assert_eq!(c.lines[5].b, ppc::b(0x80200984, 0x800019A8, false));
        assert_eq!(c.lines[6].b, ppc::b(0x801E9A2C, 0x800019A8, false));
        assert_eq!(c.lines[7].b, 1);
        assert_eq!(c.lines[1], Line::new(0x3D808000, 0x618C19A8));
        assert_eq!(c.lines[3].b, 0x800019A8);
        assert_eq!(c.lines[4].b, ppc::b(0x80200984, 0x800019A8, false));
    }

    #[test]
    fn handler_patches_move() {
        let mut c = GeckoCode {
            name: "t".into(),
            lines: vec![
                Line::new(0x06001198, 8),
                Line::new(0x38C7004C, 0x7CE33B78),
                Line::new(0x04002778, 0x80023D5C),
                Line::new(0xC2001CE0, 1),
                Line::new(0x3D808058, 0x618C0FE0),
                Line::new(0x14002778, 0),
            ],
        };
        assert_eq!(move_handler_patches(&mut c, 0x80001800, 0x800028C0, 0x100), 2);
        assert_eq!(c.lines[0].a, 0x06001198);
        assert_eq!(c.lines[2].a, 0x04002878);
        assert_eq!(c.lines[3].a, 0xC2001DE0);
        assert_eq!(c.lines[4].a, 0x3D808058);
        assert_eq!(c.lines[5].a, 0x14002778);
    }
}
