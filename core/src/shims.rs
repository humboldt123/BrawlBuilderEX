//! Code EX adds to main.dol (text right after the Gecko handler):
//!  * "SD card on the disc": replacements for Brawl's FA (SD/FAT) file API that read the mod's SD folder from pack files on the DVD
//!    (see `sdpack`). Every SD reader of the Project+ family (File Patch Code, sawnd/brstm streamers, readSDFile/checkFileSD
//!    users, Syringe, BrawlEx, THP replacement, stage/music loaders) ends up in FAFopen/FAFread/FAFseek/FAFclose/FAFstat, so the mod runs
//!    unmodified. Paths resolve through a hash table loaded on first use - a few bytes per file instead of the ~32 an FST entry costs.
//!  * a CRT .bss clear that leaves the code list and the baked data alone (the launcher instead skipped the clear entirely), and that
//!    places the EX RAM block before OSInit reads the arena bounds.

use std::collections::HashMap;

use crate::bin::{get32, require, Result};
use crate::ppc::{self, Asm};
use crate::sdpack::PackInfo;

pub const DVD_OPEN: u32 = 0x801F6278;
pub const DVD_READ_PRIO: u32 = 0x801F67F0;
pub const OS_LOCK_MUTEX: u32 = 0x801DEBB4;
pub const OS_UNLOCK_MUTEX: u32 = 0x801DEC90;
pub const MEMSET: u32 = 0x8000443C;

pub const FA_ENTRIES: [(&str, u32, u32); 19] = [
    ("open", 0x803EBEB8, 0x9421FFF0), ("read", 0x803EBEE4, 0x4BFFF7FC), ("seek", 0x803EBEE8, 0x9421FFF0),
    ("close", 0x803EBE8C, 0x9421FFF0), ("stat", 0x803EBF6C, 0x9421FFF0),
    // looking through a folder (Syringe finds its plugins so)
    ("first", 0x803EBF14, 0x9421FFF0), ("next", 0x803EBF40, 0x9421FFF0), ("first", 0x803EB72C, 0x9421FFE0), ("next", 0x803EB7A0, 0x9421FFF0),
    // changes: the disc can't take them, and the library must not get one of our files (Project+ saves My Music's and the random stage settings)
    ("write", 0x803EBF98, 0x4BFFF88C), ("write", 0x803EB824, 0x9421FFF0), ("deny", 0x803EC0CC, 0x9421FFF0), ("deny", 0x803EC200, 0x9421FFF0),
    ("none", 0x803EC128, 0x9421FFF0),
    // the prfile2 functions under them (same arguments; FAF* only normalize the result) - P+Ex's THP streamer calls pf2_fread directly
    ("open", 0x803EB644, 0x9421FFD0), ("read", 0x803EB6E0, 0x9421FFF0), ("seek", 0x803EB708, 0x9421FFF0),
    ("close", 0x803EB620, 0x9421FFF0), ("stat", 0x803EB7C4, 0x9421FFE0),
];

// file slot: +0 used, +4 position, +8 -> fake FA file object whose +0x264 is the size (RSBE reads the size that way), +0xC size,
// +0x10 offset in its pack, +0x14 -> the pack's DVDFileInfo
// RAM block (zeroed by the early hook): bounce buffer, mutex, init flag, one DVDFileInfo per pack, file slots
const NSLOT: i32 = 16;
const SLOT: i32 = 0x20;
const USED: i32 = 0;
const POS: i32 = 4;
const OBJ: i32 = 8;
const SIZE: i32 = 0xC;
const BASE: i32 = 0x10;
const FIP_SLOT: i32 = 0x14;
const BOUNCE: i32 = 0x400;
const LIST_RECORD: i32 = crate::sdpack::LIST_RECORD as i32;
const BB: u32 = 0;
const MTX: u32 = BOUNCE as u32;
const INIT: u32 = MTX + 0x20;
/// what the code handler has written in this run of it: 8 * count, 4 bytes free, then {address of a word, what was there before}
const NOTES: u32 = INIT + 0x20;
const NOTES_MAX: i32 = 0x83;
const FIP: u32 = NOTES + 8 * (NOTES_MAX as u32 + 1);

pub fn data_size(packs: usize) -> u32 {
    FIP + packs as u32 * 0x40 + (NSLOT * SLOT) as u32
}

fn prolog(a: &mut Asm, n: i32) {
    a.w(ppc::stwu(1, -0x40, 1));
    a.w(ppc::mflr(0));
    a.w(ppc::stw(0, 0x44, 1));
    a.w(ppc::stmw(32 - n, 0x08, 1));
}

fn epilog(a: &mut Asm, n: i32) {
    a.w(ppc::lmw(32 - n, 0x08, 1));
    a.w(ppc::lwz(0, 0x44, 1));
    a.w(ppc::mtlr(0));
    a.w(ppc::addi(1, 1, 0x40));
    a.w(ppc::BLR);
}

/// dst = src past "xx:" if a ':' occurs in the first 6 chars
fn strip(a: &mut Asm, dst: i32, src: i32, tag: &str) {
    a.w(ppc::mr(dst, src));
    a.w(ppc::li(0, 6));
    a.w(ppc::mtctr(0));
    a.w(ppc::mr(12, src));
    a.label(&format!("{tag}_l"));
    a.w(ppc::lbz(0, 0, 12));
    a.w(ppc::cmpwi(0, 0));
    a.bc("eq", &format!("{tag}_d"));
    a.w(ppc::cmpwi(0, 0x3A));
    a.bc("ne", &format!("{tag}_n"));
    a.w(ppc::addi(dst, 12, 1));
    a.br(&format!("{tag}_d"));
    a.label(&format!("{tag}_n"));
    a.w(ppc::addi(12, 12, 1));
    a.bdnz(&format!("{tag}_l"));
    a.label(&format!("{tag}_d"));
}

fn hi_adj(v: u32) -> i32 {
    ((v.wrapping_add(0x8000) >> 16) & 0xFFFF) as i32
}

fn lal(a: &mut Asm, reg: i32, label: &'static str, add: u32) {
    a.wf(move |_, l| ppc::lis(reg, hi_adj(l[label].wrapping_add(add))));
    a.wf(move |_, l| ppc::addi(reg, reg, (l[label].wrapping_add(add) & 0xFFFF) as i32));
}

/// reg = RAM block + off (the block's address is decided at boot and kept at label "ram")
fn lad(a: &mut Asm, reg: i32, off: u32) {
    a.wf(move |_, l| ppc::lis(reg, hi_adj(l["ram"])));
    a.wf(move |_, l| ppc::lwz(reg, (l["ram"] & 0xFFFF) as u16 as i16 as i32, reg));
    if off != 0 {
        a.w(ppc::addi(reg, reg, off as i32));
    }
}

fn sd_disc(a: &mut Asm, pk: &PackInfo) {
    let t = FIP + 0x40 * pk.paths.len() as u32;
    let idx = data_size(pk.paths.len());
    let hashes = idx + 0x20;

    // ex_init (mutex held): open the packs once and load the hash table from ex0.pak; r3 = 1 ok / 0 failed
    a.label("ex_init");
    prolog(a, 1);
    lad(a, 12, INIT);
    a.w(ppc::lwz(0, 0, 12));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "in_ok");
    for i in 0..pk.paths.len() {
        lal(a, 3, "paths", 0x10 * i as u32);
        lad(a, 4, FIP + 0x40 * i as u32);
        a.bl_addr(DVD_OPEN);
        a.w(ppc::cmpwi(3, 0));
        a.bc("eq", "in_fail");
    }
    lad(a, 3, FIP);
    lad(a, 4, idx);
    a.la(5, pk.index_load);
    a.w(ppc::li(6, 0));
    a.w(ppc::li(7, 2));
    a.bl_addr(DVD_READ_PRIO);
    a.w(ppc::cmpwi(3, 0));
    a.bc("lt", "in_fail");
    lad(a, 12, INIT);
    a.w(ppc::li(0, 1));
    a.w(ppc::stw(0, 0, 12));
    a.label("in_ok");
    a.w(ppc::li(3, 1));
    a.br("in_ret");
    a.label("in_fail");
    a.w(ppc::li(3, 0));
    a.label("in_ret");
    epilog(a, 1);

    // ex_find(r3 = path, mutex held): r3 = 1 and r4 = offset, r5 = size, r6 = pack DVDFileInfo if the file exists, else r3 = 0
    // key: path without leading '/', ASCII lower case; h1 = FNV-1a, h2 = djb2-xor (checked against the entry read from the disc)
    a.label("ex_find");
    prolog(a, 8);
    a.w(ppc::mr(31, 3));
    a.label("fd_sl");
    a.w(ppc::lbz(0, 0, 31));
    a.w(ppc::cmpwi(0, 0x2F));
    a.bc("ne", "fd_h");
    a.w(ppc::addi(31, 31, 1));
    a.br("fd_sl");
    a.label("fd_h");
    a.la(30, 0x811C9DC5);
    a.w(ppc::li(29, 5381));
    a.la(28, 0x01000193);
    a.w(ppc::li(27, 33));
    a.w(ppc::li(9, 1));
    a.label("fd_hl");
    a.w(ppc::lbz(10, 0, 31));
    a.w(ppc::cmpwi(10, 0));
    a.bc("eq", "fd_bs");
    // normalize like DVDOpen: at a segment start skip extra '/' and "./" ("/P+Ex/././pf/..." in Legacy's codes)
    a.w(ppc::cmpwi(9, 0));
    a.bc("eq", "fd_ch");
    a.w(ppc::cmpwi(10, 0x2F));
    a.bc("eq", "fd_sk1");
    a.w(ppc::cmpwi(10, 0x2E));
    a.bc("ne", "fd_ch");
    a.w(ppc::lbz(0, 1, 31));
    a.w(ppc::cmpwi(0, 0x2F));
    a.bc("ne", "fd_ch");
    a.w(ppc::addi(31, 31, 1));
    a.label("fd_sk1");
    a.w(ppc::addi(31, 31, 1));
    a.br("fd_hl");
    a.label("fd_ch");
    a.w(ppc::li(9, 0));
    a.w(ppc::cmpwi(10, 0x2F));
    a.bc("ne", "fd_cs");
    a.w(ppc::li(9, 1));
    a.label("fd_cs");
    a.w(ppc::addi(12, 10, -0x41));
    a.w(ppc::cmplwi(12, 25));
    a.bc("gt", "fd_lc");
    a.w(ppc::addi(10, 10, 0x20));
    a.label("fd_lc");
    a.w(ppc::xor(30, 30, 10));
    a.w(ppc::mullw(30, 30, 28));
    a.w(ppc::mullw(29, 29, 27));
    a.w(ppc::xor(29, 29, 10));
    a.w(ppc::addi(31, 31, 1));
    a.br("fd_hl");
    // lower bound of h1 in the sorted table: r26 lo, r25 hi, r24 table
    a.label("fd_bs");
    a.w(ppc::li(26, 0));
    a.la(25, pk.count);
    lad(a, 24, hashes);
    a.label("fd_bl");
    a.w(ppc::cmplw(26, 25));
    a.bc("ge", "fd_scan");
    a.w(ppc::add(12, 26, 25));
    a.w(ppc::rlwinm(12, 12, 31, 1, 31));
    a.w(ppc::rlwinm(11, 12, 2, 0, 29));
    a.w(ppc::lwzx(0, 24, 11));
    a.w(ppc::cmplw(0, 30));
    a.bc("lt", "fd_up");
    a.w(ppc::mr(25, 12));
    a.br("fd_bl");
    a.label("fd_up");
    a.w(ppc::addi(26, 12, 1));
    a.br("fd_bl");
    // every entry with this h1: read the header in front of its data (size, h2) and compare h2
    a.label("fd_scan");
    a.la(9, pk.count);
    a.w(ppc::cmplw(26, 9));
    a.bc("ge", "fd_no");
    a.w(ppc::rlwinm(11, 26, 2, 0, 29));
    a.w(ppc::lwzx(0, 24, 11));
    a.w(ppc::cmplw(0, 30));
    a.bc("ne", "fd_no");
    a.la(9, 4 * pk.count);
    a.w(ppc::add(11, 11, 9));
    a.w(ppc::lwzx(25, 24, 11)); // r25 = the data's offset | the pack's number
    lad(a, 3, FIP);
    a.w(ppc::rlwinm(0, 25, 6, 21, 25));
    a.w(ppc::add(3, 3, 0));
    lad(a, 4, BB);
    a.w(ppc::li(5, 0x20));
    a.w(ppc::rlwinm(6, 25, 0, 0, 26));
    a.w(ppc::addi(6, 6, -0x20)); // its header is in front of it
    a.w(ppc::li(7, 2));
    a.bl_addr(DVD_READ_PRIO);
    a.w(ppc::cmpwi(3, 0));
    a.bc("lt", "fd_no");
    lad(a, 12, BB);
    a.w(ppc::lwz(0, 4, 12));
    a.w(ppc::cmplw(0, 29));
    a.bc("eq", "fd_hit");
    a.w(ppc::addi(26, 26, 1));
    a.br("fd_scan");
    a.label("fd_hit");
    a.w(ppc::rlwinm(4, 25, 0, 0, 26));
    a.w(ppc::lwz(5, 0, 12));
    a.w(ppc::rlwinm(6, 25, 6, 21, 25));
    lad(a, 7, FIP);
    a.w(ppc::add(6, 6, 7));
    a.w(ppc::li(3, 1));
    a.br("fd_ret");
    a.label("fd_no");
    a.w(ppc::li(3, 0));
    a.label("fd_ret");
    epilog(a, 8);

    // FILE* fopen(path, mode)
    a.label("fa_open");
    prolog(a, 5);
    strip(a, 31, 3, "op");
    lad(a, 3, MTX);
    a.bl_addr(OS_LOCK_MUTEX);
    a.bl("ex_init");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "op_fail");
    a.w(ppc::mr(3, 31));
    a.bl("ex_find");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "op_fail");
    a.w(ppc::mr(29, 4));
    a.w(ppc::mr(28, 5));
    a.w(ppc::mr(27, 6));
    lad(a, 30, t);
    a.w(ppc::li(0, NSLOT));
    a.w(ppc::mtctr(0));
    a.label("op_find");
    a.w(ppc::lwz(0, USED, 30));
    a.w(ppc::cmpwi(0, 0));
    a.bc("eq", "op_got");
    a.w(ppc::addi(30, 30, SLOT));
    a.bdnz("op_find");
    a.br("op_fail");
    a.label("op_got");
    a.w(ppc::li(0, 1));
    a.w(ppc::stw(0, USED, 30));
    a.w(ppc::li(0, 0));
    a.w(ppc::stw(0, POS, 30));
    a.w(ppc::stw(29, BASE, 30));
    a.w(ppc::stw(28, SIZE, 30));
    a.w(ppc::stw(27, FIP_SLOT, 30));
    a.w(ppc::addi(0, 30, SIZE - 0x264));
    a.w(ppc::stw(0, OBJ, 30));
    a.w(ppc::mr(31, 30));
    a.br("op_ret");
    a.label("op_fail");
    a.w(ppc::li(31, 0));
    a.label("op_ret");
    lad(a, 3, MTX);
    a.bl_addr(OS_UNLOCK_MUTEX);
    a.w(ppc::mr(3, 31));
    epilog(a, 5);
    // int fclose(FILE*)
    a.label("fa_close");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "cl_ret");
    a.w(ppc::li(0, 0));
    a.w(ppc::stw(0, USED, 3));
    a.label("cl_ret");
    a.w(ppc::li(3, 0));
    a.w(ppc::BLR);
    // int fseek(FILE*, long off, int whence)
    a.label("fa_seek");
    a.w(ppc::cmpwi(5, 1));
    a.bc("eq", "sk_cur");
    a.w(ppc::cmpwi(5, 2));
    a.bc("eq", "sk_end");
    a.w(ppc::stw(4, POS, 3));
    a.w(ppc::li(3, 0));
    a.w(ppc::BLR);
    a.label("sk_cur");
    a.w(ppc::lwz(0, POS, 3));
    a.w(ppc::add(0, 0, 4));
    a.w(ppc::stw(0, POS, 3));
    a.w(ppc::li(3, 0));
    a.w(ppc::BLR);
    a.label("sk_end");
    a.w(ppc::lwz(0, SIZE, 3));
    a.w(ppc::add(0, 0, 4));
    a.w(ppc::stw(0, POS, 3));
    a.w(ppc::li(3, 0));
    a.w(ppc::BLR);
    // size_t fread(buf, size, n, FILE*): r31 f, r30 buf, r29 size, r28 remaining, r27 done, r26 pos, r25 aligned off, r24 skip, r23 chunk, r22 base, r21 pack
    a.label("fa_read");
    prolog(a, 11);
    a.w(ppc::mr(31, 6));
    a.w(ppc::mr(30, 3));
    a.w(ppc::mr(29, 4));
    a.w(ppc::mullw(28, 4, 5));
    a.w(ppc::li(27, 0));
    a.w(ppc::cmpwi(29, 0));
    a.bc("eq", "rd_zero");
    lad(a, 3, MTX);
    a.bl_addr(OS_LOCK_MUTEX);
    a.w(ppc::lwz(22, BASE, 31));
    a.w(ppc::lwz(21, FIP_SLOT, 31));
    a.w(ppc::lwz(26, POS, 31));
    a.w(ppc::lwz(0, SIZE, 31));
    a.w(ppc::cmpwi(26, 0));
    a.bc("lt", "rd_done");
    a.w(ppc::cmpw(26, 0));
    a.bc("ge", "rd_done");
    a.w(ppc::subf(0, 26, 0));
    a.w(ppc::cmplw(28, 0));
    a.bc("le", "rd_loop");
    a.w(ppc::mr(28, 0));
    a.label("rd_loop");
    a.w(ppc::cmpwi(28, 0));
    a.bc("le", "rd_done");
    // fast path: destination 32-aligned, position 4-aligned (pack offsets are 32-aligned) -> read (remaining & ~31) straight into the caller's buffer
    a.w(ppc::add(4, 30, 27));
    a.w(ppc::rlwinm(0, 4, 0, 27, 31));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "rd_slow");
    a.w(ppc::rlwinm(0, 26, 0, 30, 31));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "rd_slow");
    a.w(ppc::rlwinm(23, 28, 0, 0, 26));
    a.w(ppc::cmpwi(23, 0));
    a.bc("eq", "rd_slow");
    a.w(ppc::mr(3, 21));
    a.w(ppc::mr(5, 23));
    a.w(ppc::add(6, 26, 22));
    a.w(ppc::li(7, 2));
    a.bl_addr(DVD_READ_PRIO);
    a.w(ppc::cmpwi(3, 0));
    a.bc("lt", "rd_done");
    a.w(ppc::add(26, 26, 23));
    a.w(ppc::add(27, 27, 23));
    a.w(ppc::subf(28, 23, 28));
    a.br("rd_loop");
    a.label("rd_slow");
    a.w(ppc::add(0, 26, 22));
    a.w(ppc::rlwinm(25, 0, 0, 0, 26));
    a.w(ppc::subf(24, 25, 0));
    a.w(ppc::li(23, BOUNCE));
    a.w(ppc::subf(23, 24, 23));
    a.w(ppc::cmplw(23, 28));
    a.bc("le", "rd_c");
    a.w(ppc::mr(23, 28));
    a.label("rd_c");
    a.w(ppc::add(5, 24, 23));
    a.w(ppc::addi(5, 5, 31));
    a.w(ppc::rlwinm(5, 5, 0, 0, 26));
    a.w(ppc::mr(3, 21));
    lad(a, 4, BB);
    a.w(ppc::mr(6, 25));
    a.w(ppc::li(7, 2));
    a.bl_addr(DVD_READ_PRIO);
    a.w(ppc::cmpwi(3, 0));
    a.bc("lt", "rd_done");
    lad(a, 4, BB);
    a.w(ppc::add(4, 4, 24));
    a.w(ppc::add(5, 30, 27));
    a.w(ppc::mtctr(23));
    a.label("rd_cp");
    a.w(ppc::lbz(0, 0, 4));
    a.w(ppc::stb(0, 0, 5));
    a.w(ppc::addi(4, 4, 1));
    a.w(ppc::addi(5, 5, 1));
    a.bdnz("rd_cp");
    a.w(ppc::add(26, 26, 23));
    a.w(ppc::add(27, 27, 23));
    a.w(ppc::subf(28, 23, 28));
    a.br("rd_loop");
    a.label("rd_done");
    a.w(ppc::stw(26, POS, 31));
    lad(a, 3, MTX);
    a.bl_addr(OS_UNLOCK_MUTEX);
    a.w(ppc::divwu(3, 27, 29));
    a.br("rd_ret");
    a.label("rd_zero");
    a.w(ppc::li(3, 0));
    a.label("rd_ret");
    epilog(a, 11);
    // int fstat(path, struct stat*): st[0] = size
    a.label("fa_stat");
    prolog(a, 3);
    a.w(ppc::mr(30, 4));
    a.w(ppc::mr(29, 3));
    lad(a, 3, MTX);
    a.bl_addr(OS_LOCK_MUTEX);
    a.w(ppc::li(31, -1));
    a.bl("ex_init");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "st_ret");
    strip(a, 3, 29, "st");
    a.bl("ex_find");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "st_ret");
    a.w(ppc::stw(5, 0, 30));
    a.w(ppc::li(31, 0));
    a.label("st_ret");
    lad(a, 3, MTX);
    a.bl_addr(OS_UNLOCK_MUTEX);
    a.w(ppc::mr(3, 31));
    epilog(a, 3);

    // size_t fwrite(buf, size, n, FILE*): only files that are in the pack can be open. "Written", or the game would report an error, but not kept
    a.label("fa_write");
    a.w(ppc::mr(3, 5));
    a.w(ppc::BLR);
    // making a folder, removing a file: -1. Opening a folder: 0
    a.label("fa_deny");
    a.w(ppc::li(3, -1));
    a.w(ppc::BLR);
    a.label("fa_none");
    a.w(ppc::li(3, 0));
    a.w(ppc::BLR);
    // int FAFsfirst(pattern, attributes, FAEntryInfo* e): 0 and the first file of the folder that fits "*", "*.*", "*<end>" or a name; else -1.
    // The folder's listing (sdpack) says what's in it. What FAFsnext needs is kept in the part of `e` that was the library's own:
    // +0 the pack's DVDFileInfo, +4 the next record, +8 bytes left, +0xC 1: the whole name must fit, +0x20 the listing's key, +0x200 the end
    a.label("fa_first");
    prolog(a, 5);
    a.w(ppc::mr(31, 5));
    strip(a, 30, 3, "sf");
    a.w(ppc::mr(12, 30));
    a.w(ppc::li(0, 0));
    a.w(ppc::stw(0, 8, 31));
    a.w(ppc::addi(11, 31, 0x20));
    a.w(ppc::mr(10, 11)); // r10 after the last '/' of the copy, r9 after that of the pattern
    a.w(ppc::mr(9, 12));
    a.w(ppc::li(0, 0x1D0));
    a.w(ppc::mtctr(0));
    a.label("sf_cp");
    a.w(ppc::lbz(0, 0, 12));
    a.w(ppc::stb(0, 0, 11));
    a.w(ppc::addi(12, 12, 1));
    a.w(ppc::addi(11, 11, 1));
    a.w(ppc::cmpwi(0, 0));
    a.bc("eq", "sf_cd");
    a.w(ppc::cmpwi(0, 0x2F));
    a.bc("ne", "sf_cn");
    a.w(ppc::mr(10, 11));
    a.w(ppc::mr(9, 12));
    a.label("sf_cn");
    a.bdnz("sf_cp");
    a.br("sf_no");
    a.label("sf_cd");
    a.w(ppc::li(0, 0x2A));
    a.w(ppc::stb(0, 0, 10));
    a.w(ppc::li(0, 0));
    a.w(ppc::stb(0, 1, 10));
    // r8 = 1: a whole name; "*" goes, and "*.*" is everything
    a.w(ppc::li(8, 1));
    a.w(ppc::lbz(0, 0, 9));
    a.w(ppc::cmpwi(0, 0x2A));
    a.bc("ne", "sf_sx");
    a.w(ppc::li(8, 0));
    a.w(ppc::addi(9, 9, 1));
    a.w(ppc::lbz(0, 0, 9));
    a.w(ppc::cmpwi(0, 0x2E));
    a.bc("ne", "sf_sx");
    a.w(ppc::lbz(0, 1, 9));
    a.w(ppc::cmpwi(0, 0x2A));
    a.bc("ne", "sf_sx");
    a.w(ppc::addi(9, 9, 2));
    a.label("sf_sx");
    a.w(ppc::stw(8, 0xC, 31));
    a.w(ppc::addi(11, 31, 0x200));
    a.w(ppc::li(0, 0x20));
    a.w(ppc::mtctr(0));
    a.label("sf_sc");
    a.w(ppc::lbz(0, 0, 9));
    a.w(ppc::stb(0, 0, 11));
    a.w(ppc::addi(9, 9, 1));
    a.w(ppc::addi(11, 11, 1));
    a.w(ppc::cmpwi(0, 0));
    a.bc("eq", "sf_sd");
    a.bdnz("sf_sc");
    a.br("sf_no");
    a.label("sf_sd");
    lad(a, 3, MTX);
    a.bl_addr(OS_LOCK_MUTEX);
    a.bl("ex_init");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "sf_un");
    a.w(ppc::addi(3, 31, 0x20));
    a.bl("ex_find");
    a.w(ppc::cmpwi(3, 0));
    a.bc("eq", "sf_un");
    a.w(ppc::stw(6, 0, 31));
    a.w(ppc::stw(4, 4, 31));
    a.w(ppc::stw(5, 8, 31));
    a.label("sf_un");
    lad(a, 3, MTX);
    a.bl_addr(OS_UNLOCK_MUTEX);
    a.w(ppc::mr(3, 31));
    a.bl("fa_next"); // (nothing left if it wasn't found)
    a.br("sf_ret");
    a.label("sf_no");
    a.w(ppc::li(3, -1));
    a.label("sf_ret");
    epilog(a, 5);
    // int FAFsnext(FAEntryInfo* e): 0 and the next one, else -1
    a.label("fa_next");
    prolog(a, 5);
    a.w(ppc::mr(31, 3));
    a.w(ppc::li(30, -1));
    lad(a, 3, MTX);
    a.bl_addr(OS_LOCK_MUTEX);
    a.label("sn_l");
    a.w(ppc::lwz(29, 8, 31));
    a.w(ppc::cmpwi(29, LIST_RECORD));
    a.bc("lt", "sn_ret");
    a.w(ppc::lwz(3, 0, 31));
    lad(a, 4, BB);
    a.w(ppc::li(5, LIST_RECORD));
    a.w(ppc::lwz(6, 4, 31));
    a.w(ppc::addi(29, 29, -LIST_RECORD));
    a.w(ppc::stw(29, 8, 31));
    a.w(ppc::addi(0, 6, LIST_RECORD));
    a.w(ppc::stw(0, 4, 31));
    a.w(ppc::li(7, 2));
    a.bl_addr(DVD_READ_PRIO);
    a.w(ppc::cmpwi(3, 0));
    a.bc("lt", "sn_ret");
    // r12 the name's end, r11 the wanted end's: compared from there back
    lad(a, 28, BB);
    a.w(ppc::addi(12, 28, 7));
    a.label("sn_e1");
    a.w(ppc::addi(12, 12, 1));
    a.w(ppc::lbz(0, 0, 12));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "sn_e1");
    a.w(ppc::addi(11, 31, 0x1FF));
    a.label("sn_e2");
    a.w(ppc::addi(11, 11, 1));
    a.w(ppc::lbz(0, 0, 11));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "sn_e2");
    a.w(ppc::addi(10, 28, 8)); // the beginnings
    a.w(ppc::addi(9, 31, 0x200));
    a.label("sn_c");
    a.w(ppc::cmplw(11, 9));
    a.bc("eq", "sn_all");
    a.w(ppc::cmplw(12, 10));
    a.bc("eq", "sn_l");
    a.w(ppc::addi(11, 11, -1));
    a.w(ppc::addi(12, 12, -1));
    a.w(ppc::lbz(8, 0, 11));
    a.w(ppc::lbz(7, 0, 12));
    lower(a, 8, "sn_a");
    lower(a, 7, "sn_b");
    a.w(ppc::cmpw(8, 7));
    a.bc("eq", "sn_c");
    a.br("sn_l");
    a.label("sn_all");
    a.w(ppc::lwz(0, 0xC, 31));
    a.w(ppc::cmpwi(0, 0));
    a.bc("eq", "sn_hit");
    a.w(ppc::cmplw(12, 10));
    a.bc("ne", "sn_l");
    a.label("sn_hit");
    a.w(ppc::li(30, 0));
    a.w(ppc::stw(30, 0x224, 31)); // no dates
    a.w(ppc::lwz(0, 0, 28));
    a.w(ppc::stw(0, 0x228, 31)); // size
    a.w(ppc::li(0, 0x20));
    a.w(ppc::stb(0, 0x22C, 31)); // an ordinary file
    a.w(ppc::stb(30, 0x22D, 31)); // no short name: the long one is always there
    a.w(ppc::addi(12, 31, 0x23A));
    a.label("sn_n");
    a.w(ppc::lbz(0, 0, 10));
    a.w(ppc::stb(0, 0, 12));
    a.w(ppc::addi(10, 10, 1));
    a.w(ppc::addi(12, 12, 1));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "sn_n");
    a.label("sn_ret");
    lad(a, 3, MTX);
    a.bl_addr(OS_UNLOCK_MUTEX);
    a.w(ppc::mr(3, 30));
    epilog(a, 5);
}

/// reg = the ASCII letter in it as a lower case one (r0 is lost)
fn lower(a: &mut Asm, reg: i32, tag: &str) {
    a.w(ppc::addi(0, reg, -0x41));
    a.w(ppc::cmplwi(0, 25));
    a.bc("gt", tag);
    a.w(ppc::addi(reg, reg, 0x20));
    a.label(tag);
}

/// Where the launchers' code handler writes to memory for its 00 / 02, 04, 06, C2 and C6 codes, and its way out: (offset in it, the
/// instruction, our label). It never tells the processor that it changed code (no dcbst / icbi), so code that was already in the instruction
/// cache, or already translated by something that isn't an interpreter, goes on as it was. Each of these goes through `handler_writes` instead.
pub const HANDLER_WRITES: [(u32, u32, &str); 8] = [
    (0x21C, 0x7C8961AE, "hw_8"), (0x228, 0x7C89632E, "hw_16"), (0x240, 0x908C0000, "hw_32"), (0x25C, 0x7CA961AE, "hw_str"),
    (0x750, 0x90AC0000, "hw_c6"), (0x764, 0x90AC0000, "hw_c2"), (0x77C, 0x90AB0000, "hw_back"), (0x154, 0x7F2000A6, "hw_end"),
];

/// The handler's writes, only when they change something (it runs every field). What makes a change of code be seen comes at its way out, and
/// only for the words that aren't what they were when it began: codes of one list write over each other's words, so those change several times
/// in each run and end as they were. Told each time, a recompiler makes the same code again every field, until its memory is full.
/// The registers used (r5, r9, r11 where free, r18, r22-r24, r27, r30, lr, cr0) hold nothing of the handler's at these places.
fn handler_writes(a: &mut Asm, handler: u32) {
    // (old value's load, compare, write, base, index)
    let forms: [(Vec<u32>, u32, i32, i32); 7] = [
        (vec![ppc::lbzx(11, 9, 12), ppc::rlwinm(5, 4, 0, 24, 31), ppc::cmpw(11, 5)], ppc::stbx(4, 9, 12), 9, 12),
        (vec![ppc::lhzx(11, 9, 12), ppc::rlwinm(5, 4, 0, 16, 31), ppc::cmpw(11, 5)], ppc::sthx(4, 9, 12), 9, 12),
        (vec![ppc::lwz(9, 0, 12), ppc::cmpw(9, 4)], ppc::stw(4, 0, 12), 0, 12),
        (vec![ppc::lbzx(11, 9, 12), ppc::cmpw(11, 5)], ppc::stbx(5, 9, 12), 9, 12),
        (vec![ppc::lwz(9, 0, 12), ppc::cmpw(9, 5)], ppc::stw(5, 0, 12), 0, 12),
        (vec![ppc::lwz(9, 0, 12), ppc::cmpw(9, 5)], ppc::stw(5, 0, 12), 0, 12),
        (vec![ppc::lwz(9, 0, 11), ppc::cmpw(9, 5)], ppc::stw(5, 0, 11), 0, 11),
    ];
    for ((off, _, label), (same, write, ra, rb)) in HANDLER_WRITES.into_iter().zip(forms) {
        let back = handler + off + 4;
        a.label(label);
        for w in same {
            a.w(w);
        }
        a.wf(|pc, _| ppc::bc("eq", pc, pc + 0x10));
        a.w(if ra == 0 { ppc::mr(30, rb) } else { ppc::add(30, ra, rb) });
        a.bl("hw_note");
        a.w(write);
        a.wf(move |pc, _| ppc::b(pc, back, false));
    }

    // r30 = an address about to be written: its word is noted, unless it is already
    a.label("hw_note");
    a.w(ppc::rlwinm(30, 30, 0, 0, 29));
    lad(a, 27, NOTES);
    a.w(ppc::lwz(24, 0, 27));
    a.w(ppc::add(23, 27, 24));
    a.label("hn_next");
    a.w(ppc::cmpw(23, 27));
    a.bc("eq", "hn_new");
    a.w(ppc::lwz(22, 0, 23));
    a.w(ppc::addi(23, 23, -8));
    a.w(ppc::cmpw(22, 30));
    a.bc("ne", "hn_next");
    a.w(ppc::BLR);
    a.label("hn_new");
    a.w(ppc::cmpwi(24, 8 * NOTES_MAX));
    a.bc("lt", "hn_room");
    a.w(ppc::mflr(22));
    a.bl("hw_tell");
    a.w(ppc::mtlr(22)); // (r24 = 0 now)
    a.label("hn_room");
    a.w(ppc::addi(24, 24, 8));
    a.w(ppc::stw(24, 0, 27));
    a.w(ppc::add(23, 27, 24));
    a.w(ppc::stw(30, 0, 23));
    a.w(ppc::lwz(22, 0, 30));
    a.w(ppc::stw(22, 4, 23));
    a.w(ppc::BLR);

    // the handler's way out
    a.label("hw_end");
    a.bl("hw_tell");
    a.w(HANDLER_WRITES[7].1);
    a.wf(move |pc, _| ppc::b(pc, handler + HANDLER_WRITES[7].0 + 4, false));

    // the processor is told of the noted words that aren't what they were; none is noted any more
    a.label("hw_tell");
    lad(a, 27, NOTES);
    a.w(ppc::lwz(24, 0, 27));
    a.w(ppc::add(23, 27, 24));
    a.label("ht_next");
    a.w(ppc::cmpw(23, 27));
    a.bc("eq", "ht_done");
    a.w(ppc::lwz(24, 0, 23));
    a.w(ppc::lwz(18, 0, 24));
    a.w(ppc::lwz(24, 4, 23));
    a.w(ppc::cmpw(18, 24));
    a.bc("eq", "ht_same");
    a.w(ppc::lwz(24, 0, 23));
    a.w(ppc::dcbst(0, 24));
    a.w(ppc::SYNC);
    a.w(ppc::icbi(0, 24));
    a.label("ht_same");
    a.w(ppc::addi(23, 23, -8));
    a.br("ht_next");
    a.label("ht_done");
    a.w(ppc::li(24, 0));
    a.w(ppc::stw(24, 0, 27));
    a.w(ppc::SYNC);
    a.w(ppc::BLR);
}

/// runs from __init_data (once per .bss section), before OSInit. On the first call the EX RAM block + hash table are placed:
///  mem2: <below> bytes under the MEM2 arena top (0x80003128, lowered to the block); the MEM1 arena top is set to arena_hi if given
///  else: under the FST the apploader placed (0x80000038) and its BI2 block (0x800000F4); the MEM1 arena top OSInit uses
///        (0x80003110, else BI2 0x80000034) becomes min(arena_hi, block) (arena_hi 0: the block itself)
/// bss_clear(r3 = start, r4 = 0, r5 = size): memset every gap of [start, start+size) not covered by the protect table
fn bss_clear(a: &mut Asm, arena_hi: u32, below: u32, data_size: u32, mem2: bool) {
    a.label("bss");
    a.w(ppc::stwu(1, -0x20, 1));
    a.w(ppc::mflr(0));
    a.w(ppc::stw(0, 0x24, 1));
    a.w(ppc::stmw(27, 0x0C, 1));
    a.w(ppc::mr(31, 3));
    a.w(ppc::add(30, 3, 5));
    a.wf(|_, l| ppc::lis(10, hi_adj(l["ram"])));
    a.wf(|_, l| ppc::lwz(0, (l["ram"] & 0xFFFF) as u16 as i16 as i32, 10));
    a.w(ppc::cmpwi(0, 0));
    a.bc("ne", "placed");
    a.w(ppc::lis(11, 0x8000u32 as i32));
    if mem2 {
        a.w(ppc::lwz(12, 0x3128, 11));
        a.w(ppc::cmpwi(12, 0));
        a.bc("ne", "m2_ok");
        a.la(12, 0x935E0000);
        a.label("m2_ok");
        a.la(10, below);
        a.w(ppc::subf(12, 10, 12));
        a.w(ppc::rlwinm(12, 12, 0, 0, 26));
        a.w(ppc::stw(12, 0x3128, 11));
        if arena_hi != 0 {
            a.la(9, arena_hi);
            a.w(ppc::stw(9, 0x34, 11));
            a.w(ppc::stw(9, 0x3110, 11));
        }
    } else {
        // below the FST (0x80000038) and the BI2 block the apploader leaves under it (0x800000F4)
        a.w(ppc::lwz(12, 0x38, 11));
        a.w(ppc::lwz(10, 0xF4, 11));
        a.w(ppc::cmplw(10, 12));
        a.bc("ge", "bi2_ok");
        a.w(ppc::rlwinm(0, 10, 4, 28, 31));
        a.w(ppc::cmplwi(0, 8));
        a.bc("ne", "bi2_ok");
        a.w(ppc::mr(12, 10)); // only a MEM1 address
        a.label("bi2_ok");
        a.la(10, below);
        a.w(ppc::subf(12, 10, 12));
        a.w(ppc::rlwinm(12, 12, 0, 0, 26));
        a.w(ppc::mr(9, 12));
        if arena_hi != 0 {
            a.la(10, arena_hi);
            a.w(ppc::cmplw(10, 12));
            a.bc("ge", "ah_min");
            a.w(ppc::mr(9, 10));
            a.label("ah_min");
        }
        a.w(ppc::stw(9, 0x34, 11));
        a.w(ppc::stw(9, 0x3110, 11));
    }
    a.wf(|_, l| ppc::lis(10, hi_adj(l["ram"])));
    a.wf(|_, l| ppc::stw(12, (l["ram"] & 0xFFFF) as u16 as i16 as i32, 10));
    a.w(ppc::mr(3, 12));
    a.w(ppc::li(4, 0));
    a.la(5, data_size);
    a.bl_addr(MEMSET);
    a.label("placed");
    a.wf(|_, l| ppc::lis(29, hi_adj(l["table"])));
    a.wf(|_, l| ppc::addi(29, 29, (l["table"] & 0xFFFF) as i32));
    a.label("loop");
    a.w(ppc::lwz(28, 0, 29));
    a.w(ppc::cmpwi(28, 0));
    a.bc("eq", "tail");
    a.w(ppc::lwz(27, 4, 29));
    a.w(ppc::addi(29, 29, 8));
    a.w(ppc::cmplw(28, 30));
    a.bc("le", "lo_ok");
    a.w(ppc::mr(28, 30));
    a.label("lo_ok");
    a.w(ppc::cmplw(28, 31));
    a.bc("le", "skip");
    a.w(ppc::mr(3, 31));
    a.w(ppc::li(4, 0));
    a.w(ppc::subf(5, 31, 28));
    a.bl_addr(MEMSET);
    a.label("skip");
    a.w(ppc::cmplw(27, 31));
    a.bc("le", "loop");
    a.w(ppc::mr(31, 27));
    a.br("loop");
    a.label("tail");
    a.w(ppc::cmplw(30, 31));
    a.bc("le", "done");
    a.w(ppc::mr(3, 31));
    a.w(ppc::li(4, 0));
    a.w(ppc::subf(5, 31, 30));
    a.bl_addr(MEMSET);
    a.label("done");
    a.w(ppc::lmw(27, 0x0C, 1));
    a.w(ppc::lwz(0, 0x24, 1));
    a.w(ppc::mtlr(0));
    a.w(ppc::addi(1, 1, 0x20));
    a.w(ppc::BLR);
}

/// the code handler's writes' part alone, for right after the handler; `ram`: where the RAM block's address is kept
pub fn build_writes(base_addr: u32, handler: u32, ram: u32) -> (Vec<u8>, HashMap<String, u32>) {
    let mut a = Asm::new(base_addr);
    a.labels.insert("ram".into(), ram);
    handler_writes(&mut a, handler);
    (a.bytes(), a.labels.clone())
}

/// assemble at `base_addr`. RAM block + hash table: `fst_margin` below the FST (or at the top of MEM2 (`mem2`));
/// `arena_hi`: fixed MEM1 arena top (0: leave / the block); `handler`: where the code handler is, if its writes' part goes here too
pub fn build(base_addr: u32, protect: &[(u32, u32)], pack: &PackInfo, handler: Option<u32>, arena_hi: u32, fst_margin: u32, mem2: bool) -> Result<(Vec<u8>, HashMap<String, u32>)> {
    let mut a = Asm::new(base_addr);
    let ds = data_size(pack.paths.len());
    bss_clear(&mut a, arena_hi, ((if mem2 { 0 } else { fst_margin }) + ds + pack.index_load + 0x1F) & !0x1F, ds, mem2);
    sd_disc(&mut a, pack);
    if let Some(handler) = handler {
        handler_writes(&mut a, handler);
    }
    a.label("table");
    let mut prot = protect.to_vec();
    prot.sort_by_key(|r| r.0);
    for (lo, hi) in prot {
        a.w(lo);
        a.w(hi);
    }
    a.w(0);
    a.w(0);
    a.label("ram");
    a.w(0);
    a.label("paths");
    for p in &pack.paths {
        let mut b = [0u8; 0x10];
        let t = p.as_bytes();
        require(t.len() < 0x10, "pack path too long")?;
        b[..t.len()].copy_from_slice(t);
        for k in (0..0x10).step_by(4) {
            a.w(get32(&b, k));
        }
    }
    Ok((a.bytes(), a.labels.clone()))
}
