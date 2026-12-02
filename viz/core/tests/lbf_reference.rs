//! The L1BM forwarding register `$lbf` after a word without an L1BM-to-PE transfer, replayed
//! against the official emulator's output recorded in `lbf_reference.tsv` (see `common/mod.rs`).
mod common;
use common::*;
use std::fmt::Write;

/// Entry 18 of mncore-fpga's docs/divergences.md. Every PE word updates `$lbf`: a word with a
/// PE-to-L1BM transfer leaves 0, any other PE word (ALU, MAU, imm, L2BM only) reads like
/// `l1bmp $lb0`, from L1BM as it is before the word. Nop, MV and noforward words keep it.
///
/// The assembler rejects reading `$lbf` after such a word, so each case reads `$lbf` after an
/// L1BM-to-PE transfer that the emulator run drops from the assembled words (`# dropped`).
fn lbf_cases() -> Vec<Case> {
    let mut rng = Rng(18);
    let mut head = String::new();
    for b in 0..2 {
        for a in (0..256).step_by(64) {
            let v: Vec<u64> = (0..64).map(|_| rng.next()).collect();
            head += &dset(&format!("$lb{a}n0c0b{b}"), &v);
        }
        for m in 0..4 {
            for p in 0..4 {
                let v: Vec<u64> = (0..4).map(|_| rng.next()).collect();
                head += &dset(&format!("$lr0n0c0b{b}m{m}p{p}"), &v);
                head += &dset(&format!("$lm0n0c0b{b}m{m}p{p}"), &v);
            }
        }
    }
    head += &dset("$lc64n0c0", &(0..64).map(|_| rng.next()).collect::<Vec<_>>());
    let mut gets = String::new();
    for b in 0..2 {
        for m in 0..4 {
            for p in 0..4 {
                writeln!(gets, "d get $ln0n0c0b{b}m{m}p{p} 1").unwrap();
            }
        }
    }
    let case = |name, mid: &[&str]| {
        let mut body = vec!["l1bmp $lb16 $ln8"];
        body.extend_from_slice(mid);
        body.push("l1bmp $lb128 $ln40 # dropped");
        body.push("lpassa $lbf $ln0");
        let drop = Some(body.len() - 1);
        Case { name, vsm: format!("{head}{}\nnop/3\n{gets}", body.join("\n")), drop }
    };
    vec![
        case("lbf_after_alu", &["lpassa $lm2 $ln32"]),
        case("lbf_after_two_alu", &["lpassa $lm2 $ln32", "lpassa $lm0 $ln34"]),
        case("lbf_after_imm", &["imm i\"5\" $ln32"]),
        case("lbf_after_mau", &["fvadd $lm0v $lr2v $ln32v"]),
        case("lbf_after_l2bm_to_l1bm", &["l2bmb $lc64 $lb0"]),
        case("lbf_after_l1bm_to_l2bm", &["l2bmd $lb64 $lc0"]),
        case("lbf_after_dars", &["l2bmdars $lc0@.0 $dar0; l2bmdarw"]),
        case("lbf_after_pe_to_l1bm", &["l1bmd $lr0v $lb192", "nop", "nop"]),
        case("lbf_after_pe_to_l1bm_and_alu", &["lpassa $lm2 $ln32; l1bmm@0 $lr0v $lb192", "nop", "nop"]),
        case("lbf_after_nop", &["nop"]),
        case("lbf_after_mv", &["mvp/n64 $p0@0 $p64@0"]),
        case("lbf_after_noforward", &["noforward; lpassa $lm2 $ln32"]),
    ]
}

#[test]
fn lbf_matches_recorded_official_output() {
    check("lbf_reference", &lbf_cases());
}
