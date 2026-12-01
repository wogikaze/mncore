//! Consecutive `l2bmdars` words: cases where the simulator used to differ from the official
//! emulator, replayed against its recorded output in `dars_reference.tsv` (see
//! `common/mod.rs`).
mod common;
use common::*;
use std::fmt::Write;

/// Consecutive `l2bmdars` words (entry 19 of mncore-fpga's docs/divergences.md): only the first
/// sets the DAR write address, resets the DAR buffer read address and chooses the L2B. The DAR is
/// observed through DRAM indirect reads: DRAM chunk k holds 0xD000 + k. In `dars_nop_between` the
/// run ends (a control).
fn dars_cases() -> Vec<Case> {
    let mut head = String::new();
    for l2b in 0..2u64 {
        let chunk = |i: u64, half: u64| (7 * i + 3 * half + 29 * l2b) % 64;
        let v: Vec<u64> = (0..512).map(|i| (chunk(i, 0) << 32) | chunk(i, 1)).collect();
        head += &dset(&format!("$lc0n0c{l2b}"), &v);
    }
    let dram: Vec<u64> = (0..1024).map(|k| 0xd000 + k / 16).collect();
    head += &dram0(&dram);
    let observe = |a: u32| {
        let mut s = format!("nop/3\nmvp/n256nd1 $di{a}@0 $lc20480@0.0\nnop/3\n");
        for i in 0..16 {
            writeln!(s, "d get $lc{}n0c0 1", 20480 + 16 * i).unwrap();
        }
        s
    };
    [
        ("dars_consecutive", &["l2bmdars $lc0@.0 $dar0; l2bmdarw", "l2bmdars $lc64@.1 $dar100; l2bmdarw", "l2bmdarw"][..], 0),
        ("dars_consecutive_dar100", &["l2bmdars $lc0@.0 $dar0; l2bmdarw", "l2bmdars $lc64@.1 $dar100; l2bmdarw", "l2bmdarw"], 96),
        ("dars_m_word_between", &["l2bmdars $lc0@.1 $dar0; l2bmdarw", "mvp/n64 $d0@0 $p0@0", "l2bmdars $lc128@.0 $dar100; l2bmdarw"], 0),
        ("dars_nop_between", &["l2bmdars $lc0@.1 $dar0; l2bmdarw", "nop", "l2bmdars $lc128@.0 $dar8; l2bmdarw"], 0),
        (
            "dars_three",
            &[
                "l2bmdars $lc0@.1 $dar0; l2bmdarw",
                "l2bmdars $lc64@.0 $dar100; l2bmdarw",
                "l2bmdars $lc192@.0 $dar200",
                "l2bmdarw",
                "l2bmdars $lc256@.0 $dar4; l2bmdarw",
            ],
            0,
        ),
    ]
    .into_iter()
    .map(|(name, body, a)| Case { name, vsm: format!("{head}{}\n{}", body.join("\n"), observe(a)), drop: None })
    .collect()
}

#[test]
fn consecutive_l2bmdars_match_recorded_official_output() {
    check("dars_reference", &dars_cases());
}
