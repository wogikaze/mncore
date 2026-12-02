//! Debug statements whose output differs from what they name, replayed against the official
//! emulator's output recorded in `debug_reference.tsv` (see `common/mod.rs`).
mod common;
use common::*;

/// Entry 26 of mncore-fpga's docs/divergences.md: `d get $p<addr>n<g>` prints DRAM of group g
/// at that address, under the name PIU, not PDM. PDM itself holds what MV writes there: the
/// round trip back to L2BM gets it.
fn dget_cases() -> Vec<Case> {
    let mut rng = Rng(26);
    let mut v = |n: usize| (0..n).map(|_| rng.next()).collect::<Vec<u64>>();
    let mut vsm = String::new();
    vsm += &dram0(&v(4));
    vsm += &format!("r 0 {:09x} {:03x} {}\n", 256, 2, hex(v(2).into_iter()).to_uppercase());
    vsm += &dset("$lc64n0c0", &v(4));
    vsm += "mvd/n64 $lc64 $p0@0\nnop/4\nmvp/n64 $p0@0 $lc128@0.0\nnop/4\n";
    vsm += "d get $p0n0 4\nd get $d0n0 4\nd get $p256n0 2\nd get $d256n0 2\nd get $p0n1 2\n";
    vsm += "d get $lc128n0c0 4\n";
    vec![Case { name: "dget_p_prints_dram", vsm, drop: None }]
}

#[test]
fn debug_gets_match_recorded_official_output() {
    check("debug_reference", &dget_cases());
}
