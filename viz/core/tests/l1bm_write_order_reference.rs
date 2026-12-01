//! The order of PE-side and L2BM-side L1BM writes in one word: cases where the simulator used to
//! differ from the official emulator, replayed against its recorded output in
//! `l1bm_write_order_reference.tsv` (see `common/mod.rs`).
mod common;
use common::*;

/// PE-to-L1BM and L2BM-to-L1BM writes to the same L1BM long word in one word (entry 20 of
/// mncore-fpga's docs/divergences.md): each cycle writes the PE side first, whatever the order of
/// the expressions. In `ww_m4_b16` the two parts do not overlap (a control).
fn l1_write_order_cases() -> Vec<Case> {
    let mut rng = Rng(20);
    let mut head = String::new();
    for m in 0..16 {
        for p in 0..4 {
            let v: Vec<u64> = (0..16).map(|_| rng.next() & 0x0000_ffff_0000_ffff).collect();
            head += &dset(&format!("$lr0n0c0b0m{m}p{p}"), &v);
        }
    }
    head += &dset("$lb0n0c0b0", &(0..256).map(|_| rng.next()).collect::<Vec<_>>());
    head += &dset("$lc0n0c0", &(0..256).map(|_| rng.next()).collect::<Vec<_>>());
    let tail = "nop/3\nd get $lb0n0c0b0 256\n";
    [
        ("ww_l2_first", "l2bmb $lc64 $lb16; l1bmm@0 $lr0v $lb16"),
        ("ww_pe_first", "l1bmm@0 $lr0v $lb16; l2bmb $lc64 $lb16"),
        ("ww_m_b20", "l2bmb $lc64 $lb16; l1bmm@0 $lr0v $lb20"),
        ("ww_mw_b16", "l1bmm@0 $llr0v $llb16; l2bmb $lc64 $lb16"),
        ("ww_m4_b16", "l1bmm4@0 $lr0v $lb16; l2bmb $lc64 $lb16"),
        ("ww_d_b64", "l1bmd $lr0v $lb0; l2bmb $lc64 $lb64"),
        ("ww_distrib", "l2bmd $lc64 $lb8; l1bmm@0 $lr0v $lb16"),
        ("ww_bcast2", "l1bmm4@0 $lr0v $lb16; l2bmb2 $lc64 $lb32"),
        ("ww_imcast", "l2bmi@1 $lb16 $lb64; l1bmm@0 $lr0v $lb68"),
        ("ww_reduce", "l1bmrliadd $lr0v $lb20; l2bmb $lc64 $lb16"),
    ]
    .into_iter()
    .map(|(name, body)| Case { name, vsm: format!("{head}{body}\n{tail}"), drop: None })
    .collect()
}

#[test]
fn l1bm_write_order_matches_recorded_official_output() {
    check("l1bm_write_order_reference", &l1_write_order_cases());
}
