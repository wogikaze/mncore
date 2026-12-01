//! The L1BM turnaround register `$lbi`: cases where the simulator used to differ from the official
//! emulator, replayed against its recorded output in `lbi_reference.tsv` (see
//! `common/mod.rs`).
mod common;
use common::*;

/// `$lbi` (entries 16 and 17 of mncore-fpga's docs/divergences.md). It keeps its value across words
/// without a PE-to-L1BM transfer. A turnaround-only word (`l1bmm $lbi ...`) makes a one-long-word
/// transfer of zero into `$lbi` (MSB plane 0, LSB plane kept), except in a noforward word; the
/// assembler does not place two turnaround reads back to back, so those cases drop the transfer
/// between them.
fn lbi_cases() -> Vec<Case> {
    let mut rng = Rng(16);
    let mut head = String::new();
    for p in 0..4 {
        let v: Vec<u64> = (0..16).map(|_| rng.next()).collect();
        head += &dset(&format!("$lr0n0c0b0m0p{p}"), &v);
    }
    head += &dset("$lb0n0c0b0", &(0..64).map(|a| 0xb000_0000_0000_0000 | a).collect::<Vec<_>>());
    let gets = pe_gets(&[16, 32, 48], 0..2);
    let case = |name, body: &[&str], drop| Case { name, vsm: format!("{head}{}\nnop/3\n{gets}", body.join("\n")), drop };
    vec![
        case("lbi_kept", &["l1bmm@0 $lr0v $lbi", "l1bmp $lb0 $lr48v", "nop", "l1bmm $lbi $lr16v"], None),
        case(
            "lbi_turnaround_only",
            &["l1bmm@0 $lr0v $lbi", "l1bmm $lbi $lr16v", "l1bmm@0 $lr0v $lbi # dropped", "l1bmm $lbi $lr32v"],
            Some(3),
        ),
        case(
            "lbi_turnaround_only_two_planes",
            &["l1bmm@0 $llr0v $llbi", "l1bmm $llbi $llr16v", "l1bmm@0 $llr0v $llbi # dropped", "l1bmm $llbi $llr32v"],
            Some(3),
        ),
        case(
            "lbi_turnaround_only_noforward",
            &["l1bmm@0 $lr0v $lbi", "l1bmm $lbi $lr16v;noforward", "l1bmm@0 $lr0v $lbi # dropped", "l1bmm $lbi $lr32v"],
            Some(3),
        ),
    ]
}

#[test]
fn lbi_matches_recorded_official_output() {
    check("lbi_reference", &lbi_cases());
}
