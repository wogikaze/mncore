//! DRAM indirect MV transfers without `nd`: cases where the simulator used to differ from the
//! official emulator, replayed against its recorded output in `mv_indirect_reference.tsv` (see
//! `common/mod.rs`).
mod common;
use common::*;

/// DRAM indirect access without `nd` (entry 2 of mncore-fpga's docs/divergences.md): every chunk
/// uses `DAR[M]` and the offset grows (`16 * (DAR[M] + i)`), unlike SDM 3.5.6's `DAR[M + i]`.
/// `mv_nd2` is a control.
fn mv_cases() -> Vec<Case> {
    let mut head = String::new();
    // DRAM group 0: chunks 0..31 hold 0xD000.. | address; DAR entries are chunks 0..15.
    let dram: Vec<u64> = (0..512).map(|a| 0xd000_0000_0000_0000 | a).collect();
    head += &dram0(&dram);
    let dar: Vec<u64> = (0..32u64).map(|i| (((5 * i + 3) % 16) << 32) | ((5 * i + 11) % 16)).collect();
    head += &dset("$lc0n0c0", &dar);
    head += &dset("$lc512n0c0", &(0..256).map(|a| 0xc000_0000_0000_0000 | a).collect::<Vec<_>>());
    head += "l2bmdars $lc0@.0 $dar0; l2bmdarw\n";
    head += &"l2bmdarw\n".repeat(15);
    head += "nop/3\n";
    let l2 = "d get $lc256n0c0 64\n";
    let dram = "d get $d0n0 512\n";
    [
        ("mv_nd0_read", "mvp/n64 $di8@0 $lc256@0.0", l2),
        ("mv_nd0_write", "mvp/n64 $lc512@0.0 $di9@0", dram),
        ("mv_nd0_mvb", "mvb/n128 $di8 $lc256", "d get $lc256n0c0 128\n"),
        ("mv_nd2", "mvp/n64nd2 $di8@0 $lc256@0.0\nmvp/n64nd3 $lc512@0.0 $di12@0", "d get $lc256n0c0 64\nd get $d0n0 512\n"),
    ]
    .into_iter()
    .map(|(name, body, get)| Case { name, vsm: format!("{head}{body}\nnop/3\n{get}"), drop: None })
    .collect()
}

#[test]
fn mv_indirect_without_nd_matches_recorded_official_output() {
    check("mv_indirect_reference", &mv_cases());
}
