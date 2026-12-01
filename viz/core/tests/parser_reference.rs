//! VSM spellings the official assembler accepts: cases where the simulator used to differ from the
//! official emulator, replayed against its recorded output in `parser_reference.tsv` (see
//! `common/mod.rs`).
mod common;
use common::*;
use std::fmt::Write;

/// `uhbfn/<n>` and `uhbfe/<n>` (entry 8 of mncore-fpga's docs/divergences.md), which the parser
/// used to read as a mask.
fn bf_cases() -> Vec<Case> {
    let mut rng = Rng(8);
    let mut half = || {
        let r = rng.next();
        let exps = [0, 1, 2, 20, 30, 31, 32, 33, 40, 62, 63, 25, 27, 29, 34, 36];
        ((r & 1) << 15) | (exps[(r >> 1) as usize % exps.len()] << 9) | ((r >> 8) & 0x1ff)
    };
    let mut head = String::new();
    for m in 0..2 {
        for p in 0..4 {
            let v: Vec<u64> = (0..8).map(|_| (half() << 48) | (half() << 32) | (half() << 16) | half()).collect();
            head += &dset(&format!("$lr0n0c0b0m{m}p{p}"), &v);
        }
    }
    let gets = pe_gets(&[16], 0..2);
    [("bf_uhbfn7", "uhbfn/7"), ("bf_uhbfe7", "uhbfe/7"), ("bf_uhbfn6", "uhbfn/6"), ("bf_uhbfe9", "uhbfe/9")]
        .into_iter()
        .map(|(name, op)| Case { name, vsm: format!("{head}{op} $lr0v $lr16v\nnop/3\n{gets}"), drop: None })
        .collect()
}
/// Hexadecimal float literals (entry 9 of mncore-fpga's docs/divergences.md) in the range of normal
/// numbers, including rounding to nearest even and overflow. (Subnormal results are not covered:
/// the official assembler encodes them differently from `strtof`, for decimal literals too.)
fn hex_float_cases() -> Vec<Case> {
    let lits = [
        "0x3.p+22", "0x1p0", "0X1.8P1", "0x.8p1", "0x1.fffffep127", "0x1.ffffffp127", "0x1p-126",
        "0x1.000001p0", "0x1.0000018p0", "0x1.0000008p0", "0x1.00000080000000001p0",
        "0xabcdef.123p-3", "-0x3.p+22", "+0x1.4p3", "0x0p0", "0x123456789abcdef0123p-40",
        "0xffffff.8p0", "0xfffffe.8p0", "0x1.000003p0", "0x1.fffffefp127", "0x7.7p-5",
    ];
    let mut f = String::new();
    let mut h = String::new();
    for (i, l) in lits.iter().enumerate() {
        writeln!(f, "imm f\"{l}\" $ln{}", 2 * i).unwrap();
        // Half results stay normal: the official assembler clamps out-of-range halves.
        if !l.contains("127") && !l.contains("-126") && !l.contains("0123p") {
            writeln!(h, "imm h\"{l}\" $ln{}", 100 + 2 * i).unwrap();
        }
    }
    let vsm = format!("{f}{h}nop/3\nd get $ln0n0c0b0m0p0 {}\nd get $ln100n0c0b0m0p0 {}\n", lits.len(), lits.len());
    vec![Case { name: "hex_float_imm", vsm, drop: None }]
}

#[test]
fn parsed_programs_match_recorded_official_output() {
    check("parser_reference", &[bf_cases(), hex_float_cases()].concat());
}
