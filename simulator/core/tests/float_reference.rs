//! Vector floating-point paths against outputs of the official emulator.
//!
//! `tests/float_reference/<family>-<seed>.vsm` are random programs with `d set` inputs and
//! `<family>-<seed>.dmp` the official emulator's `d get` output for them (challenge
//! gpfn3_package_main), both written by `simulator/core/experiments/vector-float-diff/gen.py`:
//! - `alu_r`: the ALU `r` input option (single to half) in s and h instructions;
//! - `mau_d`, `mau_f`, `mau_h`: the MAU vector FMA with `e` and `r` operands, output rounding,
//!   negation and the u/d forms, and the mask flags of the first 15 instructions; the addends sit
//!   around the product drop threshold and the adder grid, often on a tie of the output;
//! - `l1bm`: L1BM max / min reductions with `e` and `r` (and fadd with `e`), over inputs with
//!   half exponent fields 0 and 63.
//!
//! Every value the emulator printed must match the simulator.

use mncore_sim::{emu, run::Sim, vsm};
use std::path::Path;

#[test]
fn vector_float_programs_match_the_official_emulator() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/float_reference");
    let mut names: Vec<String> = std::fs::read_dir(&dir)
        .unwrap()
        .filter_map(|e| {
            let name = e.unwrap().file_name().into_string().unwrap();
            name.strip_suffix(".vsm").map(str::to_string)
        })
        .collect();
    names.sort();
    assert_eq!(names.len(), 12, "{names:?}");
    let mut report = Vec::new();
    let mut checked = 0;
    for name in &names {
        let src = std::fs::read_to_string(dir.join(format!("{name}.vsm"))).unwrap();
        let dump = std::fs::read_to_string(dir.join(format!("{name}.dmp"))).unwrap();
        let expect = emu::parse_dump(&dump);
        assert!(!expect.is_empty(), "{name}: empty dump");
        let mut sim = Sim::new();
        sim.run(&vsm::parse(&src).unwrap()).unwrap_or_else(|e| panic!("{name}: {}", e.msg));
        let mut keys: Vec<_> = expect.keys().collect();
        keys.sort();
        let bad: Vec<String> = keys
            .iter()
            .filter(|k| sim.dump.get(**k) != Some(&expect[**k]))
            .map(|k| format!("{} {} {}: emu={:x} sim={:x?}", k.0, k.1, k.2, expect[*k], sim.dump.get(*k)))
            .collect();
        checked += keys.len();
        if !bad.is_empty() {
            report.push(format!("{name}: {} of {} differ, first: {}", bad.len(), keys.len(), bad[0]));
        }
    }
    assert_eq!(checked, 6728);
    assert!(report.is_empty(), "{}", report.join("\n"));
}

fn run(program: &str) -> Sim {
    let mut sim = Sim::new();
    sim.run(&vsm::parse(program).unwrap()).unwrap();
    sim
}

fn lm1(sim: &Sim, addr: u32) -> u64 {
    sim.dump[&("LM1".to_string(), "n0c0b0m0p0".to_string(), addr)]
}

/// The examples of mncore-fpga docs/divergences.md entries 3, 4 and 6 (official emulator
/// outputs).
#[test]
fn divergence_examples() {
    // Entry 3: `r` keeps -0, an underflow's rounded mantissa and an infinity's mantissa.
    let sim = run("d set $lr0n0c0b0m0p0 2 80000000307fdfffffc0000100000000\n\
                   hpassa $llr0r $lln0\nnop/3\nd get $ln0n0c0b0m0p0 2\n");
    assert_eq!(lm1(&sim, 0), 0x8000_01ff_ff00_0000);
    // Entry 4: an extended operand is multiplied exactly.
    let sim = run("d set $lr0n0c0b0m0p0 1 bf80000100000000\n\
                   d set $ls0n0c0b0m0p0 1 bff0000000000001\n\
                   dvmulu -$lr0e $ls0 $ln0\nnop/3\nd get $ln0n0c0b0m0p0 1\n");
    assert_eq!(lm1(&sim, 0), 0xbff0_0000_2000_0001);
    // Entry 6: the product is dropped when c is 55 or more binades above it.
    let sim = run("d set $lr0n0c0b0m0p0 1 a6459c860b63a7b1\n\
                   d set $ls0n0c0b0m0p0 1 561fffffffffffff\n\
                   d set $lm0n0c0b0m0p0 1 3fd0000000000000\n\
                   dvfmau $lr0 $ls0 $lm0 $ln0\nnop/3\nd get $ln0n0c0b0m0p0 1\n");
    assert_eq!(lm1(&sim, 0), 0x3fd0_0000_0000_0000);
}

/// Entry 7: the assembler accepts `r` on any ALU instruction, but the official emulator stops
/// with InvalidArgument (`ialuc.rounda can be used only with half-word`) unless the precision is
/// s or h. Checked with lpassa, ipassa, fpassa, dpassa, iadd (on y) and msl; sadd, hpassa,
/// hfloor and hbfn run.
#[test]
fn alu_rounding_needs_a_half_word_precision() {
    for line in ["lpassa $llr0r $lln0", "fpassa $llr0r $lln0", "iadd $llr0 $llr0r $lln0", "msl $lr0r $ln0"] {
        let mut sim = Sim::new();
        let err = sim.run(&vsm::parse(&format!("{line}\n")).unwrap()).unwrap_err();
        assert!(err.msg.contains("rounda can be used only with half-word"), "{line}: {}", err.msg);
    }
    for line in ["spassa $llr0r $lln0", "sadd $llr0 $llr0r $lln0", "hfloor $llr0r $lln0"] {
        run(&format!("{line}\n"));
    }
}

/// `imm h"..."` rounds the parsed single to half like the ALU `r` option, after normalizing a
/// subnormal single (values printed by the official emulator for assemble3's words).
#[test]
fn half_immediates_round_like_the_alu_r_option() {
    for (lit, half) in [
        ("1e10", 0x7e54u64),
        ("-1e10", 0xfe54),
        ("1e30", 0x7f28),
        ("-0.0", 0x8000),
        ("1e-12", 0x0033),
        ("-1e-12", 0x8033),
        ("1e-38", 0x0167),
        ("1e-39", 0x00b9),
        ("1e-40", 0x002e),
        ("1e-45", 0x0000),
        ("inf", 0x7e00),
        ("1.0", 0x3e00),
    ] {
        let sim = run(&format!("imm h\"{lit}\" $lln0\nnop/3\nd get $ln0n0c0b0m0p0 1\n"));
        assert_eq!(lm1(&sim, 0), half * 0x0001_0001_0001_0001, "{lit}");
    }
}
