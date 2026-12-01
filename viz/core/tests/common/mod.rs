//! Replays programs against the official emulator's recorded output.
//!
//! Each case is a VSM program built by a test. Its expected values are what the official tools
//! (judge v20240826 `assemble3` and `gpfn3_package_main`) print for its `d get` lines, kept in
//! `tests/<name>.tsv`. A case with `drop` runs the emulator on the assembler's output with that j/m
//! word (1-based) removed, for word sequences the assembler rejects but the machine runs; the
//! simulator runs the program without the line marked `# dropped`, the same word.
//!
//! To record the references of a test again (needs the emulator, see `emu::emu_dir`):
//!
//!     MNCORE_RECORD=1 cargo test --release --test <name>
//!
//! `MNCORE_DUMP_VSM=<dir>` also writes each program to `<dir>/<case>.vsm`.
//!
//! `check_reference` replays fixed programs kept as `tests/<dir>/<name>.vsm` with their recorded
//! values in `<name>.tsv`.
#![allow(dead_code)]

use mncore_sim::{emu, run::Sim, vsm};
use std::collections::BTreeMap;
use std::fmt::Write;
use std::path::PathBuf;

#[derive(Clone)]
pub struct Case {
    pub name: &'static str,
    pub vsm: String,
    /// j/m word of the assembled program to remove before running the emulator.
    pub drop: Option<usize>,
}

/// SplitMix64, for reproducible data.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

pub fn hex(vals: impl IntoIterator<Item = u64>) -> String {
    vals.into_iter().map(|v| format!("{v:016x}")).collect()
}

/// A `d set` line.
pub fn dset(loc: &str, vals: &[u64]) -> String {
    format!("d set {loc} {} {}\n", vals.len(), hex(vals.iter().copied()))
}

/// An `r` line: DRAM contents of group 0 from address 0.
pub fn dram0(vals: &[u64]) -> String {
    format!("r 0 {:09x} {:03x} {}\n", 0, vals.len(), hex(vals.iter().copied()).to_uppercase())
}

/// `d get` of 8 long words at each address of the PEs of MABs `mabs` of n0c0b0.
pub fn pe_gets(addrs: &[u32], mabs: std::ops::Range<u32>) -> String {
    let mut s = String::new();
    for a in addrs {
        for m in mabs.clone() {
            for p in 0..4 {
                writeln!(s, "d get $lr{a}n0c0b0m{m}p{p} 8").unwrap();
            }
        }
    }
    s
}

/// The official emulator's values of a case.
fn record(case: &Case) -> BTreeMap<(String, String, u32), u64> {
    let asm = emu::assemble(&case.vsm).unwrap_or_else(|e| panic!("{}: {e}", case.name));
    let mut word = 0;
    let asm: String = asm
        .lines()
        .filter(|l| {
            if l.starts_with("j ") || l.starts_with("m ") {
                word += 1;
                if Some(word) == case.drop {
                    return false;
                }
            }
            l.starts_with('j') || l.starts_with('m') || l.starts_with('d') || l.starts_with("r ")
        })
        .map(|l| format!("{l}\n"))
        .collect();
    assert!(case.drop.is_none_or(|d| d <= word), "{}: no word {:?}", case.name, case.drop);
    let dump = emu::run_asm(&asm).unwrap_or_else(|e| panic!("{}: {e}", case.name));
    emu::parse_dump(&dump).into_iter().collect()
}

/// Runs every case on the simulator and compares it with `tests/<name>.tsv` (recording that first
/// with `MNCORE_RECORD`).
pub fn check(name: &str, cases: &[Case]) {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/{name}.tsv"));
    if let Some(dir) = std::env::var_os("MNCORE_DUMP_VSM") {
        for c in cases {
            std::fs::write(PathBuf::from(&dir).join(format!("{}.vsm", c.name)), &c.vsm).unwrap();
        }
    }
    if std::env::var_os("MNCORE_RECORD").is_some() {
        let mut out = String::new();
        for c in cases {
            for ((space, loc, addr), v) in record(c) {
                writeln!(out, "{}\t{space}\t{loc}\t{addr}\t{v:016x}", c.name).unwrap();
            }
        }
        std::fs::write(&path, out).unwrap();
    }
    let text = std::fs::read_to_string(&path).unwrap();
    let mut expected: BTreeMap<&str, Vec<((String, String, u32), u64)>> = BTreeMap::new();
    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        let key = (f[1].to_string(), f[2].to_string(), f[3].parse().unwrap());
        expected.entry(f[0]).or_default().push((key, u64::from_str_radix(f[4], 16).unwrap()));
    }
    assert_eq!(expected.len(), cases.len(), "recorded cases");
    let mut failures = Vec::new();
    for c in cases {
        let want = &expected[c.name];
        let program: String =
            c.vsm.lines().filter(|l| !l.ends_with("# dropped")).map(|l| format!("{l}\n")).collect();
        let mut sim = Sim::new();
        sim.run(&vsm::parse(&program).unwrap()).unwrap_or_else(|e| panic!("{}: {e:?}", c.name));
        let bad: Vec<_> = want.iter().filter(|(k, v)| sim.dump.get(k) != Some(v)).collect();
        if let Some((k, v)) = bad.first() {
            failures.push(format!(
                "{}: {} of {} values differ, first {k:?}: official {v:016x}, simulator {:?}",
                c.name,
                bad.len(),
                want.len(),
                sim.dump.get(k).map(|x| format!("{x:016x}"))
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// Runs `tests/<dir>/<name>.vsm` for every name and compares every value of `<name>.tsv`
/// (space, location, long word address, value as the official emulator printed it).
pub fn check_reference(dir: &str, names: &[&str]) {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests").join(dir);
    let mut bad = Vec::new();
    for name in names {
        let text = std::fs::read_to_string(root.join(format!("{name}.vsm"))).unwrap();
        let expect = std::fs::read_to_string(root.join(format!("{name}.tsv"))).unwrap();
        let mut sim = Sim::new();
        sim.run(&vsm::parse(&text).unwrap())
            .unwrap_or_else(|e| panic!("{name}: line {}: {}", e.line, e.msg));
        let mut n = 0;
        for line in expect.lines() {
            let f: Vec<&str> = line.split('\t').collect();
            let key = (f[0].to_string(), f[1].to_string(), f[2].parse().unwrap());
            let want = u64::from_str_radix(f[3], 16).unwrap();
            n += 1;
            if sim.dump.get(&key) != Some(&want) {
                bad.push(format!(
                    "{name} {} {} {}: emulator {want:016x}, sim {:?}",
                    f[0],
                    f[1],
                    f[2],
                    sim.dump.get(&key).map(|v| format!("{v:016x}"))
                ));
            }
        }
        assert!(n > 0, "{name}: no reference values");
    }
    assert!(bad.is_empty(), "{} values differ:\n{}", bad.len(), bad.join("\n"));
}
