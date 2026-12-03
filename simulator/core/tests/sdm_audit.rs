//! Replays the SDM audit reproducers (`experiments/sdm-audit/repro/`) against the
//! official emulator's dumps recorded next to them by `record.sh`. Each listed reproducer once
//! showed a difference from the emulator; the challenge emulator and SDK 0.9 agree on all of
//! them.
use mncore_sim::{emu, run::Sim, vsm};
use std::path::PathBuf;

fn repro_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("experiments/sdm-audit/repro")
}

/// Runs one reproducer and returns the values that differ from the recorded dump.
fn mismatches(name: &str) -> Vec<String> {
    let dir = repro_dir();
    let src = std::fs::read_to_string(dir.join(format!("{name}.vsm"))).unwrap();
    let dump = std::fs::read_to_string(dir.join(format!("{name}.dmp"))).unwrap();
    let expect = emu::parse_dump(&dump);
    // Only a reproducer whose point is that nothing gets printed may have an empty dump.
    assert!(!expect.is_empty() || EMPTY_DUMP.contains(&name), "{name}: empty dump");
    let mut sim = Sim::new();
    if let Err(e) = sim.run(&vsm::parse(&src).unwrap_or_else(|e| panic!("{name}: {e}"))) {
        return vec![format!("{name}: simulator stopped at line {}: {}", e.line, e.msg)];
    }
    let mut keys: Vec<_> = expect.keys().chain(sim.dump.keys().filter(|k| !expect.contains_key(*k))).collect();
    keys.sort();
    keys.into_iter()
        .filter(|k| sim.dump.get(*k) != expect.get(*k))
        .map(|k| {
            format!(
                "{name}: {} {} {}: emu={:?} sim={:?}",
                k.0,
                k.1,
                k.2,
                expect.get(k).map(|v| format!("{v:016x}")),
                sim.dump.get(k).map(|v| format!("{v:016x}"))
            )
        })
        .collect()
}

/// Reproducers whose recorded dump is empty on purpose.
const EMPTY_DUMP: &[&str] = &["dbg-quit"];

/// Parses and runs a VSM source on the simulator, returning the error message of the parser
/// or of the run.
fn sim_error(src: &str) -> Option<String> {
    let lines = match vsm::parse(src) {
        Ok(l) => l,
        Err(e) => return Some(format!("parse: {e}")),
    };
    Sim::new().run(&lines).err().map(|e| format!("run: line {}: {}", e.line, e.msg))
}

/// Reproducers the official tools reject (no dump is recorded): the simulator must stop too.
#[test]
fn audit_reproducers_rejected_like_emulator() {
    for (name, stage) in [
        ("dbg-dset-short-payload", "parse"),
        ("dbg-dset-out-of-range", "run"),
        ("pe-wait-double-done", "run: line 5: runtime error: PE waits for double asserted DT done flag"),
    ] {
        let src = std::fs::read_to_string(repro_dir().join(format!("{name}.vsm"))).unwrap();
        assert!(!repro_dir().join(format!("{name}.dmp")).exists(), "{name}: has a dump");
        let err = sim_error(&src).unwrap_or_else(|| panic!("{name}: the simulator accepted it"));
        assert!(err.starts_with(stage), "{name}: expected a {stage} error, got {err}");
    }
}

/// Debug statements and instructions the assembler or the emulator rejects (measured on the
/// challenge emulator).
#[test]
fn rejected_like_emulator() {
    let parse_errors = [
        "d set $lm0n0c0b0m0p0 2 0123456789abcdef0123456789abcdef0123456789abcdef", // too many
        "d set $lm0n0c0b0m0p0 1",                                                   // empty
        "d set $lm0n0c0b0m0p0 1 0123456789abcde",                                   // odd digits
        "d set $lm0n0c0b0m0p0 2 0123456789abcdefl1",                                // mixed with plain
        "d set $lm0n0c0b0m0p0 1 L1",
        "d set $lm0n0c0b0m0p0 1 h1_2_3",
        "d set $lm0n0c0b0m0p0 1 s1",
        "d set $lm0n0c0b0m0p0 1 s_1",
        "d set $lm0n0c0b0m0p0 1 s1__1",
        "d set $lm0n0c0b0m0p0 1 l1_2",
        "d set $lm0n0c0b0m0p0 1 l12g",
        "d set $lm0n0c0b0m0p0 1 l000000000000000001", // 18 digits
        "d set $llr0n0c0b0m0p0 1 l1",
        "quitx",
    ];
    for src in parse_errors {
        assert!(sim_error(src).is_some_and(|e| e.starts_with("parse")), "`{src}` should not parse");
    }
    let run_errors = [
        "d set $lm4094n0c0b0m0p0 2 l5l6",
        "d set $m4095n0c0b0m0p0 2 l5l6",
        "d set $lr512n0c0b0m0p0 1 l5",
        "d set $lt 5 l1l2l3l4l5",
        "mvp/n0 $p0@0 $d0@0",
        "mvb/n0 $d0 $lc0",
        "mvriiadd/n0 $lc0 $d4096",
    ];
    for src in run_errors {
        assert!(sim_error(src).is_some_and(|e| e.starts_with("run")), "`{src}` should stop the run");
    }
}

/// `d set` payload forms the official assembler accepts, with the long words it gives.
#[test]
fn debug_set_payload_forms() {
    let cases: [(&str, &[u64]); 7] = [
        ("l0123456789abcdef0", &[0x1234_5678_9abc_def0]), // 17 digits: truncated
        ("s123456789_1", &[0x2345_6789_0000_0001]),
        ("h12345_1_1_1", &[0x2345_0001_0001_0001]),
        ("sABCDEF12_aBcD", &[0xabcd_ef12_0000_abcd]),
        ("l1s2_3", &[1, 0x2_0000_0003]),
        ("ABCDEF0123456789", &[0xabcd_ef01_2345_6789]),
        ("l1 l2", &[1]), // only the first token is read
    ];
    for (payload, want) in cases {
        let src = format!("d set $lm0n0c0b0m0p0 {} {payload}", want.len());
        let lines = vsm::parse(&src).unwrap_or_else(|e| panic!("{src}: {e}"));
        let vsm::Line::DebugSet { payload: got, .. } = &lines[0].1 else { panic!("{src}") };
        assert_eq!(got.as_slice(), want, "{src}");
    }
}

const FIXED: &[&str] = &[
    "alu-input-r-no-normalize",
    "alu-msl-fixed-operand",
    "alu-msr-fixed-operand",
    "dbg-dset-lsh-payload",
    "dbg-dset-odd-long-address",
    "dbg-imm-float-clamp",
    "dbg-imm-half-clamp",
    "dbg-quit",
    "l1-reduce-e-to-lb",
    "l1-reduce-r-to-llb",
    "l2-dars-consecutive-nop",
    "l2-darw-dars-same-step",
    "l2-lbi-operand",
    "mau-dv-drop-small-product",
    "mau-fm-output-r",
    "mau-fv-drop-single-output",
    "mau-fv-drop-small-product",
    "mau-fv-output-r-flags",
    "mau-hm-ext-low-common",
    "mau-hmfmar-drop-product",
    "mau-hmmul-x-r-no-normalize",
    "mau-hmwrite-llr",
    "mau-hmwrite-odd-row",
    "mau-hmwrite-row-9",
    "mau-hv-adder-grid",
    "mau-input-e-product",
    "mau-matrix-drop-product",
    "mau-mwrite-e-signed-zero",
    "mau-mwrite-r-no-normalize",
    "mv-indirect-nd0",
    "mv-indirect-no-nd",
    "pe-wait-after-halt",
    "pe-wait-no-mv",
    "pe-wait-tags",
];

#[test]
fn audit_reproducers_match_emulator() {
    let bad: Vec<String> = FIXED.iter().flat_map(|n| mismatches(n).into_iter().take(4)).collect();
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// The emulator stops on `gmmul` with an extended x when the result is written (it records no
/// dump), and runs on when the result goes to `$nowrite`.
#[test]
fn gmmul_with_extended_x_fails_when_used() {
    let src = std::fs::read_to_string(repro_dir().join("mau-gm-input-e-error.vsm")).unwrap();
    let err = sim_error(&src).expect("gmmul with e must fail");
    assert!(err.starts_with("run") && err.contains("EXTA=1 and dmode=pseudo_single_word"), "{err}");
    let discarded = src.replace("gmmul $lx $r0ve $ln72v", "gmmul $lx $r0ve $nowrite");
    assert_ne!(discarded, src);
    assert_eq!(sim_error(&discarded), None, "a discarded result must not fail");
}
