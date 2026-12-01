//! Replays VSM programs against values recorded with the official emulator.
use mncore_sim::{run::Sim, vsm};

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
