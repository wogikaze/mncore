//! `Sim::run` defers the implicit `$mreadf` and `$lbf` updates of a step until a later step can
//! observe them (`Machine::sync`), while `Sim::exec` writes them after every line. Both must
//! leave the same machine state.
mod common;
use common::*;
use mncore_sim::{run::Sim, vsm};

/// Halves of one long word with exponent fields near the bias, so `hbfe` makes valid blocks.
fn halves(rng: &mut Rng) -> u64 {
    (0..4).fold(0, |acc, _| {
        let r = rng.next();
        let h = ((r & 1) << 15) | ((30 + (r >> 1) % 3) << 9) | ((r >> 8) & 0x1ff);
        (acc << 16) | h
    })
}

fn programs() -> Vec<(&'static str, String)> {
    let mut rng = Rng(27);
    let mut head = String::new();
    for m in 0..4 {
        for p in 0..4 {
            let v: Vec<u64> = (0..16).map(|_| halves(&mut rng)).collect();
            head += &dset(&format!("$lm0n0c0b0m{m}p{p}"), &v);
            head += &dset(&format!("$lr0n0c0b0m{m}p{p}"), &v[..4]);
        }
    }
    let l1: Vec<u64> = (0..64).map(|_| rng.next()).collect();
    head += &dset("$lb0n0c0b0", &l1);
    head += "hbfe/9 $lm0v $ln0v\nhbfe/9 $lm8v $ln8v\nnop/3\n";
    vec![
        // The implicit $mreadf update reads the matrix register before the noforward word
        // rewrites it.
        (
            "mreadf_across_matrix_write",
            head.clone()
                + "hmwrite $ln0v $ly0\nnop/3\nlpassa $lm16 $ln40\n"
                + "noforward; hmwrite $ln8v $ly0\nlpassa $mreadf $ln48\nnop/3\n",
        ),
        // The implicit $lbf update reads L1BM before the noforward word writes it.
        (
            "lbf_across_l1bm_write",
            head.clone()
                + "l1bmp $lb16 $ln8\nlpassa $lm2 $ln32\nnoforward; l1bmd $lr0v $lb0\nnop\nnop\n"
                + "lpassa $lbf $ln24\nnop/3\n",
        ),
        // A later explicit transfer replaces a pending update.
        (
            "explicit_transfers_replace_pending",
            head + "hmwrite $ln0v $ly0\nnop/3\nlpassa $lm16 $ln40\nhmread $ly0 $ln56\n"
                + "lpassa $lm2 $ln32\nl1bmp $lb8 $ln60\nnop/3\nlpassa $mreadf $ln64\n"
                + "lpassa $lbf $ln68\nnop/3\n",
        ),
    ]
}

/// Everything a step can change, except the off-chip memories (no MV here).
fn state(sim: &Sim) -> String {
    let m = &sim.m;
    let pes: Vec<_> = m
        .pes
        .iter()
        .map(|p| (p.t, p.bar0, p.bar1, p.mask, p.aluf, p.mauf, p.mreadf, p.lbf))
        .collect();
    format!(
        "{pes:?}{:?}{:?}{:?}{:?}{:?}{:?}{:?}",
        m.mem.lm0, m.mem.lm1, m.mem.grf0, m.mem.grf1, m.mats, m.blocks.l1bm, m.fwd_error
    )
}

#[test]
fn deferred_updates_match_eager_updates() {
    for (name, text) in programs() {
        let lines = vsm::parse(&text).unwrap();
        let mut deferred = Sim::new();
        deferred.run(&lines).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let mut eager = Sim::new();
        for (_, line) in &lines {
            eager.exec(line).unwrap_or_else(|e| panic!("{name}: {}", e.message()));
        }
        assert!(state(&deferred) == state(&eager), "{name}: the deferred run differs");
        assert!(deferred.m.pes[0].mreadf != [[0; 4]; 4] || name.starts_with("lbf"), "{name}");
    }
}
