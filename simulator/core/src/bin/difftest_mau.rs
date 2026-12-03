//! Differential test of MAU vector instructions against the official emulator.
//!
//! Usage: difftest_mau <op> [runs] [seed]
//!   op: fvfma | fvmul | fvadd | fvsub | frelu | fvpassa | dvfmau | dvmulu | dvadd | dvpassa
//!       | hvfma | hvmul | hvadd | hvpassa
//!       and the rounded-output forms fvfmar | fvmulr | fvaddr | fvpassar | dvfmaur | dvmulur
//!       | dvaddr | hvfmar | hvmulr | hvaddr | hvpassar
//!
//! Each run fills LM0 (a), LM1 (b) and GRF0 (c) of 64 PEs with random operands, executes 32
//! steps of the instruction into GRF1, and compares every result bit for bit with `float::vfma`.
//! Some inputs put c far above the product (where the product is dropped) or just below the
//! adder grid, and some choose c as a tie of the rounded output.

use mncore_sim::emu;
use mncore_sim::float::{self, Fmt, Val, DOUBLE, HALF, SINGLE};

const PES: usize = 64;
const STEPS: usize = 32;
const UNITS: usize = STEPS * 4; // one unit per cycle: a and b are one long word each

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn mask(fmt: Fmt) -> u64 {
    u64::MAX >> (64 - fmt.width())
}

/// Random raw bits of `fmt`, biased toward the cases where rounding rules matter.
fn gen_value(rng: &mut Rng, fmt: Fmt) -> u64 {
    let sign = rng.below(2) << (fmt.width() - 1);
    let man = rng.next() & ((1 << fmt.man_bits) - 1);
    let emax = fmt.exp_max();
    let bias = fmt.bias() as u64;
    let exp = match rng.below(20) {
        0 => 0,                        // zero, possibly with a nonzero mantissa
        1 => emax,                     // infinity, possibly with a nonzero mantissa
        2 => 1 + rng.below(4),         // near underflow
        3 => emax - 1 - rng.below(4),  // near overflow
        4 => return rng.next() & mask(fmt),
        _ => bias - 8 + rng.below(16), // ordinary magnitudes
    };
    let man = match rng.below(6) {
        0 => (1 << fmt.man_bits) - 1,                       // all ones
        1 => man & !((1 << (fmt.man_bits - 6)) - 1),         // short mantissa
        2 => man | 1,                                        // low bit set
        _ => man,
    };
    sign | (exp << fmt.man_bits) | man
}

/// A finite value of `fmt` whose leading bit has unbiased exponent `lead`, or `None` when that
/// is out of range.
fn value_at(rng: &mut Rng, fmt: Fmt, lead: i64, tie_of: Option<Fmt>) -> Option<u64> {
    let biased = lead + fmt.bias() as i64;
    if biased < 1 || biased >= fmt.exp_max() as i64 {
        return None;
    }
    let man = match (tie_of, rng.below(3)) {
        // Exactly halfway between two values of the rounded output format.
        (Some(out), 0 | 1) if out.man_bits < fmt.man_bits => {
            let drop = fmt.man_bits - out.man_bits;
            (rng.next() & ((1 << fmt.man_bits) - 1) & !((1 << drop) - 1)) | (1 << (drop - 1))
        }
        (_, 2) => 0,
        _ => rng.next() & ((1 << fmt.man_bits) - 1),
    };
    Some((rng.below(2) << (fmt.width() - 1)) | ((biased as u64) << fmt.man_bits) | man)
}

fn lead_of(fmt: Fmt, bits: u64) -> Option<i64> {
    let e = (bits >> fmt.man_bits) & fmt.exp_max();
    (e != 0 && e != fmt.exp_max()).then(|| e as i64 - fmt.bias() as i64)
}

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Fma,
    Mul,
    Add,
    Sub,
    Relu,
    Pass,
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let op = args.get(1).map(String::as_str).unwrap_or("fvfma");
    let runs: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(1);
    let seed: u64 = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(1);
    const BASES: [&str; 14] = [
        "fvfma", "fvmul", "fvadd", "fvsub", "frelu", "fvpassa", "dvfmau", "dvmulu", "dvadd",
        "dvpassa", "hvfma", "hvmul", "hvadd", "hvpassa",
    ];
    let (base, round) = match op.strip_suffix('r') {
        Some(b) if BASES.contains(&b) => (b, true),
        _ => (op, false),
    };
    let (fmt, kind, mul_pes): (Fmt, Kind, [bool; 4]) = match base {
        "fvfma" => (SINGLE, Kind::Fma, [true; 4]),
        "fvmul" => (SINGLE, Kind::Mul, [true; 4]),
        "fvadd" => (SINGLE, Kind::Add, [true; 4]),
        "fvsub" => (SINGLE, Kind::Sub, [true; 4]),
        "frelu" => (SINGLE, Kind::Relu, [true; 4]),
        "fvpassa" => (SINGLE, Kind::Pass, [true; 4]),
        "dvfmau" => (DOUBLE, Kind::Fma, [true, true, false, false]),
        "dvmulu" => (DOUBLE, Kind::Mul, [true, true, false, false]),
        "dvadd" => (DOUBLE, Kind::Add, [true; 4]),
        "dvpassa" => (DOUBLE, Kind::Pass, [true; 4]),
        "hvfma" => (HALF, Kind::Fma, [true; 4]),
        "hvmul" => (HALF, Kind::Mul, [true; 4]),
        "hvadd" => (HALF, Kind::Add, [true; 4]),
        "hvpassa" => (HALF, Kind::Pass, [true; 4]),
        _ => panic!("unknown op {op}"),
    };
    if round && matches!(kind, Kind::Sub | Kind::Relu) {
        panic!("unknown op {op}");
    }
    // c is single for half; the rounded output is one size smaller, half stays half.
    let cfmt = if fmt == HALF { SINGLE } else { fmt };
    let ofmt = if !round {
        cfmt
    } else if fmt == DOUBLE {
        SINGLE
    } else {
        HALF
    };
    let lanes = 64 / fmt.width() as usize;
    // Words per unit of c and of the output (2: one long word, 4: two).
    let words = |f: Fmt| if lanes * f.width() as usize > 64 { 4 } else { 2 };
    let (cw, ow) = (words(cfmt), words(ofmt));
    let wl = |w: usize| if w == 4 { "l" } else { "" };
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let mut total = 0usize;
    let mut bad = 0usize;
    let one = float::decode(fmt, (fmt.bias() as u64) << fmt.man_bits);
    let zero = Val::Zero { neg: false };

    for run in 0..runs {
        let pe_name = |i: usize| format!("n0c0b0m{}p{}", i / 4, i % 4);
        // Per PE and unit: the lanes of a, b and c.
        let mut a = vec![vec![[0u64; 4]; UNITS]; PES];
        let mut b = vec![vec![[0u64; 4]; UNITS]; PES];
        let mut c = vec![vec![[0u64; 4]; UNITS]; PES];
        let mut vsm = String::new();
        for pe in 0..PES {
            for u in 0..UNITS {
                for lane in 0..lanes {
                    let x = if kind == Kind::Relu {
                        let sign = (rng.below(2) as u32) << 31;
                        let exponent = rng.below(137) as u32;
                        let mantissa = rng.next() as u32 & 0x7f_ffff;
                        (sign | (exponent << 23) | mantissa) as u64
                    } else {
                        gen_value(&mut rng, fmt)
                    };
                    let y = if matches!(kind, Kind::Fma | Kind::Mul) {
                        gen_value(&mut rng, fmt)
                    } else {
                        (fmt.bias() as u64) << fmt.man_bits
                    };
                    let mut z = gen_value(&mut rng, cfmt);
                    let nominal = lead_of(fmt, x).zip(lead_of(fmt, y)).map(|(p, q)| p + q);
                    match (rng.below(6), nominal) {
                        (0 | 1, _) => {
                            // Make c cancel most of a * b.
                            let p = float::vfma(fmt, cfmt, float::decode(fmt, x), float::decode(fmt, y), zero);
                            let ulps = rng.below(5);
                            z = (p ^ (1 << (cfmt.width() - 1))).wrapping_add(ulps) & mask(cfmt);
                        }
                        // c far above the product, around the point where it is dropped.
                        (2, Some(n)) => {
                            let d = cfmt.man_bits as i64 + rng.below(8) as i64;
                            z = value_at(&mut rng, cfmt, n + d, Some(ofmt)).unwrap_or(z);
                        }
                        // c around the adder grid below the product.
                        (3, Some(n)) => {
                            let k = match fmt.mul_full_bits {
                                Some(full) => (full + fmt.man_bits) as i64,
                                None => 2 * fmt.man_bits as i64 + 10,
                            };
                            let d = k - 2 + rng.below(5) as i64;
                            z = value_at(&mut rng, cfmt, n - d, None).unwrap_or(z);
                        }
                        _ => {}
                    }
                    a[pe][u][lane] = x;
                    b[pe][u][lane] = y;
                    c[pe][u][lane] = z;
                }
            }
            let pack = |vals: &[[u64; 4]], f: Fmt, w: usize| -> String {
                let mut s = String::new();
                for v in vals {
                    let mut full: u128 = 0;
                    for (l, x) in v.iter().enumerate().take(lanes) {
                        full |= (*x as u128) << (128 - f.width() as usize * (l + 1));
                    }
                    let hex = format!("{full:032X}");
                    s += &hex[..w * 8];
                }
                s
            };
            vsm += &format!("d set $lm0{} {UNITS} {}\n", pe_name(pe), pack(&a[pe], fmt, 2));
            vsm += &format!("d set $ln0{} {UNITS} {}\n", pe_name(pe), pack(&b[pe], fmt, 2));
            vsm += &format!("d set $lr0{} {} {}\n", pe_name(pe), UNITS * cw / 2, pack(&c[pe], cfmt, cw));
        }
        for s in 0..STEPS {
            let (wa, wc, wo) = (s * 8, s * 4 * cw, s * 4 * ow);
            let (lc, lo) = (wl(cw), wl(ow));
            let dst = format!("${lo}ls{wo}v");
            vsm += &match kind {
                Kind::Fma => format!("{op} $lm{wa}v $ln{wa}v ${lc}lr{wc}v {dst}\n"),
                Kind::Mul => format!("{op} $lm{wa}v $ln{wa}v {dst}\n"),
                Kind::Add => format!("{op} $lm{wa}v ${lc}lr{wc}v {dst}\n"),
                Kind::Sub => format!("fvadd $lm{wa}v -${lc}lr{wc}v {dst}\n"),
                Kind::Relu => format!("frelu $lm{wa}v ${lc}lr{wc}v {dst}\n"),
                Kind::Pass => format!("{op} $lm{wa}v {dst}\n"),
            };
        }
        vsm += "nop\n";
        for pe in 0..PES {
            vsm += &format!("d get $ls0{} {}\n", pe_name(pe), UNITS * ow / 2);
        }

        let dump = match emu::run(&vsm) {
            Ok(d) => d,
            Err(e) => {
                eprintln!("{e}");
                std::process::exit(2);
            }
        };
        let got = emu::parse_dump(&dump);

        for pe in 0..PES {
            for u in 0..UNITS {
                let long = |k: usize| -> u64 {
                    *got.get(&("GREG1".to_string(), pe_name(pe), (u * ow + 2 * k) as u32))
                        .unwrap_or_else(|| panic!("missing dump for pe {pe} unit {u}"))
                };
                let full: u128 = if ow == 4 { ((long(0) as u128) << 64) | long(1) as u128 } else { (long(0) as u128) << 64 };
                for lane in 0..lanes {
                    let actual = ((full >> (128 - ofmt.width() as usize * (lane + 1))) as u64) & mask(ofmt);
                    let (x, y, z) = (a[pe][u][lane], b[pe][u][lane], c[pe][u][lane]);
                    let (va, vb, vc) = match kind {
                        Kind::Fma => (float::decode(fmt, x), float::decode(fmt, y), float::decode(cfmt, z)),
                        Kind::Mul => (float::decode(fmt, x), float::decode(fmt, y), zero),
                        Kind::Add => (float::decode(fmt, x), one, float::decode(cfmt, z)),
                        Kind::Sub => (float::decode(fmt, x), one, float::decode(cfmt, z).negate()),
                        Kind::Relu => (zero, zero, zero),
                        Kind::Pass => (float::decode(fmt, x), one, zero),
                    };
                    let relu_expect = (x as u32 & 0x7fff_ffff == 0 || x as u32 & 0x8000_0000 == 0)
                        .then_some(z as u32 as u64)
                        .unwrap_or(0x8000_0000);
                    let expect = if kind == Kind::Relu {
                        relu_expect
                    } else if mul_pes[pe % 4] {
                        float::vfma(fmt, ofmt, va, vb, vc)
                    } else {
                        float::vfma(fmt, ofmt, zero, zero, vc)
                    };
                    total += 1;
                    if actual != expect {
                        bad += 1;
                        if bad <= 20 {
                            println!(
                                "MISMATCH run {run} pe {pe} unit {u} lane {lane}: a={x:0w$x} b={y:0w$x} c={z:0v$x} emu={actual:0o$x} sim={expect:0o$x}",
                                w = fmt.width() as usize / 4,
                                v = cfmt.width() as usize / 4,
                                o = ofmt.width() as usize / 4
                            );
                        }
                    }
                }
            }
        }
    }
    println!("{op}: {total} values, {bad} mismatches");
    if bad > 0 {
        std::process::exit(1);
    }
}
