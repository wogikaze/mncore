//! MN-Core 2 floating-point arithmetic.
//!
//! The formats and rounding follow the SDM (judge/sdm/sdm.txt), chapter 1.3 and chapter 4:
//! - half is sign 1 / exponent 6 / mantissa 9 (not IEEE fp16)
//! - no subnormals and no NaN; exponent field 0 is zero, all ones is infinity
//! - results are rounded once, to nearest even, then "normalized" (SDM 4.1):
//!   zero and infinity get an all-zero mantissa, and zero always gets a positive sign

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fmt {
    pub exp_bits: u32,
    pub man_bits: u32,
    /// Number of high mantissa bits that take part in every partial product of a multiplication.
    /// Products of two mantissa bits that are both below this position are dropped and replaced
    /// by a correction term (SDM 4.3, equations 4.6 to 4.9). `None` means the product is exact.
    pub mul_full_bits: Option<u32>,
}

pub const HALF: Fmt = Fmt { exp_bits: 6, man_bits: 9, mul_full_bits: None };
pub const SINGLE: Fmt = Fmt { exp_bits: 8, man_bits: 23, mul_full_bits: Some(18) };
pub const DOUBLE: Fmt = Fmt { exp_bits: 11, man_bits: 52, mul_full_bits: Some(36) };

impl Fmt {
    pub const fn bias(self) -> i32 {
        (1 << (self.exp_bits - 1)) - 1
    }
    pub const fn exp_max(self) -> u64 {
        (1 << self.exp_bits) - 1
    }
    pub const fn width(self) -> u32 {
        1 + self.exp_bits + self.man_bits
    }
    const fn man_mask(self) -> u64 {
        (1 << self.man_bits) - 1
    }
    pub fn inf(self, neg: bool) -> u64 {
        ((neg as u64) << (self.width() - 1)) | (self.exp_max() << self.man_bits)
    }
}

/// A decoded floating-point value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    Zero { neg: bool },
    Inf { neg: bool },
    /// `sig * 2^exp`, where `sig` includes the hidden bit.
    Fin { neg: bool, sig: u128, exp: i32 },
}

impl Val {
    fn neg(self) -> bool {
        match self {
            Val::Zero { neg } | Val::Inf { neg } | Val::Fin { neg, .. } => neg,
        }
    }
    pub fn negate(self) -> Val {
        match self {
            Val::Zero { neg } => Val::Zero { neg: !neg },
            Val::Inf { neg } => Val::Inf { neg: !neg },
            Val::Fin { neg, sig, exp } => Val::Fin { neg: !neg, sig, exp },
        }
    }
}

pub fn decode(fmt: Fmt, bits: u64) -> Val {
    let neg = (bits >> (fmt.width() - 1)) & 1 == 1;
    let e = (bits >> fmt.man_bits) & fmt.exp_max();
    let m = bits & fmt.man_mask();
    if e == 0 {
        Val::Zero { neg }
    } else if e == fmt.exp_max() {
        Val::Inf { neg }
    } else {
        let sig = (1u128 << fmt.man_bits) | m as u128;
        Val::Fin { neg, sig, exp: e as i32 - fmt.bias() - fmt.man_bits as i32 }
    }
}

/// Rounds `sig * 2^exp` to `fmt` with round-to-nearest-even, then normalizes (SDM 4.1, 4.3).
pub fn round_pack(fmt: Fmt, neg: bool, sig: u128, exp: i32) -> u64 {
    if sig == 0 {
        return 0;
    }
    let m = fmt.man_bits as i32;
    let mut p = 127 - sig.leading_zeros() as i32;
    let mut keep: u128 = if p > m {
        let shift = (p - m) as u32;
        let k = sig >> shift;
        let rem = sig & ((1u128 << shift) - 1);
        let half = 1u128 << (shift - 1);
        let up = rem > half || (rem == half && k & 1 == 1);
        k + up as u128
    } else {
        sig << (m - p) as u32
    };
    if keep >> (m + 1) != 0 {
        keep >>= 1;
        p += 1;
    }
    let biased = exp + p + fmt.bias();
    if biased >= fmt.exp_max() as i32 {
        return fmt.inf(neg);
    }
    if biased <= 0 {
        return 0;
    }
    ((neg as u64) << (fmt.width() - 1))
        | ((biased as u64) << fmt.man_bits)
        | (keep as u64 & fmt.man_mask())
}

pub fn encode(fmt: Fmt, v: Val) -> u64 {
    match v {
        Val::Zero { .. } => 0,
        Val::Inf { neg } => fmt.inf(neg),
        Val::Fin { neg, sig, exp } => round_pack(fmt, neg, sig, exp),
    }
}

/// Exact product of two values of `fmt`, including the dropped partial products of SDM 4.3.
fn mul_exact(fmt: Fmt, a: Val, b: Val) -> Val {
    let neg = a.neg() ^ b.neg();
    match (a, b) {
        // Not in the SDM. The emulator gives zero for inf * 0 (difftest_mau).
        (Val::Zero { .. }, _) | (_, Val::Zero { .. }) => Val::Zero { neg },
        (Val::Inf { .. }, _) | (_, Val::Inf { .. }) => Val::Inf { neg },
        (Val::Fin { sig: sa, exp: ea, .. }, Val::Fin { sig: sb, exp: eb, .. }) => {
            let mut prod = sa * sb;
            if let Some(full) = fmt.mul_full_bits {
                let low_bits = fmt.man_bits - full;
                let low_mask = (1u128 << low_bits) - 1;
                let dropped = (sa & low_mask) * (sb & low_mask);
                if dropped != 0 {
                    // r = 2^-(2*full+2) in units of 2^-(2*man_bits)
                    prod = prod - dropped + (1u128 << (2 * low_bits - 2));
                }
            }
            Val::Fin { neg, sig: prod, exp: ea + eb }
        }
    }
}

/// Exact sum of two values, kept to 128 bits with a sticky bit.
///
/// The result is only used for a single rounding to at most 53 bits, so collapsing the bits
/// shifted out of the smaller operand into a sticky bit does not change the rounded result.
fn add_exact(a: Val, b: Val) -> Val {
    match (a, b) {
        // Not in the SDM. The emulator gives +inf for inf + -inf (difftest_mau).
        (Val::Inf { neg: na }, Val::Inf { neg: nb }) => Val::Inf { neg: na && nb },
        (Val::Inf { neg }, _) | (_, Val::Inf { neg }) => Val::Inf { neg },
        (Val::Zero { neg: na }, Val::Zero { neg: nb }) => Val::Zero { neg: na && nb },
        (Val::Zero { .. }, x) | (x, Val::Zero { .. }) => x,
        (Val::Fin { neg: na, sig: sa, exp: ea }, Val::Fin { neg: nb, sig: sb, exp: eb }) => {
            const TOP: i32 = 125;
            let norm = |sig: u128, exp: i32| {
                let p = 127 - sig.leading_zeros() as i32;
                if p <= TOP {
                    let shift = (TOP - p) as u32;
                    (sig << shift, exp - shift as i32)
                } else {
                    // A sum may set bit 126 (or 127). Keep the top `TOP` bit
                    // and jam every discarded bit into the LSB before aligning
                    // the operands on the adder grid.
                    let shift = (p - TOP) as u32;
                    let sticky = sig & ((1u128 << shift) - 1) != 0;
                    ((sig >> shift) | sticky as u128, exp + shift as i32)
                }
            };
            let (sa, ea) = norm(sa, ea);
            let (sb, eb) = norm(sb, eb);
            let ((nh, sh, eh), (nl, sl, el)) =
                if ea >= eb { ((na, sa, ea), (nb, sb, eb)) } else { ((nb, sb, eb), (na, sa, ea)) };
            let d = (eh - el) as u32;
            let sl = if d == 0 {
                sl
            } else if d >= 127 {
                (sl != 0) as u128
            } else {
                (sl >> d) | ((sl & ((1u128 << d) - 1)) != 0) as u128
            };
            if nh == nl {
                Val::Fin { neg: nh, sig: sh + sl, exp: eh }
            } else if sh > sl {
                Val::Fin { neg: nh, sig: sh - sl, exp: eh }
            } else if sl > sh {
                Val::Fin { neg: nl, sig: sl - sh, exp: eh }
            } else {
                Val::Zero { neg: false }
            }
        }
    }
}

/// Aligns c to the adder grid of the MAU before it is added to the product.
///
/// Not in the SDM; measured with the emulator (see simulator/core/docs/numerics.md). The adder's
/// least significant bit has weight 2^grid, which is the smallest partial product of the
/// multiplication. Bits of c below the grid are truncated and, if any of them is set, the grid
/// LSB is set instead (sticky jamming). If the leading bit of c lies two or more places below
/// the grid LSB, c is ignored.
///
/// The vector FMA aligns c for every format, half included (`vfma_adder`); the matrix product
/// uses the grid of its block-float products (`bf_dot`).
fn align_c(c: Val, grid: i32) -> Val {
    let Val::Fin { neg, sig, exp } = c else { return c };
    if exp >= grid {
        return c;
    }
    let lead = exp + 127 - sig.leading_zeros() as i32;
    if lead - grid <= -2 {
        return Val::Zero { neg: false };
    }
    let s = (grid - exp) as u32;
    let kept = if s >= 128 { 0 } else { sig >> s };
    let sticky = s >= 128 || sig & ((1u128 << s) - 1) != 0;
    Val::Fin { neg, sig: kept | sticky as u128, exp: grid }
}

/// Adder of the MAU vector FMA, per operation format: `(K, T)`.
///
/// Not in the SDM (SDM 4.3 only says the sum is rounded once); measured with the official
/// emulator by the FPGA project (mncore-fpga WP12, `mnfp_ref.py`, every vector and boundary probe
/// row agrees). With `Ep` the sum of the unbiased exponents of a and b:
/// - K: c is aligned to the grid `2^(Ep - K)` (`align_c`). For single and double this is the
///   smallest kept partial product (`full + man_bits`: 41 and 88); half multiplies exactly but
///   still aligns c to `2^(Ep - 28)`.
/// - T: the product is dropped (treated as zero) when the unbiased exponent of the leading bit of
///   c is `Ep + T` or more.
fn vfma_adder(fmt: Fmt) -> (i32, i32) {
    match fmt.man_bits {
        52 => (88, 55),
        23 => (41, 26),
        _ => (28, 26),
    }
}

/// Vector fused multiply-add `a * b + c` of MAU (SDM 4.3).
///
/// `in_fmt` is the format of a and b after any precision extension, and `out_fmt` is the
/// format the result is rounded to (which may be lower when output rounding is requested).
pub fn vfma(in_fmt: Fmt, out_fmt: Fmt, a: Val, b: Val, c: Val) -> u64 {
    let mut c = c;
    let mut p = mul_exact(in_fmt, a, b);
    if let (Val::Fin { exp: ea, .. }, Val::Fin { exp: eb, .. }) = (a, b) {
        // Unbiased exponents are exp + man_bits.
        let m = in_fmt.man_bits as i32;
        let ep = (ea + m) + (eb + m);
        let (k, t) = vfma_adder(in_fmt);
        match c {
            Val::Fin { sig, exp, .. } if exp + 127 - sig.leading_zeros() as i32 - ep >= t => {
                p = Val::Zero { neg: false };
            }
            _ => c = align_c(c, ep - k),
        }
    }
    encode(out_fmt, add_exact(p, c))
}

/// Single to half rounding of the ALU `r` input option (SDM 3.6.12.19) and of the L1BM `fmaxr`
/// / `fminr` results.
///
/// Not the normalizing `encode(HALF, decode(SINGLE, x))`: the official emulator rounds the
/// fields bit by bit. The mantissa is rounded to nearest even from 23 to 9 bits, the carry goes
/// into the exponent, and the exponent is rebiased and clamped to the half field:
/// `sign | clamp(E - 96 + carry, 0, 63) << 9 | mantissa`. Nothing is flushed: -0 stays 0x8000,
/// an underflow keeps its rounded mantissa under exponent 0, and an infinity or an overflow keeps
/// it under exponent 63. Matches every `fp/cvt_f2h` row of the FPGA project's vectors (1,442,
/// official emulator) and tests/float_reference.
pub fn round_single_to_half(bits: u64) -> u64 {
    let sign = (bits >> 31) & 1;
    let e = ((bits >> 23) & 0xff) as i64;
    let m = bits & 0x7f_ffff;
    let mut k = m >> 14;
    let rem = m & 0x3fff;
    if rem > 0x2000 || (rem == 0x2000 && k & 1 == 1) {
        k += 1;
    }
    let carry = (k >> 9) as i64;
    let exp = (e - 96 + carry).clamp(0, 63) as u64;
    (sign << 15) | (exp << 9) | (k & 0x1ff)
}

/// Converts a value to a higher-precision format. The conversion is exact.
pub fn widen(to: Fmt, v: Val) -> u64 {
    encode(to, v)
}

/// Block-float conversion (SDM 4.4) of one block of raw values of `fmt`.
///
/// `keep` is the number of mantissa bits kept: `man_bits` for double and single, 18 for
/// pseudo-single, and 6 to 9 for half (`hbfn/<n>`). `extended` selects the half-precision
/// extended representation (`hbfe`).
pub fn block_float(fmt: Fmt, block: &[u64], keep: u32, extended: bool) -> Vec<u64> {
    let mut out = vec![0; block.len()];
    block_float_into(fmt, block, keep, extended, &mut out);
    out
}

/// `block_float` into `out` (as long as `block`), without allocating.
pub fn block_float_into(fmt: Fmt, block: &[u64], keep: u32, extended: bool, out: &mut [u64]) {
    let m = fmt.man_bits;
    let emax = fmt.exp_max();
    let sign_bit = 1u64 << (fmt.width() - 1);
    let exp = |v: u64| (v >> m) & emax;
    let man = |v: u64| v & ((1 << m) - 1);
    // Half drops b = 9 - n low bits; pseudo-single keeps the top 18 of 23 bits.
    let dropped = m - keep;
    let max_e = block.iter().map(|&v| exp(v)).max().unwrap_or(0);
    let mut common = max_e;
    let top_ones = |v: u64| (man(v) >> dropped) == (1 << keep) - 1;
    if block.iter().any(|&v| exp(v) == max_e && top_ones(v)) {
        common += 1;
    }
    if fmt == HALF {
        common += dropped as u64;
    }
    for (o, &v) in out.iter_mut().zip(block) {
        *o = (|| {
            let s = v & sign_bit;
            if common >= emax {
                return s | (emax << m);
            }
            if max_e == 0 {
                return s;
            }
            // Zero input: exponent = common exponent, or 0 with the extended representation.
            if exp(v) == 0 {
                return if extended { s } else { s | (common << m) };
            }
            let d = (common - exp(v)) as u32;
            let sig = (1u128 << m) | man(v) as u128;
            let flag = extended && (d > 6 + dropped || (d == 6 + dropped && !top_ones(v)));
            // M = sig * 2^(e - common - 1): the hidden bit lands on the field MSB when d == 0.
            // Pseudo-single rounds to its top 18 bits, so it shifts `dropped` more and back.
            let shift = if flag { d - 6 } else { d } + 1 + if fmt == HALF { 0 } else { dropped };
            let r = round_shift(sig, shift);
            let r = if fmt == HALF { r } else { r << dropped };
            // Underflow: the extended representation clears the exponent too (SDM 4.4, step 7).
            if r == 0 {
                return if extended { s } else { s | (common << m) };
            }
            let e = if flag { 0 } else { common };
            s | (e << m) | (r as u64 & ((1 << m) - 1))
        })();
    }
}

fn round_shift(v: u128, shift: u32) -> u128 {
    if shift == 0 {
        return v;
    }
    if shift >= 128 {
        return 0;
    }
    let k = v >> shift;
    let rem = v & ((1u128 << shift) - 1);
    let half = 1u128 << (shift - 1);
    k + (rem > half || (rem == half && k & 1 == 1)) as u128
}

/// Format of block-float values for the matrix product: mantissa bits used and dropped
/// partial products, per SDM 4.5.
#[derive(Clone, Copy, Debug)]
pub struct BfFmt {
    pub fmt: Fmt,
    /// Mantissa field bits that take part (18 for pseudo-single).
    pub m: u32,
}

pub const BF_DOUBLE: BfFmt = BfFmt { fmt: DOUBLE, m: 52 };
pub const BF_SINGLE: BfFmt = BfFmt { fmt: SINGLE, m: 23 };
pub const BF_PSEUDO: BfFmt = BfFmt { fmt: SINGLE, m: 18 };
pub const BF_HALF: BfFmt = BfFmt { fmt: HALF, m: 9 };

/// How the official emulator rounds a half block-float product with extended factors.
///
/// Measured exhaustively (every pair of 9-bit mantissas, the challenge emulator and SDK 0.9 agree;
/// simulator/core/experiments/hmmul-rounding): with one extended factor the product is shifted right
/// by 6, with two by 12, and the result is `floor(product / 2^shift)` plus this bit. The bit is not
/// any plain rounding of the product: with shift 6 it depends on the low six bits of each mantissa
/// and the parity of the floor (as if the low partial products were only partly summed), and it is
/// never set when the product's remainder is below half. Bits 0..8192 hold the shift-6 decision at
/// `(a & 63) << 7 | (b & 63) << 1 | parity`, bits 8192.. the shift-12 decision at `a << 9 | b`.
pub static HMUL_EXT_ROUND: &[u8; 33792] = include_bytes!("hmul_ext_round.bin");

/// Whether the emulator rounds `floor(a * b / 2^shift)` up for mantissas `a`, `b` (9 bits each).
pub fn ext_product_round_up(shift: u32, a: u32, b: u32) -> bool {
    let key = if shift == 6 {
        let parity = ((a * b) >> 6) & 1;
        ((a & 63) << 7) | ((b & 63) << 1) | parity
    } else {
        8192 + ((a & 511) << 9) + (b & 511)
    } as usize;
    HMUL_EXT_ROUND[key >> 3] >> (key & 7) & 1 == 1
}

/// Where the matrix adder puts the addend c of a dot product (see `bf_dot`).
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DotGrid {
    /// c is aligned to the grid 2^at (`align_c`).
    pub at: i32,
    /// The dot product is dropped (taken as zero) when the leading bit of a finite c is at
    /// 2^drop or above.
    pub drop: i32,
}

/// Exact dot product of block-float vectors (SDM 4.5), as a value to be added to c and rounded.
pub fn bf_dot(bf: BfFmt, a: &[u64], b: &[u64]) -> (Val, Option<DotGrid>) {
    bf_dot_dec(bf, &BfVec::new(bf, a), &BfVec::new(bf, b))
}

/// A block-float vector of at most 16 elements, decoded for `bf_dot_dec`.
#[derive(Clone, Copy)]
pub struct BfVec {
    /// Bit i: the sign of element i.
    neg: u16,
    /// Exponent field and the mantissa bits that take part, of each element.
    exp: [u16; 16],
    man: [u64; 16],
    len: usize,
    /// The largest exponent field.
    common: u64,
    /// Whether every element with a nonzero mantissa has the common exponent.
    uniform: bool,
    /// Whether every element with a nonzero mantissa has the common exponent or exponent field
    /// 0 (the half extended representation).
    uniform_ext: bool,
    /// Whether every element has the common exponent, or exponent field 0 in half precision:
    /// a valid block (`machine::check_bf`).
    block: bool,
}

impl BfVec {
    pub const EMPTY: BfVec =
        BfVec { neg: 0, exp: [0; 16], man: [0; 16], len: 0, common: 0, uniform: true, uniform_ext: true, block: true };

    #[inline]
    pub fn new(bf: BfFmt, xs: &[u64]) -> BfVec {
        let f = bf.fmt;
        let emax = f.exp_max();
        let len = xs.len().min(16);
        let mut v = BfVec { len, ..BfVec::EMPTY };
        let mut common = 0;
        for (i, &x) in xs.iter().enumerate().take(len) {
            let e = (x >> f.man_bits) & emax;
            v.exp[i] = e as u16;
            v.man[i] = (x & ((1 << f.man_bits) - 1)) >> (f.man_bits - bf.m);
            v.neg |= (((x >> (f.width() - 1)) & 1) as u16) << i;
            common = common.max(e);
        }
        let c = common as u16;
        let half = f == HALF;
        for i in 0..len {
            let (e, nonzero) = (v.exp[i], v.man[i] != 0);
            v.uniform &= !nonzero || e == c;
            v.uniform_ext &= !nonzero || e == c || e == 0;
            v.block &= e == c || (half && e == 0);
        }
        v.common = common;
        v
    }

    /// Whether the elements form a valid block-float block (see `machine::check_bf`).
    pub fn is_block(&self) -> bool {
        self.block
    }

    #[inline]
    fn el(&self, i: usize) -> (bool, u64, u64) {
        ((self.neg >> i) & 1 == 1, self.exp[i] as u64, self.man[i])
    }
}

/// `bf_dot` of decoded vectors.
pub fn bf_dot_dec(bf: BfFmt, a: &BfVec, b: &BfVec) -> (Val, Option<DotGrid>) {
    let f = bf.fmt;
    let emax = f.exp_max();
    // The half extended representation stores exponent 0 for "common exponent - 6".
    let (ca, cb) = (a.common, b.common);
    // The adder grid is the smallest kept partial product for the common exponents (see
    // align_c). With BF mantissa bits weighted 2^(1-j), it is 2^(ca + cb - 2 bias + 2 - low),
    // where low is the largest j + k that is kept.
    // A block whose common exponent is infinity makes the result +inf, whatever the signs,
    // mantissas and c are, unless the other block is all zero (measured with the emulator).
    if ca == 0 || cb == 0 {
        return (Val::Zero { neg: false }, None);
    }
    if ca == emax || cb == emax {
        return (Val::Inf { neg: false }, None);
    }
    let grid = if ca == 0 || cb == 0 {
        None
    } else {
        let low = match f.mul_full_bits {
            Some(full) if bf.m == f.man_bits => full + bf.m,
            // Half: the adder grid is 10 bits below the grid of the products of non-extended
            // elements (hmfma with single y, measured with the official emulator: aligning y to
            // 2^(ca + cb - 2 bias + 2 - 28) matches all 6144 outputs of hmmul_diff.py, the
            // product grid itself 420 and no alignment 5794).
            None if f.exp_bits == HALF.exp_bits => 2 * bf.m + 10,
            _ => 2 * bf.m,
        } as i32;
        // Ep: the exponent of the product of the common exponents.
        let ep = ca as i32 + cb as i32 - 2 * f.bias();
        // Not in the SDM: the adder drops the dot product when c is far above it,
        // lead(c) - Ep >= 30 for h, 57 for d, 28 for f and 29 for g (official emulator,
        // probe_mat.py of mncore-fpga WP36, tests/matrix_reference.rs and
        // experiments/sdm-audit/repro/mau-matrix-drop-product). That is log2 of the number of
        // products in a row (16, 4, 4, 8) plus c's mantissa bits (single for h) plus 3. f and g
        // show it when the products would round c across a power of two.
        let drop = match (f.man_bits, bf.m) {
            (52, _) => ep + 57,
            (23, 18) => ep + 29,
            (23, _) => ep + 28,
            _ => ep + 30,
        };
        Some(DotGrid { at: ep + 2 - low, drop })
    };
    let n = a.len.min(b.len);
    // Every product has the exponent of the product of the common exponents, unless an element
    // is off the common exponent (an invalid block) or the low partial products are dropped:
    // a half product with extended factors is shifted right by 6 (12) bits onto that grid. The
    // products are then summed exactly as integers.
    let half_ext = f.exp_bits == HALF.exp_bits && bf.m == HALF.man_bits;
    let drops_low = f.mul_full_bits.is_some() && bf.m == f.man_bits;
    let fast = !drops_low
        && if half_ext && (!a.uniform || !b.uniform) {
            a.uniform_ext && b.uniform_ext && ca >= 6 && cb >= 6
        } else {
            a.uniform && b.uniform
        };
    if fast {
        let e = ca as i32 + cb as i32 - 2 * f.bias() - 2 * (bf.m as i32 - 1);
        let mut int: i128 = 0;
        if half_ext {
            // Products of 9-bit mantissas.
            let mut sum: i64 = 0;
            for i in 0..n {
                let ((na, ea, ma), (nb, eb, mb)) = (a.el(i), b.el(i));
                let mut p = ma * mb;
                let ext = u32::from(ea == 0) + u32::from(eb == 0);
                if ext > 0 && p != 0 {
                    let sh = 6 * ext;
                    p = (p >> sh) + u64::from(ext_product_round_up(sh, ma as u32, mb as u32));
                }
                sum += if na ^ nb { -(p as i64) } else { p as i64 };
            }
            int = sum as i128;
        } else if bf.m <= 26 {
            // 16 products of at most 52 bits fit an i64.
            let mut sum: i64 = 0;
            for i in 0..n {
                let ((na, _, ma), (nb, _, mb)) = (a.el(i), b.el(i));
                let p = (ma * mb) as i64;
                sum += if na ^ nb { -p } else { p };
            }
            int = sum as i128;
        } else {
            for i in 0..n {
                let ((na, _, ma), (nb, _, mb)) = (a.el(i), b.el(i));
                let p = (ma as u128 * mb as u128) as i128;
                int += if na ^ nb { -p } else { p };
            }
        }
        if int == 0 {
            return (Val::Zero { neg: false }, grid);
        }
        return (Val::Fin { neg: int < 0, sig: int.unsigned_abs(), exp: e }, grid);
    }
    // A matrix row has at most 16 elements.
    let mut terms = [(false, 0u128, 0i32); 16];
    let mut n_terms = 0;
    for i in 0..n {
        let (na, ea, ma) = a.el(i);
        let (nb, eb, mb) = b.el(i);
        let (ma, mb) = (ma as u128, mb as u128);
        let neg = na ^ nb;
        if ma == 0 || mb == 0 {
            continue;
        }
        // Half extended representation: an element with exponent field 0 has exponent
        // "common - 6" (SDM 4.4). For common exponents 1 to 5 it is negative and the emulator
        // uses it as is (`hbfe` never makes such a block, but `hmwrite` of raw data does;
        // experiments/sdm-audit/repro/mau-hm-ext-low-common).
        let ext = u32::from(ea == 0) + u32::from(eb == 0);
        let ea = if ea == 0 { ca as i32 - 6 } else { ea as i32 };
        let eb = if eb == 0 { cb as i32 - 6 } else { eb as i32 };
        let mut p = ma * mb;
        // SDM 4.5: before the products are added, a product with one (two) extended factors is
        // shifted right by 6 (12) bits and rounded, onto the grid of the products of
        // non-extended elements. The SDM leaves the rounding unspecified ("details of the
        // multiplier output"), and no simple rounding of the product reproduces it, so the
        // rounding is a table measured exhaustively with the official emulator (every pair of
        // mantissas, see `ext_product_round_up`).
        let mut ext_shift = 0;
        if ext > 0 && f.exp_bits == HALF.exp_bits && bf.m == HALF.man_bits {
            let sh = 6 * ext;
            let q = p >> sh;
            p = q + u128::from(ext_product_round_up(sh, ma as u32, mb as u32));
            ext_shift = sh as i32;
            if p == 0 {
                continue;
            }
        }
        if let Some(full) = f.mul_full_bits {
            if bf.m == f.man_bits {
                let low = f.man_bits - full;
                let lm = (1u128 << low) - 1;
                let dropped = (ma & lm) * (mb & lm);
                if dropped != 0 {
                    p = p - dropped + (1u128 << (2 * low - 2));
                }
            }
        }
        // value = Ma * Mb * 2^(ea + eb - 2 bias - 2 (m - 1))
        let e = ea + eb - 2 * f.bias() - 2 * (bf.m as i32 - 1) + ext_shift;
        terms[n_terms] = (neg, p, e);
        n_terms += 1;
    }
    let terms = &terms[..n_terms];
    let Some(min_e) = terms.iter().map(|t| t.2).min() else {
        return (Val::Zero { neg: false }, grid);
    };
    let mut acc: Val = Val::Zero { neg: false };
    let mut int: i128 = 0;
    let mut exact = true;
    for &(neg, p, e) in terms {
        let sh = (e - min_e) as u32;
        if sh > 16 || p.leading_zeros() < sh + 4 {
            exact = false;
            break;
        }
        let v = (p << sh) as i128;
        int += if neg { -v } else { v };
    }
    if exact {
        if int == 0 {
            return (Val::Zero { neg: false }, grid);
        }
        return (Val::Fin { neg: int < 0, sig: int.unsigned_abs(), exp: min_e }, grid);
    }
    // Invalid block-float input (exponents differ widely): undefined in the SDM.
    for &(neg, p, e) in terms {
        acc = add_exact(acc, Val::Fin { neg, sig: p, exp: e });
    }
    (acc, grid)
}

/// Matrix FMA: rounds `dot + c` once to `out` (SDM 4.5, then the same steps as 4.3).
pub fn mat_fma(out: Fmt, dot: (Val, Option<DotGrid>), c: Val) -> u64 {
    let (mut dot, grid) = dot;
    let Some(g) = grid else {
        return encode(out, add_exact(dot, c));
    };
    if let Val::Fin { sig, exp, .. } = c {
        if exp + 127 - sig.leading_zeros() as i32 >= g.drop {
            dot = Val::Zero { neg: false };
        }
    }
    encode(out, add_exact(dot, align_c(c, g.at)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(bits: u32) -> Val {
        decode(SINGLE, bits as u64)
    }
    fn fma32(a: u32, b: u32, c: u32) -> u32 {
        vfma(SINGLE, SINGLE, f(a), f(b), f(c)) as u32
    }

    #[test]
    fn sdm_example_dropped_partial_products() {
        // SDM 4.3: (2^20 + 1)^2 - 2^40 prints 0x4a000010, not the exact 0x4a000004.
        let a = (1048577.0f32).to_bits();
        let c = (-1099511627776.0f32).to_bits();
        assert_eq!(fma32(a, a, c), 0x4a000010);
    }

    #[test]
    fn round_to_nearest_even() {
        let one = 0x3f80_0000;
        assert_eq!(fma32(one, one, 0x3380_0000), 0x3f80_0000); // 1 + 2^-24 ties to even
        assert_eq!(fma32(one, one, 0x33c0_0000), 0x3f80_0001); // 1 + 1.5 * 2^-24 rounds up
        assert_eq!(fma32(0xbf80_0000, one, one), 0); // -1 + 1 is +0
    }

    #[test]
    fn overflow_and_underflow() {
        let two = 0x4000_0000;
        assert_eq!(fma32(0x7f7f_ffff, two, 0), 0x7f80_0000);
        assert_eq!(fma32(0xff7f_ffff, two, 0), 0xff80_0000);
        assert_eq!(fma32(0x0080_0000, 0x3f00_0000, 0), 0); // min normal / 2 flushes to +0
    }

    #[test]
    fn half_one_is_3e00() {
        let one = decode(HALF, 0x3e00);
        assert_eq!(vfma(HALF, HALF, one, one, Val::Zero { neg: false }), 0x3e00);
    }

    #[test]
    fn half_fma_keeps_the_single_precision_addend_down_to_its_grid() {
        // hvfma(8, 8, c) is the exact sum rounded once to single. Half drops no partial
        // products; c is aligned to the grid 2^(Ep - 28) = 2^-22, far below the result's LSB
        // (measured with the emulator).
        let eight = decode(HALF, 0x4400);
        // 64 + 2^-18 is a tie, and 64 has an even mantissa.
        assert_eq!(vfma(HALF, SINGLE, eight, eight, decode(SINGLE, 0x3680_0000)), 0x4280_0000);
        // 64 + 2^-18 + 2^-40 is above the tie and rounds up.
        assert_eq!(vfma(HALF, SINGLE, eight, eight, decode(SINGLE, 0x3680_0001)), 0x4280_0001);
        // 64 + 2^-18 - 2^-41 is below the tie and must still round down, without sticky jamming.
        assert_eq!(vfma(HALF, SINGLE, eight, eight, decode(SINGLE, 0x367f_ffff)), 0x4280_0000);
        // hvadd(8, x) = 8 + x, not x quantized to the product's LSB.
        let one = decode(HALF, 0x3e00);
        assert_eq!(vfma(HALF, SINGLE, eight, one, decode(SINGLE, 0x3ebf_c3b9)), 0x4105_fe1e);
    }

    #[test]
    fn product_drop_and_half_grid() {
        // Official emulator (mncore-fpga WP12): dvfmau drops the product when c's leading bit
        // is 55 or more binades above Ep; exact rounding would give 0x3fcfffffffffffff.
        let d = |b: u64| decode(DOUBLE, b);
        assert_eq!(
            vfma(DOUBLE, DOUBLE, d(0xa6459c860b63a7b1), d(0x561fffffffffffff), d(0x3fd0000000000000)),
            0x3fd0000000000000
        );
    }

    #[test]
    fn single_to_half_rounding_keeps_the_fields() {
        // fp/cvt_f2h rows of the official emulator (mncore-fpga WP03).
        for (s, h) in [
            (0x8000_0000, 0x8000),
            (0x307f_dfff, 0x01ff),
            (0xffc0_0001, 0xff00),
            (0x7f80_0000, 0x7e00),
            (0x4f7f_c000, 0x7dff),
            (0x3080_0000, 0x0200),
            (0x307f_ffff, 0x0200),
        ] {
            assert_eq!(round_single_to_half(s), h, "{s:08x}");
        }
    }

    #[test]
    fn half_extended_products_are_rounded_before_the_sum() {
        // hmmulr outputs (matrix row a, vector x, both half block float with extended elements)
        // printed by the official emulator (SDK 0.9 gpfn3_package_main). Rounding the exact dot
        // product once gives the value in each comment, one ULP off.
        let cases: [([u64; 16], [u64; 16], u64); 6] = [
            // exact rounding gives 0x32cb
            ([0xba11, 0xba5d, 0x3a90, 0xbae6, 0xba3a, 0xbae4, 0xba1b, 0xbb66, 0x01ed, 0xba6b, 0x3a1b, 0x00f2, 0x3b42, 0x3bc0, 0x3a26, 0x3a5a],
             [0x0038, 0x3a52, 0x3a2b, 0xbbf0, 0xba92, 0x3ac8, 0xbb1c, 0xba2f, 0x3a70, 0x3aba, 0x3a0c, 0x3ab5, 0xba8c, 0xba1b, 0xba7c, 0x3a1f], 0x32ca),
            // exact rounding gives 0xac71
            ([0xba3b, 0xbad0, 0xbb7e, 0x3a11, 0xba12, 0xba3a, 0xbbfe, 0xba3f, 0x3a0a, 0xba26, 0x3a63, 0x3b02, 0x3b8c, 0xbb20, 0x00a7, 0xbb46],
             [0x8059, 0xba5b, 0xba3b, 0x3b0f, 0xbaa8, 0x00b5, 0x3b5a, 0x0034, 0x3b46, 0xbbc6, 0x0038, 0x3a7b, 0xbaaa, 0x3a57, 0xbbd3, 0xbbfe], 0xac70),
            // exact rounding gives 0xb611
            ([0xbbac, 0x3a0c, 0xbb9f, 0xba3e, 0xbaa9, 0xba2e, 0xbab3, 0x3ad5, 0xbac8, 0x013a, 0x80c9, 0x3ad3, 0x0117, 0x8037, 0x0088, 0x3a54],
             [0x3a3c, 0xba09, 0x3a30, 0xbb0b, 0xba32, 0xba1c, 0xbb66, 0xbbf9, 0x3a62, 0xba5e, 0x3a72, 0x3a53, 0xbb26, 0xba96, 0xba1a, 0x81e4], 0xb610),
            // exact rounding gives 0xa962
            ([0x80ec, 0x3a1f, 0xbae7, 0x3a79, 0x3a84, 0x3a2d, 0xbaf1, 0xbaca, 0xba42, 0x3a17, 0xbb0c, 0x0130, 0x3aff, 0x3a1c, 0x0144, 0xba28],
             [0x00d5, 0xba93, 0x3a55, 0x3b34, 0xba0b, 0x3ada, 0xba40, 0xba7f, 0x3a9f, 0xba23, 0x3b9b, 0x3a7d, 0x3aef, 0x3a1a, 0x3a4a, 0x3a72], 0xa961),
            // exact rounding gives 0x35b3
            ([0xba88, 0xba89, 0x3a0a, 0xbac4, 0x3ab2, 0x3a2b, 0xbacc, 0xba1c, 0x3a59, 0x3b1c, 0x3a72, 0x800f, 0x0010, 0x0026, 0x3bc8, 0x3a8c],
             [0x3b26, 0x3a1b, 0x81ca, 0x3af1, 0x3b79, 0xba2d, 0x3a28, 0x3a10, 0xbaf2, 0x3b27, 0x3a0e, 0xba0f, 0x3aa2, 0xbb1c, 0x3a45, 0x804f], 0x35b2),
            // exact rounding gives 0x3097
            ([0x3abc, 0xbae9, 0x3a61, 0x3a9e, 0xba19, 0x3a6e, 0x802f, 0xba0e, 0xbbb6, 0x3a45, 0x0091, 0xbaae, 0xbb51, 0x3a34, 0xba33, 0x3a1a],
             [0xba1d, 0xba10, 0x3baf, 0x0005, 0x01a7, 0xbaf8, 0xba95, 0xba6f, 0xba2f, 0x3a4f, 0x01f0, 0x3b4f, 0xbaa6, 0x00ba, 0x3b95, 0xbb0a], 0x3096),
        ];
        for (a, x, want) in cases {
            let got = mat_fma(HALF, bf_dot(BF_HALF, &a, &x), Val::Zero { neg: false });
            assert_eq!(got, want, "a={a:04x?} x={x:04x?}");
        }
    }

    #[test]
    fn matrix_dot_add_normalizes_a_carry_above_the_adder_top_bit() {
        let result = add_exact(
            Val::Fin { neg: false, sig: 1u128 << 126, exp: 0 },
            Val::Fin { neg: false, sig: 1, exp: -126 },
        );
        assert_eq!(result, Val::Fin { neg: false, sig: (1u128 << 125) | 1, exp: 1 });
    }
}
