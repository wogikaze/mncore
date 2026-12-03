// Device layout of the per-PE state. PE memories and the 16-word per-PE
// register files (T, OMR, aluf, mauf, mreadf, lbf) are stored address-major,
// `[word][pe]`, so the 32 PEs of a warp touch one contiguous line. The host
// transposes on upload and download (gpu.rs).
#define NPE 4096
#define PEM(pe, a) ((unsigned)(a) * 4096u + (unsigned)(pe))
#ifdef MNCORE_JIT
// In a JIT program the per-PE registers of a block's 64 PEs live in shared
// memory (jit.rs loads them at kernel start and stores them at the end).
#define PR16(pe, k) ((unsigned)(k) * 64u + ((unsigned)(pe) & 63u))
#define PRB(pe) ((unsigned)(pe) & 63u)
#else
#define PR16(pe, k) ((unsigned)(k) * 4096u + (unsigned)(pe))
#define PRB(pe) ((unsigned)(pe))
#endif

struct Fmt {
    int exp_bits;
    int man_bits;
    int mul_full_bits; // -1: exact product
};

struct Val {
    int kind; // 0 zero, 1 inf, 2 finite
    bool neg;
    unsigned __int128 sig;
    int exp;
};

__device__ __forceinline__ int width(Fmt f) {
    return 1 + f.exp_bits + f.man_bits;
}

__device__ __forceinline__ long long bias(Fmt f) {
    return (1LL << (f.exp_bits - 1)) - 1;
}

__device__ __forceinline__ unsigned long long exp_max(Fmt f) {
    return (1ULL << f.exp_bits) - 1;
}

__device__ __forceinline__ unsigned long long man_mask(Fmt f) {
    return (1ULL << f.man_bits) - 1;
}

__device__ __forceinline__ unsigned long long inf_bits(Fmt f, bool neg) {
    return ((unsigned long long)neg << (width(f) - 1)) |
           (exp_max(f) << f.man_bits);
}

__device__ __forceinline__ int lz128(unsigned __int128 x) {
    unsigned long long hi = (unsigned long long)(x >> 64);
    if (hi) return __clzll(hi);
    unsigned long long lo = (unsigned long long)x;
    return lo ? 64 + __clzll(lo) : 128;
}

__device__ __forceinline__ Val decode(Fmt f, unsigned long long bits) {
    bool neg = (bits >> (width(f) - 1)) & 1;
    unsigned long long e = (bits >> f.man_bits) & exp_max(f);
    unsigned long long m = bits & man_mask(f);
    if (e == 0) return {0, neg, 0, 0};
    if (e == exp_max(f)) return {1, neg, 0, 0};
    unsigned __int128 sig = ((unsigned __int128)1 << f.man_bits) | (unsigned __int128)m;
    return {2, neg, sig, (int)e - (int)bias(f) - f.man_bits};
}

__device__ __forceinline__ unsigned long long round_pack(
    Fmt f, bool neg, unsigned __int128 sig, int exp) {
    if (sig == 0) return 0;
    int m = f.man_bits;
    int p = 127 - lz128(sig);
    unsigned __int128 keep;
    if (p > m) {
        unsigned shift = (unsigned)(p - m);
        unsigned __int128 k = sig >> shift;
        unsigned __int128 rem = sig & ((((unsigned __int128)1) << shift) - 1);
        unsigned __int128 half = ((unsigned __int128)1) << (shift - 1);
        bool up = rem > half || (rem == half && (k & 1));
        keep = k + (up ? 1 : 0);
    } else {
        keep = sig << (unsigned)(m - p);
    }
    if ((keep >> (m + 1)) != 0) {
        keep >>= 1;
        p += 1;
    }
    long long biased = (long long)exp + p + bias(f);
    if (biased >= (long long)exp_max(f)) return inf_bits(f, neg);
    if (biased <= 0) return 0;
    return ((unsigned long long)neg << (width(f) - 1)) |
           ((unsigned long long)biased << f.man_bits) |
           ((unsigned long long)keep & man_mask(f));
}

__device__ __forceinline__ Val mul_exact(Fmt f, Val a, Val b) {
    bool neg = a.neg ^ b.neg;
    if (a.kind == 0 || b.kind == 0) return {0, neg, 0, 0};
    if (a.kind == 1 || b.kind == 1) return {1, neg, 0, 0};
    unsigned __int128 prod = a.sig * b.sig;
    if (f.mul_full_bits >= 0) {
        int low = f.man_bits - f.mul_full_bits;
        unsigned __int128 low_mask = (((unsigned __int128)1) << low) - 1;
        unsigned __int128 dropped = (a.sig & low_mask) * (b.sig & low_mask);
        if (dropped != 0) {
            prod = prod - dropped + (((unsigned __int128)1) << (2 * low - 2));
        }
    }
    return {2, neg, prod, a.exp + b.exp};
}

__device__ __forceinline__ void norm128(
    unsigned __int128 sig, int exp, unsigned __int128 &out_sig, int &out_exp) {
    int p = 127 - lz128(sig);
    if (p <= 125) {
        int shift = 125 - p;
        out_sig = sig << shift;
        out_exp = exp - shift;
    } else {
        int shift = p - 125;
        bool sticky = (sig & ((((unsigned __int128)1) << shift) - 1)) != 0;
        out_sig = (sig >> shift) | (sticky ? 1 : 0);
        out_exp = exp + shift;
    }
}

__device__ __forceinline__ Val add_exact(Val a, Val b) {
    if (a.kind == 1 && b.kind == 1) return {1, a.neg && b.neg, 0, 0};
    if (a.kind == 1) return a;
    if (b.kind == 1) return b;
    if (a.kind == 0 && b.kind == 0) return {0, a.neg && b.neg, 0, 0};
    if (a.kind == 0) return b;
    if (b.kind == 0) return a;
    unsigned __int128 sa, sb;
    int ea, eb;
    norm128(a.sig, a.exp, sa, ea);
    norm128(b.sig, b.exp, sb, eb);
    bool nh, nl;
    unsigned __int128 sh, sl;
    int eh, el;
    if (ea >= eb) {
        nh = a.neg; sh = sa; eh = ea;
        nl = b.neg; sl = sb; el = eb;
    } else {
        nh = b.neg; sh = sb; eh = eb;
        nl = a.neg; sl = sa; el = ea;
    }
    unsigned d = (unsigned)(eh - el);
    if (d == 0) {
        // keep sl
    } else if (d >= 127) {
        sl = (sl != 0) ? 1 : 0;
    } else {
        unsigned __int128 mask = (((unsigned __int128)1) << d) - 1;
        sl = (sl >> d) | ((sl & mask) ? 1 : 0);
    }
    if (nh == nl) return {2, nh, sh + sl, eh};
    if (sh > sl) return {2, nh, sh - sl, eh};
    if (sl > sh) return {2, nl, sl - sh, eh};
    return {0, false, 0, 0};
}

__device__ __forceinline__ Val align_c(Val c, int grid) {
    if (c.kind != 2) return c;
    if (c.exp >= grid) return c;
    int lead = c.exp + 127 - lz128(c.sig);
    if (lead - grid <= -2) return {0, false, 0, 0};
    unsigned s = (unsigned)(grid - c.exp);
    unsigned __int128 kept = (s >= 128) ? 0 : (c.sig >> s);
    bool sticky = s >= 128 || (c.sig & ((((unsigned __int128)1) << s) - 1)) != 0;
    return {2, c.neg, kept | (sticky ? 1 : 0), grid};
}

// The MAU adder (float::vfma_adder): c is aligned to the grid 2^(Ep - K), and the product is
// dropped when c's leading bit is at Ep + T or above. Ep is the sum of the unbiased exponents
// of a and b. K is the smallest kept partial product for single and double (41, 88) and 28 for
// half; T is 55 for double and 26 otherwise. Returns the product to add.
__device__ __forceinline__ Val mau_adder_align(Fmt in_fmt, Val a, Val b, Val& c, Val p) {
    if (a.kind != 2 || b.kind != 2) return p;
    int m = in_fmt.man_bits;
    int ep = (a.exp + m) + (b.exp + m);
    int k = in_fmt.mul_full_bits >= 0 ? in_fmt.mul_full_bits + m : 28;
    int t = m == 52 ? 55 : 26;
    if (c.kind == 2 && c.exp + 127 - lz128(c.sig) - ep >= t) return {0, false, 0, 0};
    c = align_c(c, ep - k);
    return p;
}

__device__ __forceinline__ unsigned long long vfma_bits(
    Fmt in_fmt, Fmt out_fmt, unsigned a_bits, unsigned b_bits, unsigned c_bits) {
    Val a = decode(in_fmt, a_bits);
    Val b = decode(in_fmt, b_bits);
    Val c = decode(in_fmt, c_bits);
    Val p = mau_adder_align(in_fmt, a, b, c, mul_exact(in_fmt, a, b));
    Val r = add_exact(p, c);
    if (r.kind == 0) return 0;
    if (r.kind == 1) return inf_bits(out_fmt, r.neg);
    return round_pack(out_fmt, r.neg, r.sig, r.exp);
}

__device__ __forceinline__ bool vfma_single_fast(Val a, Val b, Val c, unsigned long long& out);
#ifndef MNCORE_JIT
extern "C" __global__ void vfma_f32(
    const unsigned* a, const unsigned* b, const unsigned* c,
    unsigned* out, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) {
        Fmt f = {8, 23, 18};
        // The MAU path tries the double-based fast vfma first; check it here.
        unsigned long long r;
        if (vfma_single_fast(decode(f, a[i]), decode(f, b[i]), decode(f, c[i]), r)) {
            out[i] = (unsigned)r;
        } else {
            out[i] = (unsigned)vfma_bits(f, f, a[i], b[i], c[i]);
        }
    }
}
#endif

// b[c] with constant indices only, so that a descriptor built in registers
// is not forced into local memory by a run-time array index.
__device__ __forceinline__ unsigned pick4(const unsigned b[4], int c) {
    unsigned v = b[0];
    v = (c == 1) ? b[1] : v;
    v = (c == 2) ? b[2] : v;
    v = (c == 3) ? b[3] : v;
    return v;
}

__device__ __forceinline__ unsigned* pick_mem(
    int which, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1) {
    if (which == 0) return lm0;
    if (which == 1) return lm1;
    if (which == 2) return grf0;
    return grf1;
}

__device__ __forceinline__ int mem_len(int which) {
    return which < 2 ? 4096 : 512;
}

// Final PE word address of one operand cycle (SDM 3.6.1.6):
// BAR + (T[c] if t-indirect) + ADDR_ADRI*C + (WL if j and PE <= madpe),
// aligned down to the access length. `madpe` is -1 when `j` is absent.
__device__ __forceinline__ int pe_word_addr(
    int mem, unsigned base, int wl, int t_indirect, int madpe, int pe, int c,
    const unsigned* bar0, const unsigned* bar1, const unsigned* t) {
    unsigned a = base;
    if (t_indirect) a += t[PR16(pe, c * 4 + 1)];
    if (madpe >= 0 && (pe & 3) <= madpe) a += (unsigned)wl;
    if (mem == 0) a += bar0[PRB(pe)];
    else if (mem == 1) a += bar1[PRB(pe)];
    return (int)(a & ~(unsigned)(wl - 1));
}

// ---------------------------------------------------------------------------
// Full ALU instruction set (SDM 3.6.12) and block-float conversion (3.6.12.12).
//
// A descriptor built by `gpu::alu_line_from_expr` is passed by value. One
// thread handles one MAB (four PEs) and all four cycles: all inputs are read
// before anything is written, so msl/msr and overlapping memory destinations
// behave like the CPU model.
// ---------------------------------------------------------------------------

struct AluSrc {
    unsigned mem;
    unsigned wl;
    unsigned base[4];
    unsigned rnd;
    unsigned fixed;
    unsigned neg;
    unsigned ext;
    unsigned t_indirect;
    unsigned madpe;
};

struct AluDstDesc {
    unsigned kind;
    unsigned mem;
    unsigned wl;
    unsigned base[4];
    unsigned entry;
    unsigned mask_kind;
    unsigned mask_entry;
    unsigned mask_pattern;
    unsigned mask_ll;
    unsigned t_indirect;
    unsigned madpe;
};

struct AluDesc {
    unsigned op;
    unsigned prec;
    unsigned uns;
    unsigned arg;
    unsigned imm;
    unsigned imm_u;
    AluSrc a;
    AluSrc b;
    unsigned ndst;
    AluDstDesc dst[16];
    unsigned flush_kind;
    unsigned flush_entry;
    unsigned flush_pattern;
    unsigned flush_ll;
};

enum {
    AOP_ZERO = 0, AOP_IMM = 1, AOP_MSL = 2, AOP_MSR = 3, AOP_PASSA = 4,
    AOP_INC = 5, AOP_DEC = 6, AOP_NOT = 7, AOP_LNOT = 8, AOP_RSQRT = 9,
    AOP_FLOOR = 10, AOP_FTOI = 11, AOP_MAX = 12, AOP_MIN = 13,
    AOP_PACKBIT = 14, AOP_AND = 15, AOP_OR = 16, AOP_XOR = 17,
    AOP_ADD = 18, AOP_SUB = 19, AOP_LSL = 20, AOP_LSR = 21, AOP_BSL = 22,
    AOP_BSR = 23, AOP_RELU = 24, AOP_RELU0 = 25, AOP_RELU1 = 26,
    AOP_RELU2 = 27, AOP_RELU3 = 28, AOP_LRELUD = 29, AOP_LRELUO = 30,
    AOP_ILRELUD = 31, AOP_BFN = 32, AOP_BFE = 33
};

__device__ __forceinline__ int alu_prec_bits(unsigned p) {
    if (p == 0 || p == 4) return 64; // D, L
    if (p == 3 || p == 6) return 16; // H, S
    return 32;                       // F, G, I, none
}

__device__ __forceinline__ bool alu_is_float(unsigned p) {
    return p == 0 || p == 1 || p == 3;
}

__device__ __forceinline__ Fmt alu_fmt(unsigned p) {
    if (p == 0) return {11, 52, 36}; // double
    if (p == 3) return {6, 9, -1};   // half
    return {8, 23, 18};              // single
}

__device__ __forceinline__ unsigned long long alu_mask(int bits) {
    return bits == 64 ? ~0ULL : ((1ULL << bits) - 1);
}

__device__ __forceinline__ long long alu_sext(unsigned long long v, int bits) {
    if (bits == 64) return (long long)v;
    return (long long)(v << (64 - bits)) >> (64 - bits);
}

__device__ __forceinline__ void alu_unpack(const unsigned b[4], int bits, unsigned long long out[4]) {
    unsigned __int128 full = ((unsigned __int128)b[0] << 96) |
                             ((unsigned __int128)b[1] << 64) |
                             ((unsigned __int128)b[2] << 32) | b[3];
    int n = 64 / bits;
    unsigned __int128 m = (((unsigned __int128)1) << bits) - 1;
#pragma unroll
    for (int i = 0; i < n; ++i) {
        out[i] = (unsigned long long)((full >> (128 - bits * (i + 1))) & m);
    }
}

__device__ __forceinline__ void alu_pack_lanes(const unsigned long long in[4], int bits, unsigned out[4]) {
    unsigned __int128 full = 0;
    int n = 64 / bits;
    unsigned __int128 m = (((unsigned __int128)1) << bits) - 1;
#pragma unroll
    for (int i = 0; i < n; ++i) {
        full |= ((unsigned __int128)(in[i] & (unsigned long long)m)) << (128 - bits * (i + 1));
    }
    out[0] = (unsigned)(full >> 96);
    out[1] = (unsigned)(full >> 64);
}

__device__ __forceinline__ void alu_splat(unsigned long long lane, int bits, unsigned out[4]) {
    unsigned __int128 full = 0;
    int n = 128 / bits;
    unsigned __int128 m = (((unsigned __int128)1) << bits) - 1;
#pragma unroll
    for (int i = 0; i < n; ++i) {
        full |= ((unsigned __int128)(lane & (unsigned long long)m)) << (128 - bits * (i + 1));
    }
    out[0] = (unsigned)(full >> 96);
    out[1] = (unsigned)(full >> 64);
    out[2] = (unsigned)(full >> 32);
    out[3] = (unsigned)full;
}

__device__ __forceinline__ unsigned long long alu_fixed_value(unsigned kind, int pe, int bits) {
    int group = pe / 1024;
    int l2b = (pe / 512) & 1;
    int l1b = (pe / 64) & 7;
    int mab = (pe / 4) & 15;
    int sub = pe & 3;
    switch (kind) {
        case 1: return (unsigned long long)(group * 2 + l2b);
        case 2: return (unsigned long long)l1b;
        case 3: return (unsigned long long)mab;
        case 4: return (unsigned long long)(mab * 4 + sub);
        case 5: return (unsigned long long)sub;
        case 6: return 1ULL << (bits - 1);
        default: return 0;
    }
}

__device__ __forceinline__ unsigned long long encode_val(Fmt f, Val v) {
    if (v.kind == 0) return 0;
    if (v.kind == 1) return inf_bits(f, v.neg);
    return round_pack(f, v.neg, v.sig, v.exp);
}

// float::round_single_to_half: mantissa rounded to nearest even from 23 to 9 bits, the carry
// added to the exponent, the exponent rebiased and clamped to 0..63; nothing is flushed.
__device__ __forceinline__ unsigned long long round_single_to_half_dev(unsigned long long x) {
    unsigned long long sign = (x >> 31) & 1;
    long long e = (long long)((x >> 23) & 0xff);
    unsigned long long m = x & 0x7fffffULL;
    unsigned long long k = m >> 14;
    unsigned long long rem = m & 0x3fff;
    if (rem > 0x2000 || (rem == 0x2000 && (k & 1))) k += 1;
    long long ex = e - 96 + (long long)(k >> 9);
    ex = ex < 0 ? 0 : (ex > 63 ? 63 : ex);
    return (sign << 15) | ((unsigned long long)ex << 9) | (k & 0x1ff);
}

__device__ __forceinline__ void round_bus_dev(const unsigned in[4], unsigned out[4]) {
    unsigned long long hh[4];
    for (int i = 0; i < 4; ++i) hh[i] = round_single_to_half_dev(in[i]);
    out[0] = (unsigned)((hh[0] << 16) | hh[1]);
    out[1] = (unsigned)((hh[2] << 16) | hh[3]);
    out[2] = 0;
    out[3] = 0;
}

// Reads one input bus for one PE and cycle and applies the `r` operand option.
__device__ __forceinline__ void alu_read_src(
    const AluSrc& s, int pe, int c,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf, unsigned* lbf,
    const unsigned* bar0, const unsigned* bar1, int bits, unsigned out[4]) {
    for (int i = 0; i < 4; ++i) out[i] = 0;
    if (s.fixed != 0) {
        unsigned long long lane = alu_fixed_value(s.fixed, pe, bits);
        alu_splat(lane, bits, out);
    } else if (s.mem < 4) {
        unsigned* p = pick_mem((int)s.mem, lm0, lm1, grf0, grf1);
        int len = mem_len((int)s.mem);
        int ma = (s.madpe == 0) ? -1 : (int)s.madpe - 1;
        int base = pe_word_addr((int)s.mem, pick4(s.base, c), (int)s.wl,
                                (int)s.t_indirect, ma, pe, c, bar0, bar1, t);
#pragma unroll
        for (unsigned i = 0; i < s.wl && i < 4; ++i) {
            out[i] = p[PEM(pe, (base + (int)i) & (len - 1))];
        }
    } else if (s.mem == 4) {
        for (int i = 0; i < 4; ++i) out[i] = mauf[PR16(pe, c * 4 + i)];
    } else if (s.mem == 5) {
        for (int i = 0; i < 4; ++i) out[i] = aluf[PR16(pe, c * 4 + i)];
    } else if (s.mem == 6) {
        for (int i = 0; i < 4; ++i) out[i] = t[PR16(pe, c * 4 + i)];
    } else if (s.mem == 8) {
        for (int i = 0; i < 4; ++i) out[i] = mreadf[PR16(pe, c * 4 + i)];
    } else if (s.mem == 12) {
        for (int i = 0; i < 4; ++i) out[i] = lbf[PR16(pe, c * 4 + i)];
    }
    if (s.rnd) {
        unsigned r[4];
        round_bus_dev(out, r);
        for (int i = 0; i < 4; ++i) out[i] = r[i];
    }
    // `neg` and `ext` are no-ops for ALU instructions in the CPU model.
}

__device__ __forceinline__ unsigned alu_flags(const bool cond[4], int bits) {
    if (bits == 64) return cond[0] ? 0xf : 0;
    if (bits == 32) return (cond[0] ? 0xc : 0) | (cond[1] ? 0x3 : 0);
    unsigned f = 0;
#pragma unroll
    for (int i = 0; i < 4; ++i) f |= (cond[i] ? 1u : 0u) << (3 - i);
    return f;
}

__device__ __forceinline__ unsigned long long float_rsqrt_dev(Fmt f, unsigned long long v) {
    const unsigned MANT5[2][16] = {
        {13, 11, 10, 9, 8, 7, 6, 5, 4, 4, 3, 2, 2, 1, 1, 0},
        {31, 30, 28, 26, 25, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13},
    };
    unsigned m = (unsigned)f.man_bits;
    unsigned long long e = (v >> m) & exp_max(f);
    unsigned long long top4 = (v >> (m - 4)) & 15;
    unsigned long long bias = (unsigned long long)((1LL << (f.exp_bits - 1)) - 1);
    unsigned long long out_e = bias + (bias + 1) / 2 - 1 - (e + 1) / 2;
    return (out_e << m) | ((unsigned long long)MANT5[e & 1][top4] << (m - 5));
}

__device__ __forceinline__ unsigned long long float_floor_dev(Fmt f, unsigned long long v) {
    Val x = decode(f, v);
    if (x.kind != 2) return v;
    if (x.exp >= 0) return v;
    unsigned sh = (unsigned)(-x.exp);
    unsigned __int128 sig = x.sig;
    unsigned __int128 iv = (sh >= 128) ? 0 : (sig >> sh);
    bool frac = sh >= 128 || (sig & ((((unsigned __int128)1) << sh) - 1)) != 0;
    if (x.neg && frac) iv += 1;
    if (iv == 0) return x.neg ? (1ULL << (width(f) - 1)) : 0;
    return round_pack(f, x.neg, iv, 0);
}

__device__ __forceinline__ unsigned long long float_ftoi_dev(
    Fmt f, unsigned long long v, bool uns, int bits) {
    Val x = decode(f, v);
    bool neg = false;
    bool overflow = false;
    unsigned __int128 mag = 0;
    if (x.kind == 1) {
        neg = x.neg;
        overflow = true;
    } else if (x.kind == 2) {
        neg = x.neg;
        if (x.exp >= 0) {
            if (x.exp > 70) {
                overflow = true;
            } else {
                mag = x.sig << x.exp;
            }
        } else if (-x.exp >= 127) {
            mag = 0;
        } else {
            mag = x.sig >> (unsigned)(-x.exp);
        }
    }
    unsigned long long mask = alu_mask(bits);
    unsigned __int128 smax = (((unsigned __int128)1) << (bits - 1)) - 1;
    unsigned __int128 smin = -(((unsigned __int128)1) << (bits - 1));
    unsigned __int128 umax = (((unsigned __int128)1) << bits) - 1;
    if (uns) {
        if (overflow) return (unsigned long long)umax & mask;
        unsigned __int128 r = mag > umax ? umax : mag;
        return (unsigned long long)r & mask;
    }
    __int128 s;
    if (overflow) {
        s = neg ? (__int128)smin : (__int128)smax;
    } else if (neg) {
        s = -(__int128)mag;
        if (s < (__int128)smin) s = (__int128)smin;
    } else {
        s = (__int128)mag;
        if (s > (__int128)smax) s = (__int128)smax;
    }
    return (unsigned long long)(long long)s & mask;
}

__device__ __forceinline__ bool float_max_pick_dev(Fmt f, unsigned long long a, unsigned long long b, bool max) {
    if (a == b) return true;
    int bits = width(f);
    unsigned long long ea = (a >> f.man_bits) & exp_max(f);
    unsigned long long eb = (b >> f.man_bits) & exp_max(f);
    if (ea == 0 && eb == 0) return true;
    unsigned long long ma = a & ((1ULL << (bits - 1)) - 1);
    unsigned long long mb = b & ((1ULL << (bits - 1)) - 1);
    if (ea == 0) ma = 0;
    if (eb == 0) mb = 0;
    long long ka = (a >> (bits - 1)) ? -(long long)ma : (long long)ma;
    long long kb = (b >> (bits - 1)) ? -(long long)mb : (long long)mb;
    return max ? ka >= kb : ka <= kb;
}

__device__ __forceinline__ unsigned long long float_lrelu_dev(unsigned op, Fmt f, unsigned long long y) {
    unsigned m = (unsigned)f.man_bits;
    unsigned long long zero = 1ULL << (width(f) - 1);
    unsigned long long e = (y >> m) & exp_max(f);
    unsigned long long emax = exp_max(f);
    if (op == AOP_LRELUD) {
        if (e == emax) return y;
        if (e <= 1) return zero;
        return y - (1ULL << m);
    }
    if (op == AOP_LRELUO) {
        if (e == emax) return y;
        if (e <= 3) return zero;
        return y - (3ULL << m);
    }
    if (e == emax) return y;
    return y + (1ULL << m);
}

__device__ __forceinline__ bool is_alu_two_input(unsigned op) {
    return op >= AOP_MAX && op <= AOP_ILRELUD;
}

// Computes one lane of an ALU operation. Returns the mask-flag condition.
__device__ __forceinline__ bool alu_lane(
    unsigned op, int bits, Fmt f, bool is_float, bool uns, unsigned long long a,
    unsigned long long b, unsigned long long& r) {
    unsigned long long mask = alu_mask(bits);
    long long sa = alu_sext(a, bits);
    long long sb = alu_sext(b, bits);
    bool c = false;
    switch (op) {
        case AOP_INC: case AOP_DEC: case AOP_ADD: case AOP_SUB: {
            unsigned long long rhs = (op == AOP_INC || op == AOP_DEC) ? 1ULL : b;
            bool sub = (op == AOP_DEC || op == AOP_SUB);
            r = (sub ? a - rhs : a + rhs) & mask;
            c = (bits < 64) ? (((r >> (bits - 1)) & 1) == 0) : (((r >> 63) & 1) == 0);
            if (is_float) c = false;
            break;
        }
        case AOP_NOT:
            r = (~a) & mask;
            c = r == 0;
            break;
        case AOP_LNOT:
            r = (a == 0) ? 1ULL : 0ULL;
            c = a != 0;
            break;
        case AOP_AND: r = a & b; c = (a & b) == 0; break;
        case AOP_OR: r = a | b; c = (a | b) == 0; break;
        case AOP_XOR: r = a ^ b; c = (a ^ b) == 0; break;
        case AOP_LSL: case AOP_LSR: case AOP_BSL: case AOP_BSR: {
            unsigned s = (unsigned)(b % (unsigned long long)(2 * bits));
            if (op == AOP_LSL) {
                r = (s >= (unsigned)bits) ? 0 : ((a << s) & mask);
            } else if (op == AOP_LSR) {
                r = uns ? ((s >= (unsigned)bits) ? 0 : (a >> s))
                        : ((unsigned long long)(sa >> (s < 63 ? s : 63)) & mask);
            } else {
                unsigned sh = (s >= (unsigned)bits) ? (s - bits) : s;
                if (sh == 0) {
                    r = a;
                } else if (op == AOP_BSL) {
                    r = ((a << sh) | (a >> (bits - sh))) & mask;
                } else {
                    r = ((a >> sh) | (a << (bits - sh))) & mask;
                }
            }
            c = r == 0;
            break;
        }
        case AOP_MAX: case AOP_MIN: {
            bool pick;
            if (is_float) {
                pick = float_max_pick_dev(f, a, b, op == AOP_MAX);
            } else if (uns) {
                pick = (op == AOP_MAX) ? (a >= b) : (a <= b);
            } else {
                pick = (op == AOP_MAX) ? (sa >= sb) : (sa <= sb);
            }
            r = pick ? a : b;
            c = pick;
            break;
        }
        case AOP_PACKBIT: {
            unsigned long long msb = (b >> (bits - 1)) & 1;
            r = ((a << 1) | msb) & mask;
            c = msb == 0;
            break;
        }
        case AOP_RELU: case AOP_RELU0: case AOP_RELU1: case AOP_RELU2: case AOP_RELU3: {
            int k = (op == AOP_RELU1) ? 1 : (op == AOP_RELU2) ? 2 : (op == AOP_RELU3) ? 3 : 0;
            unsigned long long bit = (a >> (bits - 1 - k)) & 1;
            r = (bit == 0) ? b : (1ULL << (bits - 1));
            c = bit == 0;
            break;
        }
        case AOP_RSQRT:
            r = float_rsqrt_dev(f, a);
            c = ((a >> (bits - 1)) & 1) == 0;
            break;
        case AOP_FLOOR:
            r = float_floor_dev(f, a);
            c = false;
            break;
        case AOP_FTOI:
            r = float_ftoi_dev(f, a, false, bits); // unsigned handled by caller flag
            c = false;
            break;
        case AOP_LRELUD: case AOP_LRELUO: case AOP_ILRELUD: {
            // SDM 3.6.12.18: x is the condition and y the value, so a non-negative x
            // passes y through unchanged; only a negative x applies the leaky transform.
            bool pass = ((a >> (bits - 1)) & 1) == 0;
            r = pass ? b : float_lrelu_dev(op, f, b);
            c = pass;
            break;
        }
        default:
            r = 0;
            break;
    }
    return c;
}

// ---------------------------------------------------------------------------
// Mask application, shared by every destination writer.
// ---------------------------------------------------------------------------

__device__ __forceinline__ unsigned mask_flags_dev(
    const unsigned* mask, int pe, unsigned kind, unsigned entry, unsigned pattern, int c) {
    if (kind == 1) {
        if (entry == 0) return 0xf;
        if (entry <= 15) return (mask[PR16(pe, entry)] >> (4 * c)) & 0xf;
        return ((entry >> (3 - c)) & 1) ? 0xf : 0;
    }
    if (kind == 2) return ((pattern >> c) & 1) ? 0xf : 0;
    return 0xf;
}

__device__ __forceinline__ bool word_enabled(bool masked, unsigned f, bool ll, int i) {
    if (!masked) return true;
    if (ll) return ((f >> (3 - i)) & 1) == 1;
    if (i < 2) return ((f >> (2 - 2 * i)) & 3) != 0;
    return true;
}

// machine.rs bar_enabled: a masked $mb / $lmb write follows only the flag of the half
// word holding the 12 bits (bits 111:96 for a word access, 79:64 for a long word).
__device__ __forceinline__ bool bar_enabled_dev(unsigned f, bool ll, int wl) {
    int h = (wl == 1) ? 1 : 3;
    return ll ? ((f >> (3 - h / 2)) & 1) != 0 : ((f >> (3 - h)) & 1) != 0;
}

__device__ __forceinline__ unsigned merge_word(
    bool masked, unsigned f, bool ll, int i, unsigned old, unsigned v) {
    if (!masked || ll || i >= 2) return v;
    unsigned hi = (f >> (3 - 2 * i)) & 1;
    unsigned lo = (f >> (2 - 2 * i)) & 1;
    unsigned m = (hi ? 0xffff0000u : 0) | (lo ? 0x0000ffffu : 0);
    return (old & ~m) | (v & m);
}

__device__ __forceinline__ void alu_apply_flush(unsigned bus[4], unsigned f, bool ll) {
    for (int i = 0; i < 4; ++i) {
        if (ll) {
            if (((f >> (3 - i)) & 1) == 0) bus[i] = 0;
        } else if (i < 2) {
            unsigned hi = (f >> (3 - 2 * i)) & 1;
            unsigned lo = (f >> (2 - 2 * i)) & 1;
            unsigned m = (hi ? 0xffff0000u : 0) | (lo ? 0x0000ffffu : 0);
            bus[i] &= m;
        }
    }
}

__device__ __forceinline__ void alu_write_dst(
    const AluDstDesc& d, int pe, int c, const unsigned bus[4], unsigned flags,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mask, unsigned* t, unsigned* bar0, unsigned* bar1) {
    if (d.kind == 3) return;
    bool masked = d.mask_kind != 0;
    unsigned mf = masked ? mask_flags_dev(mask, pe, d.mask_kind, d.mask_entry, d.mask_pattern, c) : 0xf;
    bool ll = d.mask_ll != 0;
    if (d.kind == 4) {
        // $mb / $nb / $lmb / $lnb: the low 12 bits of the accessed word become the base
        // register. A long word access uses its low word (bus[1]), not bus[0].
        if (masked && !bar_enabled_dev(mf, ll, (int)d.wl)) return;
        unsigned* bar = d.mem ? bar1 : bar0;
        bar[PRB(pe)] = bus[d.wl == 1 ? 0 : 1] & 0xfff;
        return;
    }
    if (d.kind == 0) {
        unsigned* p = pick_mem((int)d.mem, lm0, lm1, grf0, grf1);
        int len = mem_len((int)d.mem);
        int words = (int)d.wl;
        bool any = false;
        for (int i = 0; i < words; ++i) any |= word_enabled(masked, mf, ll, i);
        if (!any) return;
        int ma = (d.madpe == 0) ? -1 : (int)d.madpe - 1;
        int base = pe_word_addr((int)d.mem, pick4(d.base, c), words,
                                (int)d.t_indirect, ma, pe, c, bar0, bar1, t);
        for (int i = 0; i < words; ++i) {
            if (!word_enabled(masked, mf, ll, i)) continue;
            int a = PEM(pe, (base + i) & (len - 1));
            // Only a 16-bit masked word merges with the old value; skip the read otherwise.
            p[a] = (masked && !ll && i < 2) ? merge_word(masked, mf, ll, i, p[a], bus[i]) : bus[i];
        }
    } else if (d.kind == 1) {
        // machine.rs t_word_enabled: under a long word mask, a cycle whose flags are all 0
        // writes neither long word of T.
        if (masked && !ll && mf == 0) return;
        bool any = false;
        for (int i = 0; i < 4; ++i) any |= word_enabled(masked, mf, ll, i);
        if (!any) return;
        for (int i = 0; i < 4; ++i) {
            if (!word_enabled(masked, mf, ll, i)) continue;
            int a = PR16(pe, c * 4 + i);
            t[a] = (masked && !ll && i < 2) ? merge_word(masked, mf, ll, i, t[a], bus[i]) : bus[i];
        }
    } else if (d.kind == 2) {
        if (d.entry == 0 || d.entry > 15) return;
        unsigned f = masked ? (flags & mf) : flags;
        int a = PR16(pe, (int)d.entry);
        mask[a] = (mask[a] & ~(0xfu << (4 * c))) | (f << (4 * c));
    }
}

// ---------------------------------------------------------------------------
// Generic MAU arithmetic and operand reads.
// ---------------------------------------------------------------------------

struct MauLineDesc {
    unsigned prec;   // 0 D, 1 F, 2 G, 3 H
    unsigned kind;   // 0 fma, 1 mul, 2 add, 3 passa
    unsigned half;   // 0 none, 1 upper PEs, 2 lower PEs
    unsigned round;
    AluSrc a;
    AluSrc b;
    AluSrc c;
    unsigned ndst;
    AluDstDesc dst[16];
    unsigned flush_kind;
    unsigned flush_entry;
    unsigned flush_pattern;
    unsigned flush_ll;
};

__device__ __forceinline__ Fmt mau_fmt(unsigned prec) {
    if (prec == 0) return {11, 52, 36};
    if (prec == 3) return {6, 9, -1};
    return {8, 23, 18};
}

__device__ __forceinline__ bool mau_is_half(Fmt f) {
    return f.exp_bits == 6 && f.man_bits == 9;
}

__device__ __forceinline__ bool mau_is_double(Fmt f) {
    return f.exp_bits == 11 && f.man_bits == 52;
}

__device__ __forceinline__ unsigned long long mau_encode(Fmt f, Val v) {
    if (v.kind == 0) return 0;
    if (v.kind == 1) return inf_bits(f, v.neg);
    return round_pack(f, v.neg, v.sig, v.exp);
}

__device__ __forceinline__ void mau_unpack(
    const unsigned bus[4], int width, int n, unsigned long long* out) {
    unsigned __int128 full = ((unsigned __int128)bus[0] << 96) |
                             ((unsigned __int128)bus[1] << 64) |
                             ((unsigned __int128)bus[2] << 32) | bus[3];
    unsigned __int128 m = width == 64
        ? (unsigned __int128)~0ULL
        : ((((unsigned __int128)1) << width) - 1);
#pragma unroll
    for (int i = 0; i < n; ++i) {
        out[i] = (unsigned long long)((full >> (128 - width * (i + 1))) & m);
    }
}

// Reads one MAU source bus (PE memory, T, or a forwarding register) without
// applying any input option: the MAU decoding below handles `e`, `r` and `-`.
__device__ __forceinline__ void mau_read_bus(
    const AluSrc& s, int pe, int c,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf, unsigned* lbf,
    const unsigned* bar0, const unsigned* bar1, unsigned out[4]) {
    for (int i = 0; i < 4; ++i) out[i] = 0;
    if (s.mem < 4) {
        unsigned* p = pick_mem((int)s.mem, lm0, lm1, grf0, grf1);
        int len = mem_len((int)s.mem);
        int ma = (s.madpe == 0) ? -1 : (int)s.madpe - 1;
        int base = pe_word_addr((int)s.mem, pick4(s.base, c), (int)s.wl,
                                (int)s.t_indirect, ma, pe, c, bar0, bar1, t);
#pragma unroll
        for (unsigned i = 0; i < s.wl && i < 4; ++i) {
            out[i] = p[PEM(pe, (base + (int)i) & (len - 1))];
        }
    } else if (s.mem == 4) {
        for (int i = 0; i < 4; ++i) out[i] = mauf[PR16(pe, c * 4 + i)];
    } else if (s.mem == 5) {
        for (int i = 0; i < 4; ++i) out[i] = aluf[PR16(pe, c * 4 + i)];
    } else if (s.mem == 6) {
        for (int i = 0; i < 4; ++i) out[i] = t[PR16(pe, c * 4 + i)];
    } else if (s.mem == 8) {
        for (int i = 0; i < 4; ++i) out[i] = mreadf[PR16(pe, c * 4 + i)];
    } else if (s.mem == 12) {
        for (int i = 0; i < 4; ++i) out[i] = lbf[PR16(pe, c * 4 + i)];
    }
}

// Reads `lanes` elements of `f` and applies sign inversion, precision
// extension and rounding, exactly like `Machine::read_vals`.
__device__ __forceinline__ void mau_read_vals(
    const AluSrc& s, Fmt f, int lanes, int pe, int c,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf, unsigned* lbf,
    const unsigned* bar0, const unsigned* bar1, Val out[4]) {
    unsigned bus[4];
    mau_read_bus(s, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                 bar0, bar1, bus);
    Fmt raw = f;
    if (s.ext) {
        if (mau_is_double(f)) raw = {8, 23, 18};
        else raw = {6, 9, -1};
    } else if (s.rnd) {
        if (mau_is_half(f)) raw = {8, 23, 18};
        else raw = {11, 52, 36};
    }
    unsigned long long v[4];
    mau_unpack(bus, (int)width(raw), lanes, v);
#pragma unroll
    for (int l = 0; l < lanes; ++l) {
        Val x = decode(raw, v[l]);
        // `e` widens exactly to the operation format (the multiplier drops partial
        // products by position in that format); `r` rounds to it.
        if (s.rnd || s.ext) x = decode(f, mau_encode(f, x));
        if (s.neg) x = x.kind == 0 ? Val{0, !x.neg, 0, 0}
                    : x.kind == 1 ? Val{1, !x.neg, 0, 0}
                                  : Val{2, !x.neg, x.sig, x.exp};
        out[l] = x;
    }
}

__device__ __forceinline__ Val mau_vfma(Fmt in_fmt, Fmt out_fmt, Val a, Val b, Val c) {
    Val p = mau_adder_align(in_fmt, a, b, c, mul_exact(in_fmt, a, b));
    return add_exact(p, c);
}

// Fast single-precision vfma for normal operands (SDM 4.3 single multiplier).
// The result is RNE(product' * 2^P + c'), where product' is the exact
// significand product with the low 5x5-bit partial product replaced by 2^8
// when nonzero, and c' is c aligned to the product grid P + 5 with a sticky
// LSB (align_c). Both terms are exact doubles; TwoSum gives the exact sum as
// s + err, and only a tie of s needs err to round correctly to single.
// Returns false (use the exact 128-bit path) for infinities and results
// outside the normal single range, where flushing differs from IEEE.
__device__ __forceinline__ bool vfma_single_fast(Val a, Val b, Val c, unsigned long long& out) {
    if (a.kind == 1 || b.kind == 1 || c.kind == 1) return false;
    if (a.kind == 0 || b.kind == 0) {
        if (c.kind == 0) { out = 0; return true; }
        // A zero product leaves c; encode it directly only when its
        // significand is already a normalized 24-bit one.
        if (((unsigned long long)c.sig >> 23) != 1) return false;
        out = ((unsigned long long)c.neg << 31) |
              ((unsigned long long)(c.exp + 127 + 23) << 23) |
              ((unsigned long long)c.sig & 0x7fffffULL);
        return true;
    }
    if ((a.sig >> 24) != 0 || (b.sig >> 24) != 0 || (c.sig >> 24) != 0) return false;
    unsigned long long sa = (unsigned long long)a.sig, sb = (unsigned long long)b.sig;
    unsigned long long prod = sa * sb;
    unsigned long long dropped = (sa & 31) * (sb & 31);
    if (dropped != 0) prod = prod - dropped + 256;
    int P = a.exp + b.exp;
    // The adder drops the product when c's leading bit is 26 or more above Ep = P + 46.
    if (c.kind == 2 && c.exp + 63 - __clzll((unsigned long long)c.sig) - (P + 46) >= 26) return false;
    double x = ldexp((double)prod, P);
    if (a.neg ^ b.neg) x = -x;
    double y = 0.0;
    if (c.kind == 2) {
        unsigned long long cs = (unsigned long long)c.sig;
        int ce = c.exp;
        int grid = P + 5;
        bool keep = true;
        if (ce < grid) {
            int lead = ce + 63 - __clzll(cs);
            if (lead - grid <= -2) {
                keep = false;
            } else {
                int sh = grid - ce;
                bool sticky = (cs & ((1ULL << sh) - 1)) != 0;
                cs = (cs >> sh) | (sticky ? 1ULL : 0ULL);
                ce = grid;
            }
        }
        if (keep) {
            y = ldexp((double)cs, ce);
            if (c.neg) y = -y;
        }
    }
    double sum = x + y;
    double bb = sum - x;
    double err = (x - (sum - bb)) + (y - bb);
    if (sum == 0.0) { out = 0; return true; }
    double mag = fabs(sum);
    if (mag < 1.1754943508222875e-38 || mag >= 3.4028234663852886e38) return false;
    unsigned long long bits = __double_as_longlong(sum);
    if ((bits & 0x1fffffffULL) == 0x10000000ULL && err != 0.0) {
        // An exact tie of s: the remainder decides the direction.
        bool away = (err > 0.0) == (sum > 0.0);
        bits += away ? 1 : -1;
        sum = __longlong_as_double(bits);
    }
    out = (unsigned long long)__float_as_uint(__double2float_rn(sum));
    return true;
}

__device__ __forceinline__ unsigned mau_flags_dev(
    const unsigned long long* out, int n, Fmt f) {
    unsigned pos[4] = {0, 0, 0, 0};
#pragma unroll
    for (int i = 0; i < n && i < 4; ++i) {
        pos[i] = ((out[i] >> (width(f) - 1)) & 1) == 0;
    }
    if (n == 1 && width(f) == 64) return pos[0] ? 0xf : 0;
    if (n == 1) return pos[0] ? 0xc : 0;
    // fv*r: one flag per half result in bits 3 and 2.
    if (n == 2 && width(f) == 16) return (pos[0] ? 8u : 0u) | (pos[1] ? 4u : 0u);
    if (n == 2) return (pos[0] ? 0xc : 0) | (pos[1] ? 0x3 : 0);
    unsigned fl = 0;
    for (int i = 0; i < 4; ++i) fl |= (pos[i] ? 1u : 0u) << (3 - i);
    return fl;
}

// One vector MAU line. Each thread handles one PE, reads every source of all
// four cycles first, then writes. Destinations use the shared ALU writer, so
// masks, multi-destination forms, T, OMR and the zero-flush mask behave like
// the CPU's generic write path.
// Shared destination writer of every vector unit: zero-flush, all destinations,
// then the unit's forwarding register `fwd` (aluf or mauf).
template <class D>
__device__ __forceinline__ void unit_store(
    const D& d, int pe, int c, const unsigned in[4], unsigned fl,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* fwd,
    unsigned* mask, unsigned* t, unsigned* bar0, unsigned* bar1, int update_forward) {
    unsigned bus[4];
    for (int i = 0; i < 4; ++i) bus[i] = in[i];
    if (d.flush_kind != 0) {
        unsigned mf = mask_flags_dev(mask, pe, d.flush_kind, d.flush_entry, d.flush_pattern, c);
        alu_apply_flush(bus, mf, d.flush_ll != 0);
    }
#pragma unroll
    for (unsigned k = 0; k < 16; ++k) {
        if (k >= d.ndst) break;
        alu_write_dst(d.dst[k], pe, c, bus, fl, lm0, lm1, grf0, grf1, mask, t, bar0, bar1);
    }
    // The CPU model stores the zero-flushed output in the forwarding register too.
    if (update_forward) {
        for (int i = 0; i < 4; ++i) fwd[PR16(pe, c * 4 + i)] = bus[i];
    }
}

// The exact 128-bit vfma, shared by every MAU shape of a JIT program (kept
// out of line so that each shape's code stays small for the instruction cache).
__device__ __noinline__ unsigned long long mau_vfma_slow(Fmt fa, Fmt fout, Val x, Val y, Val z) {
    return mau_encode(fout, mau_vfma(fa, fout, x, y, z));
}

// One PE and cycle of a vector MAU line: reads the sources and computes the
// output bus and flags without writing.
__device__ __forceinline__ void mau_compute(
    const MauLineDesc& d, int pe, int c, unsigned* lm0, unsigned* lm1, unsigned* grf0,
    unsigned* grf1, unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf,
    unsigned* lbf, const unsigned* bar0, const unsigned* bar1, unsigned values[4],
    unsigned& flags) {
    Fmt fa = mau_fmt(d.prec);
    Fmt fc = (d.prec == 3) ? Fmt{8, 23, 18} : fa;
    // Half precision accumulates in single and only rounds to half on request.
    // The `r` suffix halves the output element width: double to single, single
    // and pseudo-single to half (SDM 3.6.9.25).
    Fmt fout = (d.prec == 3) ? Fmt{8, 23, 18} : fa;
    if (d.round) {
        if (d.prec == 0) fout = {8, 23, 18};
        else fout = {6, 9, -1};
    }
    int lanes = (d.prec == 0) ? 1 : (d.prec == 3) ? 4 : 2;
    Val av[4];
    Val bv[4];
    Val cv[4];
    bool need_b = d.kind == 0 || d.kind == 1;
    bool need_c = d.kind == 0 || d.kind == 2;
    mau_read_vals(d.a, fa, lanes, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1, av);
    if (need_b) {
        mau_read_vals(d.b, fa, lanes, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1, bv);
    }
    if (need_c) {
        mau_read_vals(d.c, fc, lanes, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1, cv);
    }
    Val one = decode(fa, (unsigned long long)((1LL << (fa.exp_bits - 1)) - 1) << fa.man_bits);
    Val zero = {0, false, 0, 0};
    bool mul_here = d.half == 0 || (d.half == 1 ? (pe % 4) < 2 : (pe % 4) >= 2);
    // Single (and pseudo-single) in, single out: the double-based fast path.
    bool fast_single = (d.prec == 1 || d.prec == 2) && !d.round;
    unsigned long long out[4] = {0, 0, 0, 0};
#pragma unroll
    for (int l = 0; l < lanes; ++l) {
        Val x = mul_here ? av[l] : zero;
        Val y = mul_here ? (need_b ? bv[l] : one) : zero;
        Val z = need_c ? cv[l] : zero;
        unsigned long long r;
        if (fast_single && vfma_single_fast(x, y, z, r)) {
            out[l] = r;
        } else {
            out[l] = mau_vfma_slow(fa, fout, x, y, z);
        }
    }
    // A 64-bit output occupies words 0-1; a half output packs four halves
    // into words 0-1; a single output uses one word per element.
    if (width(fout) == 64) {
        values[0] = (unsigned)(out[0] >> 32);
        values[1] = (unsigned)out[0];
        values[2] = 0;
        values[3] = 0;
    } else if (width(fout) == 16) {
        values[0] = ((unsigned)out[0] << 16) | ((unsigned)out[1] & 0xffff);
        values[1] = ((unsigned)out[2] << 16) | ((unsigned)out[3] & 0xffff);
        values[2] = 0;
        values[3] = 0;
    } else {
#pragma unroll
        for (int i = 0; i < 4; ++i) values[i] = (i < lanes) ? (unsigned)out[i] : 0;
    }
    flags = mau_flags_dev(out, lanes, fout);
}

// One vector MAU line. Each thread handles one PE, reads every source of all
// four cycles first, then writes.
__device__ __forceinline__ void mau_line_body(
    int pe, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, int update_forward,
    const MauLineDesc& d) {
    if (pe >= 4096) return;
    unsigned values[4][4];
    unsigned flags[4];
    for (int c = 0; c < 4; ++c) {
        mau_compute(d, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1,
                    values[c], flags[c]);
    }
    for (int c = 0; c < 4; ++c) {
        unit_store(d, pe, c, values[c], flags[c], lm0, lm1, grf0, grf1, mauf, mask, t,
                   bar0, bar1, update_forward);
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void mau_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, int update_forward,
    MauLineDesc d) {
    int pe = (int)blockIdx.x * blockDim.x + threadIdx.x;
    mau_line_body(pe, lm0, lm1, grf0, grf1, mauf, aluf, mask, t, mreadf, lbf, bar0, bar1, update_forward, d);
}
#endif

// ---------------------------------------------------------------------------
// ALU line.
// ---------------------------------------------------------------------------

// ALU result of one PE and cycle: reads the sources (the MAB neighbour for
// msl/msr) and computes the output bus and mask flags without writing.
__device__ __forceinline__ void alu_compute(
    const AluDesc& d, int pe, int c, unsigned* lm0, unsigned* lm1, unsigned* grf0,
    unsigned* grf1, unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf,
    unsigned* lbf, const unsigned* bar0, const unsigned* bar1, unsigned out[4], unsigned& fl) {
    int bits = alu_prec_bits(d.prec);
    int nlanes = 64 / bits;
    Fmt f = alu_fmt(d.prec);
    bool is_float = alu_is_float(d.prec);
    bool two = is_alu_two_input(d.op);
    bool cross = (d.op == AOP_MSL || d.op == AOP_MSR);
    unsigned abus[4] = {0, 0, 0, 0};
    unsigned bbus[4] = {0, 0, 0, 0};
    if (d.op != AOP_ZERO && d.op != AOP_IMM) {
        int ape = pe;
        if (d.op == AOP_MSL) ape = (pe & ~3) | ((pe + 3) & 3);
        if (d.op == AOP_MSR) ape = (pe & ~3) | ((pe + 1) & 3);
        alu_read_src(d.a, ape, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1, bits, abus);
        if (two) {
            alu_read_src(d.b, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1, bits, bbus);
        }
    }
    bool cond[4] = {false, false, false, false};
    if (d.op == AOP_ZERO) {
        for (int i = 0; i < 4; ++i) out[i] = 0;
        fl = 0;
    } else if (d.op == AOP_IMM) {
        unsigned v = d.imm;
        if (d.imm_u) {
            out[0] = v; out[1] = 0; out[2] = v; out[3] = 0;
        } else {
            for (int i = 0; i < 4; ++i) out[i] = v;
        }
        fl = 0;
    } else if (d.op == AOP_PASSA) {
        for (int i = 0; i < 4; ++i) out[i] = abus[i];
        unsigned long long lanes[4];
        alu_unpack(abus, bits, lanes);
#pragma unroll
        for (int i = 0; i < nlanes; ++i) cond[i] = lanes[i] == 0;
        fl = alu_flags(cond, bits);
    } else if (cross) {
        out[0] = abus[0];
        out[1] = abus[1];
        out[2] = 0;
        out[3] = 0;
        fl = 0;
    } else {
        unsigned long long x[4] = {0, 0, 0, 0};
        unsigned long long y[4] = {0, 0, 0, 0};
        unsigned long long r[4] = {0, 0, 0, 0};
        alu_unpack(abus, bits, x);
        if (two) alu_unpack(bbus, bits, y);
#pragma unroll
        for (int i = 0; i < nlanes; ++i) {
            bool cc;
            if (d.op == AOP_FTOI) {
                r[i] = float_ftoi_dev(f, x[i], d.uns != 0, bits);
                cc = false;
            } else {
                cc = alu_lane(d.op, bits, f, is_float, d.uns != 0, x[i], y[i], r[i]);
            }
            cond[i] = cc;
        }
        alu_pack_lanes(r, bits, out);
        unsigned o2 = abus[2];
        unsigned o3 = abus[3];
        out[2] = o2;
        out[3] = o3;
        fl = alu_flags(cond, bits);
    }
    // The unsigned inc/dec/add/sub/lsr/max/min flags differ from the signed ones.
    if (d.uns && (d.op == AOP_INC || d.op == AOP_DEC || d.op == AOP_ADD || d.op == AOP_SUB)) {
        bool uc[4] = {false, false, false, false};
        unsigned long long x[4] = {0, 0, 0, 0};
        unsigned long long y[4] = {0, 0, 0, 0};
        alu_unpack(abus, bits, x);
        if (two) alu_unpack(bbus, bits, y);
        unsigned long long m = alu_mask(bits);
        bool sub = (d.op == AOP_DEC || d.op == AOP_SUB);
#pragma unroll
        for (int i = 0; i < nlanes; ++i) {
            unsigned long long rhs = (d.op == AOP_INC || d.op == AOP_DEC) ? 1ULL : y[i];
            unsigned __int128 sum = (unsigned __int128)x[i] + (unsigned __int128)rhs;
            uc[i] = sub ? (x[i] >= rhs) : (sum <= (unsigned __int128)m);
        }
        fl = alu_flags(uc, bits);
    } else if (d.uns && d.op == AOP_LSR) {
        bool uc[4] = {false, false, false, false};
        unsigned long long x[4] = {0, 0, 0, 0};
        unsigned long long y[4] = {0, 0, 0, 0};
        alu_unpack(abus, bits, x);
        alu_unpack(bbus, bits, y);
#pragma unroll
        for (int i = 0; i < nlanes; ++i) {
            unsigned s = (unsigned)(y[i] % (unsigned long long)(2 * bits));
            unsigned long long r = (s >= (unsigned)bits) ? 0 : (x[i] >> s);
            uc[i] = r == 0;
        }
        fl = alu_flags(uc, bits);
    } else if (d.uns && (d.op == AOP_MAX || d.op == AOP_MIN) && !is_float) {
        bool uc[4] = {false, false, false, false};
        unsigned long long x[4] = {0, 0, 0, 0};
        unsigned long long y[4] = {0, 0, 0, 0};
        alu_unpack(abus, bits, x);
        alu_unpack(bbus, bits, y);
#pragma unroll
        for (int i = 0; i < nlanes; ++i) {
            uc[i] = (d.op == AOP_MAX) ? (x[i] >= y[i]) : (x[i] <= y[i]);
        }
        fl = alu_flags(uc, bits);
    }
}

__device__ __forceinline__ void alu_line_body(
    int mab, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, int update_forward,
    const AluDesc& d) {
    if (mab >= 1024) return;
    unsigned out[4][4][4];
    unsigned fl[4][4];
    for (int p = 0; p < 4; ++p) {
        for (int c = 0; c < 4; ++c) {
            alu_compute(d, mab * 4 + p, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                        bar0, bar1, out[p][c], fl[p][c]);
        }
    }
    for (int p = 0; p < 4; ++p) {
        for (int c = 0; c < 4; ++c) {
            unit_store(d, mab * 4 + p, c, out[p][c], fl[p][c], lm0, lm1, grf0, grf1, aluf,
                       mask, t, bar0, bar1, update_forward);
        }
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void alu_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, int update_forward,
    AluDesc d) {
    int mab = (int)blockIdx.x * blockDim.x + threadIdx.x;
    alu_line_body(mab, lm0, lm1, grf0, grf1, mauf, aluf, mask, t, mreadf, lbf, bar0, bar1, update_forward, d);
}
#endif

__device__ __forceinline__ unsigned __int128 round_shift128(
    unsigned __int128 v, unsigned shift) {
    if (shift == 0) return v;
    if (shift >= 128) return 0;
    unsigned __int128 k = v >> shift;
    unsigned __int128 rem = v & ((((unsigned __int128)1) << shift) - 1);
    unsigned __int128 half = ((unsigned __int128)1) << (shift - 1);
    return k + ((rem > half || (rem == half && (k & 1))) ? 1 : 0);
}

// Generic block-float conversion (SDM 3.6.12.12 and float.rs). `keep` is the
// number of mantissa bits kept, `extended` selects the hbfe representation.
__device__ __forceinline__ void block_float_any(
    Fmt f, const unsigned long long* block, int n, int keep, bool extended,
    unsigned long long* conv) {
    int m = (int)f.man_bits;
    unsigned long long emax = exp_max(f);
    unsigned long long sign_bit = 1ULL << (width(f) - 1);
    unsigned long long man_mask_ = man_mask(f);
    int dropped = m - keep;
    unsigned long long max_e = 0;
    for (int i = 0; i < n; ++i) {
        unsigned long long e = (block[i] >> m) & emax;
        if (e > max_e) max_e = e;
    }
    unsigned long long common = max_e;
    bool top = false;
    for (int i = 0; i < n; ++i) {
        unsigned long long v = block[i];
        unsigned long long e = (v >> m) & emax;
        unsigned long long man = v & man_mask_;
        if (e == max_e && (man >> dropped) == ((1ULL << keep) - 1)) top = true;
    }
    if (top) common += 1;
    bool half = (m == 9);
    if (half) common += (unsigned long long)dropped;
    for (int i = 0; i < n; ++i) {
        unsigned long long v = block[i];
        unsigned long long s = v & sign_bit;
        unsigned long long e = (v >> m) & emax;
        unsigned long long man = v & man_mask_;
        if (common >= emax) {
            conv[i] = s | (emax << m);
            continue;
        }
        if (max_e == 0) {
            conv[i] = s;
            continue;
        }
        if (e == 0) {
            conv[i] = extended ? s : (s | (common << m));
            continue;
        }
        unsigned long long d = common - e;
        unsigned __int128 sig = (((unsigned __int128)1) << m) | man;
        bool top_ones = (man >> dropped) == ((1ULL << keep) - 1);
        bool flag = extended && ((long long)d > 6 + dropped ||
                                 ((long long)d == 6 + dropped && !top_ones));
        unsigned shift = (unsigned)(flag ? d - 6 : d) + 1 + (half ? 0u : (unsigned)dropped);
        unsigned __int128 r = round_shift128(sig, shift);
        if (!half) r <<= (unsigned)dropped;
        if (r == 0) {
            conv[i] = extended ? s : (s | (common << m));
            continue;
        }
        unsigned long long ee = flag ? 0 : common;
        conv[i] = s | (ee << m) | ((unsigned long long)r & man_mask_);
    }
}

__device__ __forceinline__ unsigned bfn_get_half(const unsigned bus[4], int k) {
    unsigned w = bus[k / 2];
    return (k & 1) ? (w & 0xffffu) : (w >> 16);
}

__device__ __forceinline__ void bfn_put_half(unsigned bus[4], int k, unsigned h) {
    unsigned& w = bus[k / 2];
    if (k & 1) {
        w = (w & 0xffff0000u) | (h & 0xffffu);
    } else {
        w = (w & 0x0000ffffu) | (h << 16);
    }
}

// One MAB and cycle of a bfn/bfe line: reads the four PEs' buses and converts
// them to block float, without writing.
__device__ __forceinline__ void bfn_compute(
    const AluDesc& d, int mab, int c, unsigned* lm0, unsigned* lm1, unsigned* grf0,
    unsigned* grf1, unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf,
    unsigned* lbf, const unsigned* bar0, const unsigned* bar1, unsigned out[4][4]) {
    unsigned prec = d.prec;
    int bits = (prec == 0) ? 64 : (prec == 3) ? 16 : 32;
    Fmt f = (prec == 0) ? Fmt{11, 52, 36} : (prec == 3) ? Fmt{6, 9, -1} : Fmt{8, 23, 18};
    bool extended = (d.op == AOP_BFE);
    int keep;
    if (prec == 0) keep = 52;
    else if (prec == 1) keep = 23;
    else if (prec == 2) keep = 18;
    else keep = d.arg ? (int)d.arg : 9;

    unsigned bus[4][4];
    for (int p = 0; p < 4; ++p) {
        alu_read_src(d.a, mab * 4 + p, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1, bits, bus[p]);
    }
    unsigned long long block[32];
    unsigned long long conv[32];
    for (int p = 0; p < 4; ++p) {
        if (prec == 0) {
            block[p] = ((unsigned long long)bus[p][0] << 32) | bus[p][1];
        } else if (prec == 1 || prec == 2) {
            block[p] = bus[p][0];
            block[4 + p] = bus[p][1];
        } else {
            for (int k = 0; k < 4; ++k) block[p * 4 + k] = bfn_get_half(bus[p], k);
            for (int k = 4; k < 8; ++k) block[16 + p * 4 + (k - 4)] = bfn_get_half(bus[p], k);
        }
    }
    if (prec == 0) {
        block_float_any(f, block, 4, keep, extended, conv);
        for (int p = 0; p < 4; ++p) {
            out[p][0] = (unsigned)(conv[p] >> 32);
            out[p][1] = (unsigned)conv[p];
            out[p][2] = 0;
            out[p][3] = 0;
        }
    } else if (prec == 1) {
        // Two blocks, one per 32-bit word of each PE.
        block_float_any(f, block, 4, 23, extended, conv);
        block_float_any(f, block + 4, 4, 23, extended, conv + 4);
        for (int p = 0; p < 4; ++p) {
            out[p][0] = (unsigned)conv[p];
            out[p][1] = (unsigned)conv[4 + p];
            out[p][2] = 0;
            out[p][3] = 0;
        }
    } else if (prec == 2) {
        // One block of eight pseudo-single values.
        block_float_any(f, block, 8, 18, extended, conv);
        for (int p = 0; p < 4; ++p) {
            out[p][0] = (unsigned)conv[p];
            out[p][1] = (unsigned)conv[4 + p];
            out[p][2] = 0;
            out[p][3] = 0;
        }
    } else {
        // Two blocks of sixteen half values: words 0-1 and words 2-3.
        block_float_any(f, block, 16, keep, extended, conv);
        block_float_any(f, block + 16, 16, keep, extended, conv + 16);
        for (int p = 0; p < 4; ++p) {
            for (int k = 0; k < 4; ++k) bfn_put_half(out[p], k, (unsigned)conv[p * 4 + k]);
            for (int k = 4; k < 8; ++k) {
                bfn_put_half(out[p], k, (unsigned)conv[16 + p * 4 + (k - 4)]);
            }
        }
    }
}

// One bfn/bfe line. One thread handles one MAB and reads all four cycles
// before writing, matching the CPU's read-all-then-write order.
__device__ __forceinline__ void bfn_line_body(
    int mab, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, int update_forward,
    const AluDesc& d) {
    if (mab >= 1024) return;
    unsigned out[4][4][4];
    for (int c = 0; c < 4; ++c) {
        bfn_compute(d, mab, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf, bar0, bar1,
                    out[c]);
    }
    for (int p = 0; p < 4; ++p) {
        for (int c = 0; c < 4; ++c) {
            unit_store(d, mab * 4 + p, c, out[c][p], 0u, lm0, lm1, grf0, grf1, aluf, mask, t,
                       bar0, bar1, update_forward);
        }
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void bfn_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, int update_forward,
    AluDesc d) {
    int mab = (int)blockIdx.x * blockDim.x + threadIdx.x;
    bfn_line_body(mab, lm0, lm1, grf0, grf1, mauf, aluf, mask, t, mreadf, lbf, bar0, bar1, update_forward, d);
}
#endif

// Converts per-PE state between the host's PE-major layout and the device's
// address-major layout. dir 0: src [pe][width] -> dst [width][pe]; dir 1: back.
#ifndef MNCORE_JIT
extern "C" __global__ void pe_transpose(const unsigned* src, unsigned* dst, int width, int dir) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= 4096u * (unsigned)width) return;
    // i enumerates the address-major index so the device side is coalesced.
    unsigned a = i / 4096u;
    unsigned pe = i % 4096u;
    if (dir == 0) dst[i] = src[pe * (unsigned)width + a];
    else dst[pe * (unsigned)width + a] = src[i];
}
#endif

#ifndef MNCORE_JIT
// Copies `rows` rows of `n` long words between strided buffers (gpu_train
// stages a batch into the four groups' DRAM with one launch).
extern "C" __global__ void copy_rows_u64(
    unsigned long long* dst, const unsigned long long* src, unsigned long long n,
    unsigned long long dst_stride, unsigned long long src_stride, int rows) {
    unsigned long long total = n * (unsigned long long)rows;
    for (unsigned long long i = (unsigned long long)blockIdx.x * blockDim.x + threadIdx.x; i < total;
         i += (unsigned long long)gridDim.x * blockDim.x) {
        unsigned long long r = i / n, k = i % n;
        dst[r * dst_stride + k] = src[r * src_stride + k];
    }
}
#endif

// Clears mreadf, like a CPU step that has no matrix read (machine.rs).
#ifndef MNCORE_JIT
extern "C" __global__ void zero_mreadf(unsigned* mreadf) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < 4096 * 16) mreadf[i] = 0;
}
#endif

// L2BM transfers. op 0: Distrib L2->L1BM; op 1: Bcast L2->L1BM;
// op 2: FromL1b L1BM->L2BM.
__device__ __forceinline__ void l2_line_body(
    int idx, unsigned long long* l1bm, unsigned long long* l2bm,
    unsigned* darbuf, unsigned* dar, unsigned* dar_addr,
    int op, unsigned a0, unsigned a1, int l1b, int mask, int l2b) {
    if (op == 5) {
        // l2bmdars: 64 long words per cycle from one L2B of each group become
        // 128 address words (MSB half first) in that group's DAR buffer. a1 =
        // 0xffffffff marks a later word of a run of consecutive l2bmdars words,
        // which keeps the DAR write and buffer read addresses (blocks.rs).
        if (idx >= 4 * 4 * 64) return;
        int i = idx % 64;
        int g = (idx / 64) % 4;
        int cyc = idx / (64 * 4);
        unsigned long long v =
            l2bm[(g * 2 + l2b) * 32768 + (a0 + (unsigned)cyc * 64 + (unsigned)i) % 32768];
        darbuf[g * 512 + cyc * 128 + 2 * i] = (unsigned)(v >> 32);
        darbuf[g * 512 + cyc * 128 + 2 * i + 1] = (unsigned)v;
        if (idx == 0 && a1 != 0xffffffffu) {
            dar_addr[0] = a1;
            dar_addr[1] = 0;
        }
        return;
    }
    if (op == 6) {
        // l2bmdarw: four address words per group, with the two addresses
        // incrementing and wrapping independently.
        if (idx != 0) return;
        unsigned w = dar_addr[0];
        unsigned r = dar_addr[1];
        for (int cyc = 0; cyc < 4; ++cyc) {
            for (int g = 0; g < 4; ++g) {
                dar[g * 1024 + w] = darbuf[g * 512 + r];
            }
            w = (w + 1) % 1024;
            r = (r + 1) % 512;
        }
        dar_addr[0] = w;
        dar_addr[1] = r;
        return;
    }
    if (op == 0) {
        if (idx >= 8 * 4 * 8 * 8) return;
        int k = idx % 8;
        int b = (idx / 8) % 8;
        int c = (idx / 64) % 4;
        int l2 = idx / (64 * 4);
        if (((mask >> b) & 1) == 0) return;
        int dst = (l2 * 8 + b) * 8192 + (a1 + c * 8 + k) % 8192;
        int src = l2 * 32768 + (a0 + c * 64 + 8 * b + k) % 32768;
        l1bm[dst] = l2bm[src];
    } else if (op == 1) {
        if (idx >= 8 * 4 * 8 * 16) return;
        int k = idx % 16;
        int b = (idx / 16) % 8;
        int c = (idx / 128) % 4;
        int l2 = idx / (128 * 4);
        if (((mask >> b) & 1) == 0) return;
        int dst = (l2 * 8 + b) * 8192 + (a1 + c * 16 + k) % 8192;
        int src = l2 * 32768 + (a0 + c * 16 + k) % 32768;
        l1bm[dst] = l2bm[src];
    } else if (op == 3) {
        if (idx >= 8 * 4 * 8 * 16) return;
        int k = idx % 16;
        int b = (idx / 16) % 8;
        int c = (idx / 128) % 4;
        int l2 = idx / (128 * 4);
        if (((mask >> b) & 1) == 0) return;
        int dst = (l2 * 8 + b) * 8192 + (a1 + c * 16 + k) % 8192;
        int src = l2 * 32768 + (a0 + c * 64 + 16 * (b / 2) + k) % 32768;
        l1bm[dst] = l2bm[src];
    } else if (op == 4) {
        if (idx >= 8 * 4 * 8 * 8) return;
        int k = idx % 8;
        int b = (idx / 8) % 8;
        int c = (idx / 64) % 4;
        int l2 = idx / (64 * 4);
        int src = (l2 * 8 + b) * 8192 + (a0 + c * 8 + k) % 8192;
        int dst = l2 * 32768 + (a1 + c * 64 + 8 * b + k) % 32768;
        l2bm[dst] = l1bm[src];
    } else {
        if (idx >= 8 * 4 * 16) return;
        int k = idx % 16;
        int c = (idx / 16) % 4;
        int l2 = idx / (16 * 4);
        int src = (l2 * 8 + l1b) * 8192 + (a0 + c * 16 + k) % 8192;
        int dst = l2 * 32768 + (a1 + c * 16 + k) % 32768;
        l2bm[dst] = l1bm[src];
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void l2_line(
    unsigned long long* l1bm, unsigned long long* l2bm,
    unsigned* darbuf, unsigned* dar, unsigned* dar_addr,
    int op, unsigned a0, unsigned a1, int l1b, int mask, int l2b, int cycles) {
    int idx = (int)blockIdx.x * blockDim.x + threadIdx.x;
    // cycles restricts the L2BM-to-L1BM transfers (ops 0, 1, 3) to some cycles (L2Line::cycles).
    if (op == 0 || op == 1 || op == 3) {
        int c = (idx / (op == 0 ? 64 : 128)) % 4;
        if (((cycles >> c) & 1) == 0) return;
    }
    l2_line_body(idx, l1bm, l2bm, darbuf, dar, dar_addr, op, a0, a1, l1b, mask, l2b);
}
#endif

// RRN reductions (SDM 3.5.5 and 4.2). `kind` is 0 fadd, 1 max, 2 min, 3 iadd,
// 4 band, 5 and, 6 bor, 7 or; `bits` is the element width.
__device__ __forceinline__ unsigned long long rrn_mask(int bits) {
    return bits == 64 ? ~0ULL : ((1ULL << bits) - 1);
}

__device__ __forceinline__ Fmt rrn_fmt(int bits) {
    if (bits == 64) return {11, 52, -1};
    if (bits == 32) return {8, 23, -1};
    return {6, 9, -1};
}

// The identity element sent by L1Bs outside the selected set.
__device__ __forceinline__ unsigned long long rrn_unit(int kind, int bits) {
    unsigned long long m = rrn_mask(bits);
    if (kind == 4) return m;
    if (kind == 5) return 1;
    if (kind == 1) return m;
    if (kind == 2) return m >> 1;
    return 0;
}

// The identity element replicated over a long word.
__device__ __forceinline__ unsigned long long rrn_unit_long(int kind, int bits) {
    unsigned long long u = rrn_unit(kind, bits);
    int lanes = 64 / bits;
    unsigned long long out = 0;
    for (int i = 0; i < lanes; ++i) out |= u << (i * bits);
    return out;
}

// One floating-point addition stage: align every mantissa to the largest
// exponent with round-to-nearest-even, add the signed mantissas exactly, then
// round once to `out` (same steps as rrn::fadd on the CPU).
__device__ __forceinline__ unsigned long long rrn_fadd(
    Fmt f, const unsigned long long* vals, int n, Fmt out) {
    unsigned long long emask = exp_max(f);
    unsigned max_e = 0;
    for (int i = 0; i < n; ++i) {
        unsigned e = (unsigned)((vals[i] >> f.man_bits) & emask);
        if (e > max_e) max_e = e;
    }
    if (max_e == 0) return 0;
    if ((unsigned long long)max_e == emask) {
        bool neg = true;
        for (int i = 0; i < n; ++i) {
            if (((vals[i] >> f.man_bits) & emask) == emask &&
                ((vals[i] >> (width(f) - 1)) & 1) == 0) {
                neg = false;
            }
        }
        return inf_bits(out, neg);
    }
    long long sum = 0;
    for (int i = 0; i < n; ++i) {
        unsigned e = (unsigned)((vals[i] >> f.man_bits) & emask);
        if (e == 0) continue;
        unsigned __int128 sig =
            (((unsigned __int128)1 << f.man_bits) |
             (unsigned __int128)(vals[i] & man_mask(f))) << 3;
        unsigned __int128 aligned = round_shift128(sig, max_e - e);
        bool neg = ((vals[i] >> (width(f) - 1)) & 1) != 0;
        sum += neg ? -(long long)aligned : (long long)aligned;
    }
    if (sum == 0) return 0;
    int e = (int)max_e - (int)bias(f) - (int)f.man_bits - 3;
    unsigned __int128 mag = sum < 0
        ? (unsigned __int128)(-(sum + 1)) + 1
        : (unsigned __int128)sum;
    return round_pack(out, sum < 0, mag, e);
}

// Sign-magnitude comparison key of max/min (SDM 4.2.2).
__device__ __forceinline__ long long rrn_key(unsigned long long v, int bits) {
    unsigned long long m = rrn_mask(bits);
    bool neg = ((v >> (bits - 1)) & 1) != 0;
    unsigned long long mag = v & (m >> 1);
    return neg ? -(long long)mag - 1 : (long long)mag;
}

// One reduction stage over `n` raw elements of the RRN precision. `out_bits`
// is the precision the floating-point addition rounds to (16 for the `r`
// option, otherwise the input precision).
__device__ __forceinline__ unsigned long long rrn_reduce_out(
    int kind, int bits, int out_bits, const unsigned long long* vals, int n) {
    unsigned long long m = rrn_mask(bits);
    if (kind == 0) return rrn_fadd(rrn_fmt(bits), vals, n, rrn_fmt(out_bits));
    if (kind == 1 || kind == 2) {
        long long best = rrn_key(vals[0], bits);
        unsigned long long pick = vals[0];
        for (int i = 1; i < n; ++i) {
            long long k = rrn_key(vals[i], bits);
            if (kind == 1 ? k > best : k < best) {
                best = k;
                pick = vals[i];
            }
        }
        // fmaxr / fminr round the selected single like the ALU `r` option.
        if (bits == 32 && out_bits == 16) return round_single_to_half_dev(pick);
        return pick;
    }
    if (kind == 3) {
        unsigned long long acc = 0;
        for (int i = 0; i < n; ++i) acc = (acc + vals[i]) & m;
        return acc;
    }
    if (kind == 4) {
        unsigned long long acc = m;
        for (int i = 0; i < n; ++i) acc &= vals[i];
        return acc;
    }
    if (kind == 5) {
        for (int i = 0; i < n; ++i) {
            if (vals[i] == 0) return 0;
        }
        return 1;
    }
    if (kind == 6) {
        unsigned long long acc = 0;
        for (int i = 0; i < n; ++i) acc |= vals[i];
        return acc;
    }
    for (int i = 0; i < n; ++i) {
        if (vals[i] != 0) return 1;
    }
    return 0;
}

__device__ __forceinline__ unsigned long long rrn_reduce(
    int kind, int bits, const unsigned long long* vals, int n) {
    return rrn_reduce_out(kind, bits, bits, vals, n);
}

// Reduces long words lane by lane in one stage (L2BM reductions).
__device__ __forceinline__ unsigned long long rrn_reduce_longs(
    int kind, int bits, const unsigned long long* vals, int n) {
    int lanes = 64 / bits;
    unsigned long long m = rrn_mask(bits);
    unsigned long long out = 0;
    unsigned long long lane_vals[8];
    for (int lane = 0; lane < lanes; ++lane) {
        int sh = 64 - bits * (lane + 1);
        for (int i = 0; i < n; ++i) lane_vals[i] = (vals[i] >> sh) & m;
        out |= (rrn_reduce(kind, bits, lane_vals, n) & m) << sh;
    }
    return out;
}

// Mask flags of one cycle and PE (SDM 3.6.2). `kind` is 0 none, 1 OMR entry,
// 2 fixed pattern; the layout matches machine.rs.
__device__ __forceinline__ unsigned mask_flags_cycle(
    const unsigned* omr, int pe, int kind, int entry, int pattern, int c) {
    if (kind == 2) return ((pattern >> c) & 1) ? 0xfu : 0u;
    if (kind == 1) {
        if (entry == 0) return 0xfu;
        if (entry <= 15) return (omr[PR16(pe, entry)] >> (4 * c)) & 0xfu;
        return ((entry >> (3 - c)) & 1) ? 0xfu : 0u;
    }
    return 0xfu;
}

__device__ __forceinline__ bool word_enabled_cycle(unsigned f, int ll, int i) {
    if (ll) return ((f >> (3 - i)) & 1) != 0;
    if (i < 2) return ((f >> (2 - 2 * i)) & 3) != 0;
    return true;
}

__device__ __forceinline__ unsigned merge_word_cycle(
    unsigned old, unsigned value, unsigned f, int ll, int i) {
    if (!ll && i < 2) {
        unsigned hi = (f >> (3 - 2 * i)) & 1;
        unsigned lo = (f >> (2 - 2 * i)) & 1;
        unsigned m = (hi ? 0xffff0000u : 0u) | (lo ? 0x0000ffffu : 0u);
        return (old & ~m) | (value & m);
    }
    return value;
}

__device__ __forceinline__ void flush_bus(unsigned* bus, unsigned f, int ll) {
    for (int i = 0; i < 4; ++i) {
        if (ll) {
            if (((f >> (3 - i)) & 1) == 0) bus[i] = 0;
        } else if (i < 2) {
            unsigned hi = (f >> (3 - 2 * i)) & 1;
            unsigned lo = (f >> (2 - 2 * i)) & 1;
            unsigned m = (hi ? 0xffff0000u : 0u) | (lo ? 0x0000ffffu : 0u);
            bus[i] &= m;
        }
    }
}

// Reads the four words of a PE operand for one cycle. `base` is the
// per-cycle, already aligned word address.
__device__ __forceinline__ void read_pe_bus(
    unsigned* bus, int mem, unsigned* lm0, unsigned* lm1, unsigned* grf0,
    unsigned* grf1, unsigned* t, unsigned* mauf, unsigned* aluf, unsigned* mreadf,
    unsigned* lbf, int pe, int c, const unsigned* base, int wl,
    int t_indirect, int madpe, const unsigned* bar0, const unsigned* bar1) {
    if (mem == 6) {
        for (int i = 0; i < 4; ++i) bus[i] = t[PR16(pe, c * 4 + i)];
        return;
    }
    if (mem == 4 || mem == 5 || mem == 8 || mem == 12) {
        unsigned* src = (mem == 4) ? mauf : (mem == 5) ? aluf : (mem == 8) ? mreadf : lbf;
        for (int i = 0; i < 4; ++i) bus[i] = src[PR16(pe, c * 4 + i)];
        return;
    }
    unsigned* p = pick_mem(mem, lm0, lm1, grf0, grf1);
    int l = mem_len(mem);
    int a = pe_word_addr(mem, pick4(base, c), wl, t_indirect, madpe, pe, c,
                         bar0, bar1, t);
    for (int i = 0; i < 4; ++i) {
        bus[i] = (i < wl) ? p[PEM(pe, (a + i) & (l - 1))] : 0;
    }
}

// Writes one PE operand for one cycle under a resolved mask.
__device__ __forceinline__ void write_pe_bus(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* t,
    int mem, int pe, int c, unsigned base, int wl, const unsigned* bus,
    unsigned flags, int ll, int kind, int t_indirect, int madpe,
    const unsigned* bar0, const unsigned* bar1) {
    if (mem == 13) return;
    if (mem >= 10) {
        if (kind != 0 && !bar_enabled_dev(flags, ll != 0, wl)) return;
        unsigned* bar = (unsigned*)((mem == 10) ? bar0 : bar1);
        bar[PRB(pe)] = bus[0] & 0xfff;
        return;
    }
    if (kind == 0) {
        if (mem == 6) {
            for (int i = 0; i < 4; ++i) t[PR16(pe, c * 4 + i)] = bus[i];
        } else {
            unsigned* p = pick_mem(mem, lm0, lm1, grf0, grf1);
            int l = mem_len(mem);
            int a = pe_word_addr(mem, base, wl, t_indirect, madpe, pe, c,
                                 bar0, bar1, t);
            for (int i = 0; i < wl; ++i) p[PEM(pe, (a + i) & (l - 1))] = bus[i];
        }
        return;
    }
    if (mem == 6 && !ll && flags == 0) return;  // machine.rs t_word_enabled
    unsigned* p = (mem == 6) ? t : pick_mem(mem, lm0, lm1, grf0, grf1);
    int l = (mem == 6) ? 16 : mem_len(mem);
    int off = (mem == 6) ? c * 4
                         : pe_word_addr(mem, base, wl, t_indirect, madpe, pe, c,
                                        bar0, bar1, t);
    int words = (mem == 6) ? 4 : wl;
    for (int i = 0; i < words; ++i) {
        if (!word_enabled_cycle(flags, ll, i)) continue;
        p[PEM(pe, off + i)] = (!ll && i < 2)
            ? merge_word_cycle(p[PEM(pe, off + i)], bus[i], flags, ll, i)
            : bus[i];
    }
}

__device__ __forceinline__ unsigned long long bus_long(const unsigned* bus, int k) {
    return ((unsigned long long)bus[2 * k] << 32) | bus[2 * k + 1];
}

// A half long word as four singles (SDM 3.6.8.4), field by field like
// blocks::extend_half_bits: the mantissa is kept, exponent 0 stays 0 and 63 becomes 255.
__device__ __forceinline__ void extend_half_long(
    unsigned long long msb, unsigned long long* out) {
    unsigned s[4];
    for (int j = 0; j < 4; ++j) {
        unsigned h = (unsigned)((msb >> (48 - 16 * j)) & 0xffffu);
        unsigned sign = (h >> 15) & 1;
        unsigned e = (h >> 9) & 0x3f;
        unsigned man = h & 0x1ff;
        if (e == 0) {
            s[j] = (sign << 31) | (man << 14);
        } else if (e == 63) {
            s[j] = (sign << 31) | (0xffu << 23) | (man << 14);
        } else {
            s[j] = (sign << 31) | ((e + 96) << 23) | (man << 14);
        }
    }
    out[0] = ((unsigned long long)s[0] << 32) | s[1];
    out[1] = ((unsigned long long)s[2] << 32) | s[3];
}

// Packs four 16-bit results of a rounding reduction into one long word, in
// the order measured with the emulator (CPU: pe_to_l1's rounded branch).
__device__ __forceinline__ unsigned long long pack_rounded(
    unsigned long long r0, unsigned long long r1) {
    unsigned long long v = 0;
    for (int j = 0; j < 4; ++j) {
        unsigned long long l = (j < 2) ? r0 : r1;
        unsigned long long h = (l >> (32 - 32 * (j & 1))) & 0xffffu;
        v = (v << 16) | h;
    }
    return v;
}

// One L1BM-to-PE read: op 0 Mbcast, 1 Distrib, 2 Pbcast, 3 M4bcast.
// `has_addr` says whether the L1BM operand is an address (else $lbi).
__device__ __forceinline__ void l1_read_line_body(
    int pe, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* t,
    unsigned long long* l1bm, unsigned long long* lbi, unsigned* omr,
    unsigned* lbf, unsigned* bar0, unsigned* bar1,
    int op, int has_addr, unsigned addr, int mabdiff, int wl, int ndst,
    int dm0, unsigned d00, unsigned d01, unsigned d02, unsigned d03, int dw0,
    int mk0, int mke0, int mkp0, int mkl0, int dt0, int dma0,
    int dm1, unsigned d10, unsigned d11, unsigned d12, unsigned d13, int dw1,
    int mk1, int mke1, int mkp1, int mkl1, int dt1, int dma1,
    int dm2, unsigned d20, unsigned d21, unsigned d22, unsigned d23, int dw2,
    int mk2, int mke2, int mkp2, int mkl2, int dt2, int dma2,
    int dm3, unsigned d30, unsigned d31, unsigned d32, unsigned d33, int dw3,
    int mk3, int mke3, int mkp3, int mkl3, int dt3, int dma3,
    int fk, int fe, int fp, int fll) {
    if (pe >= 4096) return;
    int l1b = pe >> 6;
    int mab = (pe >> 2) & 15;
    int sub = pe & 3;
    int dm[4] = {dm0, dm1, dm2, dm3};
    unsigned db[4][4] = {
        {d00, d01, d02, d03},
        {d10, d11, d12, d13},
        {d20, d21, d22, d23},
        {d30, d31, d32, d33},
    };
    int dw[4] = {dw0, dw1, dw2, dw3};
    int mk[4] = {mk0, mk1, mk2, mk3};
    int mke[4] = {mke0, mke1, mke2, mke3};
    int mkp[4] = {mkp0, mkp1, mkp2, mkp3};
    int mkl[4] = {mkl0, mkl1, mkl2, mkl3};
    int dt[4] = {dt0, dt1, dt2, dt3};
    int dma[4] = {dma0, dma1, dma2, dma3};
    int base_l1 = l1b * 8192;
    for (int c = 0; c < 4; ++c) {
        unsigned om;
        unsigned ol = 0;
        bool has_ol = false;
        if (op == 2) {
            // Pbcast: addr + cycle, and the next long word for two long words.
            om = has_addr ? (unsigned)c : 0u;
            if (wl == 4) {
                ol = om + 4;
                has_ol = true;
            }
        } else if (op == 0) {
            // Mbcast: four MAB lanes; from $lbi even a one long word read has
            // the second long word at 4 + sub (CPU blocks.rs).
            if (wl == 4) {
                unsigned b = has_addr ? (unsigned)(c * 8) : 0u;
                om = b + (unsigned)sub;
                ol = om + 4;
                has_ol = true;
            } else if (!has_addr) {
                om = (unsigned)sub;
                ol = (unsigned)(4 + sub);
                has_ol = true;
            } else {
                om = (unsigned)(c * 4) + (unsigned)sub;
            }
        } else if (op == 3) {
            // M4bcast: [[4 (MAB high bits)][2 (long word)][4 (PE)]].
            int i = mab >> 2;
            if (wl == 4) {
                unsigned b = has_addr ? (unsigned)(c * 32) : 0u;
                om = b + (unsigned)(i * 8) + (unsigned)sub;
                ol = om + 4;
                has_ol = true;
            } else {
                unsigned b = has_addr ? (unsigned)(c * 16) : 0u;
                om = b + (unsigned)(i * 4) + (unsigned)sub;
            }
        } else {
            // Distrib: the source MAB is shifted by -mabdiff.
            int sm = (mab - mabdiff) % 16;
            if (sm < 0) sm += 16;
            unsigned b = has_addr ? (unsigned)(c * 64) : 0u;
            om = b + (unsigned)(sm * 4) + (unsigned)sub;
        }
        if (!has_addr) {
            // The turnaround register holds a MSB plane and an LSB plane per cycle, so a read
            // that feeds T (always two long words) gets one long word from each plane.
            ol = om + 64u;
            has_ol = true;
        }
        unsigned long long m;
        unsigned long long l = 0;
        if (has_addr) {
            m = l1bm[base_l1 + (int)(((unsigned long long)addr + om) % 8192)];
            if (has_ol) {
                l = l1bm[base_l1 + (int)(((unsigned long long)addr + ol) % 8192)];
            }
        } else {
            int b = (l1b * 4 + c) * 128;
            m = lbi[b + (int)(om % 128)];
            l = lbi[b + (int)(ol % 128)];
        }
        unsigned bus[4] = {
            (unsigned)(m >> 32),
            (unsigned)m,
            (unsigned)(l >> 32),
            (unsigned)l,
        };
        if (fk != 0) {
            unsigned f = mask_flags_cycle(omr, pe, fk, fe, fp, c);
            flush_bus(bus, f, fll);
        }
        for (int i = 0; i < 4; ++i) lbf[PR16(pe, c * 4 + i)] = bus[i];
        for (int d = 0; d < ndst; ++d) {
            unsigned f = 0;
            if (mk[d] != 0) {
                f = mask_flags_cycle(omr, pe, mk[d], mke[d], mkp[d], c);
            }
            write_pe_bus(
                lm0, lm1, grf0, grf1, t, dm[d], pe, c, pick4(db[d], c), dw[d], bus,
                f, mkl[d], mk[d], dt[d], dma[d], bar0, bar1);
        }
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void l1_read_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* t,
    unsigned long long* l1bm, unsigned long long* lbi, unsigned* omr,
    unsigned* lbf, unsigned* bar0, unsigned* bar1,
    int op, int has_addr, unsigned addr, int mabdiff, int wl, int ndst,
    int dm0, unsigned d00, unsigned d01, unsigned d02, unsigned d03, int dw0,
    int mk0, int mke0, int mkp0, int mkl0, int dt0, int dma0,
    int dm1, unsigned d10, unsigned d11, unsigned d12, unsigned d13, int dw1,
    int mk1, int mke1, int mkp1, int mkl1, int dt1, int dma1,
    int dm2, unsigned d20, unsigned d21, unsigned d22, unsigned d23, int dw2,
    int mk2, int mke2, int mkp2, int mkl2, int dt2, int dma2,
    int dm3, unsigned d30, unsigned d31, unsigned d32, unsigned d33, int dw3,
    int mk3, int mke3, int mkp3, int mkl3, int dt3, int dma3,
    int fk, int fe, int fp, int fll) {
    int pe = (int)blockIdx.x * blockDim.x + threadIdx.x;
    l1_read_line_body(pe, lm0, lm1, grf0, grf1, t, l1bm, lbi, omr, lbf, bar0, bar1, op, has_addr, addr, mabdiff, wl, ndst, dm0, d00, d01, d02, d03, dw0, mk0, mke0, mkp0, mkl0, dt0, dma0, dm1, d10, d11, d12, d13, dw1, mk1, mke1, mkp1, mkl1, dt1, dma1, dm2, d20, d21, d22, d23, dw2, mk2, mke2, mkp2, mkl2, dt2, dma2, dm3, d30, d31, d32, d33, dw3, mk3, mke3, mkp3, mkl3, dt3, dma3, fk, fe, fp, fll);
}
#endif

// One PE-to-L1BM transfer. op 0 Mwrite, 1 Gather, 2 M4write, 3 Reduce
// (16x1), 4 Reduce4 (4x4). `has_addr` selects L1BM or the turnaround
// register $lbi as the destination; the turnaround is updated either way.
__device__ __forceinline__ void l1_write_line_body(
    int idx, int c_only, int part, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* t,
    unsigned* mauf, unsigned* aluf, unsigned* mreadf, unsigned* lbf, unsigned* omr,
    unsigned long long* l1bm, unsigned long long* lbi,
    unsigned* bar0, unsigned* bar1, int update_lbi,
    int op, int mab_sel, int mabdiff, int has_addr, unsigned addr, int dwl,
    int smem, unsigned s0, unsigned s1, unsigned s2, unsigned s3, int swl,
    int st, int sma, int two_src, int bits, int rrn, int round_it, int ext,
    int fk, int fe, int fp, int fll) {
    if (idx >= 256) return;
    int l1b = idx >> 2;
    int sub = idx & 3;
    int base_l1 = l1b * 8192;
    int lbi_base = l1b * 4 * 128;
    unsigned sb[4] = {s0, s1, s2, s3};
    bool upd = update_lbi != 0;
    int red_longs;
    if (round_it) {
        red_longs = (dwl == 4 || two_src || ext) ? 2 : 1;
    } else {
        red_longs = (dwl == 4 || ext) ? 2 : 1;
    }
    for (int c = 0; c < 4; ++c) {
        // c_only/part restrict the work to one cycle and one inner item (MAB,
        // MAB group or reduction group) when not negative, so items can run in
        // parallel: every item writes distinct L1BM and $lbi words.
        if (c_only >= 0 && c != c_only) continue;
        if (op == 0) {
            int pe = l1b * 64 + mab_sel * 4 + sub;
            unsigned bus[4];
            read_pe_bus(bus, smem, lm0, lm1, grf0, grf1, t, mauf, aluf, mreadf, lbf, pe, c, sb, swl, st, sma, bar0, bar1);
            if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
            unsigned long long v0 = bus_long(bus, 0);
            int step = (dwl == 4) ? 8 : 4;
            unsigned off = (unsigned)sub;
            if (has_addr) {
                l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off) % 8192)] = v0;
            }
            if (upd) lbi[lbi_base + c * 128 + (int)off] = v0;
            if (dwl == 4) {
                unsigned long long v1 = bus_long(bus, 1);
                if (has_addr) {
                    l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off + 4) % 8192)] = v1;
                }
                if (upd) lbi[lbi_base + c * 128 + (int)off + 64] = v1;
            }
        } else if (op == 1) {
            for (int m = 0; m < 16; ++m) {
                if (part >= 0 && m != part) continue;
                int pe = l1b * 64 + m * 4 + sub;
                unsigned bus[4];
                read_pe_bus(bus, smem, lm0, lm1, grf0, grf1, t, mauf, aluf, mreadf, lbf, pe, c, sb, swl, st, sma, bar0, bar1);
                if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
            if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
                unsigned long long v = bus_long(bus, 0);
                int dst_mab = (m + mabdiff) % 16;
                if (dst_mab < 0) dst_mab += 16;
                unsigned off = (unsigned)(dst_mab * 4 + sub);
                if (has_addr) {
                    l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * 64) + off) % 8192)] = v;
                }
                if (upd) lbi[lbi_base + c * 128 + m * 4 + sub] = v;
            }
        } else if (op == 2) {
            int step = (dwl == 4) ? 32 : 16;
            for (int mo = 0; mo < 4; ++mo) {
                if (part >= 0 && mo != part) continue;
                int mab = mo * 4 + mab_sel;
                int pe = l1b * 64 + mab * 4 + sub;
                unsigned bus[4];
                read_pe_bus(bus, smem, lm0, lm1, grf0, grf1, t, mauf, aluf, mreadf, lbf, pe, c, sb, swl, st, sma, bar0, bar1);
                if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
            if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
                unsigned long long v0 = bus_long(bus, 0);
                unsigned off0 = (dwl == 4) ? (unsigned)(mo * 8 + sub)
                                           : (unsigned)(mo * 4 + sub);
                if (has_addr) {
                    l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off0) % 8192)] = v0;
                }
                if (upd) lbi[lbi_base + c * 128 + (int)off0] = v0;
                if (dwl == 4) {
                    unsigned long long v1 = bus_long(bus, 1);
                    // The L1BM layout keeps the LSB long word next to the MSB one; the
                    // turnaround register keeps it in the second 64-long-word plane.
                    unsigned off1 = off0 + 4;
                    if (has_addr) {
                        l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off1) % 8192)] = v1;
                    }
                    if (upd) lbi[lbi_base + c * 128 + (int)(off0 + 64)] = v1;
                }
            }
        } else {
            int four = (op == 4);
            int groups = four ? 4 : 1;
            int n = four ? 4 : 16;
            int step;
            if (round_it) step = four ? 16 : 4;
            else if (ext) step = four ? 32 : 8;
            else if (dwl == 4) step = four ? 32 : 8;
            else step = four ? 16 : 4;
            for (int g = 0; g < groups; ++g) {
                if (part >= 0 && g != part) continue;
                unsigned long long v0[16];
                unsigned long long v1[16];
                for (int m = 0; m < n; ++m) {
                    int mab = four ? g * 4 + m : m;
                    int pe = l1b * 64 + mab * 4 + sub;
                    unsigned bus[4];
                    read_pe_bus(bus, smem, lm0, lm1, grf0, grf1, t, mauf, aluf, mreadf, lbf, pe, c, sb, swl, st, sma, bar0, bar1);
                if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
            if (fk != 0) flush_bus(bus, mask_flags_cycle(omr, pe, fk, fe, fp, c), fll);
                    v0[m] = bus_long(bus, 0);
                    v1[m] = bus_long(bus, 1);
                    if (ext) {
                        unsigned long long e[2];
                        extend_half_long(v0[m], e);
                        v0[m] = e[0];
                        v1[m] = e[1];
                    }
                }
                unsigned long long res[2] = {0, 0};
                int lanes = 64 / bits;
                unsigned long long mask = rrn_mask(bits);
                for (int k = 0; k < red_longs; ++k) {
                    unsigned long long r = 0;
                    for (int lane = 0; lane < lanes; ++lane) {
                        int sh = 64 - bits * (lane + 1);
                        unsigned long long lv[16];
                        for (int m = 0; m < n; ++m) {
                            unsigned long long lw = (k == 0) ? v0[m] : v1[m];
                            lv[m] = (lw >> sh) & mask;
                        }
                        unsigned long long rr;
                        if (four) {
                            rr = rrn_reduce_out(rrn, bits, round_it ? 16 : bits, lv, 4);
                        } else {
                            unsigned long long st[4];
                            for (int q = 0; q < 4; ++q) {
                                st[q] = rrn_reduce_out(rrn, bits, bits, lv + 4 * q, 4);
                            }
                            rr = rrn_reduce_out(rrn, bits, round_it ? 16 : bits, st, 4);
                        }
                        r |= (rr & mask) << sh;
                    }
                    res[k] = r;
                }
                unsigned off;
                if (round_it) {
                    off = (unsigned)((four ? g * 4 : 0) + sub);
                    unsigned long long v = pack_rounded(res[0], red_longs > 1 ? res[1] : 0);
                    if (has_addr) {
                        l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off) % 8192)] = v;
                    }
                    if (upd) lbi[lbi_base + c * 128 + (int)off] = v;
                } else {
                    // With `e` the CPU writes both reduced long words even to a
                    // one long word destination (blocks.rs ext branch).
                    if (dwl == 4 || ext) {
                        off = (unsigned)((four ? g * 8 : 0) + sub);
                        if (has_addr) {
                            l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off) % 8192)] = res[0];
                            l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off + 4) % 8192)] = res[1];
                        }
                        if (upd) lbi[lbi_base + c * 128 + (int)off] = res[0];
                        if (upd) lbi[lbi_base + c * 128 + (int)off + 64] = res[1];
                    } else {
                        off = (unsigned)((four ? g * 4 : 0) + sub);
                        if (has_addr) {
                            l1bm[base_l1 + (int)(((unsigned long long)addr + (unsigned long long)(c * step) + off) % 8192)] = res[0];
                        }
                        if (upd) lbi[lbi_base + c * 128 + (int)off] = res[0];
                    }
                }
            }
        }
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void l1_write_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* t,
    unsigned* mauf, unsigned* aluf, unsigned* mreadf, unsigned* lbf, unsigned* omr,
    unsigned long long* l1bm, unsigned long long* lbi,
    unsigned* bar0, unsigned* bar1, int update_lbi,
    int op, int mab_sel, int mabdiff, int has_addr, unsigned addr, int dwl,
    int smem, unsigned s0, unsigned s1, unsigned s2, unsigned s3, int swl,
    int st, int sma, int two_src, int bits, int rrn, int round_it, int ext,
    int fk, int fe, int fp, int fll, int cycles) {
    int idx = (int)blockIdx.x * blockDim.x + threadIdx.x;
    // cycles: the cycles to run (0xf for all; L1WriteLine::cycles).
    for (int c = 0; c < 4; ++c) {
        if (((cycles >> c) & 1) == 0) continue;
        l1_write_line_body(idx, c, -1, lm0, lm1, grf0, grf1, t, mauf, aluf, mreadf, lbf, omr, l1bm, lbi, bar0, bar1, update_lbi, op, mab_sel, mabdiff, has_addr, addr, dwl, smem, s0, s1, s2, s3, swl, st, sma, two_src, bits, rrn, round_it, ext, fk, fe, fp, fll);
    }
}
#endif

// L2BM reductions and internal multicast. op 0: l2bmr (Reduce), op 1: l2bmr2
// (Reduce2), op 2: l2bmi (Imcast). `mask`/`immode` are the L1B set.
__device__ __forceinline__ void l2_reduce_line_body(
    int idx, unsigned long long* l1bm, unsigned long long* l2bm,
    int op, unsigned a0, unsigned a1, int mask, int immode, int bits, int kind) {
    if (op == 0) {
        if (idx >= 8 * 4 * 16) return;
        int k = idx % 16;
        int c = (idx / 16) % 4;
        int l2 = idx / 64;
        unsigned long long vals[8];
        for (int b = 0; b < 8; ++b) {
            vals[b] = ((mask >> b) & 1)
                ? l1bm[(l2 * 8 + b) * 8192 + (a0 + c * 16 + k) % 8192]
                : rrn_unit_long(kind, bits);
        }
        l2bm[l2 * 32768 + (a1 + c * 16 + k) % 32768] =
            rrn_reduce_longs(kind, bits, vals, 8);
    } else if (op == 1) {
        if (idx >= 8 * 4 * 4 * 16) return;
        int k = idx % 16;
        int g = (idx / 16) % 4;
        int c = (idx / 64) % 4;
        int l2 = idx / 256;
        unsigned long long vals[2];
        for (int j = 0; j < 2; ++j) {
            vals[j] = l1bm[(l2 * 8 + 2 * g + j) * 8192 +
                           (a0 + c * 16 + k) % 8192];
        }
        l2bm[l2 * 32768 + (a1 + c * 64 + 16 * g + k) % 32768] =
            rrn_reduce_longs(kind, bits, vals, 2);
    } else {
        // One thread per destination L1B and word. The last source in the set
        // with the same immode group wins, matching the CPU's write order.
        if (idx >= 8 * 4 * 8 * 16) return;
        int k = idx % 16;
        int d = (idx / 16) % 8;
        int c = (idx / 128) % 4;
        int l2 = idx / 512;
        int src = -1;
        for (int s = 7; s >= 0; --s) {
            if (s == d || !((mask >> s) & 1)) continue;
            if ((s & immode) == (d & immode)) {
                src = s;
                break;
            }
        }
        if (src < 0) return;
        l1bm[(l2 * 8 + d) * 8192 + (a1 + c * 16 + k) % 8192] =
            l1bm[(l2 * 8 + src) * 8192 + (a0 + c * 16 + k) % 8192];
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void l2_reduce_line(
    unsigned long long* l1bm, unsigned long long* l2bm,
    int op, unsigned a0, unsigned a1, int mask, int immode, int bits, int kind, int cycles) {
    int idx = (int)blockIdx.x * blockDim.x + threadIdx.x;
    // cycles restricts an Imcast (op 2) to some cycles (L2RedLine::cycles).
    if (op == 2 && ((cycles >> ((idx / 128) % 4)) & 1) == 0) return;
    l2_reduce_line_body(idx, l1bm, l2bm, op, a0, a1, mask, immode, bits, kind);
}
#endif

// ---- matrix unit ------------------------------------------------------------------------

struct MatWriteLineDesc {
    unsigned prec;
    unsigned side;
    unsigned wl;
    unsigned addr;
    AluSrc src;
};

struct MatReadLineDesc {
    unsigned prec;
    unsigned side;
    unsigned addr;
    unsigned ndst;
    AluDstDesc dst[16];
    unsigned flush_kind;
    unsigned flush_entry;
    unsigned flush_pattern;
    unsigned flush_ll;
};

struct MatMauLineDesc {
    unsigned prec;
    unsigned side;
    unsigned kind;
    unsigned half;
    unsigned round;
    AluSrc x;
    AluSrc y;
    unsigned ndst;
    AluDstDesc dst[16];
    unsigned flush_kind;
    unsigned flush_entry;
    unsigned flush_pattern;
    unsigned flush_ll;
};

__device__ __forceinline__ bool same_fmt(Fmt a, Fmt b) {
    return a.exp_bits == b.exp_bits && a.man_bits == b.man_bits;
}

// Reads `n` raw elements of `f` from one operand, applying the `-`, `e` and
// `r` options exactly like `Machine::read_raw_elems` (no normalization).
__device__ __forceinline__ void mat_read_elems(
    const AluSrc& s, Fmt f, int n, int pe, int c,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf, unsigned* lbf,
    const unsigned* bar0, const unsigned* bar1, unsigned long long out[16],
    bool signed_zero = false) {
    unsigned bus[4];
    mau_read_bus(s, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                 bar0, bar1, bus);
    Fmt raw = f;
    if (s.ext) {
        if (mau_is_double(f)) raw = {8, 23, 18};
        else raw = {6, 9, -1};
    } else if (s.rnd) {
        if (mau_is_half(f)) raw = {8, 23, 18};
        else raw = {11, 52, 36};
    }
    unsigned long long v[16];
    mau_unpack(bus, (int)width(raw), n, v);
#pragma unroll
    for (int i = 0; i < n; ++i) {
        unsigned long long x;
        if (same_fmt(raw, f)) {
            x = v[i];
        } else if (s.rnd && mau_is_half(f)) {
            // The ALU `r` rule (machine.rs read_raw_elems).
            x = round_single_to_half_dev(v[i]);
        } else {
            Val dv = decode(raw, v[i]);
            // ?mwrite (machine.rs read_raw_elems): `e` keeps the sign of a zero.
            x = (signed_zero && s.ext && dv.kind == 0 && dv.neg) ? 1ULL << (width(f) - 1)
                                                                 : mau_encode(f, dv);
        }
        if (s.neg) x ^= 1ULL << (width(f) - 1);
        out[i] = x;
    }
}

// Packs `n` elements of `width` bits into the eight words of a physical row.
__device__ __forceinline__ void mat_pack_row(
    const unsigned long long* elems, int n, int width, unsigned out[8]) {
    for (int i = 0; i < 8; ++i) out[i] = 0;
    if (width == 64) {
        for (int j = 0; j < n && j < 4; ++j) {
            out[2 * j] = (unsigned)(elems[j] >> 32);
            out[2 * j + 1] = (unsigned)elems[j];
        }
        return;
    }
    int per_word = 32 / width;
    for (int j = 0; j < n && j < 8 * per_word; ++j) {
        int shift = 32 - width * (j % per_word + 1);
        // width is 32 for single/pseudo-single: 1u << 32 is undefined, and the
        // JIT's constant folding does not reproduce the hardware's result.
        unsigned emask = (width >= 32) ? 0xffffffffu : ((1u << width) - 1);
        out[j / per_word] |= ((unsigned)elems[j] & emask) << shift;
    }
}

// Exact block-float dot product (SDM 4.5), ported from `float::bf_dot`.
// The emulator's rounding of half products with extended factors (filled by the
// host from float::HMUL_EXT_ROUND when the module is loaded).
__device__ unsigned char hm_ext_round[33792];

__device__ __forceinline__ bool hm_ext_round_up(int shift, unsigned a, unsigned b) {
    unsigned key = (shift == 6)
        ? (((a & 63) << 7) | ((b & 63) << 1) | (((a * b) >> 6) & 1))
        : 8192 + (((a & 511) << 9) | (b & 511));
    return (hm_ext_round[key >> 3] >> (key & 7)) & 1;
}

__device__ __forceinline__ Val bf_dot_dev(
    Fmt f, int bf_m, const unsigned long long* a, const unsigned long long* b, int n,
    int* has_grid, int* grid, int* drop) {
    *has_grid = 0;
    *grid = 0;
    *drop = 0x7fffffff;
    unsigned long long emax = exp_max(f);
    int bias = (int)((1LL << (f.exp_bits - 1)) - 1);
    unsigned long long mm = man_mask(f);
    unsigned ca = 0;
    unsigned cb = 0;
#pragma unroll
    for (int i = 0; i < 16; ++i) {
        if (i >= n) break;
        unsigned ea = (unsigned)((a[i] >> f.man_bits) & emax);
        unsigned eb = (unsigned)((b[i] >> f.man_bits) & emax);
        if (ea > ca) ca = ea;
        if (eb > cb) cb = eb;
    }
    if (ca == 0 || cb == 0) return {0, false, 0, 0};
    if (ca == emax || cb == emax) return {1, false, 0, 0};
    // Half: the adder grid is 10 bits below the non-extended product grid
    // (float::bf_dot, measured with hmfma).
    int low = (f.mul_full_bits >= 0 && bf_m == (int)f.man_bits)
        ? (int)f.mul_full_bits + bf_m
        : (f.mul_full_bits < 0 && f.exp_bits == 6) ? 2 * bf_m + 10 : 2 * bf_m;
    *has_grid = 1;
    int ep = (int)ca + (int)cb - 2 * bias;
    *grid = ep + 2 - low;
    // float::bf_dot: the dot product is dropped when lead(c) - Ep >= 30 (h), 57 (d),
    // 28 (f) or 29 (g).
    if (f.exp_bits == 6) *drop = ep + 30;
    else if (f.exp_bits == 11) *drop = ep + 57;
    else *drop = ep + (bf_m == 18 ? 29 : 28);
    // Terms are kept at their element index (no compaction), so every array
    // index is a constant after unrolling and nothing goes to local memory.
    bool valid[16];
    bool negs[16];
    unsigned __int128 terms[16];
    int exps[16];
    int count = 0;
    int min_e = 0;
#pragma unroll
    for (int i = 0; i < 16; ++i) {
        valid[i] = false;
        negs[i] = false;
        terms[i] = 0;
        exps[i] = 0;
        if (i >= n) continue;
        // Double-precision mantissas need more than 32 bits.
        unsigned long long ma = (unsigned long long)((a[i] & mm) >> (f.man_bits - bf_m));
        unsigned long long mb = (unsigned long long)((b[i] & mm) >> (f.man_bits - bf_m));
        if (ma == 0 || mb == 0) continue;
        unsigned ea = (unsigned)((a[i] >> f.man_bits) & emax);
        unsigned eb = (unsigned)((b[i] >> f.man_bits) & emax);
        int ext = (ea == 0) + (eb == 0);
        // An extended element has exponent "common - 6", negative for common 1..5.
        int ea_i = (ea == 0) ? (int)ca - 6 : (int)ea;
        int eb_i = (eb == 0) ? (int)cb - 6 : (int)eb;
        unsigned __int128 p = (unsigned __int128)ma * (unsigned __int128)mb;
        // A half product with extended factors is shifted right by 6 (12) and
        // rounded with the emulator's measured rule before the sum
        // (float::ext_product_round_up, table in hm_ext_round).
        int ext_shift = 0;
        if (ext > 0 && f.exp_bits == 6 && bf_m == (int)f.man_bits) {
            ext_shift = 6 * ext;
            p = (p >> ext_shift) + (hm_ext_round_up(ext_shift, (unsigned)ma, (unsigned)mb) ? 1 : 0);
            if (p == 0) continue;
        }
        if (f.mul_full_bits >= 0 && bf_m == (int)f.man_bits) {
            int low_bits = (int)f.man_bits - (int)f.mul_full_bits;
            unsigned long long lm = (1ULL << low_bits) - 1;
            unsigned long long dropped = (ma & lm) * (mb & lm);
            if (dropped != 0) {
                p = p - (unsigned __int128)dropped +
                    (((unsigned __int128)1) << (2 * low_bits - 2));
            }
        }
        valid[i] = true;
        negs[i] = (((a[i] ^ b[i]) >> (width(f) - 1)) & 1) != 0;
        terms[i] = p;
        exps[i] = ea_i + eb_i - 2 * bias - 2 * (bf_m - 1) + ext_shift;
        if (count == 0 || exps[i] < min_e) min_e = exps[i];
        ++count;
    }
    if (count == 0) return {0, false, 0, 0};
    bool exact = true;
    __int128 total = 0;
#pragma unroll
    for (int i = 0; i < 16; ++i) {
        if (!valid[i]) continue;
        int sh = exps[i] - min_e;
        if (sh > 16 || lz128(terms[i]) < (unsigned)(sh + 4)) {
            exact = false;
            continue;
        }
        __int128 v = (__int128)(terms[i] << sh);
        total += negs[i] ? -v : v;
    }
    if (exact) {
        if (total == 0) return {0, false, 0, 0};
        bool neg = total < 0;
        unsigned __int128 sig = (unsigned __int128)(neg ? -total : total);
        return {2, neg, sig, min_e};
    }
    Val acc = {0, false, 0, 0};
#pragma unroll
    for (int i = 0; i < 16; ++i) {
        if (!valid[i]) continue;
        acc = add_exact(acc, {2, negs[i], terms[i], exps[i]});
    }
    return acc;
}

// float::mat_fma: align the y element to the matrix adder grid and round once.
__device__ __forceinline__ unsigned long long mat_fma_dev(
    Fmt out, Val dot, int has_grid, int grid, int drop, Val c) {
    if (has_grid && c.kind == 2 && c.exp + 127 - (int)lz128(c.sig) >= drop) dot = {0, false, 0, 0};
    Val cc = has_grid ? align_c(c, grid) : c;
    return mau_encode(out, add_exact(dot, cc));
}

// One matrix-register write (dmwrite/fmwrite/gmwrite/hmwrite). Each thread
// handles one MAB and one cycle. The source may be a PE memory, T or any
// forwarding register, with `-`, `e` and `r` options.
__device__ __forceinline__ void mat_write_line_body(
    int idx, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mats, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, const MatWriteLineDesc& d) {
    if (idx >= 4096) return;
    int mab = idx >> 2;
    int c = idx & 3;
    Fmt f = mau_fmt(d.prec);
    bool two_rows = d.prec == 3 && d.wl == 4;
    // A two-row write of halves rounded from singles (`hmwrite $llm0r $llx0`)
    // reads four per PE: row a gets them and row a + 1 gets zeros.
    bool two_rows_rounded = two_rows && d.src.rnd != 0;
    int per_pe;
    if (d.prec == 0) per_pe = 1;
    else if (d.prec == 3) per_pe = (two_rows && !two_rows_rounded) ? 8 : 4;
    else per_pe = 2;
    unsigned long long elems[32] = {0};
    for (int p = 0; p < 4; ++p) {
        unsigned long long e[16];
        mat_read_elems(d.src, f, per_pe, mab * 4 + p, c,
                       lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                       bar0, bar1, e, true);
        for (int i = 0; i < per_pe; ++i) elems[p * per_pe + i] = e[i];
    }
    int base = (mab * 2 + (int)d.side) * 16 * 8;
    if (d.prec == 0) {
        int row = (int)((d.addr + (unsigned)c) % 4u);
        int at = base + row * 4 * 8;
        for (int p = 0; p < 4; ++p) {
            mats[at + 2 * p] = (unsigned)(elems[p] >> 32);
            mats[at + 2 * p + 1] = (unsigned)elems[p];
        }
        return;
    }
    int rows = (d.prec == 3) ? 16 : 8;
    int step = (d.prec == 3) ? 1 : 2;
    int nrows = two_rows ? 2 : 1;
    for (int k = 0; k < nrows; ++k) {
        // The row of a two-row write is rounded down to even.
        int row = two_rows
            ? (int)((((d.addr & ~1u) + 2 * (unsigned)c) % 16u) + (unsigned)k)
            : (int)((d.addr + (unsigned)c) % (unsigned)rows);
        unsigned long long row_elems[16];
        if (two_rows_rounded) {
            for (int j = 0; j < 16; ++j) row_elems[j] = (k == 0) ? elems[j] : 0;
        } else if (two_rows) {
            for (int j = 0; j < 16; ++j) {
                row_elems[j] = elems[(j / 4) * 8 + k * 4 + j % 4];
            }
        } else {
            for (int j = 0; j < 16; ++j) row_elems[j] = elems[j];
        }
        unsigned words[8];
        mat_pack_row(row_elems, 16, (int)width(f), words);
        int at = base + row * step * 8;
        for (int j = 0; j < 8; ++j) mats[at + j] = words[j];
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void mat_write_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mats, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* bar0, unsigned* bar1, MatWriteLineDesc d) {
    int idx = (int)blockIdx.x * blockDim.x + threadIdx.x;
    mat_write_line_body(idx, lm0, lm1, grf0, grf1, mauf, aluf, mats, t, mreadf, lbf, bar0, bar1, d);
}
#endif

// One matrix-register read (dmread/fmread/gmread/hmread). Each thread handles
// one PE. Reads all four cycles first, then writes every destination with the
// shared mask/flush writer and updates mreadf.
__device__ __forceinline__ void mat_read_line_body(
    int pe, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mreadf, unsigned* lbf, unsigned* mask, unsigned* t, unsigned* mats,
    unsigned* bar0, unsigned* bar1, int update_forward, const MatReadLineDesc& d) {
    if (pe >= 4096) return;
    int mab = pe >> 2;
    int p = pe & 3;
    int base = (mab * 2 + (int)d.side) * 16 * 8;
    unsigned buses[4][4];
    for (int c = 0; c < 4; ++c) {
        for (int i = 0; i < 4; ++i) buses[c][i] = 0;
        if (d.prec == 0) {
            int col = (int)((d.addr + (unsigned)c) % 4u);
            int word = base + p * 4 * 8 + col * 2;
            buses[c][0] = mats[word];
            buses[c][1] = mats[word + 1];
        } else if (d.prec == 3) {
            int c0 = (int)((d.addr + 2 * (unsigned)c) % 16u);
            unsigned long long halves[8];
            for (int k = 0; k < 4; ++k) {
                int row = 4 * p + k;
                int w0 = mats[base + row * 8 + c0 / 2];
                int w1 = mats[base + row * 8 + (c0 + 1) / 2];
                halves[k] = (c0 % 2 == 0) ? (w0 >> 16) : (w0 & 0xffff);
                halves[4 + k] = ((c0 + 1) % 2 == 0) ? (w1 >> 16) : (w1 & 0xffff);
            }
            unsigned words[8];
            mat_pack_row(halves, 8, 16, words);
            for (int i = 0; i < 4; ++i) buses[c][i] = words[i];
        } else {
            int col = (int)((d.addr + (unsigned)c) % 8u);
            buses[c][0] = mats[base + (4 * p) * 8 + col];
            buses[c][1] = mats[base + (4 * p + 2) * 8 + col];
        }
    }
    for (int c = 0; c < 4; ++c) {
        unsigned bus[4];
        for (int i = 0; i < 4; ++i) bus[i] = buses[c][i];
        if (d.flush_kind != 0) {
            unsigned mf = mask_flags_dev(mask, pe, d.flush_kind, d.flush_entry, d.flush_pattern, c);
            alu_apply_flush(bus, mf, d.flush_ll != 0);
        }
#pragma unroll
        for (unsigned k = 0; k < 16; ++k) {
            if (k >= d.ndst) break;
            alu_write_dst(d.dst[k], pe, c, bus, 0, lm0, lm1, grf0, grf1,
                          mask, t, bar0, bar1);
        }
        if (update_forward) {
            for (int i = 0; i < 4; ++i) mreadf[PR16(pe, c * 4 + i)] = bus[i];
        }
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void mat_read_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mreadf, unsigned* lbf, unsigned* mask, unsigned* t, unsigned* mats,
    unsigned* bar0, unsigned* bar1, int update_forward, MatReadLineDesc d) {
    int pe = (int)blockIdx.x * blockDim.x + threadIdx.x;
    mat_read_line_body(pe, lm0, lm1, grf0, grf1, mreadf, lbf, mask, t, mats, bar0, bar1, update_forward, d);
}
#endif

__device__ __forceinline__ void mat_mau_fmts(
    const MatMauLineDesc& d, Fmt& fx, Fmt& fy, Fmt& fout, int& nx, int& ny, int& rows,
    int& bf_m) {
    fx = (d.prec == 0) ? Fmt{11, 52, 36} : (d.prec == 3) ? Fmt{6, 9, -1} : Fmt{8, 23, 18};
    fy = (d.prec == 0) ? Fmt{11, 52, 36} : Fmt{8, 23, 18};
    fout = (d.prec == 3) ? Fmt{8, 23, 18} : fx;
    if (d.round) {
        // machine.rs compute_mat: `r` rounds d to single and f, g, h to half.
        if (d.prec == 0) fout = {8, 23, 18};
        else fout = {6, 9, -1};
    }
    nx = (d.prec == 0) ? 1 : (d.prec == 3) ? 4 : (d.prec == 2) ? 2 : 1;
    ny = (d.prec == 0) ? 1 : (d.prec == 3) ? 4 : 2;
    rows = (d.prec == 0) ? 4 : (d.prec == 3) ? 16 : 8;
    bf_m = (d.prec == 0) ? 52 : (d.prec == 1) ? 23 : (d.prec == 2) ? 18 : 9;
}

// Reads the x elements (and y elements for fma) of one PE and cycle.
__device__ __forceinline__ void mat_mau_read(
    const MatMauLineDesc& d, int pe, int c, unsigned* lm0, unsigned* lm1, unsigned* grf0,
    unsigned* grf1, unsigned* mauf, unsigned* aluf, unsigned* t, unsigned* mreadf,
    unsigned* lbf, const unsigned* bar0, const unsigned* bar1,
    unsigned long long xo[4], unsigned long long yo[4]) {
    Fmt fx, fy, fout;
    int nx, ny, rows, bf_m;
    mat_mau_fmts(d, fx, fy, fout, nx, ny, rows, bf_m);
    unsigned long long e[16];
    mat_read_elems(d.x, fx, nx, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                   bar0, bar1, e);
    for (int i = 0; i < nx; ++i) xo[i] = e[i];
    if (d.kind == 0) {
        mat_read_elems(d.y, fy, ny, pe, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                       bar0, bar1, e);
        for (int i = 0; i < ny; ++i) yo[i] = e[i];
    }
}

// Row `i` of one MAB and cycle: the block-float dot product of the matrix row
// and the x vector (xc[p * nx + k]) plus y (yc[p * ny + k]), rounded once.
__device__ __forceinline__ unsigned long long mat_mau_row(
    const MatMauLineDesc& d, int mab, int i, const unsigned long long* xc,
    const unsigned long long* yc, const unsigned* mats) {
    Fmt fx, fy, fout;
    int nx, ny, rows, bf_m;
    mat_mau_fmts(d, fx, fy, fout, nx, ny, rows, bf_m);
    int base = (mab * 2 + (int)d.side) * 16 * 8;
    bool active = d.half == 0 || (d.half == 1 ? i < 2 : i >= 2);
    Val dot = {0, false, 0, 0};
    int has_grid = 0;
    int grid = 0;
    int drop = 0x7fffffff;
    if (active) {
        unsigned long long arow[16];
        unsigned long long xv[16];
        for (int j = 0; j < 4 * nx; ++j) xv[j] = xc[j];
        if (d.prec == 0) {
            for (int j = 0; j < 4; ++j) {
                int at = base + i * 4 * 8 + 2 * j;
                arow[j] = ((unsigned long long)mats[at] << 32) | mats[at + 1];
            }
        } else if (d.prec == 3) {
            for (int j = 0; j < 16; ++j) {
                unsigned w = mats[base + i * 8 + j / 2];
                arow[j] = (j % 2 == 0) ? (w >> 16) : (w & 0xffff);
            }
        } else if (d.prec == 1) {
            for (int j = 0; j < 4; ++j) {
                arow[j] = mats[base + i * 2 * 8 + 2 * j];
            }
        } else {
            for (int j = 0; j < 8; ++j) {
                arow[j] = mats[base + i * 2 * 8 + j];
            }
        }
        int cols = (d.prec == 0) ? 4 : (d.prec == 1) ? 4 : (d.prec == 2) ? 8 : 16;
        dot = bf_dot_dev(fx, bf_m, arow, xv, cols, &has_grid, &grid, &drop);
    }
    Val yval = {0, false, 0, 0};
    if (d.kind == 0) yval = decode(fy, yc[i]);
    return mat_fma_dev(fout, dot, has_grid, grid, drop, yval);
}

// Writes one PE and cycle of a matrix MAU result from the MAB's rows `outc`.
__device__ __forceinline__ void mat_mau_store(
    const MatMauLineDesc& d, int pe, int c, const unsigned long long* outc,
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1, unsigned* mauf,
    unsigned* mask, unsigned* t, unsigned* bar0, unsigned* bar1, int update_forward) {
    Fmt fx, fy, fout;
    int nx, ny, rows, bf_m;
    mat_mau_fmts(d, fx, fy, fout, nx, ny, rows, bf_m);
    int per_pe = rows / 4;
    int p = pe & 3;
    unsigned bus[4] = {0, 0, 0, 0};
    if (width(fout) == 64) {
        bus[0] = (unsigned)(outc[p] >> 32);
        bus[1] = (unsigned)outc[p];
    } else if (width(fout) == 16) {
        bus[0] = ((unsigned)outc[p * per_pe] << 16) | ((unsigned)outc[p * per_pe + 1] & 0xffff);
        if (per_pe >= 4) {
            bus[1] = ((unsigned)outc[p * per_pe + 2] << 16) | ((unsigned)outc[p * per_pe + 3] & 0xffff);
        }
    } else {
        for (int i = 0; i < per_pe && i < 4; ++i) bus[i] = (unsigned)outc[p * per_pe + i];
    }
    unsigned fl = mau_flags_dev(&outc[p * per_pe], per_pe, fout);
    unit_store(d, pe, c, bus, fl, lm0, lm1, grf0, grf1, mauf, mask, t, bar0, bar1,
               update_forward);
}

// One matrix MAU line. Each thread handles one MAB: reads all cycles' x and y
// first, computes every row as an exact block-float dot plus y, then writes.
__device__ __forceinline__ void mat_mau_line_body(
    int mab, unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* mats, unsigned* bar0, unsigned* bar1,
    int update_forward, const MatMauLineDesc& d) {
    if (mab >= 1024) return;
    Fmt fx, fy, fout;
    int nx, ny, rows, bf_m;
    mat_mau_fmts(d, fx, fy, fout, nx, ny, rows, bf_m);
    unsigned long long xv[4][16];
    unsigned long long yv[4][16];
    for (int c = 0; c < 4; ++c) {
        for (int p = 0; p < 4; ++p) {
            unsigned long long xo[4], yo[4];
            mat_mau_read(d, mab * 4 + p, c, lm0, lm1, grf0, grf1, mauf, aluf, t, mreadf, lbf,
                         bar0, bar1, xo, yo);
            for (int i = 0; i < nx; ++i) xv[c][p * nx + i] = xo[i];
            if (d.kind == 0) {
                for (int i = 0; i < ny; ++i) yv[c][p * ny + i] = yo[i];
            }
        }
    }
    for (int c = 0; c < 4; ++c) {
        unsigned long long out[16];
        for (int i = 0; i < rows; ++i) out[i] = mat_mau_row(d, mab, i, xv[c], yv[c], mats);
        for (int p = 0; p < 4; ++p) {
            mat_mau_store(d, mab * 4 + p, c, out, lm0, lm1, grf0, grf1, mauf, mask, t, bar0,
                          bar1, update_forward);
        }
    }
}

#ifndef MNCORE_JIT
extern "C" __global__ void mat_mau_line(
    unsigned* lm0, unsigned* lm1, unsigned* grf0, unsigned* grf1,
    unsigned* mauf, unsigned* aluf, unsigned* mask, unsigned* t,
    unsigned* mreadf, unsigned* lbf, unsigned* mats, unsigned* bar0, unsigned* bar1,
    int update_forward, MatMauLineDesc d) {
    int mab = (int)blockIdx.x * blockDim.x + threadIdx.x;
    mat_mau_line_body(mab, lm0, lm1, grf0, grf1, mauf, aluf, mask, t, mreadf, lbf, mats, bar0, bar1, update_forward, d);
}
#endif
