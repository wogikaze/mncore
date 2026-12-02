#!/usr/bin/env python3
"""Differential programs for the vector floating-point paths (ALU `r`, MAU vector FMA, L1BM
float reductions), recorded with the official emulator.

Usage: gen.py [--seeds S,...] [--emu DIR] [--out DIR] [--sim PATH] [FAMILY ...]

Each family and seed writes `<out>/<family>-<seed>.vsm` (random inputs with `d set`, the
instructions, `d get`) and `<out>/<family>-<seed>.dmp` (the official emulator's `d get` output,
reduced to the location and the raw values, which is what `emu::parse_dump` reads). simulator/core/tests/float_reference.rs replays the programs on the
simulator and compares every value. With --sim the script also runs the simulator binary
(`simulator/core/target/release/difftest_file`) and prints the number of differing values.

Families (mncore-fpga docs/divergences.md entries in brackets):
  alu_r    ALU `r` input rounding, single to half, in s and h instructions [3]
  mau_d    dvfma/dvmul/dvadd/dvpassa with u/d, `r`, `e`, negation [4, 6]
  mau_f    fvfma/... with `r` (half output, and its flags), `e` [4, 5, 6]
  mau_h    hvfma/... with `r` output, `r` inputs, `e` addend [6]
  l1bm     l1bmr/l1bmr4 fmax/fmin/fmaxr/fminr with and without `e` [14, 15]

The inputs concentrate on the boundaries of the rules: the addend exponent around the product
drop threshold and the adder grid, ties, powers of two with a product of the opposite sign,
zero and infinity with nonzero mantissas, underflow and overflow of the half rounding.
"""

import argparse
import os
import random
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))))
EMU = os.path.join(ROOT, "judge/judge-py/mncore2_emuenv")
if not os.path.exists(EMU):
    # A `git worktree` has no judge/ checkout; use the main checkout's.
    _common = subprocess.run(["git", "-C", ROOT, "rev-parse", "--git-common-dir"],
                             capture_output=True, text=True).stdout.strip()
    if _common:
        EMU = os.path.join(os.path.dirname(os.path.abspath(os.path.join(ROOT, _common))),
                           "judge/judge-py/mncore2_emuenv")
OUT = os.path.join(ROOT, "simulator/core/tests/float_reference")

FMT = {"d": (11, 52), "s": (8, 23), "h": (6, 9)}


def bias(f):
    return (1 << (FMT[f][0] - 1)) - 1


def width(f):
    e, m = FMT[f]
    return 1 + e + m


def pack(f, sign, field, man):
    e, m = FMT[f]
    return (sign << (e + m)) | (field << m) | man


def rand_man(rng, f):
    m = FMT[f][1]
    k = rng.randrange(8)
    if k == 0:
        return 0
    if k == 1:
        return (1 << m) - 1
    if k == 2:
        return rng.getrandbits(4) << (m - 4)  # few high bits
    if k == 3:
        return rng.getrandbits(6)  # only low bits
    return rng.getrandbits(m)


def rand_val(rng, f, unb=None):
    """A random value of format f, exponent `unb` (unbiased) if given."""
    e, m = FMT[f]
    k = rng.randrange(16)
    if unb is None:
        if k == 0:
            return rng.getrandbits(width(f))  # raw bits (zeros, infinities with mantissas)
        if k == 1:
            return pack(f, rng.getrandbits(1), 0, rand_man(rng, f))
        if k == 2:
            return pack(f, rng.getrandbits(1), (1 << e) - 1, rand_man(rng, f))
        span = min(bias(f) - 1, 40)
        unb = rng.randint(-span, span)
    field = unb + bias(f)
    if field <= 0:
        field = 0
    if field >= (1 << e) - 1:
        field = (1 << e) - 1
    return pack(f, rng.getrandbits(1), field, rand_man(rng, f))


def lead_exp(f, bits):
    e, m = FMT[f]
    field = (bits >> m) & ((1 << e) - 1)
    return field - bias(f)


# ---------------------------------------------------------------------------
# Program helpers

def dset(loc, words):
    return f"d set ${loc} {len(words)} " + "".join(f"{w:016x}" for w in words)


def longs_from_lanes(lanes, w):
    """Lanes of w bits (first lane in the MSB) to 64-bit long words."""
    per = 64 // w
    out = []
    for i in range(0, len(lanes), per):
        v = 0
        for j, x in enumerate(lanes[i:i + per]):
            v |= (x & ((1 << w) - 1)) << (64 - w * (j + 1))
        out.append(v)
    return out


PE = "n0c0b0m0p{}"


# ---------------------------------------------------------------------------
# ALU `r`: a single to half rounding of every input word

def alu_r_values(rng, n):
    vals = []
    for _ in range(n):
        k = rng.randrange(10)
        sign = rng.getrandbits(1)
        if k == 0:
            field = rng.choice([0, 255])
        elif k == 1:
            field = rng.randint(90, 97)  # underflow boundary of the half exponent
        elif k == 2:
            field = rng.randint(156, 160)  # overflow boundary
        else:
            field = rng.randint(0, 255)
        r = rng.randrange(6)
        if r == 0:
            man = (rng.getrandbits(9) << 14) | 0x2000  # tie
        elif r == 1:
            man = (rng.getrandbits(9) << 14) | 0x2000 | rng.getrandbits(13)
        elif r == 2:
            man = 0x7fffff - rng.getrandbits(14)  # carry into the exponent
        else:
            man = rng.getrandbits(23)
        vals.append((sign << 31) | (field << 23) | man)
    return vals


def family_alu_r(rng):
    ops = ["spassa {x}r $lln{o}v", "hpassa {x}r $lln{o}v", "sadd {x}r {y} $lln{o}v",
           "sadd {x} {y}r $lln{o}v", "hmax {x}r {y}r $lln{o}v", "hmin {x}r {y} $lln{o}v",
           "slsr {x}r {y} $lln{o}v", "hfloor {x}r $lln{o}v", "sxor {x}r {y}r $lln{o}v"]
    lines = [dset(f"lr0{PE.format(0)}", longs_from_lanes(alu_r_values(rng, 512), 32)),
             dset(f"ls0{PE.format(0)}", longs_from_lanes(alu_r_values(rng, 512), 32))]
    body = []
    for i in range(32):
        op = ops[i % len(ops)]
        a = 16 * i  # word address: 4 cycles of two long words
        body.append(op.format(x=f"$llr{a}v", y=f"$lls{a}v", o=a))
    return lines, body, [f"d get $ln0{PE.format(0)} 256"]


# ---------------------------------------------------------------------------
# MAU vector FMA

# prec: (format of a and b, format of c, lanes, output format, output format with r)
MAU = {
    "d": ("d", "d", 1, "d", "s"),
    "f": ("s", "s", 2, "s", "h"),
    "h": ("h", "s", 4, "s", "h"),
}
DROP_T = {"d": 55, "s": 26, "h": 26}
GRID_K = {"d": 88, "s": 41, "h": 28}


def lower(f):
    return {"d": "s", "s": "h"}[f]


def mau_lane(rng, prec, ext, kind, rnd):
    """Raw a, b, c of one lane in their storage formats (after `e` / `r`)."""
    fa, fc, _, _, _ = MAU[prec]
    sa = lower(fa) if ext[0] else ("s" if (prec == "h" and ext[0] is None) else fa)
    sb = lower(fa) if ext[1] else ("s" if (prec == "h" and ext[1] is None) else fa)
    sc = lower(fc) if ext[2] else fc
    style = 6 if rnd and rng.random() < 0.4 else rng.randrange(6)
    if style == 0:
        return rand_val(rng, sa), rand_val(rng, sb), rand_val(rng, sc)
    ea = rng.randint(-20, 20)
    eb = rng.randint(-20, 20)
    a = rand_val(rng, sa, ea)
    b = rand_val(rng, sb, eb)
    if kind == "add":
        eb = 0
    ep = lead_exp(sa, a) + (lead_exp(sb, b) if kind != "add" else 0)
    t, k = DROP_T[fa], GRID_K[fa]
    if style == 1 or (style == 6 and rng.random() < 0.5):
        d = rng.randint(t - 3, t + 2)  # around the product drop threshold
    elif style == 2 or style == 6:
        d = rng.randint(-k - 4, -k + 6)  # around the adder grid
    elif style == 3:
        d = rng.randint(-k, t + 2)
    else:
        d = rng.randint(-8, 8)
    c = rand_val(rng, sc, ep + d)
    e, m = FMT[sc]
    if style == 4 and rng.random() < 0.5:
        c &= ~((1 << m) - 1)  # a power of two
    if style == 6 and sc == fc:
        # c exactly on a tie of the rounded output, so any product that is not dropped decides
        # the rounding
        mo = FMT[MAU[prec][4]][1]
        tie = 1 << (m - mo - 1)
        c = (c & ~((tie << 1) - 1)) | tie
    return a, b, c


def family_mau(rng, prec):
    fa, fc, lanes, fo, fr = MAU[prec]
    kinds = ["fma", "mul", "add", "passa"]
    n_instr = 32
    pes = 4 if prec == "d" else 1
    mem = {p: {"r": [], "s": [], "m": []} for p in range(pes)}
    body = []
    for i in range(n_instr):
        kind = kinds[i % 4] if i % 8 < 4 else rng.choice(["fma", "fma", "mul", "add"])
        rnd = rng.random() < 0.5
        side = rng.choice(["u", "d"]) if prec == "d" and kind in ("fma", "mul") else ""
        uses = {"fma": (1, 1, 1), "mul": (1, 1, 0), "add": (1, 0, 1), "passa": (1, 0, 0)}[kind]
        # ext per operand: True = `e`, None = `r` (half a/b only), False = none
        ext = []
        for j in range(3):
            if not uses[j]:
                ext.append(False)
            elif prec == "h" and j < 2:
                ext.append(None if rng.random() < 0.3 else False)
            else:
                ext.append(rng.random() < 0.35)
        neg = [rng.random() < 0.3 for _ in range(3)]
        base = 16 * i  # word address: 4 cycles of two long words
        for p in range(pes):
            cols = {"r": [], "s": [], "m": []}
            for c in range(4):
                abc = [mau_lane(rng, prec, ext, kind, rnd) for _ in range(lanes)]
                for j, key in enumerate("rsm"):
                    stor = [x[j] for x in abc]
                    f = [fa, fa, fc][j]
                    if ext[j] is True:
                        f = lower(f)
                    elif ext[j] is None:
                        f = "s"
                    words = longs_from_lanes(stor, width(f))
                    words += [rng.getrandbits(64) for _ in range(2 - len(words))]
                    cols[key] += words
            for key in "rsm":
                mem[p][key] += cols[key]

        def opnd(key, j):
            sfx = "e" if ext[j] is True else ("r" if ext[j] is None else "")
            return ("-" if neg[j] else "") + f"$ll{key}{base}v{sfx}"

        srcs = [opnd("r", 0)]
        if uses[1]:
            srcs.append(opnd("s", 1))
        if uses[2]:
            srcs.append(opnd("m", 2))
        name = f"{prec}v{kind}{side}{'r' if rnd else ''}"
        flags = f" $omr{i + 1}" if i < 15 else ""
        body.append(f"{name} {' '.join(srcs)} $lln{base}v{flags}")
    lines = []
    for p in range(pes):
        for key in "rsm":
            lines.append(dset(f"l{key}0{PE.format(p)}", mem[p][key]))
    gets = []
    for p in range(pes):
        gets.append(f"d get $ln0{PE.format(p)} {8 * n_instr}")
        for i in range(15):
            gets.append(f"d get $omr{i + 1}{PE.format(p)} 1")
    return lines, body, gets


# ---------------------------------------------------------------------------
# L1BM float reductions

def family_l1bm(rng):
    # Every PE of MAB 0..15 of L1B n0c0b0 gets random half / single values in LM0; l1bmr
    # reduces the 16 MABs (4 elements of 4 PEs ...) and l1bmr4 the 4 MABs of a group.
    lines = []
    same = None
    for m in range(16):
        for p in range(4):
            if p == 3 and same is not None:
                # PE 3 holds the same values in every MAB, so max and min print the extension
                # (or the rounding) of each value itself.
                lines.append(dset(f"lm0n0c0b0m{m}p{p}", same))
                continue
            vals = []
            for _ in range(64):
                k = rng.randrange(5)
                if k == 0:
                    vals.append(rng.getrandbits(32))
                elif k == 1 or p == 3:
                    # halves with exponent 0 or 63 and nonzero mantissas
                    h = lambda: pack("h", rng.getrandbits(1), rng.choice([0, 63, rng.randint(1, 62)]), rng.getrandbits(9))
                    vals.append((h() << 16) | h())
                else:
                    vals.append(rand_val(rng, "s"))
            lines.append(dset(f"lm0n0c0b0m{m}p{p}", longs_from_lanes(vals, 32)))
            if p == 3:
                same = longs_from_lanes(vals, 32)
    body = []
    # (opcode, source suffix, destination long words)
    ops = []
    for red in ("l1bmr", "l1bmr4"):
        for mm in ("max", "min"):
            ops += [(f"{red}f{mm}", "", "lb"), (f"{red}f{mm}", "e", "llb"),
                    (f"{red}f{mm}r", "", "lb"), (f"{red}f{mm}r", "e", "lb"),
                    (f"{red}h{mm}", "", "lb")]
        ops += [(f"{red}ffadd", "e", "llb"), (f"{red}hfadd", "", "lb")]
    for j, (op, sfx, dst) in enumerate(ops):
        # `r` without `e` reduces 4 singles (two long words) to 4 halves (one long word)
        src = "$llm" if sfx == "" and op.endswith("r") else "$lm"
        body.append(f"{op} {src}{16 * (j % 4)}v{sfx} ${dst}{64 * j}")
    gets = [f"d get $lb0n0c0b0 {64 * len(ops)}"]
    return lines, body, gets


FAMILIES = {
    "alu_r": family_alu_r,
    "mau_d": lambda rng: family_mau(rng, "d"),
    "mau_f": lambda rng: family_mau(rng, "f"),
    "mau_h": lambda rng: family_mau(rng, "h"),
    "l1bm": family_l1bm,
}


# Seeds of the programs recorded in simulator/core/tests/float_reference.
SEEDS = {"alu_r": [1, 2, 3], "mau_d": [1, 2], "mau_f": [1, 2, 3], "mau_h": [1, 2, 3], "l1bm": [1]}


def run_official(vsm, emu):
    with tempfile.TemporaryDirectory() as d:
        p = os.path.join(d, "in.vsm")
        with open(p, "w") as fh:
            fh.write(vsm)
        asm = subprocess.run([os.path.join(emu, "assemble3"), p], capture_output=True, text=True)
        if asm.returncode != 0:
            raise RuntimeError("assemble3: " + asm.stderr[-2000:])
        ap = os.path.join(d, "in.asm")
        with open(ap, "w") as fh:
            fh.write(asm.stdout)
        dp = os.path.join(d, "out.dmp")
        r = subprocess.run([os.path.join(emu, "gpfn3_package_main"), "--offchip-memory-init", "zero",
                            "-i", ap, "-d", dp], capture_output=True, text=True)
        if r.returncode != 0:
            raise RuntimeError("emulator: " + r.stderr[-2000:])
        with open(dp) as fh:
            return fh.read()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("families", nargs="*", default=list(FAMILIES))
    ap.add_argument("--seeds", default=None,
                    help="comma-separated seeds (default: the recorded ones, SEEDS)")
    ap.add_argument("--emu", default=os.environ.get("MNCORE_EMU_DIR", EMU))
    ap.add_argument("--out", default=OUT)
    ap.add_argument("--sim", help="difftest_file binary to compare with")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    for name, seed in [(n, sd) for n in a.families
                       for sd in (map(int, a.seeds.split(",")) if a.seeds else SEEDS[n])]:
        rng = random.Random(f"{name}-{seed}")
        lines, body, gets = FAMILIES[name](rng)
        vsm = "\n".join(lines + body + ["nop/8"] + gets) + "\n"
        dump = run_official(vsm, a.emu)
        vp = os.path.join(a.out, f"{name}-{seed}.vsm")
        with open(vp, "w") as fh:
            fh.write(vsm)
        with open(os.path.join(a.out, f"{name}-{seed}.dmp"), "w") as fh:
            # Keep the location and the raw values of each line (`v:0x...` or `Mask{...}`),
            # which is what emu::parse_dump reads.
            for line in dump.splitlines():
                if not line.startswith("DEBUG-"):
                    continue
                line = line.split(" #", 1)[0]
                loc, rest = line.split(":", 1)
                if "v:0x" in rest:
                    rest = "".join("v:0x" + v.split(")")[0].split(",")[0].split("}")[0]
                                   for v in rest.split("v:0x")[1:])
                fh.write(f"{loc}:{rest}\n")
        msg = f"{name}-{seed}: {len(body)} instructions"
        if a.sim:
            env = dict(os.environ, MNCORE_EMU_DIR=a.emu)
            r = subprocess.run([a.sim, vp], capture_output=True, text=True, env=env)
            msg += ": " + (r.stdout.strip().splitlines() or ["?"])[-1]
        print(msg)


if __name__ == "__main__":
    sys.exit(main())
