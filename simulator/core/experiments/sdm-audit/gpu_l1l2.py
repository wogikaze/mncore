#!/usr/bin/env python3
"""Writes gpu_l1l2.vsm: the L1BM/L2BM behaviors fixed after the SDM audit, as one program for
`gpu_run_program --engine lines|program|jit` (CPU Sim vs GPU, whole final state).

Random DRAM data reaches the PEs through L2BM and L1BM, then the program runs the L1BM
reductions with e/r on fadd/max/min (16x1 and 4x4, `$lb`/`$llb`/`$lbi`/`$llbi`), `$lbi` as an
L2BM operand, runs of consecutive `l2bmdars`, and `l2bmdarw; l2bmdars` in one step.

Usage: gpu_l1l2.py > gpu_l1l2.vsm
"""
import random

rnd = random.Random(20261203)
out = []
for g in range(4):
    data = ''.join('%016X' % rnd.getrandbits(64) for _ in range(1024))
    out.append('r %d 000000000 400 %s' % (g, data))
out.append('mvp/n1024 $d0 $lc0@.0')
out.append('mvp/n1024 $d0 $lc1024@.1')
out.append('nop/2')
# L2BM -> every L1BM (512 long words), then L1BM -> PE LM words 0..15.
for k in range(8):
    out.append('l2bmb $lc%d $lb%d' % (64 * k, 64 * k))
out.append('nop/2')
out.append('l1bmd $lb0 $ln0v')
out.append('l1bmd $lb256 $ln8v')
out.append('l1bmd $lb128 $lm0v')
out.append('l1bmd $lb384 $lm8v')
out.append('nop/2')

addr = 1024
for red in ['l1bmr', 'l1bmr4']:
    for rrn in ['ffadd', 'fmax', 'fmin']:
        for r in ['', 'r']:
            for e in ['', 'e']:
                for dst in ['$lb', '$llb']:
                    for src in ['$ln0v', '$lln0v']:
                        per_cycle = (4 if dst == '$lb' else 8) * (4 if red == 'l1bmr4' else 1)
                        out.append('%s%s%s %s%s %s%d' % (red, rrn, r, src, e, dst, addr))
                        addr += 4 * per_cycle
assert addr <= 8192, addr
for red in ['l1bmr', 'l1bmr4']:
    out.append('%sfmax $lm0ve $lbi' % red)
    out.append('l1bmm4 $lbi $ln16v' if red == 'l1bmr4' else 'l1bmm $lbi $ln16v')
    out.append('%sfminr $llm0ve $llbi' % red)
    out.append('%s $llbi $t' % ('l1bmm4' if red == 'l1bmr4' else 'l1bmm'))
    out.append('%sffadd $lln0ve $lbi' % red)
    out.append('%s $lbi $ln24v' % ('l1bmm4' if red == 'l1bmr4' else 'l1bmm'))
out.append('nop/2')

# $lbi as an L2BM operand is L1BM address 0.
for line in ['l2bm@3 $lbi $lc4096', 'l2bmrffadd $lbi $lc4160', 'l2bmb $lc64 $lbi']:
    out.append(line)
    out.append('nop/8')

# Runs of consecutive l2bmdars and l2bmdarw in the same step.
out.append('l2bmdars $lc0@.0 $dar16')
out.append('l2bmdars $lc256@.1 $dar40')
out += ['l2bmdarw'] * 4
out.append('l2bmdars $lc512@.1 $dar100')
out.append('l2bmdars $lc768@.0 $dar120')
out.append('l2bmdars $lc1024@.0 $dar140')
out += ['l2bmdarw'] * 4
out.append('l2bmdars $lc1280@.1 $dar200')
out.append('nop')
out.append('l2bmdars $lc0@.1 $dar220')
out += ['l2bmdarw'] * 4
out.append('l2bmdars $lc256@.0 $dar300')
out.append('mvp/n64 $d2048@0 $lc6144@0.0')
out.append('l2bmdars $lc512@.1 $dar320')
out += ['l2bmdarw'] * 4
out.append('l2bmdarw; l2bmdars $lc768@.1 $dar500')
out.append('l2bmdars $lc1024@.0 $dar520; l2bmdarw')
out.append('l2bmdarw; l2bmdars $lc1536@.0 $dar540')
out += ['l2bmdarw'] * 4
out.append('nop')
out.append('l2bmdarw; l2bmdars $lc1792@.1 $dar600')
out.append('nop/2')
print('\n'.join(out))
