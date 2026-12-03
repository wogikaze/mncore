#!/usr/bin/env bash
# Runs the fixed MAU and ALU reproducers of the SDM audit (experiments/sdm-audit/repro) on the
# GPU with every engine and compares the whole final state with the CPU Sim, which
# tests/sdm_audit.rs checks against the official emulator's dumps.
#
#   ./scripts/gpu-sdm-audit.sh [lines|program|jit ...]   # default: all three engines
#
# The reproducers are the `mau-*` and `alu-*` names of FIXED in tests/sdm_audit.rs. Those on
# which the emulator fails must not lower to the GPU (gpu_run_program prints `not lowered`).
set -uo pipefail

cd "$(dirname "$0")/.."
repro=experiments/sdm-audit/repro
engines=("$@")
[ ${#engines[@]} -eq 0 ] && engines=(lines program jit)

mapfile -t fixed < <(sed -n '/^const FIXED/,/^];/p' tests/sdm_audit.rs | grep -oE '"(mau|alu)-[^"]+"' | tr -d '"')
rejected=(mau-gm-input-e-error)
[ ${#fixed[@]} -gt 0 ] || { echo "no reproducers found in tests/sdm_audit.rs" >&2; exit 2; }

cargo build --release --offline --bin gpu_run_program >&2 || exit 2

fail=0
for engine in "${engines[@]}"; do
    echo "=== $engine"
    paths=()
    for name in "${fixed[@]}" "${rejected[@]}"; do paths+=("$repro/$name.vsm"); done
    # One process per engine, so that the kernels compile once. It prints `== <path>` and then
    # the comparison of each program.
    out=$(./target/release/gpu_run_program --engine "$engine" "${paths[@]}" 2> /dev/null)
    if [ $? -eq 2 ]; then
        echo "FAIL: no GPU"
        exit 2
    fi
    result() {
        printf '%s\n' "$out" | awk -v p="$repro/$1.vsm" '$0 == "== " p { on = 1; next } /^== / { on = 0 } on && /mismatches|not lowered/ { print; exit }'
    }
    for name in "${fixed[@]}"; do
        r=$(result "$name")
        printf '%-30s %s\n' "$name" "${r:-no result}"
        case "$r" in *" 0 mismatches"*) ;; *) fail=1 ;; esac
    done
    for name in "${rejected[@]}"; do
        r=$(result "$name")
        printf '%-30s %s\n' "$name" "${r:-no result}"
        case "$r" in "not lowered"*) ;; *) fail=1 ;; esac
    done
done
if [ "$fail" = 0 ]; then
    echo "PASS: the GPU matches the CPU on every fixed audit reproducer"
else
    echo "FAIL"
fi
exit "$fail"
