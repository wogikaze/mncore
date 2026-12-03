#!/bin/sh
# Runs every reproducer in repro/ on the official emulator and the simulator and prints
# one line per file: the mismatch count from difftest_file, or the first error line.
# Build first: (cd simulator/core && cargo build --release --bin difftest_file)
here=$(cd "$(dirname "$0")" && pwd)
bin="$here/../../target/release/difftest_file"
for f in "$here"/repro/*.vsm; do
  name=$(basename "$f" .vsm)
  out=$("$bin" "$f" 2>&1)
  last=$(printf '%s\n' "$out" | grep -E 'values, [0-9]+ mismatches' | tail -1)
  if [ -z "$last" ]; then
    last="error: $(printf '%s\n' "$out" | grep -iE 'error|panicked|failed|unsupported' | head -1 | cut -c1-100)"
  fi
  printf '%-30s %s\n' "$name" "$last"
done
