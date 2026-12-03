#!/bin/sh
# Records the official emulator's debug dump of every reproducer as repro/<name>.dmp.
# simulator/core/tests/sdm_audit.rs replays the reproducers on the simulator against these dumps.
# Reproducers the emulator rejects get no dump.
here=$(cd "$(dirname "$0")" && pwd)
E=${MNCORE_EMU_DIR:-$here/../../../../judge/judge-py/mncore2_emuenv}
tmp=$(mktemp -d)
for f in "$here"/repro/*.vsm; do
  name=$(basename "$f" .vsm)
  rm -f "$here/repro/$name.dmp"
  "$E/assemble3" --instruction-mode flat "$f" > "$tmp/all.asm" 2>/dev/null || { echo "$name: assembler error"; continue; }
  grep -E '^(j|m|d|r )' "$tmp/all.asm" > "$tmp/in.asm"
  if "$E/gpfn3_package_main" --offchip-memory-init zero -i "$tmp/in.asm" -d "$tmp/out.dmp" > /dev/null 2>&1; then
    cp "$tmp/out.dmp" "$here/repro/$name.dmp"
  else
    echo "$name: emulator error"
  fi
done
rm -rf "$tmp"
