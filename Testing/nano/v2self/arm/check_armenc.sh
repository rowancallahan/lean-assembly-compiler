#!/usr/bin/env bash
# ArmEnc (Nano/Run/ArmEnc.lean, lake-built) = rv2arm's oracle, word for word: #guards on
# B2's instructions (every distinct J instruction of B2, the examples and synth_rv.py, plus the extra forms of gen_check.py),
# with ArmBlock.blockJ replaced by ArmEnc.blockJ.  Needs:
# riscv64-linux-gnu-gcc, qemu-riscv64(-static), python3.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../../../.." && pwd); V=$D/..; T=$(mktemp -d)
cd "$R"
# RUNNER=qemu (default) or RUNNER=nanorun (C emulator, when there is no qemu user mode)
if [ "${RUNNER:-qemu}" = nanorun ]; then
  cc -O2 "$V/run/nanorun.c" -o "$T/nanorun"
  run() { "$T/nanorun" "$V/B2.bin" "$1" "$2" 2> /dev/null; }
else
  QRV=${QRV:-$(command -v qemu-riscv64-static || command -v qemu-riscv64 || true)}
  [ -n "$QRV" ] || { echo "check_armenc: no qemu-riscv64(-static); install it or set RUNNER=nanorun" >&2; exit 1; }
  riscv64-linux-gnu-gcc -O2 -static "$V/run/shim/shim_rv.c" -o "$T/shim_rv"
  run() { "$QRV" "$T/shim_rv" "$V/B2.bin" < "$1" > "$2" 2> /dev/null; }
fi
for e in "$V"/examples/*.lean; do                      # the examples' code, compiled by B2
  grep -v '^--' "$e" > "$T/e.src"; run "$T/e.src" "$T/$(basename "$e" .lean).rv"
  [ -s "$T/$(basename "$e" .lean).rv" ] || { echo "check_armenc: B2 does not compile $e" >&2; exit 1; }
done
python3 "$D/synth_rv.py" > "$T/synth.rv"
python3 "$D/gen_check.py" "$V/B2.bin" "$D/rv2arm_rv.bin" "$T"/*.rv \
  | sed 's/^import Testing.nano.v2self.arm.ArmBlock$/import Nano.Run.ArmEnc/; s/^open ArmBlock CallProbe$/open ArmEnc CallProbe/' \
  > "$T/ArmEncCheck.lean"
n=$(head -1 "$T/ArmEncCheck.lean" | grep -o '[0-9]* distinct' | cut -d' ' -f1)   # 19,268 with B2 of 8c5ecf9b; the samples come from B2 and the examples
[ "$n" -ge 10000 ] || { echo "check_armenc: only $n distinct instructions: the test covers little" >&2; exit 1; }
lake build Nano.Run.ArmEnc > "$T/build.log" 2>&1 || { tail -20 "$T/build.log" >&2; exit 1; }      # nothing else builds it in a clean checkout
lake env lean "$T/ArmEncCheck.lean"
echo "OK $(head -1 "$T/ArmEncCheck.lean" | grep -o '[0-9]* distinct') J instructions: ArmEnc.blockJ = rv2arm oracle"
