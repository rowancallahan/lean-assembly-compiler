#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# byte_faults.sh OUT WORK: after code/sand86.sh OUT ..: a wrong byte for an instruction, one at a time, in a copy of OUT/sand86; WORK must not exist.
# The proofs on the short processor cannot notice it: they never look at bytes. `checked` in SandBytes.lean must: it compares each instruction of the base with the bytes that Kraken reads as this instruction.
set -euo pipefail
O=$(cd "$1/sand86" && pwd); [ ! -e "$2" ]; mkdir -p "$2"; W=$(cd "$2" && pwd); G=$(cd "$(dirname "$0")/../../nano/Testing/trialexport" && pwd)
export MORE=$G/join/x86/.lake/build/lib/lean:$G/../../../deps/kraken/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
plant() { # name, old, new: in the bytes of BaseCode.lean
  rm -rf "${W:?}/tree"; cp -a "$O" "$W/tree"; python3 - "$W/tree/BaseCode.lean" "$2" "$3" <<'P'
import sys
p, a, b = sys.argv[1:]; s = open(p).read(); assert s.count(a) == 1, (a, s.count(a)); open(p, "w").write(s.replace(a, b))
P
  if make -s -C "$W/tree" -j2 SandBytes.olean > "$W/log" 2>&1; then echo "BAD  NOT NOTICED: $1"; exit 1; fi
  grep -q '^FAIL SandBytes$' "$W/log" || { echo "BAD  another file broke: $1"; tail -5 "$W/log"; exit 1; }
  echo "ok   noticed: $1   SandBytes"
}
plant "shr is written as sar" '.shr d n => [rex 1 0 d, 0xC1, (0xE8 + d % 8).toUInt8, n.toUInt8]' '.shr d n => [rex 1 0 d, 0xC1, (0xF8 + d % 8).toUInt8, n.toUInt8]'
rm -rf "${W:?}/tree"
