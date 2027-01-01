#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
# decide.sh PROGRAM.lean OUT.a64 WORKDIR : nano's AArch64 code for PROGRAM. The two steps of the proved
# ARM route (compileNano = Gen, then e64), both run under nanorun: B2.bin is the compiler, and e64
# (Nano/Codegen/JArm.lean) is compiled by it. No Lean is needed.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$H/../..; V=$R/Testing/nano/v2self; W=$3
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
python3 -I - "$R/Nano/Codegen/JArm.lean" "$W/jarm.lean" <<'PY'
import re, sys
t = re.sub(r"/-.*?-/", "", open(sys.argv[1]).read(), flags=re.S)
t = "\n".join(l.split("--")[0].rstrip() for l in t.split("\n")
              if not l.startswith(("import", "namespace", "end C", "set_option", "attribute [")))
assert "def e45 " in t
open(sys.argv[2], "w").write(re.sub(r"\n\n+", "\n\n", t) + "\ndef m (x : List UInt8) : List UInt8 := e45 x\n")
PY
sed '/^import/d' "$1" > "$W/program.lean"
"$W/nanorun" "$V/B2.bin" "$W/jarm.lean" "$W/jarm.rv" 2> "$W/log1"
"$W/nanorun" "$V/B2.bin" "$W/program.lean" "$W/program.rv" 1024 2> "$W/log2"
"$W/nanorun" "$W/jarm.rv" "$W/program.rv" "$2" 2> "$W/log3"
test -s "$2" || { echo "decide.sh: nano rejected $1" >&2; cat "$W"/log*; exit 1; }
