#!/usr/bin/env bash
# self_x_pad.sh [WORKDIR] [N=60]: DEF CAP regression on a real program: self_X (C + the x86-64 translator) with N extra tiny defs, each
# calling the one before, compiles with B2 and passes its own native x86-64 fixpoint (the self_X step of native_x86/test_jx86.sh).
set -euo pipefail
V=$(cd "$(dirname "$0")/.." && pwd); W=${1:-$(mktemp -d)}; N=${2:-60}; mkdir -p "$W"
[ "$(uname -m)" = x86_64 ] || { echo "self_x_pad.sh: needs an x86-64 Linux host"; exit 77; }
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"; cc -O2 "$V/run/shim/shim_x86.c" -o "$W/shim_x86"
python3 "$V/native_x86/build_jx86.py"
python3 - "$V/native_x86/self_X_input.txt" "$W/pad.txt" "$N" <<'PY'
import sys
s, n = open(sys.argv[1]).read(), int(sys.argv[3]); i = s.index("def m (x : List UInt8)")
pad = "def zz0 (a : UInt64) : UInt64 := a\n\n" + "".join(f"def zz{k} (a : UInt64) : UInt64 := zz{k-1} a + {k}\n\n" for k in range(1, n))
s = s[:i] + pad + s[i:]; open(sys.argv[2], "w").write(s)
print("self_X padded:", sum(l.startswith("def ") for l in s.split("\n")), "defs,", len(s), "bytes")
PY
"$W/nanorun" "$V/B2.bin" "$V/native_x86/jx86_input.txt" "$W/jx86_rv.bin" 2> /dev/null
"$W/nanorun" "$V/B2.bin" "$W/pad.txt" "$W/P_rv.bin" 2> /dev/null; [ -s "$W/P_rv.bin" ] || { echo "FAIL: B2 rejects padded self_X"; exit 1; }
"$W/nanorun" "$W/jx86_rv.bin" "$W/P_rv.bin" "$W/P_x86.bin" 2> /dev/null
"$W/shim_x86" "$W/P_x86.bin" < "$W/pad.txt" 2> /dev/null > "$W/P2_x86.bin"
[ -s "$W/P_x86.bin" ] && cmp "$W/P2_x86.bin" "$W/P_x86.bin"
echo "PASS padded self_X fixpoint ($(stat -c %s "$W/P_x86.bin") bytes)"
