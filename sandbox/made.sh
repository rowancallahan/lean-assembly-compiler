#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# made.sh OUT NANO: after build.sh OUT and code/sand86.sh: is `Programs.made`, which kraken_never assumes, true of our image? nano's compiler is run as the Lean function of the theorem (`X86K.genNanoX86`), on the texts of the six programs; its bytes must be those in the image. 8 minutes; the C files are those that lake has made.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1/s" && pwd) G=$(cd "$2" && pwd)/Testing/trialexport; K=$G/../../../deps/kraken J=$G/join/x86; mkdir -p "$1/made/o"; cd "$1/made"; rm -f o/*.o
for p in sys show words; do cmp "$O/$p.lean" "$H/$p.lean"; done; for p in fat boxtables boxgates; do cmp "$O/$p.lean" "$G/../programs/drivers/nano/$p.lean"; done      # no old image
cp "$H/Made.lean" .
LEAN_PATH=$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean lean -q -c Made.c Made.lean
python3 - "$J" "$K" "$G" > files << 'P'
import os, sys
dirs = [d + "/.lake/build/ir/" for d in sys.argv[1:]]; seen = {}; todo = ["Made"]
while todo:
    m = todo.pop()
    if m in seen or m.split(".")[0] in ("Init", "Std", "Lean"): continue      # these come with Lean
    f = [d + m.replace(".", "/") + ".c" for d in dirs]; f = "Made.c" if m == "Made" else [x for x in f if os.path.exists(x)][0]; seen[m] = f
    todo += [x for x in next(l for l in open(f) if l.startswith("// Imports:"))[11:].split() if x not in ("public", "meta", "import", "all")]
print("\n".join(f"{i} {f}" for i, f in enumerate(seen.values())))
P
xargs -P 8 -L1 sh -c 'leanc -O2 -c -o "o/$0.o" "$1"' < files 2> cc.log || { tail -5 cc.log; exit 1; }
leanc -o made o/*.o
./made "$O" words boxgates boxtables fat show sys
python3 - "$O" << 'P'
import struct, sys
im = open(sys.argv[1] + "/image", "rb").read(); t = struct.unpack("<6Q", im[0x4000:0x4030])      # Code.TABLE
for a, n in zip(t, "sys show words fat boxtables boxgates".split()):
    b = open(f"{sys.argv[1]}/{n}.x86", "rb").read(); o = a - 0x80000000; assert a % 4 == 0 and im[o:o + len(b)] == b and 0x10000 <= o and o + len(b) <= 0x800000, n
print("ok   the table of the image says where these bytes lie (`low`, `high`, `bytes`)")
P
