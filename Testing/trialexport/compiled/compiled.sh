#!/bin/bash
# TRIAL PROTOTYPE: compiled.sh TEXT.nano CODE.bin [WORKDIR]: Lean's kernel proves that CODE.bin is what nano's compile function returns for TEXT.nano (RISC-V):
#   T.compiled : compileC (SrcC.mk x) = some ⟨code, 1, ..⟩     x, code: the bytes of the two files
# Every stage of the compiler is evaluated by the kernel on the result of the stage before (Lean computes the results first). Measured: 60 bytes of text 4 s, 500 bytes 80 s, 5 GB.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); T=$(readlink -f "$1"); C=$(readlink -f "$2"); W=${3:-$(mktemp -d)}; mkdir -p "$W"; cd "$W"
export LEAN_PATH=${PGLIB:-$H/../.lake/build/lib/lean}:.:$(lean --print-prefix)/lib/lean
cp "$H/CE.lean" .; (cd "$W" && python3 -c "exec(compile(open('$H/gen.py').read(), '$H/gen.py', 'exec'), {'__file__': '$H/gen.py', '__name__': '__main__'})") > gen.log
for m in PT CE; do lean --tstack=400000 -DmaxHeartbeats=2000000 -DmaxRecDepth=100000 -o $m.olean $m.lean > $m.log 2>&1 || { grep -A5 error $m.log; exit 1; }; done
lean --run "$H/Mk.lean" "$T" P
cmp P.codebytes "$C" || { echo "FAIL: the file is not the code of this text"; exit 1; }
lean --tstack=400000 -DElab.async=false PC.lean > PC.log 2>&1 || { cat PC.log; echo "FAIL: not proved"; exit 1; }
grep -qxF "'T.compiled' depends on axioms: [propext, Classical.choice, Quot.sound]" PC.log; echo "proved: T.compiled; $(stat -c %s "$T") bytes of text, $(stat -c %s "$C") bytes of code"
