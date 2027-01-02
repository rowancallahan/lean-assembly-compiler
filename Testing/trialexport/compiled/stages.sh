#!/bin/bash
# TRIAL: stages.sh WORKDIR [x86]: do CE.lean, CE70.lean, CEarm.lean and Mk.lean still fit the stages of nano's compile function?  Compiles them and lets the kernel check the bytes of one tiny
# program for RISC-V and ARM; a changed stage shows here and not only in code.sh, which needs the machine models.  CEx86.lean needs the x86-64 back end:
# without `x86` only its statement of the last stage is compared with that of CE.lean (the x86 step of main_checks.sh gives it).  Needs `lake build Nano.Main.Compile
# Nano.Main.NativeNano` in the folder above, for `x86` also X86K.XTop; PGLIB = the folders of the modules.
set -euo pipefail; X=${2:-}; [ -z "$X" ] || [ "$X" = x86 ]
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; W=$(readlink -f "$1"); L=${PGLIB:-$H/../.lake/build/lib/lean}; cp "$H"/CE*.lean "$W/"; python3 "$H/gen.py" "$W/PT.lean" > /dev/null; cd "$W"
export LEAN_PATH=$L:.:$(lean --print-prefix)/lib/lean
h7() { grep -o '(h7 : C.g39 .*= (r1, o))' "$1" | sort -u; }
[ "$(h7 CE.lean | grep -c 'x2 r0')" -ge 1 ] && [ "$(h7 CEx86.lean)" = "$(h7 CEarm.lean)" ] && h7 CE.lean | grep -qxF "$(h7 CEx86.lean)" || { echo "the statements of the last stage differ in CE*.lean"; exit 1; }
for m in PT CE CE70 CEarm ${X:+CEx86}; do lean --tstack=400000 -DmaxHeartbeats=2000000 -DmaxRecDepth=100000 -o $m.olean $m.lean > $m.log 2>&1 || { grep -A5 error $m.log; echo "$m.lean does not fit nano's stages any more"; exit 1; }; done
printf 'def m (x : List UInt8) : List UInt8 := put [] (rd x 0)\n' > tiny.nano
for t in "riscv CE" "arm CEarm" ${X:+"x86 CEx86"}; do set -- $t
  { echo "import $2"; echo "def tgt : CE.Tgt := CE.$1"; cat "$H/Mk.lean"; } > Mk_$1.lean; lean --run Mk_$1.lean tiny.nano "C_$1" "$2" > mk.log 2>&1 || { cat mk.log; echo "Mk.lean does not fit nano's stages any more ($1)"; exit 1; }
  { cat "C_$1.lean"; echo "#print axioms T.compiled"; } > ck.lean; lean --tstack=400000 -DElab.async=false ck.lean > ck.log 2>&1 || { head -20 ck.log; echo "C_$1.lean: refused by the kernel"; exit 1; }
  grep -q "T.compiled' depends on axioms" ck.log && ! grep -q sorryAx ck.log; done
echo "CE.lean, CE70.lean, CEarm.lean, Mk.lean${X:+, CEx86.lean} fit; a tiny program checked for RISC-V and ARM${X:+ and x86-64}"
