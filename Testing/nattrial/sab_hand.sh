#!/bin/bash
# NAT-TRIAL: the hand-made program with ONE check removed. Control: the undamaged copy proves. Then: the proof must fail, and the run shows why.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); export LEAN_PATH=$H/../trialexport/.lake/build/lib/lean; W=$(mktemp -d); cd $W
p() { sed '/^nano_reads/,$d' $H/NatProgProof.lean | sed 's/NatProgProof/Dam/g' > T.lean; echo "end Dam" >> T.lean; lean --tstack=400000 T.lean > out 2>&1; }
cp $H/NatProg.nano .; p && echo "control: the undamaged program proves" || { cat out; exit 1; }
sed '/^def nano_nmul/s/if c \/ a == b then c else nano_trap c/c/' $H/NatProg.nano > NatProg.nano; ! cmp -s NatProg.nano $H/NatProg.nano
if p; then echo "THE DAMAGED PROGRAM PROVES"; exit 1; fi; echo "damaged (* without its check): no proof; first error:"; grep -m1 -A3 error out
sed 's/^nano_defs Lib "Helpers.nano"/&/' /dev/null; $H/nr.sh $W/NatProg.nano; cd $H; echo "damaged, 16 x 16:"; python3 run.py $W/NatProg.bin 64 10101010101010101010101010101010
echo "Lean's m:"; printf 'import NatProg\n#eval NatProg.m (List.replicate 16 16)\n' > $W/e.lean; lean $W/e.lean
