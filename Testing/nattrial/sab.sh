#!/bin/bash
# NAT-TRIAL: sab.sh: each line damages one operation of Helpers.nano (in a scratch copy); the lemma of that operation must then fail to check
H=$(cd "$(dirname "$0")" && pwd); export LEAN_PATH=$H/../trialexport/.lake/build/lib/lean; W=$(mktemp -d); cd $W; n=0; bad=0
go() { # name, sed on Helpers.nano, file
  sed "$2" $H/Helpers.nano > Helpers.nano; cmp -s Helpers.nano $H/Helpers.nano && { echo "NO CHANGE: $1"; bad=1; return; }
  # the damaged Lib gets another namespace, so that the built one can stay imported
  if [ $3 = Nat ]; then cp $H/NatLemmas.lean T.lean; else { cat $H/NatLemmas.lean; sed 1,3d $H/IntLemmas.lean | sed 's/^import.*//; s/^open ExprSpec NanoMain$//'; } > T.lean; fi
  n=$((n+1)); if lean --tstack=400000 T.lean > out 2>&1; then echo "STILL PROVED: $1"; bad=1; else echo "refused: $1: $(grep -m1 -o "T.lean:[0-9]*" out | cut -d: -f2 | xargs -I{} sh -c "head -{} T.lean | grep -o '^theorem [a-z0-9A-Z_]*' | tail -1")"; fi; }
for k in Nat Int; do cp $H/Helpers.nano .; [ $k = Nat ] && cp $H/NatLemmas.lean T.lean || { cat $H/NatLemmas.lean; sed 1,3d $H/IntLemmas.lean | sed 's/^import.*//; s/^open ExprSpec NanoMain$//'; } > T.lean
  lean --tstack=400000 T.lean > out 2>&1 || { echo "the control ($k, nothing damaged) fails"; grep -A8 -m2 "error" out; exit 1; }; done; echo "control: both undamaged files check"
go "+ without a check" '/^def nano_nadd/s/if c < a then nano_trap c else c/c/' Nat
go "* without a check" '/^def nano_nmul/s/if c \/ a == b then c else nano_trap c/c/' Nat
go "* : fast path up to 2^33" '/^def nano_nmul/s/4294967296/8589934592/' Nat
go "- wraps" '/^def nano_nsub/s/if a < b then 0 else a - b/a - b/' Nat
go "the stop pushes 2^28 words only" 's/268435457/268435456/' Nat
go "Int + : test of the sign turned" '/^def nano_iadd/s/if b < 9223372036854775808 then/if 9223372036854775807 < b then/' Int
go "Int / : truncating" '/^def nano_idiv/s/(0 - a - 1) \/ nano_iabs b + 1/(0 - a) \/ nano_iabs b/' Int
go "Int.ofNat: up to 2^63" '/^def nano_ipos/s/a < 9223372036854775808/a < 9223372036854775809/' Int
echo "$n damaged versions, bad=$bad"; exit $bad
