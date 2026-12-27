#!/usr/bin/env bash
# proto2.sh WORK FLAGS: build and measure one prototype of proto2.py on an x86-64 host (Testing/notes/CODE_SIZE_2.md).  First WORK/base is made
# with FLAGS=base.  Every step is checked: fixpoints of C, of the x86 translator, and of C on the old source against the old outputs.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); V=$D/..; W=$1; F=$2; B=$W/base; X=$W/shim_x86
run() { "$X" "$1" < "$2" > "$3" 2> "$3.log" || { echo "$F: $1 on $2: $(tail -1 "$3.log")"; exit 1; }; [ -s "$3" ] || { echo "$F: $1 rejects $2"; exit 1; }; }
if [ "$F" = base ]; then
  mkdir -p "$B"; cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"; cc -O2 "$V/run/shim/shim_x86.c" -o "$X"; python3 "$D/proto2.py" "$B" none
  "$W/nanorun" "$V/B2.bin" "$B/JX.txt" "$B/JX.rv" 1024 2> /dev/null; "$W/nanorun" "$B/JX.rv" "$V/B2.bin" "$B/S.x86" 1024 2> /dev/null; "$W/nanorun" "$B/JX.rv" "$B/JX.rv" "$B/JX.x86" 1024 2> /dev/null
  run "$B/S.x86" "$V/self_S_input.txt" "$B/S.rv"; cmp "$B/S.rv" "$V/B2.bin"; run "$B/S.x86" "$B/X.txt" "$B/X.rv"; run "$B/JX.x86" "$B/X.rv" "$B/X.x86"
  run "$B/S.x86" "$B/A.txt" "$B/A.rv"; O=$B; P=base
else
  P=$(echo "$F" | tr , _); O=$W/$P; mkdir -p "$O"; python3 "$D/proto2.py" "$O" "$F"
  run "$B/S.x86" "$O/S.txt" "$O/S1.rv"; run "$B/JX.x86" "$O/S1.rv" "$O/S1.x86"              # new C, compiled by the old one
  run "$O/S1.x86" "$O/S.txt" "$O/S.rv"; run "$O/S1.x86" "$O/JX.txt" "$O/JX.rv"               # new C by itself
  run "$B/JX.x86" "$O/JX.rv" "$O/JX1.x86"; run "$O/JX1.x86" "$O/JX.rv" "$O/JX.x86"; run "$O/JX.x86" "$O/JX.rv" "$O/JX2.x86"; cmp "$O/JX.x86" "$O/JX2.x86"
  run "$O/JX.x86" "$O/S.rv" "$O/S.x86"; run "$O/S.x86" "$O/S.txt" "$O/S2.rv"; cmp "$O/S.rv" "$O/S2.rv"                # fixpoint of C
  run "$O/S.x86" "$O/X.txt" "$O/X.rv"; run "$O/JX.x86" "$O/X.rv" "$O/X.x86"; run "$O/X.x86" "$O/X.txt" "$O/X2.x86"; cmp "$O/X.x86" "$O/X2.x86"   # fixpoint of self_X
  run "$O/S.x86" "$O/A.txt" "$O/A.rv"
fi
run "$O/S.x86" "$B/S.txt" "$O/old.rv"; run "$O/JX.x86" "$O/old.rv" "$O/old.x86"; run "$O/old.x86" "$B/X.txt" "$O/old_X.rv"; cmp "$O/old_X.rv" "$B/X.rv"  # the old C, compiled by the new one, works as before
N=$("$W/nanorun" "$O/old.rv" "$B/S.txt" "$O/n.rv" 1024 2>&1 | sed -n 's/.* \([0-9]*\) instructions/\1/p'); cmp "$O/n.rv" "$B/S.rv"
sz() { stat -c %s "$1"; }
echo "$P | $(sz "$O/X.rv") | $(sz "$O/X.x86") | $(sz "$O/S.rv") | $(sz "$O/S.x86") | $(sz "$O/A.rv") | $(sz "$O/JX.rv") | $(sz "$O/old.rv") | $((N / 1000000))" | tee "$O/result"
