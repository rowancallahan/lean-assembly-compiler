#!/usr/bin/env bash
# readbuilt/run.sh OUTDIR [N SEED]: programs that read a list they built (Testing/notes/READ_BUILT.md), nano's machine code (B2.bin) against Lean: the attacks of cases.txt, the programs of
# programs/, N random ones; then mistakes planted in the compiler, which cases.txt must find.  UNPROVEN test glue.
set -euo pipefail
O=$(mkdir -p "$1" && cd "$1" && pwd); N=${2:-600}; SEED=${3:-1}; H=$(cd "$(dirname "$0")" && pwd); cd "$H/../../.."; V=Testing/nano/v2self; export PATH=$HOME/.elan/bin:$PATH
gcc -O2 -o "$O/nanorun" $V/run/nanorun.c
python3 "$H/fuzz.py" "$O/nanorun" $V/B2.bin "$O/cases" 0 0
python3 "$H/programs.py" "$O/nanorun" $V/B2.bin "$O/programs" 40
python3 "$H/fuzz.py" "$O/nanorun" $V/B2.bin "$O/fuzz" "$N" "$SEED"
# without NANO_ACCEPTED: what a planted compiler accepts is not for the gate step `nofallback`
plant() { # NAME OLD NEW: the compiler with NEW for OLD
  python3 - "$O/$1.txt" $V/self_S_input.txt "$2" "$3" <<'P'
import sys
o, s, a, b = sys.argv[1:]; t = open(s).read(); assert t.count(a) == 1, (a, t.count(a)); open(o, "w").write(t.replace(a, b))
P
  "$O/nanorun" $V/B2.bin "$O/$1.txt" "$O/$1.bin" 1900 2> "$O/$1.log"; test -s "$O/$1.bin"
  if env -u NANO_ACCEPTED python3 "$H/fuzz.py" "$O/nanorun" "$O/$1.bin" "$O/p_$1" 0 0 > "$O/$1.out" 2>&1; then echo "readbuilt: the planted mistake $1 is not found"; exit 1; fi
  grep -q '^readbuilt cases: ' "$O/$1.out"; echo "planted $1: $(sed -n 1p "$O/$1.out"); $(grep -c WRONG "$O/$1.out" || true) of them wrong accepts"; }
plant mask 'v5 h 1 255 0 0 0 0' 'v5 h 1 65535 0 0 0 0'                                             # `rd` without `&&& 255`
plant index 'def v301 (h : Buf) (p b : UInt64) : Buf :=
  if p == 2 then' 'def v301 (h : Buf) (p b : UInt64) : Buf :=
  if p == 9 then'                                                                                    # `rd o i` read as `len' o`
plant nat 'if p == 1 then v5 h 6 1 0 4 0 1 else h' 'v5 h 6 1 0 4 0 1'                              # `len'` as a `UInt64`
plant input 'if bget h q == 2 then (if bget h (q + 2) == 0 then 0 else 1) else 1' '1'              # the input as a list that was built
plant mark 'if bget h (d11 + (bget h (d7 + 8*a) - 1)) == 21 then 1 else 0' '0'                     # a call does not see that the def has no input
plant order 'if c == 4 then 1 else if c == 37 then 0' 'if c == 4 then 1 else if c == 37 then i2 n t (i + 1)'   # `Bytes` behind the input takes the input away
plant main 'if i3 t e == 1 then 1 else 21' '21'                                                    # `Bytes` in `m` is a built list
echo "readbuilt: OK"
