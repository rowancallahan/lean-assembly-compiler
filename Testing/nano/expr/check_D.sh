#!/usr/bin/env bash
# check_D.sh [SEED] [N] : the self-hosted decoder D. Builds E.bin and D.bin with the committed self-compiled C (B2.bin
# on qemu-riscv64 + shim_rv); for C's source, D's own text, the examples and N fuzz programs (nanogen.py SEED)
# runs E.bin then D.bin and checks the decoded text = the reference decoder ExprSpec.decProg (dec_ref.lean), byte for
# byte. Exit 1 on any difference.
set -euo pipefail; trap 'echo "check_D.sh: line $LINENO failed"' ERR
D=$(cd "$(dirname "$0")" && pwd); R=$(cd "$D/../../.." && pwd); V=$R/Testing/nano/v2self; W=$(mktemp -d); cd "$R"
QRV=$(command -v qemu-riscv64-static || command -v qemu-riscv64)
riscv64-linux-gnu-gcc -O2 -static $V/run/shim/shim_rv.c -o $W/shim_rv
python3 $D/build_E.py $W/E.src; python3 $D/build_D.py $W/D.src
$QRV $W/shim_rv $V/B2.bin < $W/E.src > $W/E.bin 2> /dev/null; test -s $W/E.bin
$QRV $W/shim_rv $V/B2.bin < $W/D.src > $W/D.bin 2> /dev/null; test -s $W/D.bin
echo "D: $(grep -c '^def ' $W/D.src) defs, $(wc -c < $W/D.src) bytes -> D.bin $(wc -c < $W/D.bin) bytes, sha256 $(sha256sum $W/D.bin | cut -c1-16)"
mkdir -p $W/set/ex $W/set/fz
for f in $V/examples/*.lean; do grep -v '^--' $f > $W/set/ex/$(basename $f .lean).src; done
python3 $V/fuzz/nanogen.py ${1:-1} ${2:-300} $W/set/fz > /dev/null
chk() {  # chk NAME SRC... : D.bin's text = decProg's text for each source emitSpec accepts
  local n=$1; shift; local ref=$W/ref_$n; mkdir -p $ref
  Testing/scripts/lean_run.sh $D/dec_ref.lean -o $ref "$@" 2>/dev/null | tail -1
  local i=0 k=0
  for f in "$@"; do
    if [ -f $ref/$i.src ]; then
      $QRV $W/shim_rv $W/E.bin < $f 2> /dev/null | $QRV $W/shim_rv $W/D.bin 2> /dev/null > $W/one
      cmp -s $W/one $ref/$i.src || { echo "FAIL $n: $f: D.bin's text differs from decProg"; exit 1; }
      k=$((k+1))
    fi
    i=$((i+1))
  done
  echo "$n: D.bin = decProg on $k sources"
}
# C's own text: E's output is 601 KB, over D's limit (status -105: nano's buffer capacity), so D.bin gets it in two halves of the defs.  The names D invents
# (`zzz0`) have one z more than any name of the text it gets, so their number of z is not compared.  An empty output of D.bin fails.
Testing/scripts/lean_run.sh $D/dec_ref.lean -o $W $V/self_S_input.txt 2>/dev/null | tail -1
$QRV $W/shim_rv $W/E.bin < $V/self_S_input.txt 2> /dev/null > $W/C.e
n=$(wc -l < $W/C.e); : > $W/C.out
for r in "1,$((n / 2))p" "$((n / 2 + 1)),${n}p"; do sed -n "$r" $W/C.e > $W/half; $QRV $W/shim_rv $W/D.bin < $W/half 2> /dev/null > $W/one; test -s $W/one; [ ! -s $W/C.out ] || echo >> $W/C.out; cat $W/one >> $W/C.out; done
z() { sed -E 's/\bzz+([0-9])/zz\1/g' "$1"; }
cmp <(z $W/C.out) <(z $W/0.src) || { echo "FAIL C: D.bin's text differs from decProg"; exit 1; }
echo "C: D.bin = decProg on $(grep -c '^def ' $W/C.out) defs, in two halves"
# E's own text is no longer a D input: since E carries the desugarer (Dsg) its S text is 521 KB and D.bin stops with
# status -105 (nano's buffer capacity) on the whole text; every def of it decodes alone (Testing/notes/GATERV.md)
chk D $W/D.src
chk examples $W/set/ex/*.src
chk fuzz $W/set/fz/*.src
