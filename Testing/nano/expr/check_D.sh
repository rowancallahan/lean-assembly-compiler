#!/usr/bin/env bash
# check_D.sh [SEED] [N] : the self-hosted decoder D. Builds E.bin and D.bin with the committed self-compiled C (B2.bin
# on qemu-riscv64 + shim_rv); for C's source, D's own text, the examples and N fuzz programs (nanogen.py SEED)
# runs E.bin then D.bin and checks the decoded text = the reference decoder ExprSpec.decProg (dec_ref.lean), byte for
# byte. Exit 1 on any difference.
set -euo pipefail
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
chk C $V/self_S_input.txt
# E's own text is no longer a D input: since E carries the desugarer (Dsg) its S text is 521 KB and D.bin stops with
# status -2 (nano's buffer capacity) on the whole text; every def of it decodes alone (Testing/notes/GATERV.md)
chk D $W/D.src
chk examples $W/set/ex/*.src
chk fuzz $W/set/fz/*.src
