#!/usr/bin/env bash
# alias_regress.sh [WORKDIR]: regression for Testing/notes/ALIAS_BUG.md (UNPROVEN glue, nanorun).
#  1. alias/same_var, alias/same_param (one buffer passed to two parameters): B2 rejects (o41);
#     own_*_bad (one buffer used twice, eight ways): rejected, own_*_ok (the same without the second use): accepted.  stage/stages.py checks that it is o41.
#  2. alias/fresh2 (`f bnew bnew` per step): before SCALAR_FREE n = 15 was the last n that fit in 512 MiB; since
#     SCALAR_FREE (`bsize (f bnew bnew)` releases both buffers) every n gives status 0 and 2n mod 256.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); V=$D/..; W=${1:-$(mktemp -d)}; mkdir -p "$W"
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
fail() { echo "FAIL: $*"; exit 1; }
riscv64-linux-gnu-gcc -O2 -static "$V/run/shim/shim_rv.c" -o "$W/shim_rv"
# $1.rv is empty if B2 rejects; a compiler that crashes stops the test (run/runcode.py)
comp() { grep -v '^--' "$D/alias/$1.lean" > "$W/$1.src"; python3 "$V/run/runcode.py" qemu-riscv64 "$W/shim_rv" "$V/B2.bin" < "$W/$1.src" > "$W/$1.rv"; }
for p in same_var same_param; do comp $p; [ ! -s "$W/$p.rv" ] || fail "B2 accepts $p"; done
echo "PASS B2 rejects same_var, same_param"
k=0
for f in "$D"/alias/own_*_bad.lean; do
  p=$(basename "$f" _bad.lean); comp ${p}_bad; [ ! -s "$W/${p}_bad.rv" ] || fail "B2 accepts ${p}_bad"; comp ${p}_ok; [ -s "$W/${p}_ok.rv" ] || fail "B2 rejects ${p}_ok"; k=$((k + 1))
done
[ $k = 8 ] || fail "$k pairs own_*, not 8"
echo "PASS own_*: 8 programs with a buffer used twice rejected, their twins accepted"
comp fresh2; [ -s "$W/fresh2.rv" ] || fail "B2 rejects fresh2"
for n in 0 1 9 15 16 31 1000; do
  head -c $n /dev/zero > "$W/in"; rm -f "$W/o"
  s=$("$W/nanorun" "$W/fresh2.rv" "$W/in" "$W/o" 512 2>&1 | sed -n 's/^nanorun: status \(-*[0-9]*\).*/\1/p' || true)
  [ "$s" = 0 ] || fail "fresh2 n=$n: status $s"
  [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $((2 * n % 256)) ] || fail "fresh2 n=$n: output"
done
echo "PASS fresh2: status 0 and output 2n for n up to 1000 at 512 MiB (SCALAR_FREE)"
echo "alias_regress: all PASS"
