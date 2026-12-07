#!/usr/bin/env bash
# alias_regress.sh [WORKDIR]: regression for Testing/notes/ALIAS_BUG.md (UNPROVEN glue, nanorun).
#  1. alias/same_var, alias/same_param (one buffer passed to two parameters): B2 rejects (o41).
#  2. alias/fresh2 (`f bnew bnew` per step): output 2n mod 256 while the work memory suffices, status -1 (out of work
#     memory, no output) past it: at 512 MiB n = 15 is the last n that fits (2n * 8(2^21 + 2) bytes of buffers).
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); V=$D/..; W=${1:-$(mktemp -d)}; mkdir -p "$W"
cc -O2 "$V/run/nanorun.c" -o "$W/nanorun"
fail() { echo "FAIL: $*"; exit 1; }
comp() { grep -v '^--' "$D/alias/$1.lean" > "$W/$1.src"; rm -f "$W/$1.rv"; "$W/nanorun" "$V/B2.bin" "$W/$1.src" "$W/$1.rv" > /dev/null 2>&1 || true; }
for p in same_var same_param; do comp $p; [ ! -s "$W/$p.rv" ] || fail "B2 accepts $p"; done
echo "PASS B2 rejects same_var, same_param"
comp fresh2; [ -s "$W/fresh2.rv" ] || fail "B2 rejects fresh2"
for n in 0 1 9 15 16; do
  head -c $n /dev/zero > "$W/in"; rm -f "$W/o"
  s=$("$W/nanorun" "$W/fresh2.rv" "$W/in" "$W/o" 512 2>&1 | sed -n 's/^nanorun: a0 = \(-*[0-9]*\).*/\1/p' || true)
  if [ $n -le 15 ]; then
    [ "$s" = 0 ] || fail "fresh2 n=$n: status $s"
    [ "$(od -An -tu1 "$W/o" | tr -d ' ')" = $((2 * n % 256)) ] || fail "fresh2 n=$n: output"
  else
    [ "$s" = -1 ] || fail "fresh2 n=$n: status $s, expected -1"; [ ! -e "$W/o" ] || fail "fresh2 n=$n: output on -1"
  fi
done
echo "PASS fresh2: n <= 15 output 2n, n = 16 status -1 at 512 MiB"
echo "alias_regress: all PASS"
