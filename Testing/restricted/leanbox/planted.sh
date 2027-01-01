#!/usr/bin/env bash
# The QEMU test must fail with each of these wrong decisions. TEST, not proof.
set -euo pipefail
cd "$(dirname "$0")"
W=$(mktemp -d); trap 'rm -rf "$W"' EXIT
for c in 's/if has (len. x) x p k b == 0 then/if k == 0 - 1 then/' \
         's/b - w8 x p < w8 x (p + 8)/b - w8 x p <= w8 x (p + 8)/' \
         's/n <= w8 x 8 \&\& a - w8 x 0 <= w8 x 8 - n/n <= w8 x 8/' \
         's/blk x (440 + w8 x 24 \* 16) (w8 x 32) 3/blk x 440 (w8 x 24) 3/'; do
  sed "$c" ../Box/Program.lean > "$W/p.lean"
  ! cmp -s ../Box/Program.lean "$W/p.lean" || { echo "nothing planted: $c"; exit 1; }
  ! ./run.sh "$W/p.lean" > "$W/log" 2>&1 || { echo "NOT CAUGHT: $c"; exit 1; }
  grep -q "^== guest" "$W/log" || { cat "$W/log"; exit 1; }   # it was built and it ran
  echo "caught: $c"; grep -E "FAIL|PANIC|WRONG|blocks|cause" "$W/log" | head -3
done
