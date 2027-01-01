#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults.sh OUT SAND NANO: one character of each text is changed, so that it means something else; the Lean function stays. Each theorem must then fail, in End_NAME.lean, at `same`: nano reads the changed text, but it is not the same function. After run.sh. `sys` takes 5 minutes, the others about 1 each. ONLY as for run.sh.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1" && cd "$1" && pwd) N=$(cd "$3" && pwd); D=$N/Testing/programs/drivers/nano
for p in ${ONLY:-words boxgates boxtables fat show sys}; do
  case $p in words) f=$H/../sandbox/words.lean a='x i == 32 ' b='x i == 33 ';; boxgates) f=$D/boxgates.lean a='0x00af9a000000ffff' b='0x00af9b000000ffff';; boxtables) f=$D/boxtables.lean a='at'"'"' x 2 + 133' b='at'"'"' x 2 + 135';;
    fat) f=$D/fat.lean a='rd x p == 0xE5' b='rd x p == 0xE6';; show) f=$H/../sandbox/show.lean a='if a < 10 then put (put o (48 + a))' b='if a < 11 then put (put o (48 + a))';; sys) f=$H/../sandbox/sys.lean a='(0 - 13) o else told x (rcd x 14' b='(0 - 12) o else told x (rcd x 14';; *) echo "BAD  $p"; exit 1;; esac
  mkdir -p "$O/$p.src"; m=$O/$p.src/$p.lean
  python3 -I -c 'import sys; f, m, a, b = sys.argv[1:]; s = open(f, encoding="utf-8").read(); assert s.count(a) == 1 and len(a) == len(b) and sum(x != y for x, y in zip(a, b)) == 1, (a, s.count(a)); open(m, "w", encoding="utf-8").write(s.replace(a, b))' "$f" "$m" "$a" "$b"
  ! ONLY=$p SRC=$m bash "$H/run.sh" "$O/$p" "$2" "$3" > "$O/$p.out" 2>&1 || { echo "NOT NOTICED  $p"; exit 1; }
  grep -qx "BAD  End_$p" "$O/$p.out" && grep -qE "End_$p.lean:[0-9:]+ error: \(kernel\)" "$O/$p/End_$p.log" || { tail -20 "$O/$p.out"; echo "BAD  $p: failed, but not where it should"; exit 1; }
  echo "ok   $p: '$a' -> '$b' is noticed"
done
