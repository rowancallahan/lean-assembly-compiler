#!/usr/bin/env bash
# check_all.sh OUT LIST: check.sh on each `kind name` line of LIST, one at a time (a check may need 13 GB).
# OUT/kind-name/page.txt; one line per program in OUT/summary.txt. A program with a page is not run again.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); mkdir -p "$1"; O=$(cd "$1" && pwd)
while read -r kind name; do
  d=$([ $kind = cli ] && echo cli/tools || echo kernels); w=$O/$kind-$name
  [ -f $w/page.txt ] && continue
  s=$(date +%s); r=0; "$H/check.sh" "$H/../programs/$d/$name.lean" $w > $w.log 2>&1 < /dev/null || r=$?
  l=$([ -f $w/page.txt ] && sed -n 's/^LABEL  *//p' $w/page.txt || echo CRASH)
  echo "$kind $name status $r seconds $(($(date +%s) - s)) $l" >> $O/summary.txt
done < "$2"
