#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults_next.sh OUTDIR LEANDIR NANO TOOLS: plants one mistake after the other in the programs of nano/next; screens.py must notice each. MATCH=..: only those with this in them
set -euo pipefail
D=$(cd "$(dirname "$0")/.." && pwd); O=$(cd "$1" && pwd) L=$2 N=$3 T=$4; export PYTHONHASHSEED=0 KEEP=$O/kept; bad=0 k=0
rm -rf "$O/base" "$KEEP"; mkdir "$O/base"; cp -r "$D/nano" "$D/spec" "$D/start" "$D/test" "$O/base/"; D=$O/base      # as they are now
python3 "$D/test/screens.py" "$O" "$L" ${COUNT:-600} 7      # without a mistake; the answers of the specification are kept
one() { local f=$1 a=$2 b=$3 d; [[ "$f $a" == *"${MATCH:-}"* ]] || return 0; k=$((k + 1)); d=$O/fault$k; rm -rf "$d"; mkdir -p "$d"; cp -r "$D/nano" "$D/spec" "$D/start" "$D/test" "$d/"; cp -rp "$O/w" "$d/o" 2> /dev/null; mkdir -p "$d/out"; mv "$d/o" "$d/out/w"
  python3 - "$d/nano/next/$f.lean" "$a" "$b" <<'P'
import sys
f, a, b = sys.argv[1:]; t = open(f).read(); assert t.count(a) == 1, (f, t.count(a), a); open(f, "w").write(t.replace(a, b))
P
  if ! "$d/nano/next/build.sh" "$d/out" "$N" "$T" > "$d/log" 2>&1; then echo "BAD  does not compile: $f '$a' -> '$b'"; bad=$((bad + 1)); else
    r=$(python3 "$d/test/screens.py" "$d/out" "$L" ${COUNT:-600} 7 2>&1 | tail -1) || true
    if [[ "$r" == *noticed* ]]; then echo "ok   $r: $f '$a' -> '$b'"; else echo "BAD  not noticed: $f '$a' -> '$b' $r"; bad=$((bad + 1)); fi; fi; rm -rf "$d"; }
. "$D/test/faults_next.txt"
[ $bad = 0 ]
