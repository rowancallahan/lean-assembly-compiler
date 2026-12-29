#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# faults.sh OUTDIR LEANDIR NANO, ONLY="dir list": those programs: plants mistakes in copies of the programs of nano/; fuzz.py, listing.py, qemu.py must notice each. OUTDIR is what build.sh, host.sh and fuzz.py made. UNPROVEN test glue.
set -euo pipefail
H=$(cd "$(dirname "$0")/.." && pwd); O=$(cd "$1" && pwd); L=$(cd "$2" && pwd); N=$(cd "$3" && pwd); export H O L N
one() { set -euo pipefail; f=$1 a=$2 b=$3; [[ " ${ONLY:-$f} " = *" $f "* ]] || exit 0; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT; mkdir -p "$D/o/w"; cp -rL "$H/nano" "$H/start" "$H/test" "$D/"; cp -r "$O/w" "$O/spec" "$O/host" "$D/o/"; rm "$D/o/w/$f".*
  [ "$(grep -cF -- "$a" "$D/nano/$f.lean")" -ge 1 ] || { echo "BAD  $f: '$a' is not there"; exit 1; }
  python3 -c 'import sys; p, a, b = sys.argv[1:]; s = open(p).read(); open(p, "w").write(s.replace(a, b, 1))' "$D/nano/$f.lean" "$a" "$b"
  notices() { case $f in      # fails if a test notices
    step) "$D/test/fuzz.py" "$D/o" "$L" 120 7;;
    drive | swap) "$D/test/fuzz.py" "$D/o" "$L" 120 7 && "$D/test/disks.py" "$D/o" "$L" 300 7 && "$D/test/listing.py" "$D/o" 1000 7 && "$D/test/slow.py" "$D/o";;
    tree) "$D/test/listing.py" "$D/o" 4000 7 && "$D/test/slow.py" "$D/o";;
    path) "$D/test/listing.py" "$D/o" 8000 7 && "$D/test/slow.py" "$D/o";;
    pixels) ONLY=small "$D/test/qemu.py" "$D/o" "$L" 1 1 "$N";;
    dir | list | once) "$D/test/listing.py" "$D/o" 8000 7;;
    *) echo "BAD  $f: no test for it"; exit 1;; esac; }
  "$D/start/build.sh" "$D/o" "$N" small > "$D/log" && "$D/test/host.sh" "$D/o" && ! notices > "$D/log" 2>&1 && grep -q "BAD\|STOP\|AssertionError" "$D/log" && echo "ok   noticed in $f: '$a' -> '$b'" || { echo "BAD  not noticed in $f: '$a' -> '$b'"; tail -3 "$D/log"; exit 1; }; }
export -f one
printf '%s\0' step 'p % 8 == 7' 'p % 8 == 6'  step 'if h ≤ n then' 'if h < n then'  step 'e - a < 200' 'e - a < 201'  step '900001 - y' '900000 - y' \
  step 'if b == 60 then (if s >>> 3 == 1 then (if s &&& 4 == 4' 'if b == 60 then (if s >>> 3 == 1 then (if 4 == 4'  step 'if z == 0 then' 'if z < 2 then'  step 'x p - 1) == 47' 'x p - 1) == 46'  step 't != 1 && t != 2 && rd x r' 't != 1 && rd x r'  step 'if k == 95 then e' 'if k == 94 then e'  dir 'dry n x b (k >>> 2) else 2' 'dry n x b (k >>> 2) else 0'  dir 'zer 16 x p == 1 then 2' 'zer 15 x p == 1 then 2'  dir '&&& 16 == 0 then 0 else di' '&&& 48 == 0 then 0 else di'  tree 'rd x i == 100 && dir' 'rd x i == 101 && dir'  tree 'e - 6 + (k - r) < 190' 'e - 6 + (k - r) < 191'  tree '0 < left || e + 1 == f && any' '1 < left || e + 1 == f && any'  tree 'x 92 r k == k' 'x 93 r k == k'  tree 'i j ≤ r then' 'i j < r then'  step 'if t == 9 then put o 47' 'if t == 8 then put o 47'  once 'x 11 0 == 1' 'x 11 0 != 0'  once '&&& 8 == 0' '&&& 9 == 0'  once 'alike 11 x' 'alike 8 x'  list '(b < 97 ||' '(b < 98 ||'  path 'rd x i != 92' 'rd x i != 94'  list 'rd x p == 0xE5' 'rd x p == 0xE4'  list '&&& 8 == 0' '&&& 9 == 0'  list 'b != 46' 'b != 45'  list '(s &&& 1) * 128' '(s &&& 1) * 64' \
  list 'rd x (p + 13) == k' 'rd x (p + 13) != k'  list 'go n x (p + 32) 1 (rd x (p + 13)) (u + h) o' 'go n x (p + 32) 1 (rd x (p + 13)) u o'  list 'go n x (p + 32) 0 0 (u + h) (ent x p 0 o)' 'go n x (p + 32) 0 0 u (ent x p 0 o)'  dir 'k >>> 2 < 0x0FFFFFF8' 'k >>> 2 < 0x0FFFFFFF'  \
  path 'if rd x 0 == 1 then 1 else 0' 'if rd x 0 != 0 then 1 else 0'  path 'if 9 < rd x 0 then put' 'if 10 < rd x 0 then put'  path 'if 9 < rd x 0 then 9' 'if 8 < rd x 0 then 8'  path 'l4 x (p + 5) < l4' 'l4 x (p + 5) + 1 < l4'  path 'if rd x p == 0 then 1' 'if rd x p == 2 then 1'  path '|| why x 1 != 0' '|| why x 1 == 9'  path 'why x (at'"'"' (w - 1)) != 0' 'why x (at'"'"' (w - 1)) == 9'  path 'x (p + 10) == 2' 'x (p + 10) != 0'  pixels 'k == 5 && p < 5' 'k == 5 && p < 4' \
  drive 'if g x 48 == k && g x 49 == s' 'if g x 49 == s' drive 'if g x 11 < c then' 'if g x 11 < 0 then' drive '90 * t * k' '0 * t * k' drive 'if g x 2 != 0 then fail x (g x 10 + 100000000) (pk' 'if g x 2 == 9 then fail x (g x 10 + 100000000) (pk' drive 'if 100000 < k then' 'if 100001 < k then' drive '900000 + (if g x 41' '900001 + (if g x 41' drive 'g x 27 - least x k (g x 27)' 'g x 27' drive 'if 8 < v then' 'if 7 < v then' drive 'g x 26 - 1' 'g x 26 - 2' drive 'cp x (nEW x) (oLD x) z o' 'cp x (oLD x) (oLD x) z o' drive 'if rd x i == 10 then k + 1' 'if rd x i == 13 then k + 1' swap 'o (rd x (p + 2))' 'o (rd x (p + 1))' | xargs -0 -n 3 -P 3 bash -c 'one "$@"' _
