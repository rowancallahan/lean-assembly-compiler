#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# files_host.sh CHECKED [LIBRARY]: after check.sh: CHECKED/files_run, test/files_run.lean as a program of this machine, through Lean's own compiler (not nano). With LIBRARY, a changed copy of files/Change.lean, for planted mistakes, in CHECKED; what it gives to others must have the same types. UNPROVEN test glue.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); cd "$1"; export LEAN_PATH=.
deps() { local d; for d in $(sed -n 's/^import //p' "$1"); do deps "$d.lean"; echo "$d"; done; }
mkdir -p c; cp "$H/files_run.lean" files_run.lean; one() { [ "c/$1.o" -nt "$1.lean" ] || { lean -Dlinter.all=false -DmaxRecDepth=100000 -c "c/$1.c" "$1.lean" > /dev/null; leanc -O2 -c "c/$1.c" -o "c/$1.o"; }; }; export -f one
if [ $# = 2 ]; then W=$2.d; rm -rf "$W"; mkdir -p "$W"; cp "$2" "$W/Change.lean"; lean -R "$W" -o "$W/Change.olean" -c "$W/Change.c" "$W/Change.lean" > "$W/log" || { cat "$W/log"; exit 1; }
  leanc -O1 "$W/Change.c" c/files_run.o $(deps Change.lean | sort -u | sed 's#.*#c/&.o#') -o "$2.run"; exit; fi
m=$(deps "$H/files_run.lean" | awk '!s[$0]++'); printf '%s\n' $m | xargs -P 4 -I{} bash -euo pipefail -c 'one {}'
lean -c c/files_run.c files_run.lean; leanc -O2 -c c/files_run.c -o c/files_run.o; leanc c/files_run.o $(printf 'c/%s.o ' $m) -o files_run
