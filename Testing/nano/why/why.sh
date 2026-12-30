#!/usr/bin/env bash
# why.sh OUT PROGRAM: what `why` (built in OUT by test.py) says about PROGRAM; if it ran out of work memory (status -1), as the compiler does then too, that.  UNPROVEN glue.
set -euo pipefail
E=$(mktemp); trap 'rm -f "$E"' EXIT; r=0; "$1/sx" "$1/why.x86" < "$2" 2> "$E" || r=$?
if [ $r = 0 ]; then echo; exit 0; fi
grep -q '^shim_x86: status -1, ' "$E" || { cat "$E" >&2; exit "$r"; }
echo 'nano ran out of work memory, before it knew whether the program is right. Each declared `inductive`, and in a program with `Option` each `structure`, takes some of it, in the whole program together: use fewer'
exit 1
