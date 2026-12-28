#!/usr/bin/env bash
# run_struct.sh WORKDIR B2.bin [FILE.py ..] : all programs of the attack that need no enum and no `Bool`, against a compiler with structures (RISC-V code, run by nanorun).
# Needs only `lean` (elan's toolchain) and cc, no lake build.  About 60,000 programs, 5 to 10 a second on 4 cores.  FILE.py: only these.  Exit 1 if nano accepts a program that Lean refuses, or
# gives another value: a line `BAD` with the program's name; its text is the p.src of a rerun with only that idea.  UNPROVEN test glue.
set -euo pipefail
A=$(cd "$(dirname "$0")" && pwd); W=$1; B=$(realpath "$2"); shift 2; mkdir -p "$W"; W=$(realpath "$W")
cc -O2 "$A/../v2self/run/nanorun.c" -o "$W/nanorun"
export NANORUN="$W/nanorun" BINS="nano=$B" NOENUM=1
bad=0
for f in ${@:-struct11.py struct12.py names1.py kinds4.py binders2.py layout1.py elab3.py checked7.py green5.py dotted8.py}; do
  echo "== $f"; python3 "$A/attack.py" "$W/p" "$A/$f" || bad=1; rm -rf "$W/p"
done
echo "run_struct: bad=$bad"; exit $bad
