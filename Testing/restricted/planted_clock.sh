#!/bin/sh
# Planted mistake in the moving-clock statement: a log without the clock values of the program's
# steps. `follow_instr` must then no longer build: today's system cannot have that log.
set -e
cd "$(dirname "$0")"
f=Restricted/RealStatement.lean
keep=$(mktemp); cp $f $keep
trap 'cp $keep $f; rm -f $keep' EXIT
lake build Restricted.RealStatement >/dev/null
sed -i '/^theorem follow_instr/,/^theorem learns_real/s/(l ++ \[some k, none\]) { y/(l ++ [none]) { y/' $f
if cmp -s $f $keep; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.RealStatement >/dev/null 2>&1; then echo "NOT CAUGHT: ticks"; exit 1; fi
echo "caught: the log without the clock values of the program's steps"
