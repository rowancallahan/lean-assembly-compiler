#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# all.sh OUT LEAN NANO: every script that checks proofs, one after the other, each against what is written in pins/; an hour or two. At the end: was each list in pins/ looked at? A list that no script has compared is a mistake, too: so one of them was out of date for a day and nobody noticed. OUT/logs: what each one said.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1/logs" && cd "$1" && pwd) N=$(cd "$3" && pwd); mkdir -p "$2"; L=$(cd "$2" && pwd); unset PINS ONLY; cd "$H"; rm -f "$O"/logs/*
r() { n=$1; shift; echo "$n ..."; "$@" > "$O/logs/$n" 2>&1 || { tail -c 3000 "$O/logs/$n"; echo "FAIL $n"; exit 1; }; }
r check ./check.sh "$L" "$N"
r ring3 code/ring3.sh "$O" "$L" "$N"
r sand86 code/sand86.sh "$O" "$L" "$N"
r level level/check.sh "$O/level"
r tool level/real.sh "$O/level" "$L" "$N"
r runs level/runs.sh "$O/runs" "$N" "$O/sand86"
r files files/nano/build.sh "$O" "$N"
r change code/change.sh "$O" "$L" "$N"
r carry code/carry.sh "$O" "$L" "$N"
for f in pins/*.names; do k=$(basename "$f" .names); [ "$(cat "$O"/logs/* | grep -c "^ok $k: [0-9]* statements")" = 1 ] || { echo "FAIL: nobody has compared pins/$k.*"; exit 1; }; done
echo "ok all: $(ls pins/*.names | wc -l) lists in pins/, each compared once"
