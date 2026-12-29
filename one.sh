# SPDX-License-Identifier: GPL-2.0-only
# one.sh NAME: for check.sh and code/base.sh (MORE: where else modules are): checks NAME.lean in this directory, with the axioms of each of its theorems (nano's own files: only that Lean accepts them; nano's prove.sh looks at their axioms, and the theorems here that use them are looked at)
set -euo pipefail; n=$1; export LEAN_PATH=.${MORE:+:$MORE}; rm -f $n.olean
t=$([ $n = Tools ] || [ $n = ProgramFat ] || sed -n "s/^theorem \([A-Za-z0-9_'.]*\).*/\1/p" $n.lean); { cat $n.lean; sed -n 's/^namespace \([A-Za-z0-9.]*\)$/open \1/p' $n.lean; for x in $t; do echo "#print axioms $x"; done; } > $n.ax.lean
lean -M 8000 -Dlinter.all=false -DmaxRecDepth=100000 -o $n.tmp $n.ax.lean > $n.out 2>&1 || { grep -v "depends on axioms\|does not depend" $n.out | head -${L:-60}; echo "FAIL $n"; exit 1; }
! grep -q sorry $n.out || { echo "FAIL $n: sorry"; exit 1; }
tr '\n' ' ' < $n.out | { grep -o 'depends on axioms: \[[^]]*' || true; } | sed 's/.*\[//' | tr -d ' ' | tr , '\n' | sort -u | { grep -vxE 'propext|Classical.choice|Quot.sound' || true; } | { ! grep .; } || { echo "FAIL $n: axioms"; exit 1; }
mv $n.tmp $n.olean; echo "ok $n: $(echo "$t" | wc -w) theorems"
