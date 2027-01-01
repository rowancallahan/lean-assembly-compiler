#!/bin/sh
# Planted mistake in `UserSame`: it must not be provable that the two runs end in EQUAL memory
# (they differ outside the window from the start).
set -e
cd "$(dirname "$0")"
f=Restricted/AlikePlan.lean
keep=$(mktemp); cp $f $keep
trap 'cp $keep $f; rm -f $keep' EXIT
lake build Restricted.AlikeUser >/dev/null
sed -i 's/      Agree lo hi w w.$/      w.mem = w'"'"'.mem/' $f
! cmp -s $f $keep
if lake build Restricted.AlikeUser >/dev/null 2>&1; then echo "NOT CAUGHT"; exit 1; fi
echo "caught: the ends have equal memory everywhere"
g=Restricted/AlikeTime.lean
keep2=$(mktemp); cp $g $keep2
trap 'cp $keep $f; cp $keep2 $g; rm -f $keep $keep2' EXIT
cp $keep $f
lake build Restricted.AlikeTime >/dev/null
sed -i 's/Agree lo hi s t → Sched l t w'"'"' → Agree lo hi w w'"'"' := by$/Agree lo hi s t → ∀ l'"'"', Sched l'"'"' t w'"'"' → Agree lo hi w w'"'"' := by/' $g
! cmp -s $g $keep2
if lake build Restricted.AlikeTime >/dev/null 2>&1; then echo "NOT CAUGHT: time"; exit 1; fi
echo "caught: the two runs may have different schedules of time"
