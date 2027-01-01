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
