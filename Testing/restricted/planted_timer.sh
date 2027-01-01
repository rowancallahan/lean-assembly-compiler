#!/bin/sh
# Planted mistakes in box.S's `down`: with each one the proof of `down`, which `timer_fires` uses, must fail.
# They fail because the proof pins the words of `down`; the first error is shown.
set -e
cd "$(dirname "$0")"
f=Restricted/BoxCode.lean
keep=$(mktemp); cp $f $keep   # if killed outright: git checkout $f
trap 'cp $keep $f; rm -f $keep' EXIT
lake build Restricted.KernelTimer >/dev/null
# the proof of `down`'s steps; building it alone is enough to see the failure, and much quicker
plant() { # old new what
  cp $keep $f
  sed -i "s/0x$1#32,/0x$2#32,/" $f
  if cmp -s $f $keep; then echo "PLANT NOT APPLIED"; exit 1; fi
  if lake build Restricted.WayDown >$keep.log 2>&1; then echo "NOT CAUGHT: $3"; exit 1; fi
  echo "caught: $3 ($(grep -m1 '^error' $keep.log))"
  rm $keep.log
}
plant 30429073 00000013 "down does not set mie"
plant 00d30333 00630333 "down adds mtime to itself: the alarm is far too late"
