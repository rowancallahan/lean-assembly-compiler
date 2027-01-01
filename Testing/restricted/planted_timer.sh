#!/bin/sh
# Planted mistakes in box.S's `down`: with each one `timer_fires` must no longer build.
# They fail because the proof pins the words of `down`; the first error is shown.
set -e
cd "$(dirname "$0")"
f=Restricted/BoxCode.lean
keep=$(mktemp); cp $f $keep   # if killed outright: git checkout $f
trap 'cp $keep $f; rm -f $keep' EXIT
lake build Restricted.KernelTimer >/dev/null
plant() { # old new what
  cp $keep $f
  sed -i "s/0x$1#32,/0x$2#32,/" $f
  ! cmp -s $f $keep
  if lake build Restricted.KernelTimer >$keep.log 2>&1; then echo "NOT CAUGHT: $3"; exit 1; fi
  echo "caught: $3 ($(grep -m1 '^error' $keep.log))"
  rm $keep.log
}
plant 30429073 00000013 "down does not set mie"
plant 00d30333 00630333 "down adds mtime to itself: the alarm is far too late"
