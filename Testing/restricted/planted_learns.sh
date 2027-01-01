#!/bin/sh
# Planted mistakes in the kernel that would let the program learn what it must not: with each one
# `learns` must no longer build (the place of the first error is printed). The same kind of mistake
# as a false SYSTEM, refused as a statement, is in Restricted/AlikePlants.lean.
set -e
cd "$(dirname "$0")"
img=Restricted/KernelImage.lean
keep=$(mktemp); cp $img $keep; log=$(mktemp)
trap 'cp $keep $img; rm -f $keep $log' EXIT
lake build Restricted.AlikeKernel Restricted.AlikePlants >/dev/null
plant() { # index old new what
  cp $keep $img
  python3 -I - "$1" "$2" "$3" <<'P'
import re, sys
k, old, new = int(sys.argv[1]), sys.argv[2], sys.argv[3]
f = 'Restricted/KernelImage.lean'
s = open(f).read()
m = list(re.finditer(r'0x[0-9a-f]{8}#32', s))[k]
assert m.group() == '0x%s#32' % old, m.group()
open(f, 'w').write(s[:m.start()] + '0x%s#32' % new + s[m.end():])
P
  if lake build Restricted.AlikeKernel >$log 2>&1; then echo "NOT CAUGHT: $4"; exit 1; fi
  echo "caught: $4: $(grep -m1 -o '^error: Restricted/[A-Za-z]*.lean:[0-9]*' $log)"
}
plant 80 00098593 00198593 "read: the block AFTER the asked one is handed to the program"
plant 91 00000993 00000013 "read: the answer register is not set, the last one stands"
plant 109 20000293 20100293 "copy: one byte more than the block goes to the program"
