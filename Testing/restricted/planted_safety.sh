#!/bin/sh
# Planted mistakes in the kernel: with each one, the proof of `safety` must no longer build.
set -e
cd "$(dirname "$0")"
img=Restricted/KernelImage.lean
keep=$(mktemp); cp $img $keep
trap 'cp $keep $img; rm -f $keep' EXIT
lake build Restricted.KernelSafe >/dev/null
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
  if lake build Restricted.KernelSafe >/dev/null 2>&1; then echo "NOT CAUGHT: $4"; exit 1; fi
  echo "caught: $4"
}
plant 101 00098593 000a0593 "write: the driver is given the offset for the block number"
plant 86 01428533 01328533 "read: the block is copied to window + block, not window + offset"
