#!/bin/sh
# Planted mistakes in the kernel: with each one, the proofs of `safety` and `one_round` must no longer
# build. The third leaves the system safe; only `one_round` is false with it. The last is a mistake in
# the statement: if time passing could also move the trap vector, `safety` would be false.
set -e
cd "$(dirname "$0")"
img=Restricted/KernelImage.lean
keep=$(mktemp); cp $img $keep
stm=Restricted/Kernel.lean
keep2=$(mktemp); cp $stm $keep2
trap 'cp $keep $img; cp $keep2 $stm; rm -f $keep $keep2' EXIT
lake build Restricted.KernelOneRound >/dev/null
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
  if lake build Restricted.KernelOneRound >/dev/null 2>&1; then echo "NOT CAUGHT: $4"; exit 1; fi
  echo "caught: $4"
}
plant 101 00098593 000a0593 "write: the driver is given the offset for the block number"
plant 86 01428533 01328533 "read: the block is copied to window + block, not window + offset"
plant 91 00000993 ffb00993 "one round: a read that went well answers EIO"
plant 9 30a01073 00000013 "start code: menvcfg is left as the firmware had it"
cp $keep $img
sed -i 's/^        mtimecmp) }$/        mtimecmp) |>.insert .mtvec mtime }/' $stm
if cmp -s $stm $keep2; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.KernelOneRound >/dev/null 2>&1; then echo "NOT CAUGHT: time"; exit 1; fi
echo "caught: time passing also moves the trap vector"
kp=Restricted/KernelPath.lean
keep3=$(mktemp); cp $kp $keep3
trap 'cp $keep $img; cp $keep2 $stm; cp $keep3 $kp; rm -f $keep $keep2 $keep3' EXIT
cp $keep2 $stm
lake build Restricted.KernelSafe >/dev/null
sed -i 's/^  (0x80000000 ≤ a.toNat ∧ a.toNat < 0x800017a0) ∨/  (0x80000000 ≤ a.toNat ∧ a.toNat < 0x80001580) ∨/' $kp
if cmp -s $kp $keep3; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.KernelSafe >/dev/null 2>&1; then echo "NOT CAUGHT: known"; exit 1; fi
echo "caught: box.S is not counted as a place where our code runs"
cp $keep3 $kp
sm=Restricted/Kernel.lean
cp $keep2 $sm
lake -f lakefile-link.toml build Link.SameMeaning >/dev/null
sed -i 's/^def fullMisa (misa : BitVec 64) : Prop := misa = 0x800000000014112F#64/def fullMisa (misa : BitVec 64) : Prop := misa = 0x800000000014112D#64/' $sm
if cmp -s $sm $keep2; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake -f lakefile-link.toml build Link.SameMeaning >/dev/null 2>&1; then echo "NOT CAUGHT: misa"; exit 1; fi
echo "caught: the full processor is another one than before"
