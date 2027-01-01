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
if cmp -s $f $keep; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.AlikeUser >/dev/null 2>&1; then echo "NOT CAUGHT"; exit 1; fi
echo "caught: the ends have equal memory everywhere"
g=Restricted/AlikeTime.lean
keep2=$(mktemp); cp $g $keep2
trap 'cp $keep $f; cp $keep2 $g; rm -f $keep $keep2' EXIT
cp $keep $f
lake build Restricted.AlikeTime >/dev/null
sed -i 's/Agree lo hi s t → Sched l t w'"'"' → Agree lo hi w w'"'"' := by$/Agree lo hi s t → ∀ l'"'"', Sched l'"'"' t w'"'"' → Agree lo hi w w'"'"' := by/' $g
if cmp -s $g $keep2; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.AlikeTime >/dev/null 2>&1; then echo "NOT CAUGHT: time"; exit 1; fi
echo "caught: the two runs may have different schedules of time"
h=Restricted/AlikeUp.lean
keep3=$(mktemp); cp $h $keep3
trap 'cp $keep $f; cp $keep2 $g; cp $keep3 $h; rm -f $keep $keep2 $keep3' EXIT
cp $keep2 $g
lake build Restricted.AlikeUp >/dev/null
sed -i 's/∀ i, 0x80400000 ≤ i → i < 0x80410000 → m\[i\]/∀ i, 0x80400000 ≤ i → i < 0x80410001 → m[i]/' $h
if cmp -s $h $keep3; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.AlikeUp >/dev/null 2>&1; then echo "NOT CAUGHT: up"; exit 1; fi
echo "caught: the windows are equal one byte past the window"
r=Restricted/AlikeRounds.lean
keep4=$(mktemp); cp $r $keep4
trap 'cp $keep $f; cp $keep2 $g; cp $keep3 $h; cp $keep4 $r; rm -f $keep $keep2 $keep3 $keep4' EXIT
cp $keep3 $h
lake build Restricted.AlikeRounds >/dev/null
sed -i 's/^  (z.out <+: z'"'"'.out ∨ z'"'"'.out <+: z.out) ∧$/  z.out = z'"'"'.out ∧/' $r
if cmp -s $r $keep4; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.AlikeRounds >/dev/null 2>&1; then echo "NOT CAUGHT: rounds"; exit 1; fi
echo "caught: at every moment both have shown exactly the same"
k=Restricted/AlikeKernel.lean
keep5=$(mktemp); cp $k $keep5
trap 'cp $keep $f; cp $keep2 $g; cp $keep3 $h; cp $keep4 $r; cp $keep5 $k; rm -f $keep $keep2 $keep3 $keep4 $keep5' EXIT
cp $keep4 $r
lake build Restricted.AlikeKernel >/dev/null
sed -i 's/^  disk : ∀ b, may u.read b → c.disk b = c'"'"'.disk b$//; s/^  have disk : ∀ b, may u.read b → c.disk b = c'"'"'.disk b := fun b m => by$/  have disk : ∀ b, c.disk b = c'"'"'.disk b := fun b => by/' $k
if cmp -s $k $keep5; then echo "PLANT NOT APPLIED"; exit 1; fi
if lake build Restricted.AlikeKernel >/dev/null 2>&1; then echo "NOT CAUGHT: kernel"; exit 1; fi
echo "caught: the two disks are equal in every block, also unreadable ones"
