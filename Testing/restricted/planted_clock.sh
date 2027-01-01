#!/bin/sh
# Planted mistakes in the moving-clock statement (Link/LearnsReal.lean). Each must stop the build.
set -e
cd "$(dirname "$0")"
f=Link/LearnsReal.lean
keep=$(mktemp); cp $f $keep
trap 'cp $keep $f; rm -f $keep' EXIT
log=$(mktemp)
b() { lake -f lakefile-link.toml build Link.LearnsProved >$log 2>&1; }
b
plant() { # sed-script what
  cp $keep $f
  sed -i "$1" $f
  if cmp -s $f $keep; then echo "PLANT NOT APPLIED: $2"; exit 1; fi
  if b; then echo "NOT CAUGHT: $2"; exit 1; fi
  echo "caught: $2"; grep -m2 "^error" $log
}
plant 's/(l ++ \[some k, none\]) { y with s := s'"'"' }/(l ++ [none]) { y with s := s'"'"' }/' \
  "the log without the clock values of the program's steps"
plant 's/RanReal I v blocks x (l ++ \[some k\]) y$/RanReal I v blocks x (l ++ [some k]) { y with s := { y.s with regs := y.s.regs.insert .x5 0#64 } }/' \
  "a skip that also changes a register"
range='/^structure ShowsSameReal/,/^structure Logged/'
plant "$range{/ x l y → /s/x' l y'/x' l' y'/;s/TwoStartsReal I u program x x' →\$/& ∀ l',/}; \
s/ fit t r r'/ fit t l' r r'/" "the two runs may have different logs"
# the walk through box.S must set the alarm: without that the second run does not follow
cp $keep $f
g=Link/Second.lean
keep2=$(mktemp); cp $g $keep2
trap 'cp $keep $f; cp $keep2 $g; rm -f $keep $keep2' EXIT
sed -i "s/^      x'.s.regs.get? .mtimecmp = some c ∧ Clocked x'$/      Clocked x'/" $g
if cmp -s $g $keep2; then echo "PLANT NOT APPLIED: walk"; exit 1; fi
if lake -f lakefile-link.toml build Link.Second >$log 2>&1; then echo "NOT CAUGHT: walk"; exit 1; fi
echo "caught: a walk through box.S that leaves the alarm open"; grep -m2 "^error" $log
# box.S's walk: no later word may store to the timer
h=Link/Walk.lean
keep3=$(mktemp); cp $h $keep3
trap 'cp $keep $f; cp $keep2 $g; cp $keep3 $h; rm -f $keep $keep2 $keep3' EXIT
cp $keep2 $g
sed -i 's/k < 78 → 44 ≤ k →$/k < 78 → 43 ≤ k →/' $h
if cmp -s $h $keep3; then echo "PLANT NOT APPLIED: store"; exit 1; fi
if lake -f lakefile-link.toml build Link.Walk >$log 2>&1; then echo "NOT CAUGHT: store"; exit 1; fi
echo "caught: word 43 counted among the words that do not store"; grep -m2 "^error" $log
