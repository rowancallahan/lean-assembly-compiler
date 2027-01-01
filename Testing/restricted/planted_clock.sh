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
range='/^structure LearnsNothingReal/,/^structure Logged/'
plant "$range{/ x l y → /s/x' l y'/x' l' y'/;s/TwoStartsReal I u program x x' →\$/& ∀ l',/}; \
s/ fit t r r'/ fit t l' r r'/" "the two runs may have different logs"
