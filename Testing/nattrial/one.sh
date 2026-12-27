#!/bin/bash
# one.sh: reads bodies of `m` (or programs, `;;` = newline), one per line; prints what the tool says
H=$(cd "$(dirname "$0")" && pwd); export LEAN_PATH=$H/.lake/build/lib/lean NANO_TEXT_LIMIT=${NANO_TEXT_LIMIT:-0}; W=$(mktemp -d)
while IFS= read -r l; do case "$l" in def*|structure*|inductive*) b="$l";; *) b="def m (x : List UInt8) : List UInt8 := put [] ($l)";; esac
printf 'import NatGen\nnamespace NanoUser\n%s\nend NanoUser\nnamespace NanoUser\nnat_prove "%s/t"\nend NanoUser\n' "${b//;;/$'\n'}" $W > $W/t.lean
o=$(lean --tstack=400000 -DElab.async=false -DmaxRecDepth=100000 $W/t.lean 2>&1); echo "$l"; echo "   => $(tr '\n' ' ' <<< "$o" | grep -o 'nat_prove ok.*kernel [0-9]* ms\|error.*' | cut -c1-${C:-300}) $(grep -c "out of bounds\|PANIC" <<< "$o") panics"; done
