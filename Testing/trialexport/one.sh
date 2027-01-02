#!/bin/bash
# TRIAL: one.sh: reads bodies of `m` (or whole programs, `;;` for a newline) on stdin, one per line, and prints what the tool says (needs LEAN_PATH as in prove.sh)
W=$(mktemp -d); while IFS= read -r l; do case "$l" in def*|structure*|inductive*|class*|instance*|namespace*|open*) b="$l";; *) b="def m (x : List UInt8) : List UInt8 := put [] ($l)";; esac
printf 'import ProofGen\nnamespace NanoUser\n%s\nend NanoUser\nnamespace NanoUser\nnano_prove gen "%s/t"\nend NanoUser\n' "${b//;;/$'\n'}" $W > $W/t.lean
echo "$l"; echo "   => $(lean -DElab.async=false -DmaxRecDepth=100000 $W/t.lean 2>&1 | tr '\n' ' ' | grep -o 'nano_prove ok.*kernel [0-9]* ms\|error.*' | cut -c1-${C:-330})"; done
