#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUT [TEXT [TO [ROUNDS]]]: TEXT in place of run.S, OUT/TO in place of OUT/p, ROUNDS in place of rounds.lean, for planted mistakes. After nano/build.sh and files/nano/build.sh: OUT/p/save add touch rm mv mkdir rmdir cp cat ls, programs for the sandbox (branch keep_round1_sandbox), each run.S with the nano programs that it needs. gcc and ld only assemble and link. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$(realpath "${2:-$(dirname "$0")/run.S}") L=$(realpath "${4:-$(dirname "$0")/rounds.lean}"); O=$(mkdir -p "$1/${3:-p}" && cd "$1/${3:-p}" && pwd)
cp "$O"/../w/{fat,dir,list,once}.x86 "$O/../f/change.x86" "$O"
python3 - "$H/../Change.lean" > "$O/reasons.inc" <<'P'
import re, sys      # the sentences of Reason.text, in the order of the numbers of change.lean; then those of rounds.lean, 9 is `unable` in run.S
t = open(sys.argv[1]).read(); d = dict(re.findall(r'^  \| \.(\w+) => "([^"\\]*)"$', t[t.index("def Reason.text"):], re.M)); l = ["damaged", "twice", "illegal", "full", "crowded", "tooLong"]; assert sorted(d) == sorted(l), d
print("reasons: .long " + ", ".join([f"r_{n} - reasons" for n in l] + [f"{n} - reasons" for n in "t_broken t_long 0 t_usage t_name t_else t_many t_deep t_noflush".replace("0", "t_broken").split()])); [print(f'r_{n}: .asciz "{d[n]}\\n"') for n in l]
P
B=$(mktemp -d); trap 'rm -r "$B"' EXIT; sed '/^def main/,$d; /^\/-- base.lean CODEDIR/d' "$H/../../start/base.lean" > "$B/BaseCode.lean"; (cd "$B"; lean -o BaseCode.olean BaseCode.lean); LEAN_PATH=$B:$(lean --print-prefix)/lib/lean lean --run "$L" > "$O/rounds.bin"      # the same BaseCode.lean as in check.sh
cd "$O"; for c in save add touch rm mv mkdir rmdir cp cat ls; do gcc -c -DIS_$c -I"$O" "$R" -o $c.o; ld -Ttext 0x80000000 -e 0x80000000 --oformat binary $c.o -o $c; [ "$(stat -c %s $c)" -le 1048576 ]; rm $c.o; done; ls -l save cat ls | awk '{print $9 ": " $5 " bytes"}'
[ $# -gt 1 ] || python3 - <<'P'
# not for planted mistakes: where the pieces lie, as `Loaded` and `Room` in code/Carry86.lean want it, in each program that changes files
rounds, change = open("rounds.bin", "rb").read(), open("change.x86", "rb").read(); assert len(rounds) == 1598, "all_length in code/Carry86.lean says another number"
for name in "save add touch rm mv mkdir rmdir cp cat ls".split():
    b = open(name, "rb").read(); at = b.index(change)
    assert b[0x1000:0x1000 + len(rounds)] == rounds and at >= 0x163E and at % 4 == 0 and at + len(change) <= 0x2000000 and bytes([0xCD, 0x80, 0x41, 0xFF, 0xE7]) in b[:0x1000], name
P
