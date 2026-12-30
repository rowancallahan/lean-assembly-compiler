#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# build.sh OUT [TEXT [TO [ROUNDS]]]: TEXT in place of run.S, OUT/TO in place of OUT/p, ROUNDS in place of rounds.lean, for planted mistakes. After nano/build.sh and files/nano/build.sh: OUT/p/save add touch rm mv mkdir rmdir cp cat ls, programs for the sandbox (branch keep_round1_sandbox), each run.S with the nano programs that it needs. gcc and ld only assemble and link. UNPROVEN GLUE.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); R=$(realpath "${2:-$(dirname "$0")/run.S}") L=$(realpath "${4:-$(dirname "$0")/rounds.lean}"); O=$(mkdir -p "$1/${3:-p}" && cd "$1/${3:-p}" && pwd)
cp "$O"/../w/{fat,dir,list,once}.x86 "$O"; cp "${CHANGE:-$O/../f/change.x86}" "$O/change.x86"      # CHANGE: a nano program with a planted mistake
python3 - "$H/../Change.lean" > "$O/reasons.inc" <<'P'
import re, sys      # the sentences of Reason.text, in the order of the numbers of change.lean; then those of rounds.lean, 9 is `unable` in run.S
t = open(sys.argv[1]).read(); d = dict(re.findall(r'^  \| \.(\w+) => "([^"\\]*)"$', t[t.index("def Reason.text"):], re.M)); l = ["damaged", "twice", "illegal", "full", "crowded", "tooLong"]; assert sorted(d) == sorted(l), d
print("reasons: .long " + ", ".join([f"r_{n} - reasons" for n in l] + [f"{n} - reasons" for n in "t_broken t_long 0 t_usage t_name t_else t_many t_deep t_noflush".replace("0", "t_broken").split()])); [print(f'r_{n}: .asciz "{d[n]}\\n"') for n in l]
P
B=$(mktemp -d); trap 'rm -r "$B"' EXIT; sed '/^def main/,$d; /^\/-- base.lean CODEDIR/d' "$H/../../start/base.lean" > "$B/BaseCode.lean"; (cd "$B"; lean -o BaseCode.olean BaseCode.lean); LEAN_PATH=$B:$(lean --print-prefix)/lib/lean lean --run "$L" > "$O/rounds.bin"      # the same BaseCode.lean as in check.sh
! sed 's@/\*.*\*/@@' "$R" | grep -nwE "rep|repe|repz|repne|repnz" || { echo "$R: rep"; exit 1; }
cd "$O"; for c in save add touch rm mv mkdir rmdir cp cat ls; do gcc -c -DIS_$c -I"$O" "$R" -o $c.o; ld -Ttext 0x80000000 -e 0x80000000 --oformat binary $c.o -o $c; [ "$(stat -c %s $c)" -le 1048576 ]; rm $c.o; done; ls -l save cat ls | awk '{print $9 ": " $5 " bytes"}'
[ $# -gt 1 ] || python3 - <<'P'
# not for planted mistakes: where the pieces lie, as `Loaded` and `Room` in code/Carry86.lean want it, in each program that changes files
import re, subprocess
def names(piece):      # the instructions of a piece that is all code
    s = subprocess.run(["objdump", "-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn", piece], check=True, capture_output=True, text=True).stdout
    l = re.findall(r"^ +[0-9a-f]+:\t(.*)$", s, re.M); assert len(l) > 200, piece; return l
# in the middle of these the processor can be interrupted, which code/Rep.lean allows, but these programs do not need it. For run.S see the grep above; rounds.bin has zeros between its instructions, and each of these is proved to be one of Kraken's (code/Carry86.lean)
for piece in "change.x86 fat.x86 dir.x86 once.x86 list.x86".split():
    l = names(piece); bad = [x for x in l if re.search(r"\brep|\b(movs|stos|lods|scas|cmps|ins|outs)\b|\(bad\)", x)]; assert not bad, (piece, bad[:3])
rounds, change = open("rounds.bin", "rb").read(), open("change.x86", "rb").read(); assert len(rounds) == 2018, "all_length in code/Carry86.lean says another number"
for name in "save add touch rm mv mkdir rmdir cp cat ls".split():
    b = open(name, "rb").read(); at = b.index(change)
    assert b[0x1000:0x1000 + len(rounds)] == rounds and at == 0x2000 and at + len(change) <= 0x1FF000 and b[0x10:0x15] == bytes([0xCD, 0x80, 0x41, 0xFF, 0xE7]) and b[:2] == bytes([0x49, 0xBA]) and b[10] == 0xE9 and 15 + int.from_bytes(b[11:15], 'little') == 0x1000, name
    assert int.from_bytes(b[2:10], 'little') == 16 + {'save': 0, 'add': 1, 'touch': 6, 'rm': 2, 'mv': 3, 'mkdir': 4, 'rmdir': 5, 'cp': 10, 'cat': 8, 'ls': 9}[name], name
P
