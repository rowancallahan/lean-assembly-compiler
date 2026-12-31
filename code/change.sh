#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# change.sh OUT LEANDIR GREEN: after check.sh (which made LEANDIR) and files/nano/build.sh OUT: the theorems of Change86.lean about the machine code that nano's compiler gives for files/nano/change.lean, on Kraken's model of x86-64.
# GREEN and Kraken as for x86.sh; what is not built there yet is built (45 minutes). Our proofs about the rounds are checked again beside nano's own compiled prelude, as in base.sh: OUT/rounds.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport; K=$G/../../../deps/kraken; J=$G/join/x86
[ "$(git -C "$G" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$G" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $G" >&2; exit 1; }
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && git -C "$K" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $K" >&2; exit 1; }
mkdir -p "$O/w" "$O/rounds"; "$H/../files/nano/text.sh" | cmp - "$O/f/change.lean"; cmp -s "$O/f/change.lean" "$O/w/change.lean" || cp "$O/f/change.lean" "$O/w/change.lean"
ONLY=change "$H/run.sh" "$O" "$L" "$G/../.."
export ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain"); (cd "$J" && lake build > "$O/code/x86.log" 2>&1) || { tail -5 "$O/code/x86.log"; exit 1; }
export MORE=$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
# the files that NanoParts stands on
need() { case " $all " in *" $1 "*) return 0;; esac; for i in $(sed -n 's/^import //p' "$L/$1.lean"); do [ ! -f "$L/$i.lean" ] || need "$i"; done; all+=" $1"; }
all=; need NanoParts; put() { cat > "$O/rounds/$1.new"; if cmp -s "$O/rounds/$1.new" "$O/rounds/$1"; then rm "$O/rounds/$1.new"; else mv "$O/rounds/$1.new" "$O/rounds/$1"; fi; }
for f in $all; do [ $f = Tools ] || put $f.lean < "$L/$f.lean"; done; put Tools.lean < "$O/code/Tools.lean"; put one.sh < "$H/../one.sh"
{ echo "all:$(printf ' %s.olean' $all)"; for f in $all; do echo "$f.olean: $f.lean one.sh$(for i in $(sed -n 's/^import //p' "$O/rounds/$f.lean"); do case " $all " in *" $i "*) printf ' %s.olean' $i;; esac; done)"; printf '\t@bash one.sh %s\n' "$f"; done; } | put Makefile
make -s -C "$O/rounds" -j4
export LEAN_PATH=$O/rounds:$O/code:$O/code/change.d:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$MORE; cd "$O/code"
cp "$H/Sem86.lean" .; lean -o Sem86.olean Sem86.lean
{ cat "$H/Change86.lean"; T=$(sed -n 's/^theorem \([A-Za-z0-9_]*\).*/\1/p' "$H/Change86.lean"); for t in $T; do echo "#print axioms Files.$t"; done; } > Change86.lean
lean --tstack=400000 -DmaxRecDepth=100000 -o Change86.olean Change86.lean > Change86.out 2>&1 || { head -c 3000 Change86.out; echo "BAD  change"; exit 1; }
[ "$(grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$" Change86.out)" = "$(grep -c '^#print' Change86.lean)" ] || { head -c 3000 Change86.out; echo "BAD  change: axioms"; exit 1; }
lean --run "$H/../there.lean" Change86
echo "ok   change: code_ends, code_strikes"
