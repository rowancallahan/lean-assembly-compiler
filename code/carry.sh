#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# carry.sh OUT LEANDIR GREEN: after check.sh (which made LEANDIR) and change.sh OUT: the theorem of Carry86.lean, about the bytes of files/process/rounds.lean and of the nano program together, on Kraken's model of x86-64. Made in OUT/carry.
# As in base.sh, our proofs are checked again beside nano's own compiled prelude.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport C=$(cd "$1/code" && pwd) O=$(mkdir -p "$1/carry" && cd "$1/carry" && pwd); K=$G/../../../deps/kraken; J=$G/join/x86
[ "$(git -C "$G" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$G" diff --quiet HEAD
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && git -C "$K" diff --quiet HEAD
export MORE=$C:$C/change.d:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
put() { sed 's/^import Reads$/import BaseReads/' > "$O/$1.new"; if cmp -s "$O/$1.new" "$O/$1"; then rm "$O/$1.new"; else mv "$O/$1.new" "$O/$1"; fi; }      # code/ and proofs/ both have a file Reads; the one of proofs/ gets another name here
need() { case " $all " in *" $1 "*) return 0;; esac; for i in $(sed -n 's/^import //p' "$L/$1.lean"); do [ ! -f "$L/$i.lean" ] || need "$i"; done; all+=" $1"; }
all=; for f in CarryBegin Machine Moves; do need $f; done; mine="Part Sem86 Bytes Change86 Carry86"
for f in $all; do case $f in Tools) put Tools.lean < "$C/Tools.lean";; Reads) put BaseReads.lean < "$L/Reads.lean";; *) put $f.lean < "$L/$f.lean";; esac; done; for f in $mine; do put $f.lean < "$H/$f.lean"; done; put one.sh < "$H/../one.sh"
all="${all/ Reads / BaseReads }$(printf ' %s' $mine)"
# Lean takes the first module with a name, and does not say so if a proof was made with another one
for f in $all; do for d in "$C" "$C/change.d"; do [ ! -f "$d/$f.lean" ] || [ $f = Change86 ] || cmp "$d/$f.lean" "$O/$f.lean"; done; done
{ echo "all:$(printf ' %s.olean' $all)"; for f in $all; do echo "$f.olean: $f.lean one.sh$(for i in $(sed -n 's/^import //p' "$O/$f.lean"); do case " $all " in *" $i "*) printf ' %s.olean' $i;; esac; done)"; printf '\t@bash one.sh %s\n' "$f"; done; } | put Makefile
make -s -C "$O" -j4
