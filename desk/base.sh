#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# base.sh OUTDIR CHK NANO [x86]: the proof about the machine code of this base, as far as it goes (DESKTOP_BASE.md): the modules of ../proofs about the trusted base, for the changed text (replay.py), and what is new, in base/. CHK: made by check.sh. A minute the first time.
# `x86`: also down to the bytes, on Kraken's model; for this desk/x86.sh must have run once
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) C=$(cd "$2" && pwd) N=$(cd "$3" && pwd) X=${4:-}; . "$H/commits.sh"; nano_at "$N"; [ "$X" != x86 ] || kraken_at "$N/../deps/kraken"; mkdir -p "$1"; cd "$1"; cp "$H/../one.sh" .
put() { cat > new; if cmp -s new "$1"; then rm new; else mv new "$1"; fi; }
for f in "$C"/*.lean; do case $f in *.ax.lean) ;; *) put "$(basename "$f")" < "$f";; esac; done
[ "$X" != x86 ] || { echo "import Nano.Main.Prelude" | put Prelude.lean; G=$N/Testing/trialexport; export MORE=$G/join/x86/.lake/build/lib/lean:$N/../deps/kraken/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean; }      # nano's own compiled copy of its prelude, as in ../code/base.sh
python3 "$H/replay.py" . $X
names=$(ls ./*.lean | sed 's|./||; s/\.lean//' | grep -v '\.ax$')
{ echo "all: $(printf '%s.olean ' $names)"; for n in $names; do echo "$n.olean: $n.lean $(sed -n 's/^import //p' $n.lean | while read -r i; do [ ! -f $i.lean ] || echo $i.olean; done | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$n"; done; } | put Makefile
make -s -j4
