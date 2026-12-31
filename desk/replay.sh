#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# replay.sh OUTDIR NANO [x86]: which proofs about the machine code of the trusted base hold for the changed one too? Lean checks them anew, on the changed text; a minute. `x86`: also those that go down to the bytes, on Kraken's model; for this desk/x86.sh must have run once. This is NOT a proof of the changed base: DESKTOP_BASE.md says what is missing.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) N=$(cd "$2" && pwd) X=${3:-}; mkdir -p "$1"; cd "$1"; cp "$H/../one.sh" .
python3 "$H/replay.py" .; "$H/../spec/tools.sh" "$N" > Tools.lean; { echo "import Tools"; echo "namespace Drive"; cat "$H/../nano/drive.lean"; echo "end Drive"; } > ProgramDrive.lean      # Base.lean speaks of drive's `rcd`, the same function as in desk.lean
if [ "$X" = x86 ]; then      # nano's own compiled copy of its prelude in place of its text, as in ../code/base.sh
  R=$N/Nano/Main/Prelude.lean; n=$(wc -l < "$R"); cmp <(head -n "$n" Tools.lean) "$R"; { echo "import Nano.Main.Prelude"; tail -n +$((n + 1)) Tools.lean; } > Tools.new; mv Tools.new Tools.lean
  for f in Part Sem86 Bytes Calls86; do sed 's/0x11000/0x101000/g' "$H/../code/$f.lean" > $f.lean; done
  G=$N/Testing/trialexport; export MORE=$G/join/x86/.lake/build/lib/lean:$N/../deps/kraken/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
fi
names=$(ls ./*.lean | sed 's|./||; s/\.lean//' | grep -v '\.ax$')
{ echo "all: $(printf '%s.olean ' $names)"; for n in $names; do echo "$n.olean: $(sed -n 's/^import //p' $n.lean | while read -r i; do [ ! -f $i.lean ] || echo $i.olean; done | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$n"; done; } > Makefile
make -s -j4
