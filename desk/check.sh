#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# check.sh OUTDIR NANO: checks spec/ and proofs/, with the programs of nano/ each in its own namespace behind nano's prelude; fails at the first mistake, a `sorry`, or an axiom beyond Lean's three. NANO: a worktree at cdec48c6. As ../check.sh, whose one.sh it uses.
set -euo pipefail
cd "$(dirname "$0")"; N=$(cd "$2" && pwd); O=$(mkdir -p "$1" && cd "$1" && pwd)
[ "$(git -C "$N" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ]; git -C "$N" diff --quiet HEAD
put() { cat > "$O/$1.new"; if cmp -s "$O/$1.new" "$O/$1"; then rm "$O/$1.new"; else mv "$O/$1.new" "$O/$1"; fi; }
cat "$N/Nano/Main/Prelude.lean" | put Prelude.lean
{ echo "import Prelude"; cat nano/lib/tree.lean; } | put ProgramTree.lean
for t in step:Step paint:Paint desk:Loop; do n=${t#*:}; t=${t%:*}; { echo "import ProgramTree"; echo "namespace $n"; cat nano/$t.lean; echo "end $n"; } | put Program${t^}.lean; done
S=../spec/Session.lean P=../proofs/Picture.lean      # the marks of the trusted screen, word for word: what a byte looks like, and the proof that two texts never look the same
{ echo "namespace Look"; sed -n '/^abbrev Text /p; /^def txt /p; /^structure Cell where/,/^deriving DecidableEq/p; /^def hex /,/^    c ++ draw /p' $S; sed -n '/^def Good /p; /^theorem hex_good/,/^\/-- cells that a line/{/^\/-- cells/!p}; /^def first /,/^theorem digits_small/{/^theorem digits_small/!p}' $P; echo "end Look"; } | put Marked.lean
names="Prelude ProgramTree ProgramStep ProgramPaint ProgramDesk Marked"; for f in spec/*.lean proofs/*.lean; do [ -f "$f" ] || continue; n=$(basename "$f" .lean); put "$n.lean" < "$f"; names+=" $n"; done
{ echo "all: $(printf '%s.olean ' $names)"; for n in $names; do echo "$n.olean: $n.lean one.sh $(sed -n 's/^import //p' "$O/$n.lean" | sed 's/$/.olean/' | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$n"; done; } | put Makefile
put one.sh < ../one.sh
make -s -C "$O" -j4
