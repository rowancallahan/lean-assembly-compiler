#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# base.sh OUT LEANDIR GREEN: after check.sh (which made LEANDIR) and x86.sh: the theorem `trusted_screen` of code/Image.lean, about the bytes of start/base.lean on Kraken's model of x86-64, with every theorem that it stands on. Made in OUT/base.
# Our proofs are checked a second time here, with nano's own compiled copy of its prelude in place of its text: only so do they and nano's library go together.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport O=$(mkdir -p "$1/base" && cd "$1/base" && pwd); K=$G/../../../deps/kraken; J=$G/join/x86
[ "$(git -C "$G" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$G" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $G" >&2; exit 1; }
[ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && git -C "$K" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $K" >&2; exit 1; }
export MORE=$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
put() { cat > "$O/$1.new"; if cmp -s "$O/$1.new" "$O/$1"; then rm "$O/$1.new"; else mv "$O/$1.new" "$O/$1"; fi; }
mine="Part Sem86 Bytes Early86 Start86 Calls86 System Image Meets"; names=$(sed -n 's/^all: //p' "$L/Makefile" | sed 's/\.olean//g')
R=$G/../../Nano/Main/Prelude.lean; n=$(wc -l < "$R"); cmp <(head -n "$n" "$L/Tools.lean") "$R"
{ echo "import Nano.Main.Prelude"; tail -n +$((n + 1)) "$L/Tools.lean"; } | put Tools.lean
for f in $names; do [ $f = Tools ] || put $f.lean < "$L/$f.lean"; done; for f in $mine; do put $f.lean < "$H/$f.lean"; done; put one.sh < "$H/../one.sh"
{ sed "1s/\$/ $(printf '%s.olean ' $mine)/" "$L/Makefile"; for f in $mine; do echo "$f.olean: $f.lean one.sh $(for i in $(sed -n 's/^import //p' "$H/$f.lean"); do case " $names $mine " in *" $i "*) echo "$i.olean";; esac; done | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$f"; done; } | put Makefile
make -s -C "$O" -j4
LEAN_PATH=$O:$MORE lean --run "$H/../there.lean" $names $mine
