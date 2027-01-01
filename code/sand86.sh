#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# sand86.sh OUT LEANDIR NANO: after check.sh (which made LEANDIR): the machine code of sandbox/base.lean on Kraken's model of x86-64: code/Sand86.lean, Met86.lean, Two86.lean, Line86.lean, Loaded86.lean, Good86.lean, Claims86.lean and Press86.lean, with every theorem that they stand on. Made in OUT/sand86.
# As base.sh does for the trusted screen: our proofs are checked a second time, with nano's own compiled copy of its prelude in place of its text. nano's proofs for x86-64 are built here if they are not (30 minutes of processor time).
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport O=$(mkdir -p "$1/sand86" && cd "$1/sand86" && pwd); K=$G/../../../deps/kraken; J=$G/join/x86
bash "$H/at.sh" "$G" cdec48c6ded4c0fd603a08db4990624773d4cbe3
bash "$H/at.sh" "$K" 120924f904a2c541a446c2cd898a24b44c0181a7
(cd "$J" && ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain") lake build > "$O/nano.log" 2>&1) || { tail -5 "$O/nano.log"; exit 1; }
export MORE=$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
put() { cat > "$O/$1.new"; if cmp -s "$O/$1.new" "$O/$1"; then rm "$O/$1.new"; else mv "$O/$1.new" "$O/$1"; fi; }
mine="Part SandBytes SandCalls Sand86 Met86 Two86 Line86 Loaded86 Good86 Claims86 Press86"; also="Granted Returns Deals2 Deals3 Deals4 Waits Deals Hears NoKeys Rounded Counted Boots2 Disk1"      # of proofs/, for level/runs.sh
names=$(sed -n 's/^all: //p' "$L/Makefile" | sed 's/\.olean//g')
R=$G/../../Nano/Main/Prelude.lean; n=$(wc -l < "$R"); cmp <(head -n "$n" "$L/Tools.lean") "$R"
{ echo "import Nano.Main.Prelude"; tail -n +$((n + 1)) "$L/Tools.lean"; } | put Tools.lean
for f in $names; do [ $f = Tools ] || put $f.lean < "$L/$f.lean"; done; for f in Part Sand86 Met86 Two86 Line86 Loaded86 Good86 Claims86 Press86; do put $f.lean < "$H/$f.lean"; done; python3 "$H/sand86.py" "$O"; put one.sh < "$H/../one.sh"
{ sed "1s/.*/all: $(printf '%s.olean ' $mine $also)/" "$L/Makefile"; for f in $mine; do echo "$f.olean: $f.lean one.sh $(for i in $(sed -n 's/^import //p' "$O/$f.lean"); do case " $names $mine " in *" $i "*) echo "$i.olean";; esac; done | tr '\n' ' ')"; printf '\t@bash one.sh %s\n' "$f"; done; } | put Makefile
make -s -C "$O" -j${JOBS:-4} ${ONLY:-all}
[ -n "${ONLY:-}" ] || (cd "$O" && LEAN_PATH=.:$MORE "$H/../pins/pins.sh" sand86)
