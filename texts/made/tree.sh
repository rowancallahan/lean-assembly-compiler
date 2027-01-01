#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# tree.sh OUT TEXT CODE NANO MEMBOUND: as run.sh, but from the program tree on (TREE.md): `Made.made` (the new `Programs.made`, FromTree.lean) and `Made.outcome` in OUT/TreeEnd.lean, for TEXT and the bytes of CODE. No lexer, parser or ownership stage of the compiler is run.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(mkdir -p "$1" && cd "$1" && pwd) N=$(cd "$4" && pwd) M=$(cd "$5" && pwd)/Testing/membound
export TEXT=$(cd "$(dirname "$2")" && pwd)/$(basename "$2") CODE=$(cd "$(dirname "$3")" && pwd)/$(basename "$3")
G=$N/Testing/trialexport; K=$N/../deps/kraken
bash "$H/../../code/at.sh" "$N" cdec48c6ded4c0fd603a08db4990624773d4cbe3
bash "$H/../../code/at.sh" "$K" 120924f904a2c541a446c2cd898a24b44c0181a7
bash "$H/../../code/at.sh" "$5" 7b6031dde931cfe172d1f35b5895adffc9941978
export ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain"); P=$(lean --print-prefix); export PATH=$P/bin:$PATH
export LEAN_PATH=$O:$G/join/x86/.lake/build/lib/lean:$K/.lake/build/lib/lean:$P/lib/lean
lc() { python3 -I "$H/measure.py" "$1" timeout ${TIMEOUT:-1800} lean --tstack=400000 -DmaxRecDepth=100000 -DElab.async=false -DmaxHeartbeats=0 -R "$2" -o "$O/$1.olean" "$2/$1.lean" > "$O/$(basename $1).log" 2>&1 || { head -c 1500 "$O/$(basename $1).log"; echo "BAD  $1"; exit 1; }; tail -1 "$O/$(basename $1).log"; }
mkdir -p "$O/Sparse"; for f in Sparse/Attr Sparse SparseX86; do lc $f "$M" > /dev/null; done
cp "$H"/{FromTree,TreeRead,TreeData,TreeEnd,TreeFiles}.lean "$H/../../code/Same.lean" "$O/"; lc Same "$O" > /dev/null; lc FromTree "$O"
{ echo "import ProofGen"; echo "namespace Txt"; cat "$TEXT"; echo; echo "end Txt"; echo "namespace Txt"; echo "nano_prove check \"$TEXT\""; echo "end Txt"; } > "$O/P.lean"
NANO_TEXT=skip lc P "$O"; lc TreeRead "$O"; lc TreeData "$O"; grep -E "(a|es|ws): " "$O/TreeData.log" || true
stage() { printf 'import TreeRead\nimport TreeData\nimport SparseX86\nset_option autoImplicit false\nopen Made ParSpec\ntheorem %s : %s := by decide +kernel\n' "$1" "$2" > "$O/$1.lean"; lc $1 "$O"; }
stage t_ser "serialize bodies = a"
stage t_ok "OwnSpec.progOk [] [] ks bodies = true ∧ ∀ K ∈ ks, ∀ k ∈ K, k ≤ 2"
stage t_e70 "C.e70 a C.g_999 = es"
stage t_e72 "(C.e72 16777216 es 0 == 0) = false"
stage t_e124 "CS.abs (CS.e124 (CS.ofList es)) = ws"
lc TreeEnd "$O"; lc TreeFiles "$O"
for t in Made.made Made.outcome; do grep -qxF "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$O/TreeFiles.log" || { cat "$O/TreeFiles.log"; echo "BAD  axioms of $t"; exit 1; }; done
! grep -q "sorryAx\|ofReduceBool\|trustCompiler" "$O/TreeFiles.log"
echo "ok   made from the tree, and outcome: $(basename "$TEXT") ($(stat -c %s "$TEXT") bytes), $(stat -c %s "$CODE") bytes of code"
