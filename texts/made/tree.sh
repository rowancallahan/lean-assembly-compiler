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
cp "$H"/{FromTree,TreeRead,TreeData,GenSteps,TrSteps,Split,Join,TreeEnd,TreeFiles}.lean "$H/../../code/"{Same,TextReads}.lean "$O/"; lc Same "$O" > /dev/null; lc TextReads "$O" > /dev/null; lc FromTree "$O"
{ echo "import ProofGen"; echo "namespace Txt"; sed 's/\bover\b/«over»/g' "$TEXT"; echo; echo "end Txt"; echo "namespace Txt"; echo "nano_prove check \"$TEXT\""; echo "end Txt"; } > "$O/P.lean"
NANO_TEXT=skip lc P "$O"; lc TreeRead "$O"; lc TreeData "$O"; grep -E "(a|es|ws): " "$O/TreeData.log" || true
stage() { printf 'import TreeRead\nimport TreeData\nimport SparseX86\nset_option autoImplicit false\nopen Made ParSpec\ntheorem %s : %s := by decide +kernel\n' "$1" "$2" > "$O/$1.lean"; lc $1 "$O"; }
stage t_ser "serialize bodies = a"
stage t_ok "OwnSpec.progOk [] [] ks bodies = true ∧ ∀ K ∈ ks, ∀ k ∈ K, k ≤ 2"
export COUNTS="$O/counts"; lc GenSteps "$O"; lc TrSteps "$O"; lc Split "$O"; read -r n1 n2 n3 n4 < "$COUNTS"
piece() { printf 'import Split\nset_option autoImplicit false\nopen Made\ntheorem Made.%s : %s := %s\n' "$1" "$2" "$3" > "$O/$1.lean"; }
: > "$O/Pieces.lean"; names=()
for ((i = 0; i < n1; i++)); do piece g$i "gIter a ${STEP:-25} s$i = s$((i + 1))" "by decide +kernel"; names+=(g$i); done
for ((i = 0; i < n2; i++)); do piece p$i "iter122 (CS.ofList es) (CS.ssize (CS.ofList es)) ${TSTEP:-200} t$i = t$((i + 1))" "tsEq_sound _ _ (by decide +kernel)"; names+=(p$i); done
for ((i = 0; i < n3; i++)); do piece q$i "iter123 (CS.ofList es) (CS.ssize (CS.ofList es)) t$n2.z ${TSTEP:-200} u$i = u$((i + 1))" "tsEq_sound _ _ (by decide +kernel)"; names+=(q$i); done
for ((i = 0; i < n4; i++)); do piece w$i "wIter a ${WSTEP:-100} v$i = v$((i + 1))" "by decide +kernel"; names+=(w$i); done
# the checks that are no piece of a loop
k='by decide +kernel'; S='(CS.ssize (CS.ofList es))'; e="tsEq_sound _ _ ($k)"
x() { piece "x_$1" "$2" "${3:-$k}"; names+=("x_$1"); }
x short "¬ 2147483647 < bsize a"; x irv "(bget a 0 == 2) = true"; x v0 "v0 = wStart"; x wdone "wStops v$n4 = true"; x wd "(if bget v$n4.2 1 == 1 then C.g_0 else C.g_1) = wd"; x w0 "¬ (wd == 0) = true"
x done "(C.g55 a s$n1.r s$n1.o == 1) = true"; x end "C.g56 s$n1.r s$n1.o s$n1.t = (r1, es)"; x good "¬ (bget r1 4 == 1) = true"
x s1 "¬ 16777215 < bsize es"; x s2 "¬ 262143 < bsize es"; x start "s0 = ⟨r0, C.g34 bnew, bnew, bnew, bnew⟩"
x small "es.all (fun v => decide (¬ 4294967295 < v)) = true"; x len "es.length < 16777216"
x t0 "t0 = ⟨0, CS.spush CS.snew 0, CS.snew⟩" "$e"; x u0 "u0 = ⟨0, t$n2.z, CS.snew⟩" "$e"
x some "¬ ($S == 0) = true"; x few "¬ 262144 < $S"; x tdone "¬ t$n2.i < $S"; x fits "CS.sget t$n2.z $S < 1073741824"; x z0 "¬ (CS.ssize t$n2.z == 0) = true"; x udone "¬ u$n3.i < $S"
x abs "CS.abs u$n3.o = ws"
# JOBS pieces side by side, each in a file of its own, so that the memory of one is free before the next
export -f lc; export H O
printf '%s\n' "${names[@]}" | xargs -P ${JOBS:-2} -I{} bash -c 'set -euo pipefail; lc {} "$O" > "$O/{}.time"' || { echo "BAD  a piece"; exit 1; }
python3 -I -c 'import re, sys, glob; o = sys.argv[1]; r = [re.match(r"\S+: ([\d.]+) s, peak (\d+) MB", open(f"{o}/{n}.time").read().strip().split("\n")[-1]).groups() for n in sys.argv[2:]]; print(f"pieces and checks: {len(r)}, {sum(float(a) for a, b in r):.0f} s in sum, largest {max(int(b) for a, b in r)} MB")' "$O" "${names[@]}"
for n in "${names[@]}"; do echo "import $n" >> "$O/Pieces.lean"; done
lc Pieces "$O"; lc Join "$O"
lc TreeEnd "$O"; lc TreeFiles "$O"
for t in Made.made Made.outcome; do grep -qxF "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" "$O/TreeFiles.log" || { cat "$O/TreeFiles.log"; echo "BAD  axioms of $t"; exit 1; }; done
! grep -q "sorryAx\|ofReduceBool\|trustCompiler" "$O/TreeFiles.log"
echo "ok   made from the tree, and outcome: $(basename "$TEXT") ($(stat -c %s "$TEXT") bytes), $(stat -c %s "$CODE") bytes of code"
