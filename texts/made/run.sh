#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# run.sh OUT TEXT CODE NANO MEMBOUND: `Programs.made` for one text: nano's compiler for x86-64 (the Lean function) gives for TEXT exactly the bytes of CODE. The theorem is `Made.made` in OUT/End.lean; see MADE.md.
# CODE: the file that sandbox/build.sh writes, OUTDIR/s/NAME.x86. NANO: as for texts/run.sh, after code/sand86.sh. MEMBOUND: a worktree of nano's branch keep_round1_membound at 7b6031dde: its sparse copies of nano's parser and translator, with proofs that they are the same functions (Apache-2.0: used from there, not copied).
# One file for each stage, so that the memory of one is free before the next. TIMEOUT: seconds for each, default 1800.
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
mkdir -p "$O/Sparse"; for f in Sparse/Attr Sparse SparseParser SparseX86; do lc $f "$M" > /dev/null; done
cp "$H"/{Data,End,files}.lean "$H/../../code/Same.lean" "$O/"; lc Same "$O" > /dev/null; lc Data "$O"; grep -E "^[^ ]*(ts|ps|es|ws): " "$O/Data.log" || true
stage() { printf 'import Data\nset_option autoImplicit false\nopen Made\ntheorem %s : %s := by decide +kernel\n' "$1" "$2" > "$O/$1.lean"; lc $1 "$O"; }
stage h_l10 "(C.l10 src == 1) = true"
stage h_s10 "C.s10 src = ts"
stage h_t10 "C.t10 ts = tt"
stage h_y16 "CS.abs (CS.v99 (CS.ofList tt) 1) = ps"
stage h_u10 "C.u10 ps = us"
stage h_o41 "C.o41 us = os"
stage h_e70 "C.e70 os C.g_999 = es"
stage h_e72 "(C.e72 16777216 es 0 == 0) = false"
stage h_e124 "CS.abs (CS.e124 (CS.ofList es)) = ws"
lc End "$O"; lc files "$O"
for t in Made.made Made.src.file Made.code.file; do grep -q "'$t' depends on axioms: \[propext, Classical.choice, Quot.sound\]\|'$t' does not depend on any axioms\|'$t' depends on axioms: \[propext\]\|'$t' depends on axioms: \[propext, Quot.sound\]" "$O/files.log" || { cat "$O/files.log"; echo "BAD  axioms of $t"; exit 1; }; done
echo "ok   made: nano's compiler gives for $(basename "$TEXT") ($(stat -c %s "$TEXT") bytes) the $(stat -c %s "$CODE") bytes of $(basename "$CODE")"
