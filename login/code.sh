#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# code.sh OUT GREEN: after check.sh OUT: any correct compiler gives code for the text of seal.lean that computes `Seal.m`, on any machine; so (Sealed.lean) AES-256-XTS. GREEN: a worktree of nano at cdec48c6d whose Testing/trialexport is built (code/run.sh says how). 6 GB of memory.
# Then the same for nano's own compiler on Kraken's model of x86-64 (Coded86.lean).
# As for the larger programs there, that nano reads the text as this program is shown in small steps, by code/TextReads.lean.
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1/login/proofs" && pwd) G=$(cd "$2" && pwd)/Testing/trialexport
[ "$(git -C "$G" rev-parse HEAD)" = cdec48c6ded4c0fd603a08db4990624773d4cbe3 ] && git -C "$G" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $G" >&2; exit 1; }
J=$G/join/x86 K=$G/../../../deps/kraken; [ "$(git -C "$K" rev-parse HEAD)" = 120924f904a2c541a446c2cd898a24b44c0181a7 ] && git -C "$K" diff --quiet HEAD || { echo "WRONG COMMIT, or changed files, in $K" >&2; exit 1; }
P=$(lean --print-prefix); export PATH=$P/bin:$PATH ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain") LEAN_PATH=$O:$G/.lake/build/lib/lean:$P/lib/lean; D=$O/code; mkdir -p "$D"
l() { lean --tstack=400000 -DmaxRecDepth=100000 -DmaxHeartbeats=0 -DElab.async=false -o "$2" "$1" > "${2%.olean}.out" 2>&1 || { tail -20 "${2%.olean}.out"; echo "BAD  $1"; exit 1; }; }
cd "$D"; cp "$H"/../code/{Same,Grow,TextReads}.lean "$H/seal.lean" .; export LEAN_PATH=$D:$LEAN_PATH; l Same.lean Same.olean; l Grow.lean Grow.olean; l TextReads.lean TextReads.olean
NANO_TEXT=skip SECS=1500 "$G/prove.sh" check "$D/seal.lean" "$D" > prove.out 2>&1 || { grep -a "error\|FAIL\|PANIC" prove.out | head -5; exit 1; }
printf 'import P_seal\nimport TextReads\ntext_is_read NanoUser.nano "%s"\n' "$D/seal.lean" > Text_seal.lean; l Text_seal.lean Text_seal.olean
{ echo "import Nano.Main.Prelude"; echo "namespace Seal"; cat "$H/seal.lean"; echo "end Seal"; } > ProgramSeal.lean      # our proofs once more, on nano's own copy of its prelude
for f in ProgramSeal Planes Lanes Rounds Bytes Keys Expand Sealed Header; do [ $f = ProgramSeal ] || cp "$H/$f.lean" .; l $f.lean $f.olean; done
cp "$H/Coded.lean" .; l Coded.lean Coded.olean; cat Coded.out
# on Kraken's model of x86-64, at its fixed commit beside the worktree
[ -s "$J/.lake/build/lib/lean/X86K/XRelease.olean" ] || (cd "$J" && lake build)
export LEAN_PATH=$D:$O:$J/.lake/build/lib/lean:$K/.lake/build/lib/lean:$G/.lake/build/lib/lean:$P/lib/lean; cp "$H/Coded86.lean" .; l Coded86.lean Coded86.olean; cat Coded86.out
[ "$(cat Coded.out Coded86.out | grep -c "depends on axioms: \[propext, Classical.choice, Quot.sound\]$")" = 6 ]; echo "ok   the machine code of seal.lean"
