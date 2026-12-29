#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# run.sh OUT LEANDIR GREEN: for each program NAME in OUT/w (made by nano/build.sh) the theorem OUT/code/NAME.lean, `code_computes`: any correct compiler gives code for this text that computes our Lean function.
# LEANDIR: made by check.sh. GREEN: a worktree of nano at cda6fcdf858504916394ed47fea22effc7cde2bc, whose Testing/trialexport (nano's proof tool) is built here if it is not (13 minutes). ONLY="step cat": these programs only.
# For step.lean the kernel would need more than 12 GB to check that nano reads the text as this program; there `text` stays a hypothesis, which nano's own compiled reader has only computed.
set -euo pipefail
export H=$(cd "$(dirname "$0")" && pwd) O=$(cd "$1" && pwd) L=$(cd "$2" && pwd) G=$(cd "$3" && pwd)/Testing/trialexport
[ "$(git -C "$G" rev-parse HEAD)" = cda6fcdf858504916394ed47fea22effc7cde2bc ] && git -C "$G" diff --quiet HEAD
P=$(lean --print-prefix); export PATH=$P/bin:$PATH ELAN_TOOLCHAIN=$(cat "$G/lean-toolchain") D=$O/code; mkdir -p "$D"; [ -f "$G/.lake/build/lib/lean/ProofGen.olean" ] || (cd "$G" && lake build ProofGen NoStop Nano.Main.TopOn > "$D/build.log" 2>&1)
export LEAN_PATH=$D:$G/.lake/build/lib/lean:$P/lib/lean
R=$G/../../Nano/Main/Prelude.lean; n=$(wc -l < "$R"); cmp <(head -n "$n" "$L/Tools.lean") "$R"; { echo "import Nano.Main.Prelude"; tail -n +$((n + 1)) "$L/Tools.lean"; } > "$D/Tools.lean"      # the same definitions, but nano's own copy of its prelude
own() { lean --tstack=400000 -DmaxRecDepth=100000 -o $1.olean $1.lean > $1.log 2>&1 || { tail -20 $1.log; echo "BAD  $1"; exit 1; }; }
cp "$H/Same.lean" "$H/Space.lean" "$L"/Program{Step,Pixels,Path,List,Fat,Dir}.lean "$D/"; cd "$D"; for f in Same Space Tools ProgramFat ProgramStep ProgramPixels ProgramPath ProgramList ProgramDir; do own $f; done; cd "$H"
one() { set -euo pipefail; p=$1; s=$(date +%s); mkdir -p "$D/$p.d"
  case $p in list) N=Entries I=ProgramList;; step|pixels|path|dir|fat) N=${p^} I=Program${p^};; *) N=Tool.$p I=Tools;; esac
  if [ $p = step ]; then export NANO_TEXT=skip; S=_if_read A="(text : ExprSpec.emitXs NanoUser.nano.src = .ok NanoUser.nano.table) " B=" text"; else S= A= B=; fi
  SECS=1500 "$G/prove.sh" check "$O/w/$p.lean" "$D/$p.d" > "$D/$p.log" 2>&1 || { grep -a "error\|FAIL\|PANIC" "$D/$p.log" | head -5; echo "BAD  $p"; exit 1; }
  cat > "$D/$p.lean" <<X
import $I
import P_$p
import Same
import Space
$([ $p != cat ] || echo import NoStop)
$(if grep -q '^structure Opt ' "$O/w/$p.lean"; then for f in inSet argEnd argsEnd; do echo "same NanoUser $N $f"; done; tail -n +2 "$H/opt.txt"; fi)
same NanoUser $N m
/-- code for the text of $p, from any correct compiler, computes \`$N.m\`, on any machine -/
theorem code_computes $A: Trial.CodeComputesLoaded NanoUser.nano.src $N.m := NanoUser.m.same ▸ NanoUser.nano.correct_loaded$S$B
text_is NanoUser.nano.src "$O/w/$p.lean"
#print axioms code_computes
$([ $p = step ] || echo work_memory_of NanoUser.nano)
$([ $p != cat ] || tail -n +2 "$H/cat_room.txt")
X
  cd "$D"; LEAN_PATH=$LEAN_PATH:$D/$p.d lean --tstack=400000 -DmaxRecDepth=100000 $p.lean > "$D/$p.out" 2>&1 || { head -c 900 "$D/$p.out"; echo "BAD  $p"; exit 1; }
  grep -qx "'code_computes' depends on axioms: \[propext, Classical.choice, Quot.sound\]" "$D/$p.out" || { head -c 900 "$D/$p.out"; echo "BAD  $p"; exit 1; }
  echo "ok   $p: code computes $N.m$([ -z "$B" ] || echo ', if nano reads the text as this program')$(sed -n 's/^\(.*: \)\?\(work memory: .*\)/, \2 for every input/p' "$D/$p.out") [$(($(date +%s) - s)) s]"; }
export -f one
echo ${ONLY:-cat echo fat list path pixels wc head tail sort grep dir step} | tr ' ' '\n' | xargs -P ${JOBS:-2} -I{} bash -c 'one {}'
