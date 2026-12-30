#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# run_decoder.sh LEANDIR GREEN: nano's decoder for Kraken must know each instruction of files/process/rounds.lean, with the length that it has there. After check.sh; Kraken as for code/x86.sh.
set -euo pipefail
H=$(cd "$(dirname "$0")/.." && pwd) L=$(cd "$1" && pwd) G=$(cd "$2" && pwd)/Testing/trialexport; T=$(mktemp -d); trap 'rm -r "$T"' EXIT; cd "$T"
sed '/^def main/,$d' "$H/files/process/rounds.lean" > Rounds86.lean; cp "$L/BaseCode.lean" .
export LEAN_PATH=.:$G/join/x86/.lake/build/lib/lean:$G/../../../deps/kraken/.lake/build/lib/lean:$G/.lake/build/lib/lean:$(lean --print-prefix)/lib/lean
lean -o BaseCode.olean BaseCode.lean; lean -o Rounds86.olean Rounds86.lean
cat > Look.lean <<'L'
import Rounds86
import Spec.X86.Kraken
def main : IO Unit := do
  let ps := Code.places Rounds.AT Rounds.code; let ls := Code.labels ps; let mut n := 0
  for (p, i) in ps do
    match i with
    | .lab _ | .even => pure ()
    | i =>
      let b := i.bytes (fun n => (ls.lookup n).getD 0) p
      match Proven.Top.x86Decode (Int64.ofNat p) (b ++ List.replicate (16 - b.length) 0) with
      | some d => assert! d.length == b.length; n := n + 1
      | none => throw (.userError s!"not known, at {p}")
  IO.println s!"{n} instructions, all known"
L
lean --run Look.lean
