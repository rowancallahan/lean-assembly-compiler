#!/usr/bin/env bash
# SPDX-License-Identifier: GPL-2.0-only
# again.sh DIR NANO, for obey.py: Lean itself runs the programs on the inputs in DIR/runs, and compares the outputs
set -euo pipefail
H=$(cd "$(dirname "$0")" && pwd); cd "$1"; N=$2; F=$N/Testing/programs/drivers/nano
{ cat "$N/Nano/Main/Prelude.lean"
  for p in sys:"$H/sys.lean" show:"$H/show.lean" words:"$H/words.lean" fat:"$F/fat.lean" boxtables:"$F/boxtables.lean" boxgates:"$F/boxgates.lean"; do echo "namespace P_${p%%:*}"; cat "${p#*:}"; echo "end P_${p%%:*}"; done
  cat << 'L'
def main : IO Unit := do
  let mut n := 0
  for e in ← System.FilePath.readDir "runs" do
    let f := e.path.toString
    if f.endsWith ".in" then
      let x := (← IO.FS.readBinFile f).toList; let y ← IO.FS.readBinFile (((f.dropEnd 3).toString) ++ ".out")
      let p := (e.fileName.splitOn ".")[1]!
      let some m := [("sys", P_sys.m), ("show", P_show.m), ("words", P_words.m), ("fat", P_fat.m), ("boxtables", P_boxtables.m), ("boxgates", P_boxgates.m)].lookup p | throw (.userError p)
      if ByteArray.mk (m x).toArray != y then throw (.userError s!"{f}: Lean says something else than the machine")
      n := n + 1
  IO.println s!"ok   {n} different runs of nano's programs, each with the output that Lean gives"
L
} > again.lean
lean --run again.lean
