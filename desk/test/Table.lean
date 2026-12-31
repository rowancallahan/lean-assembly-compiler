-- SPDX-License-Identifier: GPL-2.0-only
-- Table.lean FILES: does what stands in the image meet the conditions of the theorems (`good`, desk/proofs/Steps.lean)? It is computed, not proved: 500 KB are too much for the kernel. UNPROVEN test glue
import Steps
def main (a : List String) : IO Unit := do
  let b := (← IO.FS.readBinFile a[0]!).toList; let x := List.replicate 512 0 ++ b
  unless Desk.good x && 4 ≤ (Desk.filesOf x).count do throw (.userError "BAD  the table of files is not as the theorems want it")
  IO.println s!"ok   the table of files is as the theorems want it: {(Desk.filesOf x).count} files, lines {(List.range (Desk.filesOf x).count).map (Desk.filesOf x).lines}"
