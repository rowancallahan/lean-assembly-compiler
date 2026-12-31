-- SPDX-License-Identifier: GPL-2.0-only
-- Table.lean FILES [I PATH ..]: does what stands in the image meet the conditions of the theorems (`setup`, desk/proofs/Checked.lean; `reads`, Clock.lean; `sizeOf?`, Shown.lean), on screens of some sizes; and is file I in it the one at PATH, byte for byte? It is computed, not proved: 500 KB are too much for the kernel. UNPROVEN test glue
import Shown
open Desk
def main (a : List String) : IO Unit := do
  let b := (← IO.FS.readBinFile a[0]!).toList
  for (w, h) in [(80, 80), (1280, 800), (1920, 1080), (3840, 2160)] do
    let x := List.replicate 64 0 ++ le4 w ++ le4 h ++ le4 w ++ le4 1 ++ List.replicate 432 0 ++ b
    unless setup x w h do throw (.userError s!"BAD  {w} x {h}: the files are not as the theorems want them")
    if w = 80 then
      unless reads (fontOf x (four x 512)) do throw (.userError "BAD  two letters of the clock look the same")
      unless clear (fontOf x 528) do throw (.userError "BAD  two letters of the texts look the same")
      for i in List.range (filesOf x).count do
        if (filesOf x).kind i = 2 then match sizeOf? (bytesOf x i) with
          | some (w, h) => IO.println s!"ok   file {i} is a picture, {w} x {h}"
          | none => throw (.userError s!"BAD  file {i} is no whole picture")
      for k in List.range (a.length / 2) do
        unless ByteArray.mk (textOf x a[2 * k + 1]!.toNat!).toArray == (← IO.FS.readBinFile a[2 * k + 2]!) do throw (.userError s!"BAD  file {a[2 * k + 1]!}")
      IO.println s!"ok   the files are as the theorems want them: {(filesOf x).count} files, lines {(List.range (filesOf x).count).map (filesOf x).lines}"
