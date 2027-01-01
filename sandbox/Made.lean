-- SPDX-License-Identifier: GPL-2.0-only
import X86K.XTop
/-! For made.sh: nano's compiler, as the Lean function that `Programs.made` (code/Calls86.lean, for the sandbox by code/sand86.py) names, on our texts; its bytes must be those of the image. The theorem's function also asks for some bytes and for at most 2 ^ 20 bytes of text -/
def main (a : List String) : IO Unit := do
  for n in a.drop 1 do
    let x ← IO.FS.readBinFile (a.head! ++ "/" ++ n ++ ".lean"); let y ← IO.FS.readBinFile (a.head! ++ "/" ++ n ++ ".x86")
    let t ← IO.monoMsNow; let g := X86K.genNanoX86 x.toList
    if y.size = 0 ∨ x.size > 2 ^ 20 ∨ ByteArray.mk g.toArray != y then throw (.userError s!"{n}: Lean's compiler gives {g.length} other bytes, the image has {y.size}")
    IO.println s!"ok   {n}: {g.length} bytes, {(← IO.monoMsNow) - t} ms"
