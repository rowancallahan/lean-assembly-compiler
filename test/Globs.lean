-- SPDX-License-Identifier: GPL-2.0-only
import Glob
/-! For glob.py: a line is an input of nano/glob.lean in hex; the answer of the specification. UNPROVEN test glue. -/
def unhex (s : String) : Text := let d (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Text | a :: b :: l => (d a * 16 + d b).toUInt8 :: go l | _ => []
  go s.toList
def hexed (t : Text) : String := String.join (t.map fun b => let h (n : Nat) := String.ofList (Nat.toDigits 16 n); if b < 16 then "0" ++ h b.toNat else h b.toNat)
partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let x := unhex l.trimAscii.toString; let d := x.takeWhile (· ≠ 0); let r := x.drop (d.length + 1); let p := r.takeWhile (· ≠ 0)
  IO.println (hexed (Glob.spec d p (r.drop (p.length + 1)))); loop h
def main : IO Unit := do loop (← IO.getStdin)
