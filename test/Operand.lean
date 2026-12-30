-- SPDX-License-Identifier: GPL-2.0-only
import Operands
/-! For operands.py: runs spec/Operands.lean on cases. UNPROVEN test glue. A line: the tool, the words, `;`, the files, each a name and its bytes, `;`, and the input, if there is one; in hex, an empty text is `-`. -/
def unhex (s : String) : Text := let d (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Text | a :: b :: l => (d a * 16 + d b).toUInt8 :: go l | _ => []
  if s = "-" then [] else go s.toList
def hexed (t : Text) : String := String.join (t.map fun b => let h (n : Nat) := (Nat.toDigits 16 n).asString; if b < 16 then "0" ++ h b.toNat else h b.toNat)
def pairs : List Text → List (Text × Text) | a :: b :: l => (a, b) :: pairs l | _ => []
partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let [a, f, i] := (l.trimAscii.toString.splitOn ";").map fun p => ((p.splitOn " ").filter (· ≠ "")).map unhex | throw (.userError "a case has three parts")
  let n :: args := a | throw (.userError "a tool is wanted")
  let some t := (Operands.more ++ tools).lookup n | throw (.userError "no such tool")
  let some k := Operands.takes.lookup n | throw (.userError "not in the table")
  let t : Tool := if n = txt "cat" then fun _ _ i => (0, i) else t
  let g := Operands.gave t k (fun p => (pairs f).lookup p) args i.head?
  IO.println s!"{g.status} {hexed g.output}; {hexed g.said}"
  loop h
def main : IO Unit := do loop (← IO.getStdin)
