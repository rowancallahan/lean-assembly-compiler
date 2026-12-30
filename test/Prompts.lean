-- SPDX-License-Identifier: GPL-2.0-only
import Prompt
/-! For prompt.py: runs spec/Prompt.lean on cases. UNPROVEN test glue. A line: the text, `;`, the files of the one directory, each a name and its bytes; in hex, an empty text is `-`. -/
def unhex (s : String) : Text := let d (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Text | a :: b :: l => (d a * 16 + d b).toUInt8 :: go l | _ => []
  if s = "-" then [] else go s.toList
def hexed (t : Text) : String := String.join (t.map fun b => let h (n : Nat) := String.ofList (Nat.toDigits 16 n); if b < 16 then "0" ++ h b.toNat else h b.toNat)
def pairs : List Text → List (Text × Text) | a :: b :: l => (a, b) :: pairs l | _ => []
def small : Screen := ⟨90, 40, 8, 18, fun _ _ _ => 0⟩
partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let [t, f] := (l.trimAscii.toString.splitOn ";").map fun p => ((p.splitOn " ").filter (· ≠ "")).map unhex | throw (.userError "a case has two parts")
  let f := pairs f
  let D : Disk := fun p => if p = [47] then some (f.flatMap fun (n, b) => digits b.length ++ [32] ++ n ++ [10]) else f.lookup (p.map Prompt.capital)
  let (a, why) := (t.headD []).foldl (init := (({} : Prompt.Session), ([] : Text))) fun (a, why) k => let a := Prompt.press small D [] a k; (a, if why = [] then a.shell.stopped.getD [] else why)      -- the first refusal
  IO.println s!"{a.shell.status} {hexed (a.shell.ran.flatMap (·.output))}; {hexed why}; {a.begun.length}; {hexed (a.shell.ran.flatMap (·.said))}; {hexed ((a.above.flatMap (·.rows small)).flatMap fun r => r.cells.map (·.letter) ++ [10])}"
  loop h
def main : IO Unit := do loop (← IO.getStdin)
