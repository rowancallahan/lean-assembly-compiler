-- SPDX-License-Identifier: GPL-2.0-only
import Prompt
/-! For screens.py: runs spec/Prompt.lean, as Spec.lean does with Session.lean. UNPROVEN test glue. Input, a line each in hex: columns and rows; the number of files; path, bytes; ..; the keys. For each key, and before the first: the rows on the screen as cells (as nano/next/step.lean writes them) as one number modulo 2^61 - 1. -/
def unhex (s : String) : Text := go s.toList where
  go | a :: b :: t => (16 * d a + d b).toUInt8 :: go t | _ => []
  d (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
def bytes (n : Nat) (l : UInt8) (r : Row) : Text :=
  let c := [0, l] ++ r.cells.flatMap fun c => [c.letter, if c.dim then 2 else 1]
  c ++ if r.broken then [43, 2] else List.replicate (2 * n + 4 - c.length) 0
def look : Prompt.Line → UInt8 | .ran _ => 7 | .open' _ => 8 | .old l => match l.bar with | .typed => 3 | .output => 4 | .message => 5 | .more => 6 | .ran => 7 | .goesOn => 8
def view (s : Screen) (ls : List Prompt.Line) : Nat :=
  let b := ls.flatMap fun l => (l.rows s).map (bytes s.cols (look l))
  (b.drop (b.length - s.rows)).foldl (fun a r => r.foldl (fun a x => (a * 256 + x.toNat) % (2 ^ 61 - 1)) a) 0
def main : IO Unit := do
  let i ← IO.getStdin
  let line := do return unhex (← i.getLine).trimAscii.toString
  repeat
    let g ← line
    if g = [] then break
    let s : Screen := ⟨g[0]!.toNat, g[1]!.toNat, 1, 1, fun _ _ _ => 0⟩
    let mut fs : List (Text × Text) := []
    for _ in [0:g[2]!.toNat] do fs := fs ++ [(← line, ← line)]
    let D : Disk := fun p => fs.lookup p
    let mut a : Prompt.Session := { shell := { vars := [], status := 0, ran := [] } }
    let mut o := s!"{view s [.old (.typing [])]}"
    for k in ← line do
      a := Prompt.press s D helpText a k
      a := { a with above := a.above.drop (a.above.length - s.rows), shell := { a.shell with ran := [] } }      -- a line has at least one row: older ones are not on the screen
      o := o ++ s!" {view s (a.above ++ [.old (.typing a.line)])}"
    IO.println o
