-- SPDX-License-Identifier: GPL-2.0-only
import ShellTape
/-! For shell.py: runs spec/Shell.lean on cases. UNPROVEN test glue. A case: the text; the files, each a name and its bytes; an empty line. A name that ends in / is a directory. In hex. The tools are p0, p1, p2, p7: each gives its words and its input, with their lengths, and its number as status. -/
open Shell
def unhex (s : String) : Text := let d (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87
  let rec go : List Char → Text | a :: b :: l => (d a * 16 + d b).toUInt8 :: go l | _ => []
  go s.toList
def measured (t : Text) : Text := digits t.length ++ [58] ++ t ++ [44]
/-- where a path leads, from the names of all files and directories; we are in p/w, which is not in the root -/
def walk (fs : List (Text × Text)) (p : Text) : Option Text := (p.splitOn 47).foldl (init := some (if p.head? = some 47 then [] else txt "p/w/")) fun at' c => match at' with
  | none => none
  | some d => if c = [] ∨ c = [46] then some d
    else if c = [46, 46] then some ((d.dropLast.reverse.dropWhile (· ≠ 47)).reverse)
    else let q := (if d = [] then [47] else d) ++ c; if (fs.lookup (q ++ [47])).isSome then some (q ++ [47]) else none
def cutPath (p : Text) : Text × Text := let f := (p.reverse.takeWhile (· ≠ 47)).reverse; (p.take (p.length - f.length), f)
def world (fs : List (Text × Text)) : World where
  tool ws i := let n := (ws.head?.bind fun w => w.getLast?).getD 48; ⟨n - 48, [n, 91] ++ ws.tail.flatMap measured ++ [93] ++ measured (i.getD []) ++ [10], [], 0⟩
  file p := (·.elim (.error (txt ": there is no such file")) .ok) <| (walk fs (cutPath p).1).bind fun d => if (cutPath p).2 = [] then none else fs.lookup ((if d = [] then [47] else d) ++ (cutPath p).2)
  names d := match walk fs d with
    | none => some ([], look)
    | some d => let d := if d = [] then [47] else d
      some <| (·, look) <| fs.filterMap fun (n, _) => let n := if n.getLast? = some 47 then n.dropLast else n
        if d.isPrefixOf n ∧ n.length > d.length ∧ ¬ (n.drop d.length).contains 47 then some (n.drop d.length) else none
  same := id
def out (t : Text) : String := String.join (t.map fun b => let h (n : Nat) := (Nat.toDigits 16 n).asString; if b < 16 then "0" ++ h b.toNat else h b.toNat)
partial def loop (h : IO.FS.Stream) : IO Unit := do
  let l ← h.getLine
  if l.isEmpty then return
  let mut fs : List (Text × Text) := []
  repeat
    let a ← h.getLine
    if a.trimAscii.isEmpty then break
    let b ← h.getLine
    fs := fs ++ [(unhex a.trimAscii.toString, unhex b.trimAscii.toString)]
  let tools := [txt "p0", txt "p1", txt "p2", txt "p7"]; let l := unhex l.trimAscii.toString; let s := step (world fs) tools { vars := [], status := 3, ran := [] } l
  for old in [[], [txt "x", txt "y1"]] do IO.print s!"{out (read tools old l).code} "      -- what parse has to answer
  match read tools [] l, s with
  | _, some { stopped := some [116, 111, 111, 32, 108, 111, 110, 103], .. } => IO.println s!"no 2 {out (txt "too long")}"      -- the text, whatever parse says
  | .more, none => IO.println "more"
  | .no w, some s => IO.println s!"no {s.status} {out w}"
  | .ok _, some s => let o := out (s.ran.flatMap (·.output)); IO.println (match s.stopped with | none => s!"ok {s.status} {o}." | some why => s!"stop {s.status} {o}. {out why}")
  | _, _ => throw (.userError "read and step do not agree")
  loop h
def main : IO Unit := do loop (← IO.getStdin)
