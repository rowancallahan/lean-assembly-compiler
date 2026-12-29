-- SPDX-License-Identifier: GPL-2.0-only
import Session
/-! # Everything below a directory, for `find`. It uses only what `ls` shows: `ls p` is the text at the path `p`, which ends in `/`. So each line has the path under which its file or directory can be opened. -/
namespace Find
/-- the lines of a text that ends with a newline -/
def lines (t : Text) : List Text := (t.splitOn 10).dropLast
/-- behind the first space of a line of `ls`: `A.TXT` in `12 A.TXT`, `SUB/` in `dir SUB/` -/
def rest (l : Text) : Text := (l.dropWhile (· ≠ 32)).drop 1
/-- The directory that a line of `ls p` names, as a path; none if it is no directory, has a mark in its name (also `.` and `..`), or if the path gets longer than 190. -/
def below (p l : Text) : Option Text :=
  let name := (rest l).takeWhile (· ≠ 47)
  if l.head? = some 100 ∧ 92 ∉ name ∧ p.length + name.length < 190 then some (p ++ name ++ [47]) else none
/-- A line of `ls p` in the answer of `find`: the path stands in front of the name. `3 pieces of long names ..` has no name. -/
def line (p l : Text) : Text :=
  if (rest l).head? = some 112 then p ++ [32] ++ l ++ [10] else
    l.takeWhile (· ≠ 32) ++ [32] ++ p ++ rest l ++ (if l.head? = some 100 ∧ below p l = none then txt " not looked into" else []) ++ [10]
def sayNot : Text := txt " not looked into: cannot be opened, or takes too long" ++ [10]
def sayStop : Text := txt "stopped here: more than 500000 bytes, or 1000 directories" ++ [10]
/-- as many of the lines as there is room for -/
def fit (room : Nat) : List Text → Text
  | [] => []
  | l :: t => if l.length ≤ room then l ++ fit (room - l.length) t else []
/-- The directory `p` is looked into; `todo`: the ones that are still to come; `left`: how many of them may. What is to come now, and what is written. -/
def one (left room : Nat) (p : Text) (todo : List Text) (t : Option Text) : List Text × Text :=
  let ls := match t with | none => [p ++ sayNot] | some t => (lines t).map (line p)
  let todo := todo ++ match t with | none => [] | some t => (lines t).filterMap (below p)
  if ls.flatten.length ≤ room ∧ (todo = [] ∨ 0 < left) then (todo, ls.flatten) else ([], fit room ls ++ sayStop)
/-- A text of more than 500000 bytes is none. -/
def small (t : Option Text) : Option Text := t.filter (·.length ≤ 500000)
/-- `slow`: which ones, counted from the last, are left out because the work got too much: more than some seconds. It is seen as well: `sayNot`. -/
def walk (ls : Text → Option Text) (slow : Nat → Bool) : Nat → Nat → List Text → Text
  | _, _, [] => []
  | 0, _, _ => []
  | n + 1, room, p :: todo => let (todo, t) := one n room p todo (small (if slow n then none else ls p)); t ++ walk ls slow n (room - t.length) todo
/-- **All that is below `p`**, directory by directory, the near ones first. Always at most 500058 bytes. -/
def all (ls : Text → Option Text) (slow : Nat → Bool) (p : Text) : Text := walk ls slow 1000 500000 [p]
end Find
