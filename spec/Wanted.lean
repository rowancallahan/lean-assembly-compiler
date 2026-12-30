-- SPDX-License-Identifier: GPL-2.0-only
import Files
/-! # What is typed, and which operation it means: `save a.txt some words`
The words of the line are given, without the rights and without the name of the command. A path means what `meaning` in Volumes.lean says, on a machine with one disk. -/
namespace Files
/-- the commands that change files. `touch` is `add` without words: if there is no such file, an empty one is made, and an old file stays as it is; `cp a b` writes to `b` what is in `a` -/
inductive Cmd | save | add | rm | mv | mkdir | rmdir | touch | cp
inductive Unclear
  | missing      -- a name is missing
  | name         -- this is no name, or a `/` at the end of a file
  | elsewhere    -- `mv` to another directory
  | many         -- more words than names: nobody knows what was meant
  | long         -- more than 255 names in a path
/-- the names of a path; `file`: it must not end in `/` -/
def pathOf (file : Bool) (t : Text) : Except Unclear Path := match Volumes.meaning 1 t with
  | none => .error .name
  | some (_, dir, l) => if l = [] ∨ (file ∧ dir) then .error .name else if 255 < l.length then .error .long else .ok l
/-- the content: the words with a space between them, and a new line; no words, no content -/
def lineOf (l : List Text) : List UInt8 := if l = [] then [] else (l.intersperse [32]).flatten ++ [10]
/-- **The operation that is meant.** `old`: for `cp`, what is in the first file -/
def wanted (old : List UInt8) : Cmd → List Text → Except Unclear Op
  | _, [] => .error .missing
  | .save, a :: l => do .ok (.write (← pathOf true a) (lineOf l))
  | .add, a :: l => do .ok (.append (← pathOf true a) (lineOf l))
  | .mv, [_] | .cp, [_] => .error .missing
  | .mv, [a, b] => do let p ← pathOf false a; let q ← pathOf false b; if p.dropLast = q.dropLast then .ok (.rename p q) else .error .elsewhere
  | .cp, [_, b] => do .ok (.write (← pathOf true b) old)
  | .rm, [a] => do .ok (.delete (← pathOf true a))
  | .touch, [a] => do .ok (.append (← pathOf true a) [])
  | .mkdir, [a] => do .ok (.mkdir (← pathOf false a))
  | .rmdir, [a] => do .ok (.rmdir (← pathOf false a))
  | _, _ => .error .many
/-- `cp` reads the first file before it looks at the second name -/
def first : List Text → Except Unclear Path
  | [] => .error .missing
  | a :: _ => pathOf true a
/-- what `cp` copies: the content of the first file, in the tree `T` -/
def Copied (T : Tree) (c : Cmd) (l : List Text) (old : List UInt8) : Prop := c = .cp → ∃ p, first l = .ok p ∧ T p = some (.file old)
/-! ## Checks of these definitions -/
def example' (c : Cmd) (l : List String) : Except Unclear Op := wanted [] c (l.map txt)
theorem typed_save : example' .save ["a.txt", "two", "words"] = .ok (.write [txt "A       TXT"] (txt "two words\n")) := by rfl
theorem typed_mv : example' .mv ["d/x", "D/y.z"] = .ok (.rename [txt "D          ", txt "X          "] [txt "D          ", txt "Y       Z  "]) := by rfl
theorem typed_away : example' .mv ["d/x", "x"] = .error .elsewhere := by rfl
theorem typed_two : example' .rm ["a", "b"] = .error .many := by rfl
end Files
