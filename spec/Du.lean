-- SPDX-License-Identifier: GPL-2.0-only
import Cmp
/-! # What `du` shows: the sum of the sizes in a list of `ls` or `find`. `du DIR` stands for `find DIR | du`. -/
namespace Du
open Cmp (say)
/-- `1234 NAME`: a file, and its size of up to 10 digits -/
def size (l : List UInt8) : Option Nat :=
  let d := l.takeWhile fun b => 48 ≤ b ∧ b ≤ 57
  if 0 < d.length ∧ d.length ≤ 10 ∧ l[d.length]? = some 32 then some (d.foldl (fun a b => a * 10 + (b.toNat - 48)) 0) else none
/-- the lines `.` and `..`, which every directory but the first has: they lead back, and `find` does not follow them -/
def back (l : List UInt8) : Prop := say "/\\x2e/ not looked into" <:+ l ∨ say "/\\x2e\\x2e/ not looked into" <:+ l
instance (l) : Decidable (back l) := by unfold back; infer_instance
/-- a directory that was looked into, as far as `find` says -/
def dir (l : List UInt8) : Prop := say "dir " <+: l ∧ ¬ say "into" <:+ l
instance (l) : Decidable (dir l) := by unfold dir; infer_instance
/-- bytes, files, directories, and the lines that are none of these: something could not be looked into, or does not belong to a file -/
def add (a : Nat × Nat × Nat × Nat) (l : List UInt8) : Nat × Nat × Nat × Nat := match a, size l with
  | (b, f, d, o), some s => (b + s, f + 1, d, o)
  | (b, f, d, o), none => if l = [] ∨ back l then (b, f, d, o) else if dir l then (b, f, d + 1, o) else (b, f, d, o + 1)
def total (t : List UInt8) : Nat × Nat × Nat × Nat := (lines t).foldl add (0, 0, 0, 0)
/-- it takes no words -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 := if args = [] then
    let (b, f, d, o) := total inp
    (0, digits b ++ say " bytes in " ++ digits f ++ say " files, " ++ digits d ++ say " directories" ++ (if o = 0 then [] else say "; " ++ digits o ++ say " more lines, see find") ++ [10])
  else (1, [])
end Du
