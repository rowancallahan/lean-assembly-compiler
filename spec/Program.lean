-- SPDX-License-Identifier: GPL-2.0-only
import Typing
import ProgramFat
/-! # Which program file is started
A program is a file in the first directory of partition 1. Everything else that may lie there is refused: no such file, a table that is damaged on the way to it, clusters in a circle (`Fat.file`), a file without a byte, a file that does not fit into 1 MiB, and a volume that says it is larger than its partition: its blocks would lie in the next one. -/
namespace Sandbox
/-- the most bytes that a program file may have -/
def most : Nat := 1048576
/-- **the file that is started when `w` is typed**, or nothing. `D`: the sectors of partition 1, `count`: how many it has -/
def program (count : Nat) (D : Nat → List UInt8) (w : Word) : Option (List UInt8) :=
  match Fat.file D [entry w] with
  | some f => if (0 < f.length) ∧ (f.length ≤ most) ∧ (Fat.total D ≤ count) then some f else none
  | none => none
end Sandbox
