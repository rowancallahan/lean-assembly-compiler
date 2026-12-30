-- SPDX-License-Identifier: GPL-2.0-only
import ProgramCall
import NextNames
import Prompt

/-! # nano/next/call.lean: its table
`call` knows the tools from a text with a line for each, spec/Operands.lean and spec/Prompt.lean from Lean lists. Here: for each tool that can be typed the line says the same as the lists: what it does with files, which options it has, its status if a file is missing, where it puts its status, and which program it is. -/
namespace Call
open Operands (How Takes takes)
/-- the letter for what a tool does with its files -/
def letterOf : Takes → Char
  | ⟨_, _, .behind, _, _⟩ => 'b' | ⟨_, _, .lines, _, false⟩ => 'l' | ⟨_, _, .lines, _, true⟩ => 'a' | ⟨_, _, .each, _, _⟩ => 'e' | ⟨_, _, .titled, _, _⟩ => 't'
  | ⟨_, _, .named _ false, _, _⟩ => 'n' | ⟨_, _, .named _ true, _, _⟩ => 's' | ⟨_, _, .counted, _, _⟩ => 'w' | ⟨_, _, .one, _, _⟩ => 'o'
  | ⟨_, _, .given true, _, _⟩ => 'g' | ⟨_, _, .given false, _, _⟩ => 'h' | ⟨_, _, .two true, _, _⟩ => 'u' | ⟨_, _, .two false, _, _⟩ => 'v' | ⟨_, _, .patch, _, _⟩ => 'p' | ⟨_, _, .before, _, _⟩ => 'f'
/-- what the line of the tool `n` is to be, by the specification; without the place of its status and its program -/
def kindOf (n : Text) : Char × UInt8 × Text × Text :=
  if n = txt "cat" then ('c', 1, [], []) else if n = txt "ls" then ('L', 0, [], []) else if n = txt "find" then ('F', 0, [], []) else if n = txt "du" then ('D', 0, [], []) else
  match takes.lookup n with
  | some k => (letterOf k, k.bad, k.flags, k.values)
  | none => (if n ∈ Prompt.onlyInput then 'I' else 'W', 0, [], [])
/-- the letters from `i` up to a sign that is none -/
def upTo (t : Text) (i : Nat) : Text := (t.drop i).takeWhile fun b => b ≠ 47 ∧ b ≠ 10
/-- what `call` finds for the word `n`, as it stands in its input -/
def row (n : Text) : Char × UInt8 × Text × Text × Char × Nat :=
  let t := table; let j := (line (len' t) (n ++ [15]) 0 t 0).toNat; let f := upTo t (j + 6)
  (Char.ofNat (t.getD j 0).toNat, t.getD (j + 1) 0 - 48, f, upTo t (j + 7 + f.length), Char.ofNat (t.getD (j + 2) 0).toNat, ((t.getD (j + 3) 0).toNat - 48) * 10 + ((t.getD (j + 4) 0).toNat - 48))
/-- the tools of the prompt, 43; `cat` and `grep` are twice in the list, the first one counts -/
theorem names_are : (Prompt.toolNames []).eraseDups.length = 43 := by decide +kernel
/-- **the table says of each tool what the specification says** -/
theorem table_is : ∀ n ∈ Prompt.toolNames [], ((row n).1, (row n).2.1, (row n).2.2.1, (row n).2.2.2.1) = kindOf n := by decide +kernel
/-- **and its program is the one with its name**, in the order of the programs in the next base; `ls` and `find` have none -/
theorem program_is : ∀ n ∈ Prompt.toolNames [], if n = txt "ls" ∨ n = txt "find" then (row n).2.2.2.2.2 = 0 else (NextBase.names.map txt)[(row n).2.2.2.2.2]? = some n := by decide +kernel
/-- a word that is no tool has no line: `line` comes to the end of the table; so has one with a letter more or less -/
theorem no_line : ∀ w ∈ [txt "rm", txt "ca", txt "catt", txt "", txt "Cat"], (line (len' table) (w ++ [15]) 0 table 0).toNat = table.length := by decide +kernel
/-- it can fail: with the options of `head` for `tail`, or without the `r` of `sort`, the table would not be what is said here -/
theorem table_bites : kindOf (txt "wc") ≠ kindOf (txt "sort") ∧ kindOf (txt "sort") ≠ ('a', 2, txt "u", []) ∧ kindOf (txt "grep") ≠ ('g', 1, (kindOf (txt "grep")).2.2) := by decide +kernel
end Call
