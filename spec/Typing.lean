-- SPDX-License-Identifier: GPL-2.0-only
import Sandbox
/-! # What a typed line means: `keys: r:3 w:8-20 NAME WORDS`
`keys:`, if the program may have the keys and wait. Then the rights to blocks, one word each, in any order: `r:` to read, `w:` to write; then the name of the program; what follows is for the program. Behind `r:` or `w:` stands `8-20`, the blocks 8 to 20, both with them; or one digit, 1 to 4: all blocks of this partition.
That sys.lean reads it so is proved in proofs/Letters.lean. -/
namespace Sandbox
abbrev Word := List UInt8
/-- what the disk says: where its partitions lie (by their numbers, 1 to 4), and its last block -/
structure Layout where
  part : Nat → Space
  last : Nat
def digit (c : UInt8) : Prop := (48 ≤ c) ∧ (c ≤ 57)
instance (c : UInt8) : Decidable (digit c) := inferInstanceAs (Decidable (_ ∧ _))
def value (w : Word) : Nat := w.foldl (fun a c => a * 10 + (c.toNat - 48)) 0
/-- 1 to 12 digits, and nothing else -/
def number (w : Word) : Option Nat := if (w ≠ []) ∧ (w.length ≤ 12) ∧ (∀ c ∈ w, digit c) then some (value w) else none
/-- the blocks that `8-20` or `3` names; `none`: refused. The first block must not lie behind the last one, nor the last one behind the end of the disk; a partition must have a block, and end on the disk -/
def blocks (l : Layout) (w : Word) : Option Space :=
  match w.dropWhile (· ≠ 45) with      -- 45: `-`; what stands before the first one, and behind it
  | [] => do
    let n ← number w
    if (w.length = 1) ∧ (1 ≤ n) ∧ (n ≤ 4) ∧ (0 < (l.part n).count) ∧ ((l.part n).first + (l.part n).count ≤ l.last + 1) then some (l.part n) else none
  | _ :: b => do
    let i ← number (w.takeWhile (· ≠ 45))
    let j ← number b
    if (i ≤ j) ∧ (j ≤ l.last) then some ⟨i, j - i + 1⟩ else none
/-- a word speaks of a right if its second letter is `:` -/
def ofRight : Word → Bool
  | _ :: c :: _ => c == 58
  | _ => false
/-- the rights at the beginning of a line, added to `k`, and the words behind them; `none`: one of them is refused. At most 8 of each -/
def rights (l : Layout) : List Word → Rights → Option (Rights × List Word)
  | w :: ws, k =>
    if ofRight w then
      match blocks l (w.drop 2) with
      | none => none
      | some s =>
        if (w.head? = some 114) ∧ (k.read.length < 8) then rights l ws { k with read := k.read ++ [s] } else      -- 114: `r`
        if (w.head? = some 119) ∧ (k.write.length < 8) then rights l ws { k with write := k.write ++ [s] } else none      -- 119: `w`
    else some (k, w :: ws)
  | [], k => some (k, [])
/-- letters, figures, `_` and `-` -/
def letter (c : UInt8) : Prop := ((97 ≤ c) ∧ (c ≤ 122)) ∨ ((65 ≤ c) ∧ (c ≤ 90)) ∨ (digit c) ∨ (c = 95) ∨ (c = 45)
instance (c : UInt8) : Decidable (letter c) := inferInstanceAs (Decidable (_ ∨ _))
/-- the name of a program: 1 to 8 letters; or these, a dot, and 1 to 3 more -/
def name (w : Word) : Prop :=
  let a := w.takeWhile (· ≠ 46)      -- 46: `.`
  (a ≠ []) ∧ (a.length ≤ 8) ∧ (∀ c ∈ a, letter c) ∧
  (match w.dropWhile (· ≠ 46) with
    | [] => True
    | _ :: b => (b ≠ []) ∧ (b.length ≤ 3) ∧ (∀ c ∈ b, letter c))
instance (w : Word) : Decidable (name w) := by unfold name; dsimp only; split <;> infer_instance
/-- how FAT writes this name: 8 letters and 3 letters, with spaces behind them; small letters become large ones, and the dot is not there -/
def upper (c : UInt8) : UInt8 := if (97 ≤ c) ∧ (c ≤ 122) then c - 32 else c
def pad (n : Nat) (w : Word) : Word := (w.map upper ++ List.replicate n 32).take n
def entry (w : Word) : Word := pad 8 (w.takeWhile (· ≠ 46)) ++ pad 3 ((w.dropWhile (· ≠ 46)).drop 1)
/-- what the program gets as its input: each word, and a 0 behind it -/
def input (ws : List Word) : List UInt8 := ws.flatMap fun w => w ++ [0]
inductive Meaning where
  | badRight      -- the sentence about `r:` and `w:`
  | badName       -- the sentence about names
  | runs (k : Rights) (name : Word) (input : List Word)
/-- the first word, `keys:` -/
def keysWord : Word := [107, 101, 121, 115, 58]
/-- and `share:`, behind it -/
def shareWord : Word := [115, 104, 97, 114, 101, 58]
/-- does the word `w` stand in front? And what is behind it -/
def front (w : Word) (ws : List Word) : Bool × List Word := if ws.head? = some w then (true, ws.tail) else (false, ws)
/-- all rights at the beginning of a line, in the order `keys: share: r:.. w:..`, and the words behind them -/
def allRights (l : Layout) (ws : List Word) : Option (Rights × List Word) :=
  let (k, ws) := front keysWord ws; let (s, ws) := front shareWord ws; rights l ws ⟨[], [], k, false, s⟩
/-- **what the words of a line mean**, before the limits of the disk are looked at -/
def meaning (l : Layout) (ws : List Word) : Meaning :=
  match allRights l ws with
  | none => .badRight
  | some (_, []) => .badName
  | some (k, w :: ws) => if name w then .runs k w ws else .badName
/-- the words of a line: what stands between spaces; `w`: the letters of the word that has begun -/
def words : List UInt8 → Word → List Word
  | [], w => if w = [] then [] else [w]
  | c :: l, w => if c = 32 then (if w = [] then words l [] else w :: words l []) else words l (w ++ [c])
/-- what a key does to the line: 8, Backspace, takes its last letter away; a letter, 32 to 126, is put behind it, up to 200 of them; all other keys do nothing. 13, Enter, is not meant here: it ends the line -/
def press (l : List UInt8) (k : Nat) : List UInt8 := if k = 8 then l.dropLast else if (32 ≤ k) ∧ (k ≤ 126) ∧ (l.length < 200) then l ++ [k.toUInt8] else l
/-- the line after these keys -/
def pressed (ks : List Nat) : List UInt8 := ks.foldl press []
/-- **what a line means** -/
def line (l : Layout) (text : List UInt8) : Meaning := meaning l (words text [])
/-- where a partition lies, as an old partition table (MBR) in block 0 of the disk says. An entry of kind 0 is empty, whatever its numbers are: a partition without blocks. Other kinds are all the same here -/
def table (b : Block) (k : Nat) : Space :=
  let n := fun i => (b.getD i 0).toNat + 256 * (b.getD (i + 1) 0).toNat + 65536 * (b.getD (i + 2) 0).toNat + 16777216 * (b.getD (i + 3) 0).toNat
  if b.getD (446 + 16 * (k - 1) + 4) 0 = 0 then ⟨0, 0⟩ else ⟨n (446 + 16 * (k - 1) + 8), n (446 + 16 * (k - 1) + 12)⟩
end Sandbox
