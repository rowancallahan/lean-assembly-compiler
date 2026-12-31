-- SPDX-License-Identifier: GPL-2.0-only
import CallOpts
/-! # nano/next/call.lean: the line of the table that it finds for a tool -/
namespace Call
open Script (codeW fuel fuel')
open Operands (How Takes takes)
/-! ## The line of a tool -/
theorem same_eq (w : Text) {t : Bytes} : ∀ (n n' : Nat) {x y : List UInt8} {i i' e e' : UInt64} {r r' : Text} (j : UInt64), Seg x i e (w ++ 15 :: r) → Seg y i' e' (w ++ 15 :: r') → Big w → w.length < n → w.length < n' → same n x i t j = same n' y i' t j := by
  induction w with
  | nil =>
    intro n n' x y i i' e e' r r' j h h' _ hn hn'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn')
    obtain ⟨-, a, -, -⟩ := Seg.cons h; obtain ⟨-, b, -, -⟩ := Seg.cons h'; rw [same, same, a, b]; rfl
  | cons c w ih =>
    intro n n' x y i i' e e' r r' j h h' hw hn hn'
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega); obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n' ≠ 0 by omega)
    obtain ⟨-, a, a', -⟩ := Seg.cons h; obtain ⟨-, b, b', -⟩ := Seg.cons h'
    rw [same, same, a, b, ih n n' (j + 1) a' b' (fun d hd => hw d (by simp [hd])) (by simpa using hn) (by simpa using hn')]
theorem line_eq {w : Text} (hw : Big w) {x y : List UInt8} {i i' e e' : UInt64} {r r' : Text} (h : Seg x i e (w ++ 15 :: r)) (h' : Seg y i' e' (w ++ 15 :: r')) {t : Bytes} : ∀ (n : Nat) (j : UInt64), line n x i t j = line n y i' t j := by
  intro n; induction n with
  | zero => intro j; rfl
  | succ n ih => intro j; rw [line, line, ih, same_eq w (len' x) (len' y) j h h' hw (by have := h.fuel; simp at this; omega) (by have := h'.fuel; simp at this; omega)]
/-- where the line of the tool `n` has its first letter behind the name -/
def lineAt (n : Text) : UInt64 := line (len' table) (n ++ [15]) 0 table 0
def flagsOf (n : Text) : Text := (kindOf n).2.2.1
def valuesOf (n : Text) : Text := (kindOf n).2.2.2
/-- the place of its status, and its program -/
def placeOf (n : Text) : UInt8 := table.getD ((lineAt n).toNat + 2) 0
def progOf (n : Text) : Nat := (row n).2.2.2.2.2
private theorem linea : ∀ n ∈ Prompt.toolNames [], rd table (lineAt n) = UInt64.ofNat (kindOf n).1.toNat ∧ rd table (lineAt n + 1) - 48 = (kindOf n).2.1.toUInt64 ∧ rd table (lineAt n + 2) = (placeOf n).toUInt64 ∧ (rd table (lineAt n + 3) - 48) * 10 + (rd table (lineAt n + 4) - 48) = UInt64.ofNat (progOf n) := by decide +kernel
private theorem lineb : ∀ n ∈ Prompt.toolNames [], (table.drop ((lineAt n).toNat + 6)).take ((flagsOf n).length + (valuesOf n).length + 2) = flagsOf n ++ 47 :: (valuesOf n ++ [10]) ∧ (lineAt n).toNat + 6 + (flagsOf n).length + (valuesOf n).length + 2 ≤ table.length := by decide +kernel
private theorem linec : ∀ n ∈ Prompt.toolNames [], find (len' table) table (lineAt n + 6) 47 + 1 = lineAt n + 7 + UInt64.ofNat (flagsOf n).length ∧ (find (len' table) table (lineAt n + 6) 47 + 1 == lineAt n + 7 && rd table (find (len' table) table (lineAt n + 6) 47 + 1) == 10) = decide (flagsOf n = [] ∧ valuesOf n = []) := by decide +kernel
private theorem lined : ∀ n ∈ Prompt.toolNames [], (∀ a ∈ flagsOf n, a ≠ 47 ∧ a ≠ 10) ∧ (∀ a ∈ valuesOf n, a ≠ 47 ∧ a ≠ 10) ∧ ∀ b ∈ n, 32 ≤ b := by decide +kernel
structure Line (n : Text) : Prop where
  kind : rd table (lineAt n) = UInt64.ofNat (kindOf n).1.toNat
  bad : rd table (lineAt n + 1) - 48 = (kindOf n).2.1.toUInt64
  place : rd table (lineAt n + 2) = (placeOf n).toUInt64
  prog : (rd table (lineAt n + 3) - 48) * 10 + (rd table (lineAt n + 4) - 48) = UInt64.ofNat (progOf n)
  letters : (table.drop ((lineAt n).toNat + 6)).take ((flagsOf n).length + (valuesOf n).length + 2) = flagsOf n ++ 47 :: (valuesOf n ++ [10])
  room : (lineAt n).toNat + 6 + (flagsOf n).length + (valuesOf n).length + 2 ≤ table.length
  slash : find (len' table) table (lineAt n + 6) 47 + 1 = lineAt n + 7 + UInt64.ofNat (flagsOf n).length
  none : (find (len' table) table (lineAt n + 6) 47 + 1 == lineAt n + 7 && rd table (find (len' table) table (lineAt n + 6) 47 + 1) == 10) = decide (flagsOf n = [] ∧ valuesOf n = [])
  fl : ∀ a ∈ flagsOf n, a ≠ 47 ∧ a ≠ 10
  wl : ∀ a ∈ valuesOf n, a ≠ 47 ∧ a ≠ 10
  big : ∀ b ∈ n, 32 ≤ b
theorem lines_are : ∀ n ∈ Prompt.toolNames [], Line n := fun n h => ⟨(linea n h).1, (linea n h).2.1, (linea n h).2.2.1, (linea n h).2.2.2, (lineb n h).1, (lineb n h).2, (linec n h).1, (linec n h).2, (lined n h).1, (lined n h).2.1, (lined n h).2.2⟩
end Call
