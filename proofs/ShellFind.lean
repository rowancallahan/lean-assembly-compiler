-- SPDX-License-Identifier: GPL-2.0-only
import ProgramShell
import ParseMeets
/-! # nano/next/shell.lean: its loops along pieces of bytes, and the variables -/
namespace Script
open Shell (Word Piece State)
open Parse (Ok OkW)
theorem fuel {b : List UInt8} {i e l} (h : Seg b i e l) {n} (hn : l.length ≤ n) (hl : l ≠ []) : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_iff.2 hl; omega)
theorem fuel' {A} {l : List A} {n} (hn : l.length ≤ n) (hl : l ≠ []) : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by have := List.length_pos_iff.2 hl; omega)
theorem cut_eq (l : List UInt8) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} (o : List UInt8), Seg x i e l → l.length ≤ n → cut n x i e o = o ++ l := by
  induction l with
  | nil => intro n x i e o h _; cases n with | zero => simp [cut] | succ n => rw [cut, if_neg h.nil]; simp
  | cons b l ih =>
    intro n x i e o h hn; obtain ⟨n, rfl⟩ := fuel h hn (by simp); obtain ⟨h1, h2, h3, -⟩ := h.cons
    rw [cut, if_pos h1, ih n _ h3 (by simpa using hn), h2, put_eq, u8]; simp
theorem app_eq (l : List UInt8) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} (o : List UInt8), Seg x i e l → l.length ≤ n → Brain.app n x i e o = o ++ l := by
  induction l with
  | nil => intro n x i e o h _; cases n with | zero => simp [Brain.app] | succ n => rw [Brain.app, if_neg h.nil]; simp
  | cons b l ih =>
    intro n x i e o h hn; obtain ⟨n, rfl⟩ := fuel h hn (by simp); obtain ⟨h1, h2, h3, -⟩ := h.cons
    rw [Brain.app, if_pos h1, ih n _ h3 (by simpa using hn), h2, put_eq, u8]; simp
theorem app_all (b o : List UInt8) (h : b.length < 2 ^ 32) : Brain.app (len' b) b 0 (len b) o = o ++ b := app_eq b _ o (Seg.all b h) (Nat.le_refl _)
/-- up to a letter that is there -/
theorem upto_eq (c : UInt8) (a : List UInt8) : ∀ (n : Nat) {x : List UInt8} {i e : UInt64} {r : List UInt8}, Seg x i e (a ++ c :: r) → c ∉ a → a.length < n →
    Seg x i (upto n x i c.toUInt64) a ∧ Seg x (upto n x i c.toUInt64 + 1) e r ∧ rd x (upto n x i c.toUInt64) = c.toUInt64 := by
  induction a with
  | nil => intro n x i e r h _ hn
           obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨h1, h2, h3, -⟩ := Seg.cons h
           rw [upto, h2, if_pos (by simp)]; exact ⟨Seg.none h.1 (by have := h.le; omega), h3, h2⟩
  | cons b a ih =>
    intro n x i e r h hc hn; simp only [List.mem_cons, not_or] at hc
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨h1, h2, h3, h4⟩ := Seg.cons h
    rw [upto, h2, if_neg (by simpa [u8c] using Ne.symm hc.1)]
    obtain ⟨k1, k2, k3⟩ := ih n h3 hc.2 (by simpa using hn)
    exact ⟨Seg.join (a := [b]) ⟨h.1, by rw [h.2.1, h3.2.1]; simp, by simp [h4], by have := h3.le; omega⟩ k1, k2, k3⟩
theorem find_eq (c : UInt8) (a : List UInt8) : ∀ (n : Nat) {x : List UInt8} {i : UInt64} {r : List UInt8}, Seg x i (len x) (a ++ c :: r) → c ∉ a → a.length < n →
    Seg x i (find n x i c.toUInt64) a ∧ Seg x (find n x i c.toUInt64 + 1) (len x) r ∧ rd x (find n x i c.toUInt64) = c.toUInt64 := by
  induction a with
  | nil => intro n x i r h _ hn
           obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨h1, h2, h3, -⟩ := Seg.cons h
           rw [find, if_pos h1, h2, if_pos (by simp)]; exact ⟨Seg.none h.1 (by have := h.le; omega), h3, h2⟩
  | cons b a ih =>
    intro n x i r h hc hn; simp only [List.mem_cons, not_or] at hc
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨h1, h2, h3, h4⟩ := Seg.cons h
    rw [find, if_pos h1, h2, if_neg (by simpa [u8c] using Ne.symm hc.1)]
    obtain ⟨k1, k2, k3⟩ := ih n h3 hc.2 (by simpa using hn)
    exact ⟨Seg.join (a := [b]) ⟨h.1, by rw [h.2.1, h3.2.1]; simp, by simp [h4], by have := h3.le; omega⟩ k1, k2, k3⟩
theorem value_eq (c : UInt8) (a : List UInt8) : ∀ (n : Nat) {x : List UInt8} {i : UInt64} {r : List UInt8} (o : List UInt8), Seg x i (len x) (a ++ c :: r) → c ∉ a → a.length < n → value n x i c.toUInt64 o = o ++ a := by
  induction a with
  | nil => intro n x i r o h _ hn
           obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨h1, h2, -, -⟩ := Seg.cons h
           rw [value, if_pos h1, h2, if_pos (by simp)]; simp
  | cons b a ih =>
    intro n x i r o h hc hn; simp only [List.mem_cons, not_or] at hc
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn))
    obtain ⟨h1, h2, h3, h4⟩ := Seg.cons h
    rw [value, if_pos h1, h2, if_neg (by simpa [u8c] using Ne.symm hc.1), ih n _ h3 hc.2 (by simpa using hn), put_eq, u8]; simp
/-! ## The variables as bytes -/
abbrev Vars := List (Text × Text)
def codeV (v : Vars) : Text := v.flatMap fun (x, w) => x ++ 4 :: (w ++ [15])
/-- a letter that no sign is -/
def big (b : UInt8) : Prop := 32 ≤ b ∨ b = 10
/-- names, each once, and values without signs -/
structure OkV (v : Vars) : Prop where
  name : ∀ a ∈ v, Shell.isName a.1 = true
  value : ∀ a ∈ v, ∀ b ∈ a.2, big b
  once : (v.map (·.1)).Nodup
theorem big_not {l : Text} (h : ∀ b ∈ l, big b) (c : UInt8) (hc : ¬ big c) : c ∉ l := fun q => hc (h c q)
theorem name_big {x : Text} (h : Shell.isName x = true) : ∀ b ∈ x, big b := fun b hb => .inl (Parse.name_all h b hb).1
theorem codeV_cons (x w) (v : Vars) : codeV ((x, w) :: v) = x ++ 4 :: (w ++ 15 :: codeV v) := by simp [codeV]
theorem codeV_len (v : Vars) : (codeV v).length = Shell.sizeVars v := by
  induction v with
  | nil => rfl
  | cons a v ih => rw [show a = (a.1, a.2) from rfl, codeV_cons]; simp only [List.length_append, List.length_cons, ih, Shell.sizeVars, Shell.size, List.map_cons, List.sum_cons]; omega
/-- the name at `i` in the input, with its 4, against the one at `j` in the variables -/
theorem same_eq (a : List UInt8) : ∀ (n : Nat) (b : List UInt8) {x v : List UInt8} {i j e f : UInt64} {r s : List UInt8}, Seg x i e (a ++ 4 :: r) → Seg v j f (b ++ 4 :: s) → 4 ∉ a → 4 ∉ b → a.length < n →
    same n x i v j = if a = b then 1 else 0 := by
  induction a with
  | nil =>
    intro n b x v i j e f r s h h' _ hb hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn); obtain ⟨-, h2, -, -⟩ := Seg.cons h
    cases b with
    | nil => obtain ⟨-, k2, -, -⟩ := Seg.cons h'; rw [same, h2, k2]; simp
    | cons c b => obtain ⟨-, k2, -, -⟩ := Seg.cons h'; simp only [List.mem_cons, not_or] at hb; rw [same, h2, k2, if_neg (by rw [beq_iff_eq, u8c]; exact fun q => hb.1 q)]; simp
  | cons c a ih =>
    intro n b x v i j e f r s h h' ha hb hn; simp only [List.mem_cons, not_or] at ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hn)); obtain ⟨-, h2, h3, -⟩ := Seg.cons h
    cases b with
    | nil => obtain ⟨-, k2, -, -⟩ := Seg.cons h'; rw [same, h2, k2, if_neg (by rw [beq_iff_eq, u8c]; exact fun q => ha.1 q.symm)]; simp
    | cons d b =>
      simp only [List.mem_cons, not_or] at hb; obtain ⟨-, k2, k3, -⟩ := Seg.cons h'; rw [same, h2, k2]
      by_cases q : c = d
      · subst q; rw [if_pos (by simp), if_neg (by simpa [eqn] using Ne.symm ha.1), ih n b h3 k3 ha.2 hb.2 (by simpa using hn)]; simp
      · rw [if_neg (by simpa [u8c] using q), if_neg (by simp [q])]
/-- where the entry of a name stands: behind those with other names -/
theorem entry_eq {x : List UInt8} {i e : UInt64} {a r : List UInt8} (h : Seg x i e (a ++ 4 :: r)) (ha : 4 ∉ a) (v : Vars) : ∀ (n : Nat) {b : List UInt8} {j : UInt64}, OkV v → Seg b j (len b) (codeV v) → v.length ≤ n →
    Seg b j (entry n x i b j) (codeV (v.takeWhile (·.1 ≠ a))) ∧ Seg b (entry n x i b j) (len b) (codeV (v.dropWhile (·.1 ≠ a))) := by
  induction v with
  | nil => intro n b j _ hb hn
           have : entry n x i b j = j := by cases n with | zero => rfl | succ n => rw [entry, if_neg hb.nil]
           rw [this]; exact ⟨Seg.none hb.1 (by have := hb.le; omega), hb⟩
  | cons p v ih =>
    intro n b j ok hb hn; obtain ⟨y, w⟩ := p
    obtain ⟨n, rfl⟩ := fuel' hn (by simp)
    rw [codeV_cons] at hb
    have y4 : 4 ∉ y := big_not (name_big (ok.name _ List.mem_cons_self)) 4 (by simp [big])
    have y15 : 15 ∉ y ++ 4 :: w := by
      have := big_not (name_big (ok.name _ List.mem_cons_self)) 15 (by simp [big]); have := big_not (ok.value _ List.mem_cons_self) 15 (by simp [big]); simp_all
    rw [entry, if_pos (hb.pos (by simp)), same_eq a _ y h hb ha y4 (by have := h.fuel; simp at this; omega)]
    by_cases q : a = y
    · subst q; rw [if_pos (by simp), List.takeWhile_cons, List.dropWhile_cons]; simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
      rw [codeV_cons]; exact ⟨Seg.none hb.1 (by have := hb.le; omega), hb⟩
    · rw [if_neg (by simp [q]), List.takeWhile_cons, List.dropWhile_cons]; simp only [ne_eq, Ne.symm q, not_false_eq_true, decide_true, if_true]
      obtain ⟨k1, k2, k3⟩ := find_eq 15 (y ++ 4 :: w) (r := codeV v) (len' b) (hb.of_eq (by simp)) y15 (by have := hb.fuel; simp at this ⊢; omega)
      obtain ⟨g1, g2⟩ := ih n ⟨fun a h => ok.name a (by simp [h]), fun a h => ok.value a (by simp [h]), (List.nodup_cons.1 ok.once).2⟩ k2 (by simpa using hn)
      refine ⟨?_, g2⟩
      rw [codeV_cons]
      have one : Seg b (find (len' b) b j 15) (find (len' b) b j 15 + 1) [15] := by
        have := k1.le; have := k2.le; have := hb.le; simp at *
        refine ⟨hb.1, ?_, ?_, ?_⟩
        · rw [k2.2.1, show (find (len' b) b j 15).toNat = j.toNat + (y ++ 4 :: w).length by simp; omega, ← List.drop_drop, hb.2.1]; simp
        all_goals simp; omega
      exact (Seg.join (Seg.join k1 one) g1).of_eq (by simp)
