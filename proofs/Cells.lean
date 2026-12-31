-- SPDX-License-Identifier: GPL-2.0-only
import ProgramStep
import Session
import Picture
/-! # nano/step.lean draws a line as the specification does: bytes -> cells -> rows of cells -/
namespace Step
/-- a cell of the grid: letter and look -/
abbrev Duo := UInt8 × UInt8
def _root_.Cell.duo (c : Cell) : Duo := (c.letter, if c.dim then 2 else 1)
def _root_.Bar.look : Bar → UInt8 | .typed => 3 | .output => 4 | .message => 5 | .more => 6 | .ran => 7 | .goesOn => 8
/-- a row as nano/step.lean writes it: the bar, `n` cells, the mark -/
def _root_.Row.bytes (n : Nat) (r : Row) : List UInt8 :=
  [0, r.bar.look] ++ (r.cells.map Cell.duo).flatMap (fun d => [d.1, d.2]) ++ if r.broken then [43, 2] else List.replicate (2 * (n - r.cells.length) + 2) 0
/-- cells from the `p`-th of a line on, with the end of a row and the start of the next one in between -/
def strip (n : Nat) (w : UInt8) (p : Nat) : List Duo → List UInt8
  | [] => []
  | d :: l => (if 0 < p ∧ p % n = 0 then [43, 2, 0, w] else []) ++ [d.1, d.2] ++ strip n w (p + 1) l
theorem strip_append (n : Nat) (w : UInt8) (a b : List Duo) : ∀ p, strip n w p (a ++ b) = strip n w p a ++ strip n w (p + a.length) b := by
  induction a with
  | nil => intro p; rfl
  | cons d a ih => intro p; rw [List.cons_append, strip, strip, ih]; simp [Nat.add_assoc, Nat.add_comm 1]
theorem strip_plain (n : Nat) (w : UInt8) (a : List Duo) : ∀ p, p + a.length ≤ n → strip n w p a = a.flatMap (fun d => [d.1, d.2]) := by
  induction a with
  | nil => intro p _; rfl
  | cons d a ih =>
    intro p h; simp only [List.length_cons] at h
    rw [strip, if_neg (by rintro ⟨h1, h2⟩; rw [Nat.mod_eq_of_lt (by omega)] at h2; omega), ih _ (by omega)]; rfl
theorem strip_shift (n : Nat) (w : UInt8) (a : List Duo) : ∀ p, 0 < p → strip n w (n + p) a = strip n w p a := by
  induction a with
  | nil => intro p _; rfl
  | cons d a ih => intro p h; rw [strip, strip, Nat.add_assoc, ih _ (by omega), Nat.add_mod_left]; simp [h, show 0 < n + p by omega]
theorem strip_next (n : Nat) (hn : 0 < n) (w : UInt8) (a : List Duo) (ha : a ≠ []) : strip n w n a = [43, 2, 0, w] ++ strip n w 0 a := by
  cases a with
  | nil => exact absurd rfl ha
  | cons d a =>
    rw [strip, if_pos ⟨hn, Nat.mod_self n⟩, strip, if_neg (by simp)]
    have := strip_shift n w a 1 (by decide); rw [this]; rfl
/-- the empty cells behind the last of `p` cells, and the empty mark -/
def rest (n p : Nat) : List UInt8 := List.replicate (2 * (if p = 0 then n + 1 else n - (p - 1) % n)) 0
theorem rest_shift (n p : Nat) (hp : 0 < p) : rest n (n + p) = rest n p := by
  unfold rest; rw [if_neg (by omega), if_neg (by omega), show n + p - 1 = n + (p - 1) by omega, Nat.add_mod_left]
theorem rows_strip (n : Nat) (hn : 0 < n) (bar : Bar) (c : List Cell) : (fold n bar c).flatMap (Row.bytes n) = [0, bar.look] ++ strip n bar.look 0 (c.map Cell.duo) ++ rest n c.length := by
  fun_induction fold n bar c with
  | case1 c h ih =>
    rw [List.flatMap_cons, ih]
    have e : c.map Cell.duo = (c.take n).map Cell.duo ++ (c.drop n).map Cell.duo := by rw [← List.map_append, List.take_append_drop]
    have l : ((c.take n).map Cell.duo).length = n := by simp; omega
    rw [e, strip_append, l, Nat.zero_add, strip_next n hn _ _ (by simp; omega), strip_plain n _ ((c.take n).map Cell.duo) 0 (by omega)]
    rw [show c.length = n + (c.drop n).length by simp; omega, rest_shift _ _ (by simp; omega)]
    simp [Row.bytes]
  | case2 c h =>
    have h : c.length ≤ n := by omega
    rw [strip_plain n _ _ 0 (by simpa using h)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Row.bytes, Bool.false_eq_true, if_false, rest]
    congr 2; split
    · rename_i h0; rw [h0]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ## The program's pieces -/
/-- numbers that are far from the end of `UInt64` -/
theorem add_nat (p a : UInt64) (h : p.toNat + a.toNat < 2 ^ 40) : (p + a).toNat = p.toNat + a.toNat := by rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
theorem zero_iff (p : UInt64) : p = 0 ↔ p.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
theorem cel_eq (x : List UInt8) (c w p l k : UInt64) (o : List UInt8) : cel x c w p l k o = o ++ strip c.toNat w.toUInt8 p.toNat [(l.toUInt8, k.toUInt8)] := by
  unfold cel strip strip; simp only [beq_iff_eq, zero_iff, UInt64.toNat_mod]
  by_cases h : p.toNat = 0
  · simp [h, put]
  · by_cases h' : p.toNat % c.toNat = 0
    · simp [h, h', put, Nat.pos_of_ne_zero h]
    · simp [h, h', put]
theorem fill_nat (x : List UInt8) (k : UInt64) (o : List UInt8) (h : k.toNat ≤ 512) : fill 512 x k 0 o = o ++ List.replicate k.toNat 0 := fill_eq 512 x 0 k o h
theorem pad_eq (x : List UInt8) (c p : UInt64) (o : List UInt8) (h0 : 0 < c.toNat) (hc : c.toNat ≤ 253) : pad x c p o = o ++ rest c.toNat p.toNat := by
  unfold pad rest; simp only [beq_iff_eq, zero_iff]; split
  · rw [fill_nat] <;> simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    · congr 2; omega
    · omega
  · rename_i h
    have h1 : (p - 1).toNat = p.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
    have h2 : ((p - 1) % c).toNat = (p.toNat - 1) % c.toNat := by rw [UInt64.toNat_mod, h1]
    have h3 := Nat.mod_lt (p.toNat - 1) h0
    have h4 : (c - (p - 1) % c).toNat = c.toNat - (p.toNat - 1) % c.toNat := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), h2]
    rw [fill_nat] <;> simp only [UInt64.toNat_mul, h4, UInt64.reduceToNat]
    · congr 2; omega
    · omega
theorem hgt_eq (c p : UInt64) (h0 : 0 < c.toNat) (bar : Bar) (cs : List Cell) (hp : p.toNat = cs.length) (hl : cs.length < 2 ^ 40) : (hgt c p).toNat = (fold c.toNat bar cs).length := by
  have key : ∀ (n : Nat) (cs : List Cell), 0 < n → (fold n bar cs).length = if cs.length = 0 then 1 else (cs.length - 1) / n + 1 := by
    intro n cs hn; fun_induction fold n bar cs with
    | case1 c h ih =>
      rw [List.length_cons, ih]; simp only [List.length_drop]
      rw [if_neg (by omega), if_neg (by omega), show c.length - 1 = (c.length - n - 1) + n by omega, Nat.add_div_right _ hn]
    | case2 c h => split <;> simp; exact .inr (by omega)
  rw [key _ _ h0, ← hp]; unfold hgt; simp only [beq_iff_eq, zero_iff]; split
  · rfl
  · rename_i h
    have h1 : (p - 1).toNat = p.toNat - 1 := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))
    have : (p.toNat - 1) / c.toNat ≤ p.toNat - 1 := Nat.div_le_self _ _
    rw [add_nat _ _ (by rw [UInt64.toNat_div, h1]; simp; omega), UInt64.toNat_div, h1]; rfl
/-- a mark's letters as cells -/
def dims (l : List UInt8) : List Cell := l.map (⟨·, true⟩)
theorem marks_tab (p : Nat) : marks p 9 = List.replicate (7 - p % 8) 45 ++ [62] := by
  rw [marks, if_pos rfl, show txt ">" = [62] by decide]; rfl
theorem dash_eq (x : List UInt8) (c w : UInt64) (n : Nat) : ∀ (p : UInt64) (o : List UInt8), p.toNat + 8 < 2 ^ 40 → 8 ≤ n + p.toNat % 8 → 0 < n →
    dash n x c w p o = o ++ strip c.toNat w.toUInt8 p.toNat ((dims (marks p.toNat 9)).map Cell.duo) := by
  induction n with
  | zero => intro p o _ _ h; omega
  | succ n ih =>
    intro p o hp h _; rw [dash]; simp only [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_mod, UInt64.reduceToNat]
    by_cases h7 : p.toNat % 8 = 7
    · rw [if_pos h7, cel_eq, marks_tab, h7]; rfl
    · have e : (p + 1).toNat = p.toNat + 1 := add_nat p 1 (by simp; omega)
      have hm := Nat.mod_lt p.toNat (show 0 < 8 by decide)
      rw [if_neg h7, ih _ _ (by omega) (by rw [e]; omega) (by omega), cel_eq, e, marks_tab, marks_tab, show 7 - p.toNat % 8 = (7 - (p.toNat + 1) % 8) + 1 by omega, List.replicate_succ]
      rw [List.append_assoc]; congr 1
      show strip _ _ _ [((45 : UInt64).toUInt8, (2 : UInt64).toUInt8)] ++ _ = _
      exact (strip_append _ _ [((45 : UInt64).toUInt8, (2 : UInt64).toUInt8)] _ _).symm
/-- the cells of a byte; `more`: something that is no space stands behind it -/
def group (p : Nat) (b : UInt8) (more : Bool) : List Cell := if 32 < b ∧ b < 127 ∨ b = 32 ∧ more = true then [⟨b, false⟩] else dims (marks p b)
theorem draw_cons (p : Nat) (b : UInt8) (t : Text) : draw p (b :: t) = group p b (t.any (· ≠ 32)) ++ draw (p + (group p b (t.any (· ≠ 32))).length) t := by rw [draw]; rfl
theorem hexd_eq : ∀ b : UInt8, (hexd (b.toUInt64 >>> 4)).toUInt8 = hex (b.toNat / 16) ∧ (hexd (b.toUInt64 &&& 15)).toUInt8 = hex (b.toNat % 16) := allBytes (by decide +kernel)
theorem byt_eq (x : List UInt8) (c w p : UInt64) (b : UInt8) (m : Bool) (o : List UInt8) (hp : p.toNat + 8 < 2 ^ 40) :
    byt x c w p b.toUInt64 (if m then 1 else 0) o = o ++ strip c.toNat w.toUInt8 p.toNat ((group p.toNat b m).map Cell.duo) := by
  have e1 : (p + 1).toNat = p.toNat + 1 := add_nat p 1 (by simp; omega)
  have e2 : (p + 2).toNat = p.toNat + 2 := add_nat p 2 (by simp; omega)
  have e3 : (p + 3).toNat = p.toNat + 3 := add_nat p 3 (by simp; omega)
  unfold byt group
  by_cases h32 : b = 32
  · subst h32; cases m
    · simp only [show ((32 : UInt8).toUInt64 == 32) = true by decide, if_true, Bool.false_eq_true, if_false, beq_self_eq_true, cel_eq, and_false, or_false, show ¬((32 : UInt8) < 32 ∧ (32 : UInt8) < 127) by decide]
      rfl
    · simp only [show ((32 : UInt8).toUInt64 == 32) = true by decide, if_true, show ((1 : UInt64) == 0) = false by decide, Bool.false_eq_true, if_false, cel_eq]; rfl
  · rw [if_neg (by simp [eqn, h32])]
    have hv : (decide (32 < b.toUInt64) && decide (b.toUInt64 < 127)) = decide (32 < b ∧ b < 127) := by
      have : ∀ b : UInt8, (decide (32 < b.toUInt64) && decide (b.toUInt64 < 127)) = decide (32 < b ∧ b < 127) := allBytes (by decide +kernel)
      exact this b
    rw [hv]
    by_cases h : 32 < b ∧ b < 127
    · simp only [h, and_self, decide_true, if_true, true_or, cel_eq, u8]; rfl
    · simp only [h, decide_false, Bool.false_eq_true, if_false, h32, false_and, or_self]
      by_cases h9 : b = 9
      · subst h9; rw [if_pos (by decide), dash_eq x c w 8 p o hp (by omega) (by decide)]
      · rw [if_neg (by simp [eqn, h9])]
        by_cases h13 : b = 13
        · subst h13; rw [if_pos (by decide), cel_eq, cel_eq, e1, List.append_assoc, show dims (marks p.toNat 13) = [⟨92, true⟩] ++ [⟨114, true⟩] by simp [marks]; decide, List.map_append, strip_append]; rfl
        · rw [if_neg (by simp [eqn, h13]), cel_eq, cel_eq, cel_eq, cel_eq, e1, e2, e3, (hexd_eq b).1, (hexd_eq b).2]
          have : dims (marks p.toNat b) = [⟨92, true⟩] ++ ([⟨120, true⟩] ++ ([⟨hex (b.toNat / 16), true⟩] ++ [⟨hex (b.toNat % 16), true⟩])) := by
            rw [marks, if_neg h9, if_neg h32, if_neg h13, show txt "\\x" = [92, 120] by decide]; rfl
          rw [this]; simp only [List.map_append, strip_append, List.append_assoc]; rfl
theorem wid_eq (p : UInt64) (b : UInt8) (m : Bool) : (wid p b.toUInt64).toNat = (group p.toNat b m).length := by
  unfold wid
  by_cases h9 : b = 9
  · subst h9
    rw [if_pos (by decide), show group p.toNat 9 m = dims (marks p.toNat 9) by simp [group], marks_tab, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]
    simp [dims]; omega
  · rw [if_neg (by simp [eqn, h9])]
    by_cases h13 : b = 13
    · subst h13; cases m <;> rfl
    · rw [if_neg (by simp [eqn, h13])]
      have hv : (decide (32 ≤ b.toUInt64) && decide (b.toUInt64 < 127)) = decide (32 < b ∧ b < 127 ∨ b = 32) := by
        have : ∀ b : UInt8, (decide (32 ≤ b.toUInt64) && decide (b.toUInt64 < 127)) = decide (32 < b ∧ b < 127 ∨ b = 32) := allBytes (by decide +kernel)
        exact this b
      rw [hv]; unfold group
      by_cases h : 32 < b ∧ b < 127
      · simp [h]
      · by_cases h32 : b = 32
        · subst h32; cases m <;> rfl
        · simp [h, h32, marks, h9, h13, dims]; decide
/-- cells of `t` when something visible follows: no space in it is at the end -/
def inner (p : Nat) : Text → List Cell
  | [] => []
  | b :: t => group p b true ++ inner (p + (group p b true).length) t
theorem group_more (p : Nat) (b : UInt8) (h : b ≠ 32) (m m' : Bool) : group p b m = group p b m' := by simp [group, h]
theorem group_length (p : Nat) (b : UInt8) (m m' : Bool) : (group p b m).length = (group p b m').length := by
  by_cases h : b = 32
  · subst h; cases m <;> cases m' <;> simp [group, marks, dims] <;> decide
  · rw [group_more p b h m m']
theorem draw_inner (a r : Text) (hr : r.any (· ≠ 32) = true) : ∀ p, draw p (a ++ r) = inner p a ++ draw (p + (inner p a).length) r := by
  induction a with
  | nil => intro p; simp [inner]
  | cons b a ih =>
    intro p; rw [List.cons_append, draw_cons, show (a ++ r).any (· ≠ 32) = true by rw [List.any_append, hr]; simp, ih, inner]; simp [Nat.add_assoc]
theorem wide_eq (t : Text) : ∀ (n : Nat) (x : List UInt8) (i e p : UInt64), Seg x i e t → t.length ≤ n → p.toNat + 8 * t.length < 2 ^ 39 →
    (wide n x i e p).toNat = p.toNat + (draw p.toNat t).length ∧ (draw p.toNat t).length ≤ 8 * t.length ∧ (inner p.toNat t).length = (draw p.toNat t).length := by
  induction t with
  | nil => intro n x i e p h _ _; cases n <;> simp [wide, h.nil, draw, inner]
  | cons b t ih =>
    intro n x i e p h hn hp; obtain ⟨h1, h2, h3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hp hn
      have hw := wid_eq p b (t.any (· ≠ 32)); have hw' := wid_eq p b true
      have h8 : (wid p b.toUInt64).toNat ≤ 8 := by
        unfold wid; split
        · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        · split
          · decide
          · split <;> decide
      have ep : (p + wid p b.toUInt64).toNat = p.toNat + (wid p b.toUInt64).toNat := add_nat _ _ (by omega)
      obtain ⟨i1, i2, i3⟩ := ih n x _ e (p + wid p b.toUInt64) h3 (by omega) (by omega)
      rw [wide, if_pos h1, h2, i1, draw_cons, inner, List.length_append, List.length_append, ← hw', ← hw, ← ep, i3]
      refine ⟨by omega, by simp only [List.length_cons]; omega, by omega⟩
theorem any_cons (b : UInt8) (t : Text) : (b :: t).any (· ≠ 32) = (decide (b ≠ 32) || t.any (· ≠ 32)) := rfl
/-- `solid`: a place is before it exactly if something visible stands there or behind -/
theorem solid_eq (t : Text) : ∀ (n : Nat) (x : List UInt8) (i e k : UInt64), Seg x i e t → t.length ≤ n → k.toNat ≤ i.toNat →
    ∀ a b, t = a ++ b → ((i.toNat + a.length < (solid n x i e k).toNat) ↔ b.any (· ≠ 32) = true) := by
  induction t with
  | nil => intro n x i e k h _ hk a b q; simp at q; obtain ⟨rfl, rfl⟩ := q; cases n <;> simp [solid, h.nil] <;> omega
  | cons c t ih =>
    intro n x i e k h hn hk a b q; obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [solid, if_pos h1, h2]
      have hk' : (if (c.toUInt64 == 32) = true then k else i + 1).toNat ≤ (i + 1).toNat := by split <;> omega
      have next := ih n x (i + 1) e _ h3 (by simpa using hn) hk'
      cases a with
      | cons d a => simp at q; have := next a b q.2; rw [h4] at this; simp only [List.length_cons]; rw [← this]; omega
      | nil =>
        simp at q; subst q; rw [any_cons]
        have n0 := next [] t rfl
        by_cases hc : c = 32
        · subst hc; simp only [show ((32 : UInt8).toUInt64 == 32) = true by decide, if_true] at n0 ⊢
          simp only [List.length_nil, Nat.add_zero, ne_eq, not_true_eq_false, decide_false, Bool.false_or] at n0 ⊢
          -- no position strictly between: the value is k or behind i
          have low : ∀ (t : Text) (n : Nat) (i k : UInt64), Seg x i e t → t.length ≤ n → (t.any (· ≠ 32) = false → solid n x i e k = k) := by
            intro t; induction t with
            | nil => intro n i k h _ _; cases n <;> simp [solid, h.nil]
            | cons d t ih' =>
              intro n i k h hn hd; obtain ⟨g1, g2, g3, _⟩ := h.cons
              rw [any_cons] at hd; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Classical.not_not] at hd
              cases n with
              | zero => simp at hn
              | succ n => rw [solid, if_pos g1, g2, hd.1, if_pos (by decide)]; exact ih' n _ _ g3 (by simpa using hn) (by simpa using hd.2)
          constructor
          · intro q
            by_cases ht : t.any (· ≠ 32) = true
            · exact ht
            · have := low t n (i + 1) k h3 (by simpa using hn) (by simpa using ht); rw [this] at q; omega
          · intro q; have := n0.2 q; omega
        · have hs : ∀ (t : Text) (n : Nat) (i k : UInt64), Seg x i e t → t.length ≤ n → k.toNat ≤ i.toNat → k.toNat ≤ (solid n x i e k).toNat := by
            intro t; induction t with
            | nil => intro n i k h _ _; cases n <;> simp [solid, h.nil]
            | cons d t ih' =>
              intro n i k h hn hk; obtain ⟨g1, g2, g3, g4⟩ := h.cons
              cases n with
              | zero => simp at hn
              | succ n =>
                rw [solid, if_pos g1]; refine Nat.le_trans ?_ (ih' n _ _ g3 (by simpa using hn) ?_) <;> split <;> omega
          have := hs t n (i + 1) (i + 1) h3 (by simpa using hn) (Nat.le_refl _)
          simp only [show (c.toUInt64 == 32) = false by simp [eqn, hc], Bool.false_eq_true, if_false] at this ⊢
          simp [hc]; omega
/-- drawing, when `t` separates the spaces at the end from the others -/
theorem drw_eq (t : Text) : ∀ (n : Nat) (x : List UInt8) (c w i e k p : UInt64) (o : List UInt8), Seg x i e t → t.length ≤ n → p.toNat + 8 * t.length < 2 ^ 39 →
    (∀ a b, t = a ++ b → ((i.toNat + a.length < k.toNat) ↔ b.any (· ≠ 32) = true)) → drw n x c w i e k p o = o ++ strip c.toNat w.toUInt8 p.toNat ((draw p.toNat t).map Cell.duo) := by
  induction t with
  | nil => intro n x c w i e k p o h _ _ _; cases n <;> simp [drw, h.nil, draw, strip]
  | cons b t ih =>
    intro n x c w i e k p o h hn hp hk; obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hp hn
      have hw := wid_eq p b (t.any (· ≠ 32))
      have h8 := (wide_eq [b] 1 x i (i + 1) p ⟨h.1, by rw [drop_at x i (by have := h.le; simp at this; omega) (by have := h.1; omega), h4]; rw [rd_at x i (by have := h.le; simp at this; omega), u64_eq] at h2; rw [h2]; rfl, by simp [h4], by have := h3.le; omega⟩ (by simp) (by simp; omega)).2.1
      have h8 : (wid p b.toUInt64).toNat ≤ 8 := by
        rw [draw_cons] at h8; simp only [draw, List.append_nil, List.length_cons, List.length_nil] at h8; rw [wid_eq p b _]; exact h8
      have ep : (p + wid p b.toUInt64).toNat = p.toNat + (wid p b.toUInt64).toNat := add_nat _ _ (by omega)
      have hf : (if i < k then 1 else 0 : UInt64) = if (b :: t).any (· ≠ 32) then 1 else 0 := by
        have := hk [] (b :: t) rfl; simp only [List.length_nil, Nat.add_zero] at this
        by_cases q : i < k
        · rw [if_pos q, if_pos (this.1 (by rwa [lt64] at q))]
        · rw [if_neg q, if_neg (fun z => q (by rw [lt64]; exact this.2 z))]
      have hg : group p.toNat b ((b :: t).any (· ≠ 32)) = group p.toNat b (t.any (· ≠ 32)) := by
        by_cases q : b = 32
        · subst q; rfl
        · exact group_more _ _ q _ _
      rw [drw, if_pos h1, h2, hf, byt_eq x c w p b _ o (by omega), hg, ih n x c w _ e k _ _ h3 (by omega) (by omega) (fun a r q => by
        have := hk (b :: a) r (by rw [q]; rfl); rw [← this, h4, List.length_cons]; omega), draw_cons, List.map_append, strip_append, List.append_assoc, ep, hw]
      simp
theorem drw_inner (t : Text) : ∀ (n : Nat) (x : List UInt8) (c w i e p : UInt64) (o : List UInt8), Seg x i e t → t.length ≤ n → p.toNat + 8 * t.length < 2 ^ 39 →
    drw n x c w i e e p o = o ++ strip c.toNat w.toUInt8 p.toNat ((inner p.toNat t).map Cell.duo) := by
  induction t with
  | nil => intro n x c w i e p o h _ _; cases n <;> simp [drw, h.nil, inner, strip]
  | cons b t ih =>
    intro n x c w i e p o h hn hp; obtain ⟨h1, h2, h3, h4⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hp hn
      have hw := wid_eq p b true
      have h8 : (wid p b.toUInt64).toNat ≤ 8 := by
        unfold wid; split
        · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        · split
          · decide
          · split <;> decide
      have ep : (p + wid p b.toUInt64).toNat = p.toNat + (wid p b.toUInt64).toNat := add_nat _ _ (by omega)
      rw [drw, if_pos h1, h2, if_pos h1, show byt x c w p b.toUInt64 1 o = _ from byt_eq x c w p b true o (by omega), ih n x c w _ e _ _ h3 (by omega) (by omega), inner, List.map_append, strip_append, List.append_assoc, ep, hw]
      simp
/-- the bytes of a line's rows -/
def rowBytes (n : Nat) (bar : Bar) (cs : List Cell) : List UInt8 := (fold n bar cs).flatMap (Row.bytes n)
/-- **A line is drawn as the specification says**, with one dim letter behind it or none. -/
theorem row_eq {x i e t} (c w k : UInt64) (bar : Bar) (o : List UInt8) (h : Seg x i e t) (h0 : 0 < c.toNat) (hc : c.toNat ≤ 253) (hw : w.toUInt8 = bar.look) (ht : t.length < 2 ^ 32) (hk : k ≠ 95) :
    row x c w i e k o = o ++ rowBytes c.toNat bar (draw 0 t ++ if k = 0 then [] else [⟨k.toUInt8, true⟩]) := by
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hw1 := wide_eq t (len' x) x i e 0 h h.fuel (by simp; omega)
  have hd := drw_eq t (len' x) x c w i e (solid (len' x) x i e i) 0 (put (put o 0) w) h h.fuel (by simp; omega) (solid_eq t _ x i e i h h.fuel (Nat.le_refl _))
  rw [hz] at hw1 hd; simp only [Nat.zero_add] at hw1
  unfold row rowBytes; rw [rows_strip _ h0, ← hw]; simp only [beq_iff_eq, if_neg hk]; split
  · rename_i q; subst q; rw [pad_eq _ _ _ _ h0 hc, hd, hw1.1]; simp [put]
  · rw [pad_eq _ _ _ _ h0 hc, cel_eq, hd, add_nat _ _ (by rw [hw1.1]; simp; omega), hw1.1, List.map_append, strip_append]; simp [put, Cell.duo]
theorem front_inner (t : Text) : front t = inner 0 t := by
  have h := front_eq t; rw [draw_inner t [95] (by decide)] at h
  exact List.append_cancel_right (h.symm.trans (by simp [draw]))
/-- The line being typed, with the cursor behind it. -/
theorem row_typing {x i e t} (c w : UInt64) (bar : Bar) (o : List UInt8) (h : Seg x i e t) (h0 : 0 < c.toNat) (hc : c.toNat ≤ 253) (hw : w.toUInt8 = bar.look) (ht : t.length < 2 ^ 32) :
    row x c w i e 95 o = o ++ rowBytes c.toNat bar (front t ++ [⟨95, true⟩]) := by
  have hz : (0 : UInt64).toNat = 0 := rfl
  have hw1 := wide_eq t (len' x) x i e 0 h h.fuel (by simp; omega)
  have hd := drw_inner t (len' x) x c w i e 0 (put (put o 0) w) h h.fuel (by simp; omega)
  rw [hz] at hw1 hd; simp only [Nat.zero_add] at hw1
  unfold row rowBytes; rw [rows_strip _ h0, ← hw, front_inner]; simp only [beq_iff_eq, if_true]; rw [if_neg (by decide)]
  rw [pad_eq _ _ _ _ h0 hc, cel_eq, hd, add_nat _ _ (by rw [hw1.1]; simp; omega), hw1.1, List.map_append, strip_append, ← hw1.2.2]; simp [put, Cell.duo]
end Step
