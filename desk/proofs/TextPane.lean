-- SPDX-License-Identifier: GPL-2.0-only
import Lines
import TextFile
/-! # The text pane shows the bytes of the file, each with its own look -/
namespace Desk
open Look
/-! ## One byte -/
/-- how many cells, and what stands in cell `j` of them: the program's `wide` and `sign` in natural numbers. `m`: something else than spaces follows -/
def wideN (b p : Nat) : Nat := if b = 9 then 8 - p % 8 else if 32 ≤ b ∧ b < 127 then 1 else if b = 13 then 2 else 4
def hexN (n : Nat) : Nat := if n < 10 then 48 + n else 87 + n
def signN (b p j : Nat) (m : Bool) : Nat :=
  if b = 9 then (if j = 7 - p % 8 then 318 else 301) else if 32 ≤ b ∧ b < 127 then (if b = 32 ∧ m = false then 302 else b)
  else if j = 0 then 348 else if b = 13 then 370 else if j = 1 then 376 else if j = 2 then 256 + hexN (b / 16) else 256 + hexN (b % 16)
/-- a cell as a number: 256 more for a mark -/
def code (c : Cell) : Nat := c.letter.toNat + if c.dim then 256 else 0
theorem hex_eq (n : Nat) (h : n < 16) : (Look.hex n).toNat = hexN n := (show ∀ k : Fin 16, (Look.hex k.1).toNat = hexN k.1 from by decide) ⟨n, h⟩
theorem group_eq (p : Nat) (b : UInt8) (m : Bool) : (group p b m).length = wideN b.toNat p ∧ ∀ j (h : j < (group p b m).length), code (group p b m)[j] = signN b.toNat p j m := by
  have n9 : (b = 9) = (b.toNat = 9) := propext ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
  have n32 : (b = 32) = (b.toNat = 32) := propext ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
  have n13 : (b = 13) = (b.toNat = 13) := propext ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.1 h⟩
  have vis : (32 < b ∧ b < 127) = (32 < b.toNat ∧ b.toNat < 127) := by rw [UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]; rfl
  have lt := b.toNat_lt
  unfold wideN signN
  by_cases c1 : (32 < b ∧ b < 127) ∨ (b = 32 ∧ m = true)
  · have k1 := c1; rw [vis, n32] at k1
    have g : group p b m = [⟨b, false⟩] := if_pos c1
    rw [g, if_neg (by omega), if_pos (by omega)]; refine ⟨rfl, fun j h => ?_⟩
    have : j < 1 := h; obtain rfl : j = 0 := by omega
    have q : ¬(b.toNat = 32 ∧ m = false) := by rintro ⟨h1, h2⟩; rcases k1 with c | c; omega; rw [h2] at c; exact absurd c.2 (by decide)
    rw [if_neg (by omega), if_pos (by omega), if_neg q]; rfl
  have k1 := c1; rw [vis, n32] at k1
  have g : group p b m = (marks p b).map (⟨·, true⟩) := if_neg c1
  rw [g]; unfold marks
  by_cases c2 : b = 9
  · have k2 := c2; rw [n9] at k2
    simp only [if_pos c2, if_pos k2]; have g : txt ">" = [62] := by decide
    rw [g]; refine ⟨by simp; omega, fun j h => ?_⟩
    simp only [List.length_map, List.length_append, List.length_replicate, List.length_cons, List.length_nil] at h
    simp only [List.getElem_map]; by_cases k : j = 7 - p % 8
    · rw [if_pos k, List.getElem_append_right (by simp; omega)]; simp [k]; rfl
    · rw [if_neg k, List.getElem_append_left (by simp; omega), List.getElem_replicate]; rfl
  have k2 := c2; rw [n9] at k2; simp only [if_neg c2, if_neg k2]
  by_cases c3 : b = 32
  · have k3 := c3; rw [n32] at k3; have mf : m = false := by cases m; rfl; exact absurd (.inr ⟨c3, rfl⟩) c1
    simp only [if_pos c3, if_pos (show 32 ≤ b.toNat ∧ b.toNat < 127 by omega), if_pos (show b.toNat = 32 ∧ m = false from ⟨k3, mf⟩)]
    rw [show txt "." = [46] by decide]; refine ⟨rfl, fun j h => ?_⟩; have : j < 1 := h; obtain rfl : j = 0 := by omega
    rfl
  have k3 := c3; rw [n32] at k3; simp only [if_neg c3, if_neg (show ¬(32 ≤ b.toNat ∧ b.toNat < 127) by omega)]
  by_cases c4 : b = 13
  · have k4 := c4; rw [n13] at k4; simp only [if_pos c4, if_pos k4]; rw [show txt "\\r" = [92, 114] by decide]; refine ⟨rfl, fun j h => ?_⟩; have : j < 2 := h
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  · have k4 := c4; rw [n13] at k4; simp only [if_neg c4, if_neg k4]; rw [show txt "\\x" = [92, 120] by decide]; refine ⟨rfl, fun j h => ?_⟩; have : j < 4 := h
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · rfl
    · rfl
    · show (Look.hex (b.toNat / 16)).toNat + 256 = 256 + hexN _; rw [hex_eq _ (by omega), Nat.add_comm]
    · show (Look.hex (b.toNat % 16)).toNat + 256 = 256 + hexN _; rw [hex_eq _ (by omega), Nat.add_comm]
theorem group_pos (p : Nat) (b : UInt8) (m : Bool) : 0 < (group p b m).length ∧ (group p b m).length ≤ 8 := by rw [(group_eq p b m).1]; unfold wideN; (repeat' split) <;> omega

/-! ## A line in the input -/
/-- bytes `a` to `t - 1` are the line `l`; `z`: behind them only spaces; `e`: one more if the newline is missing -/
structure InLine (x : List UInt8) (a t z e : Nat) (l : Text × Bool) : Prop where
  long : t = a + l.1.length
  bytes : At x a l.1
  ends : e = t + if l.2 then 0 else 1
  z1 : a ≤ z ∧ z ≤ t
  z2 : ∀ q, z ≤ q → q < t → at' x q = 32
  z3 : z = a ∨ at' x (z - 1) ≠ 32
  small : t < 2 ^ 32
theorem InLine.byte {x a t z e l} (H : InLine x a t z e l) {q : Nat} (h1 : a ≤ q) (h2 : q < t) : ∃ h : q - a < l.1.length, at' x q = (l.1[q - a]).toNat := by
  have := H.long; refine ⟨by omega, ?_⟩; have := H.bytes.get (q - a) (by omega); rw [show a + (q - a) = q by omega] at this
  rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
/-- is there anything but spaces behind byte `q`? -/
theorem InLine.more {x a t z e l} (H : InLine x a t z e l) {q : Nat} (h1 : a ≤ q) (h2 : q < t) (sp : at' x q = 32) : (l.1.drop (q - a + 1)).any (· ≠ 32) = decide (q < z) := by
  have L := H.long; rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  have n32 : ∀ b : UInt8, b ≠ 32 ↔ b.toNat ≠ 32 := fun b => ⟨fun h h' => h (UInt8.toNat_inj.1 h'), fun h h' => h (by rw [h']; rfl)⟩
  constructor
  · rintro ⟨b, hb, nb⟩; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hb; rw [List.length_drop] at hi; rw [List.getElem_drop] at nb
    have nb := (n32 _).1 (by simpa using nb)
    obtain ⟨_, e⟩ := H.byte (q := q + 1 + i) (by omega) (by omega)
    refine Classical.byContradiction fun c => nb ?_
    rw [← H.z2 (q + 1 + i) (by omega) (by omega), e]; congr 2; omega
  · intro qz; have z3 := H.z3.resolve_left (by omega); have z1 := H.z1
    have ne : q ≠ z - 1 := fun h => z3 (by rw [← h, sp])
    obtain ⟨hl, e⟩ := H.byte (q := z - 1) (by omega) (by omega)
    refine ⟨l.1[z - 1 - a], List.mem_iff_getElem.2 ⟨z - 1 - (q + 1), by rw [List.length_drop]; omega, by rw [List.getElem_drop]; congr 1; omega⟩, ?_⟩
    simpa using (n32 _).2 (by rw [← e]; exact z3)
/-- the cells from unit `q` on: a byte, or behind them the mark for the missing newline -/
def rest (a t : Nat) (l : Text × Bool) (q p : Nat) : List Cell := if q ≤ t then draw p (l.1.drop (q - a)) ++ (if l.2 then [] else [⟨37, true⟩]) else []
/-- the unit at `q`, and what the program says of it -/
theorem unit_eq {x a t z e l} (H : InLine x a t z e l) {q p : Nat} (h1 : a ≤ q) (h2 : q < e) (hp : p < 2 ^ 33) : ∃ G : List Cell, ((0 < G.length ∧ G.length ≤ 8) ∧ rest a t l q p = G ++ rest a t l (q + 1) (p + G.length)) ∧
    (Paint.wide x (u t) (u q) (u p) = u G.length ∧ ∀ j (h : j < G.length), Paint.sign x (u t) (u z) (u q) (u j) (u p) = u (code G[j])) := by
  have L := H.long; have E := H.ends; have S := H.small; have z1 := H.z1
  have qt : q ≤ t := by rw [E] at h2; split at h2 <;> omega
  have B : ∀ n, n < 2 ^ 40 → n < BIG := fun n h => by unfold BIG; omega
  by_cases c : q = t
  · subst c; have lf : l.2 = false := by cases h : l.2; rfl; rw [h] at E; simp at E; omega
    refine ⟨[⟨37, true⟩], ⟨⟨Nat.one_pos, by decide⟩, ?_⟩, ?_, fun j h => ?_⟩
    · unfold rest; rw [if_pos (Nat.le_refl q), if_neg (show ¬ q + 1 ≤ q by omega), List.drop_of_length_le (show l.1.length ≤ q - a by omega), lf]; rfl
    · unfold Paint.wide; dsimp only; rw [if_pos (by simp)]; rfl
    · have : j < 1 := h; obtain rfl : j = 0 := by omega
      unfold Paint.sign; dsimp only; rw [if_pos (by simp)]; rfl
  · obtain ⟨hl, b⟩ := H.byte h1 (by omega)
    have dr : l.1.drop (q - a) = l.1[q - a] :: l.1.drop (q - a + 1) := List.drop_eq_getElem_cons hl
    have b' := at_lt x q; have G := group_eq p l.1[q - a] ((l.1.drop (q - a + 1)).any (· ≠ 32)); rw [← b] at G
    refine ⟨group p l.1[q - a] ((l.1.drop (q - a + 1)).any (· ≠ 32)), ⟨group_pos .., ?_⟩, ?_, fun j h => ?_⟩
    · unfold rest; rw [if_pos qt, if_pos (show q + 1 ≤ t by omega), dr, draw_cons, show q + 1 - a = q - a + 1 by omega, List.append_assoc]
    · rw [G.1]; unfold Paint.wide wideN; dsimp only
      rw [rd_u x (B q (by omega)), u_beq (B q (by omega)) (B t (by omega)), if_neg (by simpa using c)]
      simp only [show (9 : UInt64) = u 9 from rfl, show (8 : UInt64) = u 8 from rfl, show (32 : UInt64) = u 32 from rfl, show (127 : UInt64) = u 127 from rfl, show (13 : UInt64) = u 13 from rfl, u_beq (B (at' x q) (by omega)) (show 9 < BIG by decide), u_beq (B (at' x q) (by omega)) (show 13 < BIG by decide), u_le (show 32 < BIG by decide) (B (at' x q) (by omega)), u_lt (B (at' x q) (by omega)) (show 127 < BIG by decide), Bool.and_eq_true, decide_eq_true_eq]
      rw [u_mod (B p (by omega)) (by decide), u_sub (by decide) (by omega)]; (repeat' split) <;> rfl
    · rw [G.2 j h]; have jj := h; rw [G.1] at jj; have j8 : j < 8 := by unfold wideN at jj; (repeat' split at jj) <;> omega
      unfold Paint.sign signN; dsimp only
      rw [rd_u x (B q (by omega)), u_beq (B q (by omega)) (B t (by omega)), if_neg (by simpa using c)]
      simp only [show (9 : UInt64) = u 9 from rfl, show (8 : UInt64) = u 8 from rfl, show (7 : UInt64) = u 7 from rfl, show (32 : UInt64) = u 32 from rfl, show (127 : UInt64) = u 127 from rfl, show (13 : UInt64) = u 13 from rfl, show (0 : UInt64) = u 0 from rfl, show (1 : UInt64) = u 1 from rfl, show (2 : UInt64) = u 2 from rfl]
      rw [u_mod (B p (by omega)) (by decide), u_sub (show 7 < BIG by decide) (by omega)]
      simp only [u_beq (B (at' x q) (by omega)) (show 9 < BIG by decide), u_beq (B (at' x q) (by omega)) (show 13 < BIG by decide), u_beq (B (at' x q) (by omega)) (show 32 < BIG by decide), u_le (show 32 < BIG by decide) (B (at' x q) (by omega)), u_lt (B (at' x q) (by omega)) (show 127 < BIG by decide), u_le (B z (by omega)) (B q (by omega)),
        u_beq (B j (by omega)) (B (7 - p % 8) (by omega)), u_beq (B j (by omega)) (show 0 < BIG by decide), u_beq (B j (by omega)) (show 1 < BIG by decide), u_beq (B j (by omega)) (show 2 < BIG by decide), Bool.and_eq_true, decide_eq_true_eq]
      have hx : ∀ n, n < 16 → 256 + Paint.hexa (u n) = u (256 + hexN n) := by intro n h; unfold Paint.hexa hexN; simp only [show (10 : UInt64) = u 10 from rfl, u_lt (B n (by omega)) (show 10 < BIG by decide)]; split <;> simp only [show (256 : UInt64) = u 256 from rfl, show (48 : UInt64) = u 48 from rfl, show (87 : UInt64) = u 87 from rfl, u_add]
      rw [show (16 : UInt64) = u 16 from rfl, u_div (B _ (by omega)) (by decide), u_mod (B _ (by omega)) (by decide), hx _ (by omega), hx _ (by omega)]
      have spc : (at' x q = 32 ∧ z ≤ q) ↔ (at' x q = 32 ∧ (l.1.drop (q - a + 1)).any (· ≠ 32) = false) := by
        constructor
        · rintro ⟨h1', h2'⟩; exact ⟨h1', by rw [H.more h1 (by omega) h1']; exact decide_eq_false (by omega)⟩
        · rintro ⟨h1', h2'⟩; refine ⟨h1', ?_⟩; rw [H.more h1 (by omega) h1'] at h2'; have := of_decide_eq_false h2'; omega
      simp only [spc]; (repeat' split) <;> first | rfl | contradiction
theorem rest_end {x a t z e l} (H : InLine x a t z e l) (p : Nat) : rest a t l e p = [] := by
  have L := H.long; have E := H.ends; unfold rest; split
  · next h => cases h2 : l.2
              · rw [h2] at E; simp at E; omega
              · rw [h2] at E; simp at E; rw [List.drop_of_length_le (by omega)]; rfl
  · rfl

/-! ## The loop over the cells -/
/-- what stands in cell `c` of the pane, as a number -/
def codeAt (L : List Cell) (c1 l c : Nat) : Nat := if c = l then 572 else if c + 1 = c1 ∧ c + 1 < L.length then 574 else match L[c]? with | some k => code k | none => 32
/-- line `y` of a cell -/
def cellInk (x : List UInt8) (s y i : Nat) : Colour := Paint.ink x 528 (u (s % 256)) (u i) (u y) * if s < 256 then 65793 else if s < 512 then 257 else 65536
theorem stamp_eq (x : List UInt8) (s y : Nat) (hs : s < 1000) : ∀ n i o, i ≤ at' x 528 → at' x 528 - i ≤ n → Paint.stamp n x (u s) (u y) (u i) o = o ++ (List.range' i (at' x 528 - i)).flatMap fun i => dots x (cellInk x s y i) := by
  have w := at_lt x 528; have B : ∀ n, n < 2000 → n < BIG := fun n h => by unfold BIG; omega
  intro n; induction n with
  | zero => intro i o h1 h2; rw [Paint.stamp, show at' x 528 - i = 0 by omega]; simp
  | succ n ih =>
    intro i o h1 h2; rw [Paint.stamp, show rd x 528 = u (at' x 528) from rd_u x (p := 528) (by decide)]; simp only [u_lt (B i (by omega)) (B (at' x 528) (by omega))]; split
    · rw [show (1 : UInt64) = u 1 from rfl, u_add, ih _ _ (by omega) (by omega), dot_eq, show at' x 528 - i = (at' x 528 - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons, List.append_assoc]; congr 3
      unfold cellInk; rw [show (256 : UInt64) = u 256 from rfl, show (512 : UInt64) = u 512 from rfl, u_mod (B s (by omega)) (by decide)]; simp only [u_lt (B s (by omega)) (show 256 < BIG by decide), u_lt (B s (by omega)) (show 512 < BIG by decide)]
    · rw [show at' x 528 - i = 0 by omega]; simp
theorem gap {a b : Nat} (h : a < b) : b - a = b - (a + 1) + 1 := by omega
theorem gap' {a b c n : Nat} (h : b - a ≤ n + 1) (e : c = a + 1) : b - c ≤ n := by omega
/-- the pixels of cells `c` to `c1 - 1`, those before `c0` left out -/
def cellsFrom (x : List UInt8) (L : List Cell) (y c0 c1 lc c : Nat) : List UInt8 := (List.range' c (c1 - c)).flatMap fun c => if c < c0 then [] else (List.range' 0 (at' x 528)).flatMap fun i => dots x (cellInk x (codeAt L c1 lc c) y i)
/-- from cell `p + j` on. `L`: all cells of the line; from `p` on they are those of the units from `q` on, and `j` is in the first of these units -/
theorem cells_eq {x a t z e l} (H : InLine x a t z e l) (y c0 c1 lc : Nat) (h1 : c1 < 2 ^ 32) (h0 : c0 < 2 ^ 32) (hlc : lc < 2 ^ 32) (L : List Cell) : ∀ n q j p o, a ≤ q → q ≤ e → p + j ≤ c1 → c1 - (p + j) ≤ n →
    (j = 0 ∨ (q < e ∧ ∃ k, Paint.wide x (u t) (u q) (u p) = u k ∧ (j < k ∧ k ≤ 8))) → (∀ i, L[p + i]? = (rest a t l q p)[i]?) →
    Paint.cells n x (u t) (u z) (u e) (u y) (u c0) (u c1) (u lc) (u q) (u j) (u p) o = o ++ cellsFrom x L y c0 c1 lc (p + j) := by
  have B : ∀ n, n < 2 ^ 40 → n < BIG := fun n h => by unfold BIG; omega
  have cb : ∀ k : Cell, code k < 512 := fun k => by unfold code; have := k.letter.toNat_lt; split <;> omega
  have E := H.ends; have S := H.small; have e33 : e < 2 ^ 33 := by rw [E]; split <;> omega
  have len : ∀ (R : List Cell) p, (∀ i, L[p + i]? = R[i]?) → ∀ i, (p + i < L.length ↔ i < R.length) := by
    intro R p h i; have := h i; constructor
    · intro k; refine Classical.byContradiction fun c => ?_; rw [List.getElem?_eq_none (l := R) (by omega), List.getElem?_eq_getElem k] at this; cases this
    · intro k; refine Classical.byContradiction fun c => ?_; rw [List.getElem?_eq_none (l := L) (by omega), List.getElem?_eq_getElem k] at this; cases this
  intro n; induction n with
  | zero => intro q j p o _ _ g1 g2 _ _; unfold cellsFrom; rw [Paint.cells, show c1 - (p + j) = 0 by omega]; simp
  | succ n ih =>
    intro q j p o q1 q2 g1 g2 hj inv; rw [Paint.cells]; dsimp only; rw [u_add p j]; simp only [u_lt (B (p + j) (by omega)) (B c1 (by omega))]
    by_cases cc : p + j < c1
    rotate_left; · rw [if_neg cc]; unfold cellsFrom; rw [show c1 - (p + j) = 0 by omega]; simp
    rw [if_pos cc]; have j33 : j < 2 ^ 32 := by omega
    simp only [u_lt (B q (by omega)) (B e (by omega)), show (1 : UInt64) = u 1 from rfl, u_add]
    have small : codeAt L c1 lc (p + j) < 1000 := by unfold codeAt; split; decide; split; decide; split; exact Nat.lt_trans (cb _) (by decide); decide
    have tail : (if u (p + j) < u c0 then o else Paint.stamp 256 x (u (codeAt L c1 lc (p + j))) (u y) 0 o) = o ++ (if p + j < c0 then [] else (List.range' 0 (at' x 528)).flatMap fun i => dots x (cellInk x (codeAt L c1 lc (p + j)) y i)) := by
      simp only [u_lt (B (p + j) (by omega)) (B c0 (by omega))]; split
      · simp
      · rw [show (0 : UInt64) = u 0 from rfl, stamp_eq x _ y small 256 0 o (Nat.zero_le _) (by have := at_lt x 528; omega), Nat.sub_zero]
    have step : cellsFrom x L y c0 c1 lc (p + j) = (if p + j < c0 then [] else (List.range' 0 (at' x 528)).flatMap fun i => dots x (cellInk x (codeAt L c1 lc (p + j)) y i)) ++ cellsFrom x L y c0 c1 lc (p + j + 1) := by
      unfold cellsFrom; rw [gap cc, List.range'_succ, List.flatMap_cons]
    have pick : ∀ (C : Prop) [Decidable C] (s : UInt64), (C ↔ p + j + 1 < L.length) → s = u (match L[p + j]? with | some k => code k | none => 32) →
        (if (u (p + j) == u lc) = true then 572 else if (u (p + j + 1) == u c1) = true ∧ C then 574 else s) = u (codeAt L c1 lc (p + j)) := by
      intro C _ s e1 e2; rw [u_beq (B _ (by omega)) (B _ (by omega)), u_beq (B _ (by omega)) (B _ (by omega)), e2]; unfold codeAt; simp only [decide_eq_true_eq, e1]; (repeat' split) <;> first | rfl | contradiction
    by_cases qe : q < e
    · obtain ⟨G, ⟨g0, hr⟩, hw, hs⟩ := unit_eq H q1 qe (p := p) (by omega)
      have jG : j < G.length := by
        rcases hj with rfl | ⟨_, k, k1, k2, k3⟩
        · exact g0.1
        · rw [hw, u_inj (B _ (by omega)) (B _ (by omega))] at k1; omega
      have more : (q + 1 < e ∨ (q < e ∧ j + 1 < G.length)) ↔ p + j + 1 < L.length := by
        rw [Nat.add_assoc, len _ _ inv, hr, List.length_append]; by_cases k : q + 1 < e
        · obtain ⟨G', ⟨g0', hr'⟩, _⟩ := unit_eq H (q := q + 1) (p := p + G.length) (by omega) k (by omega)
          rw [hr', List.length_append]; omega
        · rw [show q + 1 = e by omega, rest_end H, List.length_nil]; omega
      have here : L[p + j]? = some G[j] := by rw [inv, hr, List.getElem?_append_left jG, List.getElem?_eq_getElem jG]
      simp only [if_pos qe, hw, hs j jG, u_lt (B (j + 1) (by omega)) (B G.length (by omega)), u_lt (B (q + 1) (by omega)) (B e (by omega)), Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [pick _ _ more (by rw [here]), tail, step, ← List.append_assoc]
      by_cases k : j + 1 < G.length
      · rw [if_pos k, ih q (j + 1) p _ q1 q2 (by omega) (gap' g2 (by omega)) (.inr ⟨qe, _, hw, k, g0.2⟩) inv, Nat.add_assoc p j 1]
      · rw [if_neg k, show (0 : UInt64) = u 0 from rfl, u_add, ih (q + 1) 0 (p + G.length) _ (by omega) (by omega) (by omega) (gap' g2 (by omega)) (.inl rfl) (fun i => by
          rw [Nat.add_assoc, inv, hr, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]), show p + G.length + 0 = p + j + 1 by omega]
    · obtain rfl : q = e := by omega
      obtain rfl : j = 0 := by rcases hj with h | h; exact h; omega
      have no := inv; rw [rest_end H] at no
      simp only [if_neg qe, u_lt (show 1 < BIG by decide) (show 1 < BIG by decide), u_lt (B (0 + 1) (by omega)) (show 1 < BIG by decide), u_lt (B (q + 1) (by omega)) (B q (by omega)), Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      rw [pick _ _ (by have := len _ _ no 1; simp only [List.length_nil] at this; omega) (by rw [no]; rfl), tail, step, ← List.append_assoc, if_neg (by omega), show (0 : UInt64) = u 0 from rfl, u_add,
        ih q 0 (p + 1) _ q1 q2 (by omega) (gap' g2 (by omega)) (.inl rfl) (fun i => by rw [rest_end H, Nat.add_assoc, no]; rfl)]

/-! ## The spaces at the end of a line -/
theorem trail_eq (x : List UInt8) (a t : Nat) (ht : t < 2 ^ 32) : ∀ n z, a ≤ z → z ≤ t → z - a ≤ n → (∀ q, z ≤ q → q < t → at' x q = 32) → ∃ z', (Paint.trail n x (u a) (u z) = u z' ∧ (a ≤ z' ∧ z' ≤ t)) ∧ ((∀ q, z' ≤ q → q < t → at' x q = 32) ∧ (z' = a ∨ at' x (z' - 1) ≠ 32)) := by
  have B : ∀ n, n < 2 ^ 40 → n < BIG := fun n h => by unfold BIG; omega
  intro n; induction n with
  | zero => intro z h1 h2 h3 h4; exact ⟨z, ⟨rfl, h1, h2⟩, h4, .inl (by omega)⟩
  | succ n ih =>
    intro z h1 h2 h3 h4; rw [Paint.trail]; simp only [u_lt (B a (by omega)) (B z (by omega))]
    by_cases c : a < z
    rotate_left; · rw [if_neg c]; exact ⟨z, ⟨rfl, h1, h2⟩, h4, .inl (by omega)⟩
    rw [if_pos c, show (1 : UInt64) = u 1 from rfl, show (32 : UInt64) = u 32 from rfl, u_sub (B z (by omega)) (by omega), rd_u x (B _ (by omega)), u_beq (B _ (by have := at_lt x (z - 1); omega)) (by decide)]
    by_cases k : at' x (z - 1) = 32
    · rw [if_pos (decide_eq_true k)]; exact ih (z - 1) (by omega) (by omega) (by omega) fun q q1 q2 => by by_cases r : q = z - 1; rw [r, k]; exact h4 q (by omega) q2
    · rw [if_neg (by simpa using k)]; exact ⟨z, ⟨rfl, h1, h2⟩, h4, .inr k⟩

/-! ## The table of lines -/
/-- the bytes of the text whose table of lines stands at `d`, and whose end is at `f` -/
def fileText (x : List UInt8) (d f : Nat) : Text := slice x (d + 4 * four x d + 8) (f - (d + 4 * four x d + 8))
/-- where each line begins if the first one begins at `b`; and one more -/
def begins : Nat → List (Text × Bool) → List Nat
  | b, [] => [b]
  | b, l :: r => b :: begins (b + l.1.length + 1) r
/-- the table is right: it says of each line of the text where it begins -/
structure TextAt (x : List UInt8) (d f : Nat) : Prop where
  first : 512 ≤ d
  room : d + 4 * four x d + 8 ≤ f
  inside : f ≤ x.length
  starts : (List.range' 0 (four x d + 1)).map (fun i => four x (d + 4 + 4 * i)) = begins (d + 4 * four x d + 8) (fileLines [] (fileText x d f))
theorem begins_len : ∀ (l : List (Text × Bool)) b, (begins b l).length = l.length + 1 := by intro l; induction l with | nil => intro b; rfl | cons a l ih => intro b; rw [begins, List.length_cons, ih]; rfl
theorem begins_head (l : List (Text × Bool)) (b : Nat) : (begins b l).getD 0 0 = b := by cases l <;> rfl
/-- line `i` stands where the table says, and has its newline unless it ends with the file -/
theorem lines_at (x : List UInt8) : ∀ (T l : Text) b, At x b (l ++ T) → ∀ i (h : i < (fileLines l T).length), let r := (fileLines l T)[i]; let s := (begins b (fileLines l T)).getD i 0
    (At x s r.1 ∧ (begins b (fileLines l T)).getD (i + 1) 0 = s + r.1.length + 1) ∧ ((b ≤ s ∧ s + r.1.length ≤ b + (l ++ T).length) ∧ (r.2 = true ↔ s + r.1.length < b + (l ++ T).length)) := by
  intro T; induction T with
  | nil =>
    intro l b H i h; simp only [List.append_nil] at H ⊢; by_cases c : l = []
    · have e : fileLines l [] = [] := if_pos c
      rw [e] at h; exact absurd h (Nat.not_lt_zero _)
    · have e : fileLines l [] = [(l, false)] := if_neg c
      simp only [e] at h ⊢; have : i < 1 := h; obtain rfl : i = 0 := by omega
      exact ⟨⟨H, rfl⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨fun h => (by cases h), fun h => absurd h (Nat.lt_irrefl _)⟩⟩
  | cons c T ih =>
    intro l b H i h; by_cases k : c = 10
    · have e : fileLines l (c :: T) = (l, true) :: fileLines [] T := if_pos k
      simp only [e] at h ⊢
      have H2 : At x (b + l.length + 1) ([] ++ T) := by have := H.right; exact this.right (l := [c])
      have ln : (l ++ c :: T).length = l.length + T.length + 1 := by simp; omega
      cases i with
      | zero => refine ⟨⟨H.left, ?_⟩, ⟨Nat.le_refl _, ?_⟩, ⟨fun _ => ?_, fun _ => rfl⟩⟩
                · show (begins (b + l.length + 1) _).getD 0 0 = _; rw [begins_head]; rfl
                · show b + l.length ≤ _; rw [ln]; omega
                · show b + l.length < _; rw [ln]; omega
      | succ i => have q := ih [] (b + l.length + 1) H2 i (by simpa using h); dsimp only at q
                  have l2 : ([] ++ T).length = T.length := rfl
                  rw [l2] at q; rw [ln]; simp only [List.getElem_cons_succ]
                  show (At x ((begins (b + l.length + 1) (fileLines [] T)).getD i 0) _ ∧ (begins (b + l.length + 1) (fileLines [] T)).getD (i + 1) 0 = (begins (b + l.length + 1) (fileLines [] T)).getD i 0 + _ + 1) ∧
                    (b ≤ (begins (b + l.length + 1) (fileLines [] T)).getD i 0 ∧ (begins (b + l.length + 1) (fileLines [] T)).getD i 0 + _ ≤ _) ∧ (_ ↔ (begins (b + l.length + 1) (fileLines [] T)).getD i 0 + _ < _)
                  refine ⟨q.1, ⟨by omega, by omega⟩, ?_⟩; rw [q.2.2]; omega
    · have e : fileLines l (c :: T) = fileLines (l ++ [c]) T := if_neg k
      simp only [e] at h ⊢; have a : l ++ c :: T = (l ++ [c]) ++ T := by simp
      rw [a] at H ⊢; exact ih _ b H i h
theorem lineCells_rest (a t : Nat) (l : Text × Bool) (h : a ≤ t) : rest a t l a 0 = lineCells l := by unfold rest lineCells; rw [if_pos h, Nat.sub_self]; rfl

/-! ## The pane -/
theorem grid (x : List UInt8) (F : Nat → Nat → Colour) (k : Nat) : ∀ n, (List.range' 0 n).flatMap (fun c => (List.range' 0 k).flatMap fun i => dots x (F c i)) = drawn x (n * k) fun a => F (a / k) (a % k) := by
  intro n; induction n with
  | zero => rw [Nat.zero_mul]; rfl
  | succ n ih =>
    rw [← List.range'_append_1 (s := 0) (m := n) (n := 1), List.flatMap_append, ih, Nat.add_mul, Nat.one_mul, drawn_add]; congr 1
    simp only [List.range'_one, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_add]
    refine drawn_congr fun a ha => ?_
    rw [Nat.mul_comm n k, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt ha, Nat.add_zero]
theorem cells_drawn (x : List UInt8) (L : List Cell) (y c0 n lc : Nat) : cellsFrom x L y c0 (c0 + n) lc 0 = drawn x (n * at' x 528) fun a => cellInk x (codeAt L (c0 + n) lc (c0 + a / at' x 528)) y (a % at' x 528) := by
  unfold cellsFrom; rw [Nat.sub_zero, ← List.range'_append_1, List.flatMap_append, Nat.zero_add]
  have e : ∀ F : Nat → List UInt8, (List.range' 0 c0).flatMap (fun c => if c < c0 then [] else F c) = [] := by
    intro F; rw [List.flatMap_eq_nil_iff]; intro c hc; exact if_pos (by simpa using hc)
  rw [e, List.nil_append, show List.range' c0 n = (List.range' 0 n).map (c0 + ·) by rw [List.map_add_range'] ; rfl, List.flatMap_map, ← grid x (fun c i => cellInk x (codeAt L (c0 + n) lc (c0 + c)) y i)]
  exact flat_congr fun c _ => if_neg (by omega)
theorem column_ink (x : List UInt8) (L : List Cell) (y c0 n lc i a : Nat) (hy : y < 65536) (ha : a < 65536) (hc : c0 + i < 2 ^ 32 - 1) (hlc : lc = if 0 < c0 ∧ L ≠ [] then c0 else 2 ^ 32 - 1) :
    cellInk x (codeAt L (c0 + n) lc (c0 + i)) y a = (column L c0 n i).ink (fontOf x 528) a y := by
  have K : ∀ s, cellInk x s y a = UInt64.ofNat ((fontOf x 528).ink (s % 256) a y) * if s < 256 then 65793 else if s < 512 then 257 else 65536 := by
    intro s; unfold cellInk; rw [show (528 : UInt64) = u 528 from rfl, ink_eq x 528 _ _ _ (by decide) (Nat.mod_lt _ (by decide)) ha hy]
  have c1 : (c0 + i = lc) ↔ (i = 0 ∧ (0 < c0 ∧ L ≠ [])) := by rw [hlc]; split; (next h => exact ⟨fun k => ⟨by omega, h⟩, fun k => by omega⟩); (next h => exact ⟨fun k => by omega, fun k => absurd k.2 h⟩)
  have c2 : (c0 + i + 1 = c0 + n ∧ c0 + i + 1 < L.length) ↔ (i + 1 = n ∧ c0 + i + 1 < L.length) := by omega
  unfold codeAt column; simp only [c1, c2, K]; split; rfl
  split; rfl
  cases L[c0 + i]? with
  | none => rfl
  | some k => obtain ⟨b, m⟩ := k; have := b.toNat_lt; unfold Show.ink code; dsimp only; cases m
              · simp only [Bool.false_eq_true, if_false, Nat.add_zero]; rw [Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
              · simp only [if_true]; rw [show (b.toNat + 256) % 256 = b.toNat by omega, if_neg (by omega), if_pos (by omega)]
/-- **the text pane shows its file** -/
theorem text_eq (x : List UInt8) (d f s w h y : Nat) (T : TextAt x d f) (hd : d < 2 ^ 32) (hf : f < 2 ^ 32) (hs : s < 65536) (hw : w < 65536) (hh : h < 65536) (hy : y < 65536) (o : List UInt8) :
    Paint.text x (u d) (u f) (u s) (u w) (u h) (u y) o = o ++ drawn x w fun a => textPane (fontOf x 528) (fileText x d f) s w h a y := by
  have B : ∀ n, n < 2 ^ 40 → n < BIG := fun n h => by unfold BIG; omega
  have hg := at_lt x 529; have hk := at_lt x 528; have hn := four_lt x d; have d1 : y / at' x 529 ≤ y := Nat.div_le_self ..; have d2 : s / 4096 ≤ 15 := by omega
  have m1 : at' x 529 * (y / at' x 529 + 1) ≤ 256 * 65536 := Nat.mul_le_mul (by omega) (by omega)
  have d3 : w / at' x 528 ≤ w := Nat.div_le_self ..; have d4 : w / at' x 528 * at' x 528 ≤ w := Nat.div_mul_le_self ..
  have ye : y % at' x 529 ≤ y := Nat.mod_le ..
  have len := congrArg List.length T.starts; rw [begins_len, List.length_map, List.length_range'] at len
  unfold Paint.text; dsimp only
  simp only [show (529 : UInt64) = u 529 from rfl, show (528 : UInt64) = u 528 from rfl, show (4096 : UInt64) = u 4096 from rfl, show (40 : UInt64) = u 40 from rfl, show (1 : UInt64) = u 1 from rfl, show (4 : UInt64) = u 4 from rfl, show (8 : UInt64) = u 8 from rfl]
  rw [rd_u x (by decide), rd_u x (by decide), u_div (B y (by omega)) (B _ (by omega)), u_mod (B s (by omega)) (by decide), u_div (B s (by omega)) (by decide), u_div (B w (by omega)) (B _ (by omega)), u_mod (B y (by omega)) (B _ (by omega))]
  simp only [u_add, u_mul]; rw [l4_u x (by unfold BIG; omega), l4_u x (by unfold BIG; omega), l4_u x (by unfold BIG; omega)]
  simp only [u_le (B _ (show at' x 529 * (y / at' x 529 + 1) < 2 ^ 40 by omega)) (B h (by omega)), u_lt (B (s % 4096 + y / at' x 529) (by omega)) (B (four x d) (by omega)), Bool.and_eq_true, decide_eq_true_eq]
  by_cases C : at' x 529 * (y / at' x 529 + 1) ≤ h ∧ s % 4096 + y / at' x 529 < four x d
  · rw [if_pos C]; have C2 := C.2
    have get : ∀ i, i < four x d + 1 → four x (d + 4 + 4 * i) = (begins (d + 4 * four x d + 8) (fileLines [] (fileText x d f))).getD i 0 := by
      intro i hi; rw [← T.starts]; simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' hi]
    have base : At x (d + 4 * four x d + 8) ([] ++ fileText x d f) := by show slice _ _ (fileText x d f).length = _; unfold fileText; rw [slice_len]; rfl
    have LA := lines_at x (fileText x d f) [] _ base (s % 4096 + y / at' x 529) (by omega); dsimp only at LA
    have fl : ([] ++ fileText x d f).length = f - (d + 4 * four x d + 8) := slice_len ..
    have some : (fileLines [] (fileText x d f))[s % 4096 + y / at' x 529]? = some (fileLines [] (fileText x d f))[s % 4096 + y / at' x 529] := List.getElem?_eq_getElem _
    rw [← get _ (by omega), ← get _ (by omega), fl] at LA; have ro := T.room; have ins := T.inside
    rw [show d + 4 + 4 * (s % 4096 + y / at' x 529 + 1) = d + 8 + 4 * (s % 4096 + y / at' x 529) by omega] at LA
    have pane : ∀ a, textPane (fontOf x 528) (fileText x d f) s w h a y = if a / at' x 528 < w / at' x 528 then (column (lineCells (fileLines [] (fileText x d f))[s % 4096 + y / at' x 529]) (s / 4096 * 40) (w / at' x 528) (a / at' x 528)).ink (fontOf x 528) (a % at' x 528) (y % at' x 529) else 0 := by
      intro a; unfold textPane; simp only [show (fontOf x 528).high = at' x 529 from rfl, show (fontOf x 528).wide = at' x 528 from rfl, some]
      by_cases z : a / at' x 528 < w / at' x 528
      · rw [if_pos ⟨C.1, z⟩, if_pos z]
      · rw [if_neg (fun k => z k.2), if_neg z]
    simp only [pane]; clear pane some get base
    generalize (fileLines [] (fileText x d f))[s % 4096 + y / at' x 529] = l at *; generalize four x (d + 4 + 4 * (s % 4096 + y / at' x 529)) = a at *; generalize four x (d + 8 + 4 * (s % 4096 + y / at' x 529)) = t' at *
    obtain ⟨⟨A1, A2⟩, ⟨A3, A4⟩, A5⟩ := LA; obtain ⟨t, ht⟩ : ∃ t, t = a + l.1.length := ⟨_, rfl⟩
    rw [u_sub (B t' (by omega)) (by omega), show t' - 1 = t by omega, u_beq (B t (by omega)) (B f (by omega))]
    obtain ⟨z, ⟨Z1, Z2⟩, Z3, Z4⟩ := trail_eq x a t (by omega) (len' x) t (by omega) (Nat.le_refl _) (by unfold len'; omega) (fun q h1 h2 => by omega)
    obtain ⟨e, he⟩ : ∃ e, e = t + if l.2 then 0 else 1 := ⟨_, rfl⟩
    have ee : (if decide (t = f) = true then u t + u 1 else u t) = u e := by
      rw [he]; cases q : l.2
      · rw [if_pos (decide_eq_true (by have : ¬ a + l.1.length < d + 4 * four x d + 8 + (f - (d + 4 * four x d + 8)) := fun h => Bool.false_ne_true (q.symm.trans (A5.2 h)); omega)), u_add]; rfl
      · rw [if_neg (by have := A5.1 q; simp; omega)]; rfl
    have IL : InLine x a t z e l := ⟨ht, A1, he, Z2, Z3, Z4, by omega⟩
    have e1 : e ≤ t + 1 := by rw [he]; split <;> omega
    have e0 : t ≤ e := by omega
    have ne : a < e ↔ lineCells l ≠ [] := by
      rw [← lineCells_rest a t l (by omega)]; constructor
      · intro h; obtain ⟨G, ⟨g0, hr⟩, _⟩ := unit_eq IL (q := a) (p := 0) (Nat.le_refl _) h (by decide)
        intro n; rw [hr] at n; have := congrArg List.length n; rw [List.length_append, List.length_nil] at this; omega
      · intro n; refine Classical.byContradiction fun h => n ?_; obtain rfl : e = a := by omega
        exact rest_end IL 0
    obtain ⟨lc, hlc⟩ : ∃ lc, lc = if 0 < s / 4096 * 40 ∧ lineCells l ≠ [] then s / 4096 * 40 else 2 ^ 32 - 1 := ⟨_, rfl⟩
    have ll : (if u 0 < u (s / 4096 * 40) ∧ u a < u e then u (s / 4096 * 40) else 4294967295) = u lc := by
      simp only [u_lt (show 0 < BIG by decide) (B (s / 4096 * 40) (by omega)), u_lt (B a (by omega)) (B e (by omega)), ne]; rw [hlc]; split <;> rfl
    have lcs : lc < 2 ^ 32 := by rw [hlc]; split <;> omega
    rw [ee, Z1, show (0 : UInt64) = u 0 from rfl, ll, cells_eq IL _ _ _ lc (by omega) (by omega) lcs (lineCells l) 66200 a 0 0 o (Nat.le_refl _) (by omega) (Nat.zero_le _) (by omega) (.inl rfl) (fun i => by rw [lineCells_rest a t l (by omega), Nat.zero_add]),
      cells_drawn, u_sub (B w (by omega)) d4, show u 0 = (0 : UInt64) from rfl, fill_eq x 0 65536 _ _ (by omega) (B _ (by omega)), List.append_assoc]; refine congrArg (o ++ ·) ?_
    rw [drawn_split x (w / at' x 528 * at' x 528) (w - w / at' x 528 * at' x 528) w _ (by omega)]; refine congr (congrArg HAppend.hAppend (drawn_congr fun i hi => ?_)) (drawn_congr (f := fun _ => 0) fun i hi => ?_)
    · have ps : 0 < at' x 528 := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hi; omega
      have q1 : i / at' x 528 < w / at' x 528 := (Nat.div_lt_iff_lt_mul ps).2 hi; have q2 := Nat.mod_lt i ps
      rw [if_pos q1, column_ink x _ _ _ _ lc _ _ (by omega) (by omega) (by omega) hlc]
    · rw [if_neg]; intro q
      have ps : 0 < at' x 528 := Nat.pos_of_ne_zero fun h => by rw [h, Nat.div_zero, Nat.div_zero] at q; omega
      have := (Nat.div_lt_iff_lt_mul ps).1 q; omega
  · rw [if_neg C, fill_eq x 0 65536 w o (by omega) (B _ (by omega))]; refine congrArg (o ++ ·) ?_
    refine drawn_congr (f := fun _ => 0) fun a _ => ?_; unfold textPane; simp only [show (fontOf x 528).high = at' x 529 from rfl]
    split
    · next q => rw [List.getElem?_eq_none (by have := fun h => C ⟨q.1, h⟩; omega)]
    · rfl
end Desk
