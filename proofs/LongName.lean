-- SPDX-License-Identifier: GPL-2.0-only
import ProgramList
import Dir
import Picture
import Drawn
/-! # nano/list.lean reads and writes a long name as `longOf` and `unitText` say -/
namespace Entries
open Fat Dir
/-- the pieces `ps` stand directly in front of `p`; the nearest one is the last -/
structure Front (x : List UInt8) (p : Nat) (ps : List (List UInt8)) : Prop where
  room : 32 * ps.length ≤ p
  size : ∀ e ∈ ps, e.length = 32
  at' : ∀ j (h : j < ps.reverse.length), At x (p - 32 * (j + 1)) ps.reverse[j]
theorem Front.nil {x p} : Front x p [] := ⟨by simp, by simp, fun j h => by simp at h⟩
theorem Front.snoc {x p ps e} (F : Front x p ps) (he : e.length = 32) (h : At x p e) : Front x (p + 32) (ps ++ [e]) := by
  have r := F.room
  refine ⟨by simp; omega, fun a ha => ?_, fun j hj => ?_⟩
  · rcases List.mem_append.1 ha with h | h; exact F.size a h; rw [List.mem_singleton.1 h]; exact he
  · have w : (ps ++ [e]).reverse = e :: ps.reverse := by simp
    cases j with
    | zero => simp only [w, List.getElem_cons_zero]; simpa using h
    | succ j => have q := F.at' j (by simp at hj ⊢; omega); simp only [w, List.getElem_cons_succ]; rw [show p + 32 - 32 * (j + 1 + 1) = p - 32 * (j + 1) by omega]; exact q
theorem Front.one {x p e} (he : e.length = 32) (h : At x p e) : Front x (p + 32) [e] := by have := (Front.nil (x := x) (p := p)).snoc he h; simpa using this
/-- all characters of the pieces, also behind the end -/
def chars (ps : List (List UInt8)) : List Nat := ps.reverse.flatMap units
theorem flat13 (l : List (List UInt8)) : (l.flatMap units).length = 13 * l.length ∧ ∀ j k, j < l.length → k < 13 → (l.flatMap units).getD (13 * j + k) 0 = (units (l.getD j [])).getD k 0 := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have u : (units e).length = 13 := by simp [units]
    refine ⟨by rw [List.flatMap_cons, List.length_append, u, ih.1]; simp; omega, fun j k hj hk => ?_⟩
    rw [List.flatMap_cons]; simp only [List.getD_eq_getElem?_getD] at ih ⊢; cases j with
    | zero => rw [List.getElem?_append_left (by omega)]; simp
    | succ j => rw [List.getElem?_append_right (by omega), u, show 13 * (j + 1) + k - 13 = 13 * j + k by omega, ih.2 j k (by simpa using hj) hk]; simp
theorem chars_len (ps) : (chars ps).length = 13 * ps.length := by unfold chars; rw [(flat13 _).1]; simp
theorem units_small (e : List UInt8) : ∀ c ∈ units e, c < 65536 := by
  intro c hc; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hc; have := (e.getD i 0).toNat_lt; have := (e.getD (i + 1) 0).toNat_lt; simp only [le]; omega
theorem chars_small (ps) : ∀ c ∈ chars ps, c < 65536 := fun c hc => by obtain ⟨e, _, h⟩ := List.mem_flatMap.1 hc; exact units_small e c h
theorem off_eq (i : UInt64) (h : i.toNat < 13) : (off i).toNat < 31 ∧ (off i).toNat + 1 < 32 ∧ ∀ e : List UInt8, (units e).getD i.toNat 0 = le e (off i).toNat 2 := by
  have : ∀ k < 13, (off (UInt64.ofNat k)).toNat < 31 ∧ (off (UInt64.ofNat k)).toNat = [1, 3, 5, 7, 9, 14, 16, 18, 20, 22, 24, 28, 30].getD k 0 := by decide
  obtain ⟨a, b⟩ := this i.toNat h; rw [UInt64.ofNat_toNat] at a b
  refine ⟨a, by omega, fun e => ?_⟩
  rw [b]; unfold units; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem (by simpa using h)]; rfl
section
variable {x : List UInt8} (hx : x.length < 2 ^ 42) {p : UInt64} {ps : List (List UInt8)} (F : Front x p.toNat ps) (hp : p.toNat < 2 ^ 42) (few : ps.length ≤ 20)
include hx F hp few
theorem un_eq (c : UInt64) (hc : c.toNat < 13 * ps.length) : (un x p c).toNat = (chars ps).getD c.toNat 0 := by
  have r := F.room
  have d : (c / 13).toNat = c.toNat / 13 := by rw [UInt64.toNat_div]; rfl
  have m : (c - c / 13 * 13).toNat = c.toNat % 13 := by
    have a : (c / 13 * 13).toNat = c.toNat / 13 * 13 := by rw [UInt64.toNat_mul, d, show UInt64.toNat 13 = 13 from rfl]; omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), a]; omega
  obtain ⟨o1, o2, o3⟩ := off_eq (c - c / 13 * 13) (by omega)
  have j : c.toNat / 13 < ps.reverse.length := by simp; omega
  have A := F.at' (c.toNat / 13) j
  have b1 : ((c / 13 + 1) * 32).toNat = 32 * (c.toNat / 13 + 1) := by rw [UInt64.toNat_mul, UInt64.toNat_add, d]; simp only [UInt64.reduceToNat]; omega
  have b2 : (p - (c / 13 + 1) * 32).toNat = p.toNat - 32 * (c.toNat / 13 + 1) := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), b1]
  rw [← b2] at A
  have s := F.size _ (List.mem_reverse.1 (List.getElem_mem j))
  have R := A.l2 hx (off (c - c / 13 * 13)) (by rw [s]; omega)
  unfold un; dsimp only
  have e : (rd x (p - (c / 13 + 1) * 32 + off (c - c / 13 * 13)) + rd x (p - (c / 13 + 1) * 32 + off (c - c / 13 * 13) + 1) * 256).toNat = (l2 x (p - (c / 13 + 1) * 32 + off (c - c / 13 * 13))).toNat := by
    rw [l2_nat]; have a := rd_lt x (p - (c / 13 + 1) * 32 + off (c - c / 13 * 13)); have b := rd_lt x (p - (c / 13 + 1) * 32 + off (c - c / 13 * 13) + 1)
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat] at *; omega
  rw [e, R, ← o3, m]
  have := (flat13 ps.reverse).2 (c.toNat / 13) (c.toNat % 13) j (by omega)
  unfold chars; rw [show 13 * (c.toNat / 13) + c.toNat % 13 = c.toNat by omega] at this; rw [this]
  have q : ps.reverse.getD (c.toNat / 13) [] = ps.reverse[c.toNat / 13] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j]; rfl
  rw [q]
/-- the number that the piece `j` places away has, or should have -/
def number (ps : List (List UInt8)) (j : Nat) : Nat := ((ps.reverse.getD j []).getD 0 0).toNat
def should (h j : Nat) : Nat := if j + 1 = h then j + 65 else j + 1
theorem nums_eq (h : UInt64) (hh : h.toNat = ps.length) (n : Nat) : ∀ j : UInt64, h.toNat - j.toNat ≤ n → j.toNat ≤ h.toNat → (nums n x p h j = 1 ∧ ∀ i, j.toNat ≤ i → i < h.toNat → number ps i = should h.toNat i) ∨ (nums n x p h j = 0 ∧ ∃ i, i < h.toNat ∧ number ps i ≠ should h.toNat i) := by
  have r := F.room
  induction n with
  | zero => intro j a b; exact .inl ⟨rfl, fun i i1 i2 => by omega⟩
  | succ n ih =>
    intro j a b; rw [nums]; by_cases q : j < h
    · have q' := UInt64.lt_iff_toNat_lt.1 q
      have j1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have b1 : ((j + 1) * 32).toNat = 32 * (j.toNat + 1) := by rw [UInt64.toNat_mul, j1]; simp only [UInt64.reduceToNat]; omega
      have b2 : (p - (j + 1) * 32).toNat = p.toNat - 32 * (j.toNat + 1) := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), b1]
      have l : j.toNat < ps.reverse.length := by simp; omega
      have A := F.at' j.toNat l; rw [← b2] at A
      have s := F.size _ (List.mem_reverse.1 (List.getElem_mem l))
      have R := A.rd hx 0 (by rw [s]; decide); rw [UInt64.add_zero] at R
      have R : (rd x (p - (j + 1) * 32)).toNat = number ps j.toNat := by unfold number; rw [R, List.getD_eq_getElem?_getD (l := ps.reverse), List.getElem?_eq_getElem l]; rfl
      have S : (if j + 1 == h then j + 65 else j + 1 : UInt64).toNat = should h.toNat j.toNat := by
        have e : (j + 1 == h) = decide (j.toNat + 1 = h.toNat) := by rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, j1]
        unfold should; rw [e]; by_cases z : j.toNat + 1 = h.toNat
        · rw [if_pos (by simpa using z), if_pos z, UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        · rw [if_neg (by simpa using z), if_neg z, j1]
      rw [if_pos q]
      by_cases w : number ps j.toNat = should h.toNat j.toNat
      · rw [if_pos (beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [R, S, w])))]
        rcases ih (j + 1) (by omega) (by omega) with ⟨e, g⟩ | e
        · refine .inl ⟨e, fun i i1 i2 => ?_⟩; by_cases z : i = j.toNat
          · rw [z]; exact w
          · exact g i (by omega) i2
        · exact .inr e
      · rw [if_neg (fun z => w (by rw [← R, ← S, beq_iff_eq.1 z]))]; exact .inr ⟨rfl, _, q', w⟩
    · rw [if_neg q]; rw [UInt64.lt_iff_toNat_lt] at q; exact .inl ⟨rfl, fun i i1 i2 => by omega⟩
/-- where the first 0 is -/
theorem zero_eq (e : UInt64) (he : e.toNat = 13 * ps.length) (n : Nat) : ∀ c : UInt64, e.toNat - c.toNat ≤ n → c.toNat ≤ e.toNat → (zero n x p c e).toNat = c.toNat + (((chars ps).drop c.toNat).takeWhile (· ≠ 0)).length := by
  have cl := chars_len ps
  have stop : ∀ c : UInt64, ¬ c.toNat < e.toNat → c.toNat ≤ e.toNat → c.toNat = c.toNat + (((chars ps).drop c.toNat).takeWhile (· ≠ 0)).length := fun c h h2 => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  induction n with
  | zero => intro c a b; exact stop c (by omega) b
  | succ n ih =>
    intro c a b; rw [zero]; by_cases q : c < e
    · have q' := UInt64.lt_iff_toNat_lt.1 q
      have U := un_eq hx F hp few c (by omega)
      have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have g : (chars ps).getD c.toNat 0 = (chars ps)[c.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [if_pos q, List.drop_eq_getElem_cons (by omega), List.takeWhile_cons, ← g, ← U]
      by_cases z : un x p c = 0
      · rw [if_pos (by simpa using z), z]; simp
      · have z' : (un x p c).toNat ≠ 0 := fun h => z (UInt64.toNat_inj.1 h)
        rw [if_neg (by simpa using z), if_pos (by simpa using z'), ih _ (by omega) (by omega), c1]; simp; omega
    · rw [if_neg q]; rw [UInt64.lt_iff_toNat_lt] at q; exact stop c q b
theorem fil_eq (e : UInt64) (he : e.toNat = 13 * ps.length) (n : Nat) : ∀ c : UInt64, e.toNat - c.toNat ≤ n → c.toNat < 2 ^ 32 → fil n x p c e = if ((chars ps).drop c.toNat).all (· = 65535) then 1 else 0 := by
  have cl := chars_len ps
  have stop : ∀ c : UInt64, ¬ c.toNat < e.toNat → (1 : UInt64) = if ((chars ps).drop c.toNat).all (· = 65535) then 1 else 0 := fun c h => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  induction n with
  | zero => intro c a _; exact stop c (by omega)
  | succ n ih =>
    intro c a b; rw [fil]; by_cases q : c < e
    · have q' := UInt64.lt_iff_toNat_lt.1 q
      have U := un_eq hx F hp few c (by omega)
      have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have g : (chars ps).getD c.toNat 0 = (chars ps)[c.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [if_pos q, List.drop_eq_getElem_cons (by omega), List.all_cons, ← g, ← U]
      by_cases z : un x p c = 65535
      · rw [if_pos (by simpa using z), ih _ (by omega) (by omega), c1, z]; rfl
      · have z' : (un x p c).toNat ≠ 65535 := fun h => z (UInt64.toNat_inj.1 h)
        rw [if_neg (by simpa using z)]; simp [z']
    · rw [if_neg q]; rw [UInt64.lt_iff_toNat_lt] at q; exact stop c q
end
theorem numbers_iff (ps : List (List UInt8)) : (ps.reverse.map fun e => (e.getD 0 0).toNat) = (List.range ps.length).map (fun i => if i + 1 = ps.length then i + 65 else i + 1) ↔ ∀ i < ps.length, number ps i = should ps.length i := by
  constructor
  · intro h i hi; have := congrArg (fun l => l.getD i 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map] at this
    rw [List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (by simpa using hi)] at this
    unfold number should; rw [List.getD_eq_getElem?_getD (l := ps.reverse), List.getElem?_eq_getElem (by simpa using hi)]; simpa using this
  · intro h; refine List.ext_getElem (by simp) fun i i1 i2 => ?_
    have hi : i < ps.length := by simpa using i1
    have := h i hi; unfold number should at this; rw [List.getD_eq_getElem?_getD (l := ps.reverse), List.getElem?_eq_getElem (by simpa using hi)] at this; simpa using this
theorem longOf_eq (ps : List (List UInt8)) : longOf ps = if ps.length ≤ 20 ∧ (∀ i < ps.length, number ps i = should ps.length i) ∧ 13 * (ps.length - 1) < ((chars ps).takeWhile (· ≠ 0)).length ∧ ((chars ps).takeWhile (· ≠ 0)).length ≤ 255 ∧ ((chars ps).drop (((chars ps).takeWhile (· ≠ 0)).length + 1)).all (· = 65535) then some ((chars ps).takeWhile (· ≠ 0)) else none := by
  unfold longOf; dsimp only; rw [show ps.reverse.flatMap units = chars ps from rfl]; simp only [numbers_iff]
/-- **the length that the program finds**: 0 if the name is not complete; its characters are the first ones -/
theorem long_eq {x : List UInt8} (hx : x.length < 2 ^ 42) {p h : UInt64} {ps : List (List UInt8)} (F : Front x p.toNat ps) (hp : p.toNat < 2 ^ 42) (hh : h.toNat = ps.length) (h0 : ps ≠ []) :
    match longOf ps with
    | none => long x p h = 0
    | some name => (long x p h).toNat = name.length ∧ 0 < name.length ∧ name.length ≤ 255 ∧ ps.length ≤ 20 ∧ name = (chars ps).take name.length := by
  have hl := List.length_pos_iff.2 h0
  rw [longOf_eq]; unfold long; dsimp only
  by_cases few : ps.length ≤ 20
  rotate_left
  · rw [if_neg (fun z => few z.1), if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact .inr (UInt64.lt_iff_toNat_lt.2 (by rw [hh]; simp only [UInt64.reduceToNat]; omega)))]
  have z : ¬(h == 0 || decide (20 < h)) = true := by simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, hh, UInt64.reduceToNat]; omega
  rw [if_neg z]
  have e13 : (h * 13).toNat = 13 * ps.length := by rw [UInt64.toNat_mul, hh]; simp only [UInt64.reduceToNat]; omega
  have e12 : ((h - 1) * 13).toNat = 13 * (ps.length - 1) := by rw [UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hh]; exact hl)), hh]; simp only [UInt64.reduceToNat]; omega
  have cl := chars_len ps
  have Z := zero_eq hx F hp few (h * 13) e13 260 0 (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega)
  simp only [UInt64.reduceToNat, List.drop_zero, Nat.zero_add] at Z
  have tl := (List.takeWhile_sublist (fun c : Nat => decide (c ≠ 0)) (l := chars ps)).length_le
  rcases nums_eq hx F hp few h hh 20 0 (by simp only [UInt64.reduceToNat]; omega) (by simp) with ⟨e, g⟩ | ⟨e, i, i1, i2⟩
  rotate_left
  · rw [e, if_pos (show ((0 : UInt64) == 0) = true from rfl), if_neg]; rintro ⟨_, z, _⟩; rw [hh] at i1 i2; exact i2 (z i i1)
  rw [e, if_neg (show ¬((1 : UInt64) == 0) = true by decide)]
  generalize hz : zero 260 x p 0 (h * 13) = l at *
  have l1 : (l + 1).toNat = l.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have Y := fil_eq hx F hp few (h * 13) e13 260 (l + 1) (by omega) (by omega)
  rw [l1, Z] at Y; rw [Y]
  have pre : (chars ps).takeWhile (· ≠ 0) = (chars ps).take ((chars ps).takeWhile (· ≠ 0)).length := (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _))
  by_cases c : 13 * (ps.length - 1) < ((chars ps).takeWhile (· ≠ 0)).length ∧ ((chars ps).takeWhile (· ≠ 0)).length ≤ 255 ∧ ((chars ps).drop (((chars ps).takeWhile (· ≠ 0)).length + 1)).all (· = 65535) = true
  · rw [if_pos ⟨few, fun i hi => by have := g i (Nat.zero_le _) (by omega); rwa [hh] at this, c⟩]
    rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, e12, Z, c.2.2, UInt64.reduceToNat]; exact ⟨⟨c.1, by omega⟩, rfl⟩)]
    exact ⟨Z, by omega, c.2.1, few, pre⟩
  · rw [if_neg (fun z => c z.2.2)]
    rw [if_neg]; simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, e12, Z, UInt64.reduceToNat]
    rintro ⟨⟨a, b⟩, d⟩; refine c ⟨a, by omega, ?_⟩; by_cases w : ((chars ps).drop (((chars ps).takeWhile (· ≠ 0)).length + 1)).all (· = 65535) = true
    · exact w
    · rw [if_neg w] at d; exact absurd d (by decide)
/-! ## The text -/
theorem digit_eq (d : UInt64) (h : d.toNat < 16) : (hexd d).toUInt8 = hex d.toNat := by
  have : ∀ k < 16, (hexd (UInt64.ofNat k)).toUInt8 = hex k := by decide +kernel
  have := this d.toNat h; rwa [UInt64.ofNat_toNat] at this
theorem uch_eq (x : List UInt8) (c : UInt64) (o : List UInt8) (h : c.toNat < 65536) : uch x c o = o ++ unitText c.toNat := by
  have a15 : ∀ d : UInt64, (d &&& 15).toNat = d.toNat % 16 := fun d => by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod d.toNat 4
  have s12 : (c >>> 12).toNat = c.toNat / 4096 % 16 := by rw [UInt64.toNat_shiftRight]; simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]; omega
  have s8 : ((c >>> 8) &&& 15).toNat = c.toNat / 256 % 16 := by rw [a15, UInt64.toNat_shiftRight]; simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  have s4 : ((c >>> 4) &&& 15).toNat = c.toNat / 16 % 16 := by rw [a15, UInt64.toNat_shiftRight]; simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]
  have q : (decide (31 < c) && decide (c < 127) && (c != 39) && (c != 47) && (c != 92)) = decide (32 ≤ c.toNat ∧ c.toNat < 127 ∧ c.toNat ≠ 39 ∧ c.toNat ≠ 47 ∧ c.toNat ≠ 92) := by
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]; omega
  have tx : txt "\\u" = [92, 117] := by decide
  unfold uch unitText; rw [q]; simp only [decide_eq_true_eq]; split
  · have : c.toUInt8 = c.toNat.toUInt8 := by apply UInt8.toNat_inj.1; simp
    rw [put, this]
  · unfold put; rw [digit_eq _ (show (c >>> 12).toNat < 16 by omega), digit_eq _ (show ((c >>> 8) &&& 15).toNat < 16 by omega), digit_eq _ (show ((c >>> 4) &&& 15).toNat < 16 by omega), digit_eq _ (show (c &&& 15).toNat < 16 by rw [a15]; omega), s12, s8, s4, a15, tx]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
theorem lon_eq {x : List UInt8} (hx : x.length < 2 ^ 42) {p : UInt64} {ps : List (List UInt8)} (F : Front x p.toNat ps) (hp : p.toNat < 2 ^ 42) (few : ps.length ≤ 20) (e : UInt64) (he : e.toNat ≤ 13 * ps.length) (n : Nat) :
    ∀ (c : UInt64) (o : List UInt8), e.toNat - c.toNat ≤ n → c.toNat ≤ e.toNat → lon n x p c e o = o ++ (((chars ps).take e.toNat).drop c.toNat).flatMap unitText := by
  have cl := chars_len ps
  have stop : ∀ (c : UInt64) (o : List UInt8), ¬ c.toNat < e.toNat → o = o ++ (((chars ps).take e.toNat).drop c.toNat).flatMap unitText := fun c o h => by rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]; simp
  induction n with
  | zero => intro c o a _; exact stop c o (by omega)
  | succ n ih =>
    intro c o a b; rw [lon]; by_cases q : c < e
    · have q' := UInt64.lt_iff_toNat_lt.1 q
      have U := un_eq hx F hp few c (by omega)
      have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have g : (chars ps).getD c.toNat 0 = (chars ps)[c.toNat]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have sm := chars_small ps _ (List.getElem_mem (show c.toNat < (chars ps).length by omega))
      rw [if_pos q, uch_eq _ _ _ (by rw [U, g]; exact sm), ih _ _ (by omega) (by omega), c1, List.drop_eq_getElem_cons (i := c.toNat) (by rw [List.length_take]; omega), List.flatMap_cons, List.getElem_take, ← g, ← U, List.append_assoc]
    · rw [if_neg q]; rw [UInt64.lt_iff_toNat_lt] at q; exact stop c o q
end Entries
