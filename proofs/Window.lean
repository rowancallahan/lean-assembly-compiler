-- SPDX-License-Identifier: GPL-2.0-only
import Tables
import PageWalk
/-! # What the tables of `prep` show
Read as nano's `Box.walk` reads page tables (Intel SDM volume 3, 4.5). That a processor reads them so is assumed; Kraken has none. -/
namespace Early
open Code Code.Prep Base Asm Box
theorem word_eq (m : Mem) (a : Nat) : Box.word m a = (ld8 m a).toNat := by
  have h : ∀ i, (m i).toNat < 256 := fun i => (m i).toNat_lt
  have h0 := h (a + 0); have h1 := h (a + 1); have h2 := h (a + 2); have h3 := h (a + 3); have h4 := h (a + 4); have h5 := h (a + 5); have h6 := h (a + 6); have h7 := h (a + 7)
  rw [ld8, UInt64.toNat_ofNat']; simp only [Box.word, slice, nat8, nat4, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add, Nat.reduceAdd]
  omega
/-- the bytes of the tables that a walk looks at -/
def Reads (m : Mem) : Nat → Nat → Nat → Nat → Prop
  | 0, _, _, _ => False
  | l + 1, t, va, a =>
    let x := t + va / 2 ^ (12 + 9 * l) % 512 * 8; let e := Box.word m x
    (x ≤ a ∧ a < x + 8) ∨ (bit 0 e = true ∧ ¬ (l = 0 ∨ bit 7 e ∧ l ≤ 2) ∧ Reads m l (e % 2 ^ 52 / 4096 * 4096) va a)
/-- the same place, and no right to write or to execute less -/
def Same (g g' : Page) : Prop := g'.place = g.place ∧ (g.write = true → g'.write = true) ∧ (g.exec = true → g'.exec = true)
theorem word_same {m m' : Mem} {x : Nat} (h : ∀ a, x ≤ a → a < x + 8 → m' a = m a) : Box.word m' x = Box.word m x := by rw [word_eq, word_eq, ld_congr h]
theorem kept {m m' : Mem} (l : Nat) : ∀ {t va : Nat} {r r' g : Page}, (∀ a, Reads m l t va a → m' a = m a) → (r.write = true → r'.write = true) → (r.exec = true → r'.exec = true) → walk m l t va r = some g → ∃ g', walk m' l t va r' = some g' ∧ Same g g' := by
  induction l with
  | zero => intro t va r r' g _ _ _ h; simp [walk] at h
  | succ l ih =>
    intro t va r r' g hr w x h
    have e := word_same (m := m) (m' := m') (x := t + va / 2 ^ (12 + 9 * l) % 512 * 8) fun a h1 h2 => hr a (.inl ⟨h1, h2⟩)
    rw [walk] at h ⊢; dsimp only at h ⊢; rw [e]
    generalize he : Box.word m (t + va / 2 ^ (12 + 9 * l) % 512 * 8) = e at h ⊢
    by_cases b0 : bit 0 e = true
    · rw [if_neg (by simp [b0])] at h ⊢
      by_cases c : l = 0 ∨ bit 7 e = true ∧ l ≤ 2
      · rw [if_pos c] at h ⊢; split at h
        · cases h
        · rename_i q; rw [if_neg q]; cases h; exact ⟨_, rfl, rfl, by simp only [Bool.and_eq_true]; exact fun h => ⟨w h.1, h.2⟩, by simp only [Bool.and_eq_true]; exact fun h => ⟨x h.1, h.2⟩⟩
      · rw [if_neg c] at h ⊢; split at h
        · cases h
        · rename_i q; rw [if_neg q]
          exact ih (fun a ha => hr a (.inr (by rw [he]; exact ⟨b0, c, ha⟩))) (by simp only [Bool.and_eq_true]; exact fun h => ⟨w h.1, h.2⟩) (by simp only [Bool.and_eq_true]; exact fun h => ⟨x h.1, h.2⟩) h
    · rw [if_pos (by simp [b0])] at h; cases h
variable {p : Spots} {own : Nat → Prop} {m m' : Mem} {D : Nat} {cr3 : UInt64}
theorem to_nat {x : UInt64} {n : Nat} (h : x = UInt64.ofNat n) (l : n < 2 ^ 64) : x.toNat = n := by rw [h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt l]
/-- **the window**: of the gigabyte from 0x80000000 on, the first half is the memory that AllocatePages gave, for writing and executing, not for ring 3; the second half is not there -/
theorem window_shown (F : p.Fits own m D) (M : p.Made m m' D cr3) (va : Nat) (h : START ≤ va) (h' : va < 0xC0000000) :
    translate m' p.tab va = if va < 0xA0000000 then some ⟨p.win + (va - START), false, true, true⟩ else none := by
  obtain ⟨w1, w3, w4, w2⟩ := lie p F.page; have low := F.low
  have eP : PAGES = 131587 := rfl
  have eS : START = 0x80000000 := rfl
  rw [eS] at h ⊢; simp only [eP] at low
  have o := M.one.1; have t := M.two.1; obtain ⟨t1, t2⟩ := M.three
  generalize p.tab = tab at *; generalize p.win = win at *
  have i4 : va / 2 ^ (12 + 9 * 3) % 512 * 8 = 0 := by simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]; omega
  have i3 : va / 2 ^ (12 + 9 * 2) % 512 * 8 = 8 * 2 := by simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]; omega
  rw [translate, if_pos (.inl (by omega))]
  rw [walk_table m' va 3 tab (tab + 0x1000) (by decide) _ false (by rw [i4, Nat.add_zero, word_eq, to_nat o (by omega)]; simp) (by omega) (by omega)]
  rw [walk_table m' va 2 (tab + 0x1000) (tab + 0x2000) (by decide) _ false (by rw [i3, word_eq, to_nat t (by omega)]; simp) (by omega) (by omega)]
  split
  · have i : va / 2 ^ 21 % 512 < 256 := by omega
    have e := t1 _ i
    rw [walk_page m' va (tab + 0x2000) (win + va / 2 ^ 21 % 512 * 2 ^ 21) _ false true false (by rw [word_eq, Nat.mul_comm _ 8, to_nat e (by omega)]; simp; omega) (by omega) (by omega)]
    simp; omega
  · have e := t2 (va / 2 ^ 21 % 512 - 256) (by omega)
    exact walk_absent m' va 1 _ _ (by rw [word_eq, show tab + 0x2000 + va / 2 ^ (12 + 9 * 1) % 512 * 8 = tab + 0x2800 + 8 * (va / 2 ^ 21 % 512 - 256) by simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reducePow]; omega, e]; rfl)
/-- **everywhere else, what the firmware's tables show stays where it is**, if none of its tables lies in the memory that it has just given away -/
theorem others_same (F : p.Fits own m D) (M : p.Made m m' D cr3) (odd : (ld8 m p.C).toNat % 2 = 1) (old : ∀ va a, Reads m 4 p.C va a → a < p.P ∨ p.P + PAGES * 4096 ≤ a) (va : Nat) (h : va / 2 ^ 30 ≠ 2) {g : Page} (hg : translate m p.C va = some g) :
    ∃ g', translate m' p.tab va = some g' ∧ Same g g' := by
  obtain ⟨w1, w3, w4, w2⟩ := lie p F.page; have low := F.low
  have eP : PAGES = 131587 := rfl
  have hD := (F.first odd).1
  have same : ∀ a, Reads m 4 p.C va a → m' a = m a := fun a ha => M.rest a (old va a ha)
  rw [translate] at hg ⊢; by_cases ca : va < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ va ∧ va < 2 ^ 64
  case neg => rw [if_neg ca] at hg; cases hg
  rw [if_pos ca] at hg ⊢
  simp only [eP] at low
  have i4 : va / 2 ^ (12 + 9 * 3) = va / 2 ^ 39 := rfl
  by_cases c : va / 2 ^ 39 % 512 = 0
  · -- the first 512 GiB
    have e4 : Box.word m (p.C + va / 2 ^ (12 + 9 * 3) % 512 * 8) = (ld8 m p.C).toNat := by rw [i4, c, Nat.zero_mul, Nat.add_zero, word_eq]
    have b0 : bit 0 (ld8 m p.C).toNat = true := by simp [Box.bit, odd]
    have cD : (ld8 m p.C).toNat % 2 ^ 52 / 4096 * 4096 = D := by rw [hD]; omega
    rw [walk] at hg; dsimp only at hg; rw [e4, b0, cD] at hg
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Nat.reduceEqDiff, Nat.reduceLeDiff, and_false, or_false] at hg
    by_cases b7 : bit 7 (ld8 m p.C).toNat = true
    · rw [if_pos b7] at hg; cases hg
    rw [if_neg b7] at hg
    have r3 : ∀ a, Reads m 3 D va a → m' a = m a := fun a ha => same a (.inr (by dsimp only; rw [e4, cD]; exact ⟨b0, by simp, ha⟩))
    have o := M.one.1; have t := M.two.2 (va / 2 ^ 30 % 512) (by omega) (by omega)
    rw [walk_table m' va 3 p.tab (p.tab + 0x1000) (by decide) _ false (by rw [i4, c, Nat.zero_mul, Nat.add_zero, word_eq, to_nat o (by omega)]; simp) (by omega) (by omega)]
    -- one more step by hand: this table is a copy
    have e3 : Box.word m' (p.tab + 0x1000 + va / 2 ^ (12 + 9 * 2) % 512 * 8) = Box.word m (D + va / 2 ^ (12 + 9 * 2) % 512 * 8) := by
      rw [word_eq, word_eq, Nat.mul_comm _ 8]; exact congrArg _ t
    rw [walk] at hg ⊢; dsimp only at hg ⊢; rw [e3]
    generalize he : Box.word m (D + va / 2 ^ (12 + 9 * 2) % 512 * 8) = e at hg ⊢
    by_cases b : bit 0 e = true
    · rw [if_neg (by simp [b])] at hg ⊢
      by_cases k : 2 = 0 ∨ bit 7 e = true ∧ 2 ≤ 2
      · rw [if_pos k] at hg ⊢; split at hg
        · cases hg
        · rename_i q; rw [if_neg q]; cases hg; exact ⟨_, rfl, rfl, by simp, by simp⟩
      · rw [if_neg k] at hg ⊢; split at hg
        · cases hg
        · rename_i q; rw [if_neg q]
          exact kept 2 (fun a ha => r3 a (.inr (by dsimp only; rw [he]; exact ⟨b, k, ha⟩))) (by simp) (by simp) hg
    · rw [if_pos (by simp [b])] at hg; cases hg
  · have o := M.one.2 (va / 2 ^ 39 % 512) (by omega) c
    have e4 : Box.word m' (p.tab + va / 2 ^ (12 + 9 * 3) % 512 * 8) = Box.word m (p.C + va / 2 ^ (12 + 9 * 3) % 512 * 8) := by rw [word_eq, word_eq, Nat.mul_comm _ 8]; exact congrArg _ o
    rw [walk] at hg ⊢; dsimp only at hg ⊢; rw [e4]
    generalize he : Box.word m (p.C + va / 2 ^ (12 + 9 * 3) % 512 * 8) = e at hg ⊢
    by_cases b : bit 0 e = true
    · rw [if_neg (by simp [b])] at hg ⊢; rw [if_neg (by simp)] at hg ⊢; split at hg
      · cases hg
      · rename_i q; rw [if_neg q]
        exact kept 3 (fun a ha => same a (.inr (by dsimp only; rw [he]; exact ⟨b, by simp, ha⟩))) id id hg
    · rw [if_pos (by simp [b])] at hg; cases hg
end Early
