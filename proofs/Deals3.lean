-- SPDX-License-Identifier: GPL-2.0-only
import Deals2
/-! # A process starts another one
Two more statements of proofs/Deal.lean: START, when it may be done, and when not. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table After State rcd cp pk ce run zer nxt say leave quit go reg g rg cell spot lies)
open Sandbox (Rights)
/-! ## Where the bytes of a process lie -/
theorem lies_iff (x : List UInt8) {a n p z : UInt64} (h : p.toNat + z.toNat < 18446744073709551616) : ((lies x a n p z == 1) = true) ↔ (p.toNat ≤ a.toNat) ∧ (a.toNat + n.toNat ≤ p.toNat + z.toNat) := by
  unfold lies; constructor
  · intro e; split at e
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; obtain ⟨⟨c1, c2⟩, c3⟩ := c
      have d1 := UInt64.le_iff_toNat_le.1 c1; have d2 := UInt64.le_iff_toNat_le.1 c2; have d3 := UInt64.le_iff_toNat_le.1 c3
      rw [UInt64.toNat_sub_of_le _ _ c2] at d3; rw [UInt64.toNat_sub_of_le _ _ c1] at d2 d3; omega
    · simp at e
  · rintro ⟨h1, h2⟩
    have c1 : p ≤ a := UInt64.le_iff_toNat_le.2 h1
    have c2 : a - p ≤ z := UInt64.le_iff_toNat_le.2 (by rw [UInt64.toNat_sub_of_le _ _ c1]; omega)
    have c3 : n ≤ z - (a - p) := UInt64.le_iff_toNat_le.2 (by rw [UInt64.toNat_sub_of_le _ _ c2, UInt64.toNat_sub_of_le _ _ c1]; omega)
    rw [if_pos (by simp [c1, c2, c3])]; rfl
theorem far_to (x : List UInt8) {i a c p : UInt64} {j : Nat} (hi : i.toNat = j) (hj : j ≤ 3) (hc : c.toNat ≤ 0x1400000) (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat ≤ p.toNat + 0x2C00000) : (Sys.mEM x i + c + (a - p)).toNat = 0x2000000 + j * 0x4000000 + c.toNat + (a.toNat - p.toNat) := by
  have e := UInt64.toNat_sub_of_le a p (UInt64.le_iff_toNat_le.2 h1)
  generalize a - p = d at e ⊢
  unfold Sys.mEM; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hi, e]; simp only [UInt64.reduceToNat]; omega
theorem near_to (x : List UInt8) {i a p : UInt64} {j : Nat} (hi : i.toNat = j) (hj : j ≤ 3) (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat ≤ p.toNat + 0x2C00000) : (Sys.mEM x i + (a - p)).toNat = 0x2000000 + j * 0x4000000 + (a.toNat - p.toNat) := by
  have e := UInt64.toNat_sub_of_le a p (UInt64.le_iff_toNat_le.2 h1)
  generalize a - p = d at e ⊢
  unfold Sys.mEM; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hi, e]; simp only [UInt64.reduceToNat]; omega
/-- **`spot` says yes for the areas of the process, and only for them**, and then says where the bytes are -/
theorem spot_at (x : List UInt8) {i a n w : UInt64} {j : Nat} (hi : i.toNat = j) (hj : j ≤ 3) : ((spot x i a n w ≠ 0) ↔ Its (w == 1) a.toNat n.toNat) ∧ (spot x i a n w ≠ 0 → 0 < n.toNat → (spot x i a n w).toNat = lay j a.toNat) := by
  have l := fun (p z : UInt64) (h : p.toNat + z.toNat < 18446744073709551616) => lies_iff x (a := a) (n := n) h
  have l1 := l 0x82000000 0x1000000 (by decide); have l2 := l 0x88000000 0x2C00000 (by decide); have l3 := l 0x80000000 0x200000 (by decide); have l4 := l 0x81000000 0x200000 (by decide)
  simp only [UInt64.reduceToNat, Nat.reduceAdd] at l1 l2 l3 l4
  have at' := fun (c p : UInt64) (hc : c.toNat ≤ 0x1400000) (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat ≤ p.toNat + 0x2C00000) => far_to x hi hj hc h1 h2
  have at0 := fun (p : UInt64) (h1 : p.toNat ≤ a.toNat) (h2 : a.toNat ≤ p.toNat + 0x2C00000) => near_to x hi hj h1 h2
  have nz : ∀ {v : UInt64}, 0 < v.toNat → v ≠ 0 := fun h e => by rw [e] at h; exact absurd h (by decide)
  have w1 : ((w == 1) = false) → ¬ (w == 1) = true := fun h => by rw [h]; decide
  unfold spot; split
  · rename_i c; have c' := l1.1 c; have v := at' 0x400000 0x82000000 (by decide) (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat] at v
    exact ⟨⟨fun _ => .inl (by omega), fun _ => nz (by omega)⟩, fun _ h => by rw [v]; unfold lay MEM; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega⟩
  rename_i c1; have c1' := fun h => c1 (l1.2 h); split
  · rename_i c; have c' := l2.1 c; have v := at' 0x1400000 0x88000000 (by decide) (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat] at v
    exact ⟨⟨fun _ => .inr (.inl (by omega)), fun _ => nz (by omega)⟩, fun _ h => by rw [v]; unfold lay MEM; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega⟩
  rename_i c2; have c2' := fun h => c2 (l2.2 h); split
  · rename_i c; refine ⟨⟨fun h => absurd rfl h, fun h => ?_⟩, fun h => absurd rfl h⟩
    unfold Its at h; rw [c] at h; rcases h with h | h | ⟨h, _⟩
    · exact absurd (by omega) c1'
    · exact absurd (by omega) c2'
    · cases h
  rename_i c3; have c3' : (w == 1) = false := by simpa using c3
  split
  · rename_i c; have c' := l3.1 c; have v := at0 0x80000000 (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat] at v
    exact ⟨⟨fun _ => .inr (.inr ⟨c3', .inl (by omega)⟩), fun _ => nz (by omega)⟩, fun _ h => by rw [v]; unfold lay MEM; rw [if_pos (by omega)]; omega⟩
  rename_i c4; have c4' := fun h => c4 (l3.2 h); split
  · rename_i c; have c' := l4.1 c; have v := at' 0x200000 0x81000000 (by decide) (by simp only [UInt64.reduceToNat]; omega) (by simp only [UInt64.reduceToNat]; omega); simp only [UInt64.reduceToNat] at v
    exact ⟨⟨fun _ => .inr (.inr ⟨c3', .inr (by omega)⟩), fun _ => nz (by omega)⟩, fun _ h => by rw [v]; unfold lay MEM; rw [if_neg (by omega), if_pos (by omega)]; omega⟩
  rename_i c5; have c5' := fun h => c5 (l4.2 h)
  refine ⟨⟨fun h => absurd rfl h, fun h => ?_⟩, fun h => absurd rfl h⟩
  unfold Its at h; rcases h with h | h | ⟨_, h | h⟩
  · exact absurd (by omega) c1'
  · exact absurd (by omega) c2'
  · exact absurd (by omega) c4'
  · exact absurd (by omega) c5'
/-! ## The memory as a function -/
/-- the bytes `F` are those of `f`, and nothing has changed on a disk -/
def Has (F : Nat → Prop) (f : Sys.Mem) (s t : State) : Prop := (∀ (i : Nat), F i → t.mem i = f i) ∧ (t.disk = s.disk)
/-- `n` bytes from `a` on come to `b` -/
def copied (f : Sys.Mem) (a b n : Nat) : Sys.Mem := fun i => if b ≤ i ∧ i < b + n then f (a + (i - b)) else f i
def zeroed (f : Sys.Mem) (a n : Nat) : Sys.Mem := fun i => if a ≤ i ∧ i < a + n then 0 else f i
section
variable {x o : List UInt8} {s : State} {F : Nat → Prop} {f : Sys.Mem}
theorem cp_h {a b n : UInt64} {A B N : Nat} (ha : a.toNat % 4294967296 = A) (hb : b.toNat % 4294967296 = B) (hn : n.toNat % 4294967296 = N) (h : After o s (Has F f s)) (q : ∀ (i : Nat), i < N → F (A + i)) : After (cp x a b n o) s (Has F (copied f A B N) s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; rw [ha, hb, hn] at g; simp [Sys.Obey] at g; obtain ⟨g1, _, g3, g4⟩ := g
  refine ⟨fun i hi => ?_, g1.trans d⟩; unfold copied; split
  · rename_i c; have := g4 (i - B) (by omega); rw [show B + (i - B) = i by omega] at this; exact this.trans (k _ (q _ (by omega)))
  · rename_i c; exact (g3 i (by omega)).trans (k i hi)
theorem zer_h {a n : UInt64} {A N : Nat} (ha : a.toNat % 4294967296 = A) (hn : n.toNat % 4294967296 = N) (e : N % 8 = 0) (h : After o s (Has F f s)) : After (zer x a n o) s (Has F (zeroed f A N) s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; rw [ha, hn] at g; simp [Sys.Obey] at g; obtain ⟨g1, _, g⟩ := g; obtain ⟨g3, g4⟩ := g (by omega)
  refine ⟨fun i hi => ?_, g1.trans d⟩; unfold zeroed; split
  · rename_i c; have := g4 (i - A) (by omega); rw [show A + (i - A) = i by omega] at this; exact this
  · rename_i c; exact (g3 i (by omega)).trans (k i hi)
/-- a number that stands at `A`, too -/
theorem pk_h {a v : UInt64} {A B : Nat} (ha : a.toNat % 4294967296 = B) (hv : v.toNat = n8 f A) (h : After o s (Has F f s)) : After (pk x a v o) s (Has F (copied f A B 8) s) := fun t ht => by
  have y := Sys.pk_st (x := x) (a := a) (v := v) (Q := fun m => ∀ (i : Nat), F i → m i = f i) (R := fun m => ∀ (i : Nat), F i → m i = copied f A B 8 i) (fun t ht => (h t ht).1) fun m m' p k w => by
    rw [ha] at k w; intro i hi; unfold copied; split
    · have := Sys.n8_eq (w.trans hv) (i - B) (by omega); rw [show B + (i - B) = i by omega] at this; exact this
    · exact (k i (by omega)).trans (p i hi)
  exact ⟨y t ht, Sys.disk_st (x := x) (k := 2) (a := a) (b := v) (c := v >>> 32) (fun t ht => (h t ht).2) (by decide) t ht⟩
theorem keeps_has (h : After o s (Keeps F s)) : After o s (Has F s.mem s) := h
/-! what does not touch `F` -/
theorem cp_n {a b n : UInt64} (h : After o s (Has F f s)) (q : ∀ (i : Nat), F i → i < b.toNat % 4294967296 ∨ b.toNat % 4294967296 + n.toNat % 4294967296 ≤ i) : After (cp x a b n o) s (Has F f s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; simp [Sys.Obey] at g; obtain ⟨g1, _, g3, _⟩ := g
  exact ⟨fun i hi => (g3 i (q i hi)).trans (k i hi), g1.trans d⟩
theorem pk_n {a v : UInt64} (h : After o s (Has F f s)) (q : ∀ (i : Nat), F i → i < a.toNat % 4294967296 ∨ a.toNat % 4294967296 + 8 ≤ i) : After (pk x a v o) s (Has F f s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; simp [Sys.Obey] at g; obtain ⟨g1, _, g3, _⟩ := g
  exact ⟨fun i hi => (g3 i (q i hi)).trans (k i hi), g1.trans d⟩
theorem nxt_h {w a n : UInt64} (hn : n.toNat ≤ 4096) (h : After o s (Has F f s)) (q : ∀ (i : Nat), F i → ¬ Scrap i) : After (nxt x w a n o) s (Has F f s) := by
  have e : CEL = 0x1200000 := rfl
  have q' : ∀ (i : Nat), F i → (0x1200000 ≤ i) ∧ (i < CEL + 8 ∨ CEL + 40 ≤ i) := fun i hi => by have := q i hi; unfold Scrap at this; omega
  have c4 : (Sys.cEL x + 8 * 4).toNat % 4294967296 = CEL + 32 := by simp only [Sys.cEL]; decide
  have k : After (cp x a 512 n (cp x (Sys.cEL x) 0 512 (ce x 4 w o))) s (Has F f s) := cp_n (cp_n (pk_n h fun i hi => by rw [c4]; have := q' i hi; omega) fun i hi => .inr (by have := q' i hi; simp only [UInt64.reduceToNat]; omega)) fun i hi => .inr (by have := q' i hi; simp only [UInt64.reduceToNat]; omega)
  refine Sys.after_rcd k fun t u ⟨m, d⟩ g => ?_
  simp [Sys.Obey] at g; obtain ⟨g1, g2, _⟩ := g; exact ⟨fun i hi => by rw [g2]; exact m i hi, g1.trans d⟩
end
/-! ## A process begins -/
/-- what `begin` of sys.lean has done up to now for process `j`, from the memory `f`; `h`: its registers -/
structure Born (F : Nat → Prop) (f : Sys.Mem) (j : Nat) (h : Nat → Nat) (m : Sys.Mem) : Prop where
  mem : ∀ (i : Nat), i < 0x4000000 → m (MEM j + i) = if 0x1FF000 ≤ i ∧ i < 0x1FF040 then f (0x1370000 + (i - 0x1FF000)) else if 0x1FF100 ≤ i ∧ i < 0x1FF210 then f (ROW j + (i - 0x1FF100)) else f (MEM j + i)
  regs : ∀ (k : Nat), k < 24 → Sys.kept m j k = h k
  mx : n8 m (PRC j + 24) = 0x1F80
  low : ∀ (i : Nat), i < 832 → ¬ (24 ≤ i ∧ i < 32) → m (PRC j + i) = 0
  rest : ∀ (i : Nat), F i → (i < PRC j ∨ PRC j + 1024 ≤ i) → (i < MEM j ∨ MEM j + 0x4000000 ≤ i) → (i < CEL + 112 ∨ CEL + 120 ≤ i) → m i = f i
/-- what the records of `begin` may touch, and where it reads -/
def Wide (i : Nat) : Prop := (Sys.Fixed i) ∨ (0x1370000 ≤ i ∧ i < 0x1370040)
theorem wide_scrap (i : Nat) (h : Wide i) : ¬ Scrap i := by unfold Wide Sys.Fixed at h; unfold Scrap; have e : CEL = 0x1200000 := rfl; omega
section
variable {x o : List UInt8} {s : State} {f : Sys.Mem} {j : Nat}
theorem prc_at (x : List UInt8) {w : UInt64} (hw : w.toNat = j) (hj : j ≤ 3) (c : UInt64) (hc : c.toNat ≤ 2048) : (Sys.pRC x w + c).toNat % 4294967296 = PRC j + c.toNat := by
  unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega
theorem mem_at (x : List UInt8) {w : UInt64} (hw : w.toNat = j) (hj : j ≤ 3) (c : UInt64) (hc : c.toNat ≤ 0x4000000) : (Sys.mEM x w + c).toNat % 4294967296 = MEM j + c.toNat := by
  unfold Sys.mEM MEM; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega
/-- a register -/
theorem reg_b {h : Nat → Nat} {w r v : UInt64} (hw : w.toNat = j) (hj : j ≤ 3) (hr : r.toNat < 24) (H : After o s (fun t => Born Wide f j h t.mem)) : After (reg x w r v o) s (fun t => Born Wide f j (fun k => if k = r.toNat then v.toNat else h k) t.mem) := by
  have ea : (Sys.pRC x w + 832 + 8 * r).toNat % 4294967296 = PRC j + 832 + 8 * r.toNat := by
    unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega
  have pj : PRC j = 0x1330000 + 2048 * j := rfl
  have mj : MEM j = 0x2000000 + 0x4000000 * j := rfl
  refine Sys.pk_st (x := x) (a := Sys.pRC x w + 832 + 8 * r) (v := v) (Q := Born Wide f j h) (R := Born Wide f j (fun k => if k = r.toNat then v.toNat else h k)) H fun m m' b g hv => ?_
  rw [ea] at g hv
  refine ⟨fun i hi => (g _ (by omega)).trans (b.mem i hi), fun k hk => ?_, (Sys.n8_congr fun a ha => g _ (by omega)).trans b.mx, fun i hi n => (g _ (by omega)).trans (b.low i hi n), fun i h1 h2 h3 h4 => (g _ (by omega)).trans (b.rest i h1 h2 h3 h4)⟩
  split
  · rename_i c; rw [c]; exact hv
  · exact (Sys.n8_congr fun a ha => g _ (by omega)).trans (b.regs k hk)
/-- **`begin`**: the output is a `go`, and what stands before it makes the process ready. `n`: how long its input is -/
theorem begin_b {w n : UInt64} (hw : w.toNat = j) (hj : j ≤ 3) (q : Quiets o) (H : After o s (Has Wide f s)) :
    ∃ (o' : List UInt8), (Sys.begin' x w n o = go x w o') ∧ (Quiets o') ∧ (After o' s (fun t => (Born Wide f j (Sys.first n.toNat) t.mem) ∧ (t.disk = s.disk))) := by
  have pj : PRC j = 0x1330000 + 2048 * j := rfl
  have mj : MEM j = 0x2000000 + 0x4000000 * j := rfl
  have rj : ROW j = PRC j + 1024 := rfl
  have tj : CEL = 0x1200000 := rfl
  refine ⟨_, rfl, ce_q (reg_q (reg_q (reg_q (reg_q (reg_q (reg_q (reg_q (reg_q (pk_q (rcd_q (rcd_q (rcd_q q)))))))))))), ?_⟩
  have W1 : ∀ (i : Nat), i < 64 → Wide (0x1370000 + i) := fun i hi => .inr (by omega)
  have W2 : ∀ (i : Nat), i < 272 → Wide (PRC j + 1024 + i) := fun i hi => .inl (by unfold Sys.Fixed; omega)
  have h1 := cp_h (x := x) (a := Sys.eND x) (b := Sys.mEM x w + 0x1FF000) (n := 64) (A := 0x1370000) (B := MEM j + 0x1FF000) (N := 64) (by simp only [Sys.eND]; decide) (mem_at x hw hj _ (by decide)) (by decide) H W1
  have h2 := cp_h (x := x) (a := Sys.pRC x w + 1024) (b := Sys.mEM x w + 0x1FF100) (n := 272) (A := PRC j + 1024) (B := MEM j + 0x1FF100) (N := 272) (prc_at x hw hj _ (by decide)) (mem_at x hw hj _ (by decide)) (by decide) h1 W2
  have p0 : (Sys.pRC x w).toNat % 4294967296 = PRC j := by have := prc_at x hw hj 0 (by decide); rw [UInt64.add_zero] at this; exact this
  have h3 := zer_h (x := x) (a := Sys.pRC x w) (n := 1024) (A := PRC j) (N := 1024) p0 (by decide) (by decide) h2
  have hd : ∀ {a v : UInt64} {o : List UInt8}, After o s (fun t => t.disk = s.disk) → After (pk x a v o) s (fun t => t.disk = s.disk) := fun h => Sys.disk_st h (by decide)
  have d3 := fun t ht => (h3 t ht).2
  have h4 := Sys.pk_st (x := x) (a := Sys.pRC x w + 24) (v := 0x1F80) (Q := fun m => ∀ (i : Nat), Wide i → m i = zeroed (copied (copied f 0x1370000 (MEM j + 0x1FF000) 64) (PRC j + 1024) (MEM j + 0x1FF100) 272) (PRC j) 1024 i) (R := Born Wide f j (fun _ => 0)) (fun t ht => (h3 t ht).1) fun m m' k g hv => by
    rw [prc_at x hw hj _ (by decide)] at g hv; simp only [UInt64.reduceToNat] at g hv
    have zz : ∀ (i : Nat), i < 1024 → m (PRC j + i) = 0 := fun i hi => by rw [k _ (.inl (by unfold Sys.Fixed; omega))]; unfold zeroed; exact if_pos (by omega)
    refine ⟨fun i hi => ?_, fun r hr => ?_, hv, fun i hi n => (g _ (by omega)).trans (zz i (by omega)), fun i h1 h2 h3 h4 => ?_⟩
    · rw [g _ (by omega), k _ (.inl (by unfold Sys.Fixed; omega))]; unfold zeroed copied
      rw [if_neg (by omega)]
      by_cases c1 : 0x1FF000 ≤ i ∧ i < 0x1FF040
      · rw [if_neg (by omega), if_pos (by omega), if_pos c1]; exact congrArg f (by omega)
      · by_cases c2 : 0x1FF100 ≤ i ∧ i < 0x1FF210
        · rw [if_pos (by omega), if_neg (by omega), if_neg c1, if_pos c2]; exact congrArg f (by omega)
        · rw [if_neg (by omega), if_neg (by omega), if_neg c1, if_neg c2]
    · have z : ∀ (a : Nat), a < 8 → m' (PRC j + 832 + 8 * r + a) = 0 := fun a ha => by rw [g _ (by omega), show PRC j + 832 + 8 * r + a = PRC j + (832 + 8 * r + a) by omega]; exact zz _ (by omega)
      unfold Sys.kept n8; have z0 := z 0 (by decide); rw [Nat.add_zero] at z0; rw [z0, z 1 (by decide), z 2 (by decide), z 3 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), z 7 (by decide)]; rfl
    · rw [g _ (by omega), k _ h1]; unfold zeroed copied; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have h5 := reg_b (x := x) (r := 16) (v := 0x80000000) hw hj (by decide) (reg_b (x := x) (r := 15) (v := 0x801FF000) hw hj (by decide) (reg_b (x := x) (r := 8) (v := 0x82000000) hw hj (by decide) (reg_b (x := x) (r := 7) (v := 0x81000000) hw hj (by decide) (reg_b (x := x) (r := 6) (v := n) hw hj (by decide)
    (reg_b (x := x) (r := 4) (v := 0x8AC00000) hw hj (by decide) (reg_b (x := x) (r := 2) (v := 0x88000000) hw hj (by decide) (reg_b (x := x) (r := 0) (v := 0x8AC00000) hw hj (by decide) h4)))))))
  have c14 : (Sys.cEL x + 8 * 14).toNat % 4294967296 = CEL + 112 := by simp only [Sys.cEL]; decide
  have h6 := Sys.pk_st (x := x) (a := Sys.cEL x + 8 * 14) (v := w) (R := Born Wide f j (Sys.first n.toNat)) h5 fun m m' b g _ => by
    rw [c14] at g
    exact ⟨fun i hi => (g _ (by omega)).trans (b.mem i hi), fun k hk => ((Sys.n8_congr fun a ha => g _ (by omega)).trans (b.regs k hk)).trans (by unfold Sys.first; simp only [UInt64.reduceToNat]), (Sys.n8_congr fun a ha => g _ (by omega)).trans b.mx, fun i hi n => (g _ (by omega)).trans (b.low i hi n), fun i h1 h2 h3 h4 => (g _ (by omega)).trans (b.rest i h1 h2 h3 h4)⟩
  exact fun t ht => ⟨h6 t ht, (hd (hd (hd (hd (hd (hd (hd (hd (hd (hd d3)))))))))) t ht⟩
end
end Deal
