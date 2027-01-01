-- SPDX-License-Identifier: GPL-2.0-only
import Deals2
/-! # Waiting for a key
`WaitRound` of proofs/Deal.lean: the round behind a look, for a process that has asked for a key. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay After State rcd cp pk ce run nxt go reg g rg cell kept answer hand waits take)
section
variable {b s : State} {j : Nat}
theorem fixed_noted (i : Nat) (h : Sys.Fixed i) : (¬ Noted i) ∧ (i < CEL + 120 ∨ CEL + 128 ≤ i) := by unfold Sys.Fixed at h; unfold Noted; have e : CEL = 0x1200000 := rfl; omega
/-- a cell, as `sys` sees it -/
theorem cell_n (cg : ∀ (i : UInt64), i.toNat < 64 → g s.next i = UInt64.ofNat (n8 s.mem (CEL + 8 * i.toNat))) (i : UInt64) (h : i.toNat < 64) : (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := by
  rw [cg i h, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Sys.n8_lt _ _)]
/-- an answer that `sys` gives itself: only rax changes -/
theorem says_at {o : List UInt8} {r : UInt64} (j3 : j ≤ 3) (hw : (g s.next 14).toNat = j) (m : Sys.m s.next = answer s.next r o) (q : Quiets o) (h : After o s (Keeps Sys.Fixed s)) : GoesOn s j fun _ v => (v.disk = s.disk) ∧ Says j s v r.toNat noByte := by
  refine go_goes j3 hw m (reg_q q) fun t ht => ?_
  obtain ⟨⟨k, d⟩, e⟩ := reg_v (x := s.next) (i := j) (w := g s.next 14) (r := 0) (v := r) (F := fun i => (Sys.Fixed i) ∧ (i < PRC j + 832 ∨ PRC j + 840 ≤ i)) (P := fun _ => True) (Q := fun m => kept m j 0 = r.toNat) j3 hw (by decide)
    (fun t ht => ⟨⟨fun i hi => (h t ht).1 i hi.1, (h t ht).2⟩, trivial⟩) (fun a h => by have := h.2; simp only [UInt64.reduceToNat]; omega) (fun _ _ _ _ h => h) t ht
  exact ⟨d, e, fun i hi ho _ => k i ⟨hi, ho⟩⟩
/-- a key is the answer: rax and rdx change, and cell 15. `X`: what the places of the kept keys say behind it -/
theorem hands_at {o : List UInt8} {k : UInt64} {X : Sys.Mem → Prop} (st : ∀ (m m' : Sys.Mem), (∀ (i : Nat), (CEL + 256 ≤ i) → (i < CEL + 320) → m' i = m i) → X m → X m') (j3 : j ≤ 3) (hw : (g s.next 14).toNat = j) (m : Sys.m s.next = hand s.next k o) (q : Quiets o) (h : After o s (Keeps Sys.Fixed s))
    (hx : After o s fun t => X t.mem) : GoesOn s j fun _ v => (v.disk = s.disk) ∧ (X v.mem) ∧ Hands j s v k.toNat := by
  let F : Nat → Prop := fun i => (Sys.Fixed i) ∧ (i < PRC j + 832 ∨ PRC j + 840 ≤ i) ∧ (i < PRC j + 848 ∨ PRC j + 856 ≤ i)
  have E : CEL = 0x1200000 := rfl
  have pj : PRC j = 0x1330000 + 2048 * j := rfl
  have a : (Sys.cEL s.next + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
  have h0 : After (ce s.next 15 0 o) s (Keeps Sys.Fixed s) := pk_k h fun i hi => by rw [a]; have := (fixed_noted i hi).2; omega
  have x0 : After (ce s.next 15 0 o) s fun t => X t.mem := Sys.pk_st (Q := X) (R := X) hx fun m m' p g _ => st m m' (fun i h1 h2 => g i (by rw [a]; omega)) p
  have h1 := reg_v (x := s.next) (i := j) (w := g s.next 14) (r := 0) (v := 1) (F := F) (P := X) (Q := fun m => (kept m j 0 = 1) ∧ (X m)) j3 hw (by decide)
    (fun t ht => ⟨⟨fun i hi => (h0 t ht).1 i hi.1, (h0 t ht).2⟩, x0 t ht⟩) (fun a h => by have := h.2.1; simp only [UInt64.reduceToNat]; omega) (fun m m' p g h => ⟨h, st m m' (fun i h1 h2 => g i (by simp only [UInt64.reduceToNat]; omega)) p⟩)
  have h2 := reg_v (x := s.next) (i := j) (w := g s.next 14) (r := 2) (v := k) (F := F) (P := fun m => (kept m j 0 = 1) ∧ (X m)) (Q := fun m => ((kept m j 0 = 1) ∧ (kept m j 2 = k.toNat)) ∧ (X m)) j3 hw (by decide) h1 (fun a h => by have := h.2.2; simp only [UInt64.reduceToNat]; omega)
    fun m m' p g hv => ⟨⟨(Sys.n8_congr fun a ha => g _ (by simp only [UInt64.reduceToNat]; omega)).trans p.1, hv⟩, st m m' (fun i h1 h2 => g i (by simp only [UInt64.reduceToNat]; omega)) p.2⟩
  refine go_goes j3 hw m (reg_q (reg_q (ce_q q))) fun t ht => ?_
  obtain ⟨⟨k, d⟩, ⟨e, e'⟩, x⟩ := h2 t ht
  exact ⟨d, x, e, e', fun i hi h h' => k i ⟨hi, h, h'⟩⟩
end
/-- **behind the look** -/
theorem wait_round : WaitRound := fun b s j B r f e k6 n3 few => by
  obtain ⟨c14, j3, c4, cg⟩ := who_at B r e
  have E : CEL = 0x1200000 := rfl
  have N := fun (i : UInt64) hi => cell_n cg i hi
  have k0 := rg_at B r e (.inr f) 0 (by decide)
  have k7 := rg_at B r e (.inr f) 7 (by decide); simp only [UInt64.reduceToNat] at k7
  have k58 := rg_at B r e (.inr f) 58 (by decide); simp only [UInt64.reduceToNat] at k58
  have n2 := N 2 (by decide); have n40 := N 40 (by decide); have n31 := N 31 (by decide)
  simp only [UInt64.reduceToNat, Nat.reduceMul] at n2 n40 n31
  have g2 : ¬ (g s.next 2 / 65536 == 3) = true := fun h => n3 (by
    have := congrArg UInt64.toNat (beq_iff_eq.1 h); rw [UInt64.toNat_div, n2] at this; exact this)
  have g6 : (rg s.next 0 == 6) = true := beq_iff_eq.2 (UInt64.toNat_inj.1 (k0.trans k6))
  have mm : Sys.m s.next = waits s.next [] := by rw [Sys.m_12 (c4.trans f), if_neg g2, if_pos g6]
  have zero : ∀ (x : UInt64), (x = 0) ↔ (x.toNat = 0) := fun x => ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
  have c15 : (Sys.cEL s.next + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
  have c31 : (Sys.cEL s.next + 8 * 31).toNat % 4294967296 = CEL + 248 := by simp only [Sys.cEL]; decide
  have c40 : (Sys.cEL s.next + 8 * 40).toNat % 4294967296 = CEL + 320 := by simp only [Sys.cEL]; decide
  have w0 : (Sys.l8 s.next 976 % 2 == 0) = true ↔ ¬ ((Sys.rightsOf s.mem j).keys = true) := by
    have k58' : (Sys.l8 s.next 976).toNat = n8 s.mem (Sys.WORD j) := k58
    unfold Sys.rightsOf Sys.rightsIn; rw [beq_iff_eq, zero, UInt64.toNat_mod, k58', decide_eq_true_eq]; simp only [UInt64.reduceToNat]; omega
  have w1 : 10000 < rg s.next 7 ↔ 10000 < kept s.mem j 7 := by rw [UInt64.lt_iff_toNat_lt, k7]; exact Iff.rfl
  unfold waits at mm; dsimp only at mm
  by_cases h0 : (Sys.rightsOf s.mem j).keys = true
  rotate_left
  · rw [if_pos (w0.2 h0)] at mm
    exact ⟨fun _ => by rw [if_neg h0]; exact says_at j3 c14 mm nil_q nil_k, fun M => absurd M.1 h0⟩
  rw [if_neg fun h => w0.1 h h0] at mm
  by_cases h1 : 10000 < kept s.mem j 7
  · rw [if_pos (w1.2 h1)] at mm
    exact ⟨fun _ => by rw [if_pos h0]; exact says_at j3 c14 mm nil_q nil_k, fun M => absurd M.2 (by omega)⟩
  rw [if_neg fun h => h1 (w1.1 h)] at mm
  refine ⟨fun M => absurd ⟨h0, by omega⟩ M, fun _ => ?_⟩
  have p0 : (32 + g s.next 31 % 8).toNat = 32 + n8 s.mem (CEL + 248) % 8 := by rw [UInt64.toNat_add, UInt64.toNat_mod, n31]; simp only [UInt64.reduceToNat]; omega
  have np := N (32 + g s.next 31 % 8) (by rw [p0]; omega); rw [p0] at np
  have tk : After (take s.next []) s (Keeps Sys.Fixed s) := take_k nil_k fun i h => (fixed_noted i h).1
  by_cases h2 : g s.next (32 + g s.next 31 % 8) = 0
  rotate_left
  · rw [if_pos (bne_iff_ne.2 h2)] at mm
    have sl : (Sys.cEL s.next + 8 * (32 + g s.next 31 % 8)).toNat % 4294967296 = CEL + 256 + 8 * (n8 s.mem (CEL + 248) % 8) := by rw [slot_at, n31]
    obtain ⟨o9, c9, e9, l9, post⟩ := hands_at (X := fun m => n8 m (CEL + 256 + 8 * (n8 s.mem (CEL + 248) % 8)) = 0) (fun m m' h p => (Sys.n8_congr fun a ha => h _ (by omega) (by omega)).trans p) j3 c14 mm (rcd_q (rcd_q (take_q nil_q)))
      (pk_k (pk_k tk fun i h => by rw [c31]; have := (fixed_noted i h).1; unfold Noted at this; omega) fun i h => by rw [slot_at]; have := (fixed_noted i h).1; unfold Noted at this; omega)
      (Sys.pk_st (Q := fun _ => True) (R := fun m => n8 m (CEL + 256 + 8 * (n8 s.mem (CEL + 248) % 8)) = 0) (fun _ _ => trivial) fun m m' _ _ v => by rw [sl] at v; exact v)
    exact .inl ⟨_, fun h => h2 ((zero _).2 h), o9, c9, e9, l9, fun bad v w h => by
      obtain ⟨d, x, H⟩ := post bad v w h; exact ⟨d, .inl ⟨n8 s.mem (CEL + 248) % 8, by omega, by rw [np]; congr 1; omega, x⟩, H⟩⟩
  rw [if_neg fun h => bne_iff_ne.1 h h2] at mm
  by_cases h3 : g s.next 2 = 0
  rotate_left
  · rw [if_pos (bne_iff_ne.2 h3)] at mm
    obtain ⟨o9, c9, e9, l9, post⟩ := hands_at (X := fun _ => True) (fun _ _ _ h => h) j3 c14 mm nil_q nil_k fun _ _ => trivial
    exact .inl ⟨_, fun h => h3 ((zero _).2 h), o9, c9, e9, l9, fun bad v w h => by obtain ⟨d, _, H⟩ := post bad v w h; exact ⟨d, .inr n2, H⟩⟩
  rw [if_neg fun h => bne_iff_ne.1 h h3] at mm
  have z2 : n8 s.mem (CEL + 16) = 0 := by rw [← n2, h3]; rfl
  have w2 : rg s.next 7 ≤ 50 * g s.next 40 ↔ kept s.mem j 7 ≤ 50 * n8 s.mem (CEL + 320) := by
    rw [UInt64.le_iff_toNat_le, k7, UInt64.toNat_mul, n40]; simp only [UInt64.reduceToNat]; rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h4 : kept s.mem j 7 ≤ 50 * n8 s.mem (CEL + 320)
  · rw [if_pos (w2.2 h4)] at mm
    exact .inr (.inl ⟨z2, h4, says_at j3 c14 mm (rcd_q nil_q) (pk_k nil_k fun i h => by rw [c15]; have := (fixed_noted i h).2; omega)⟩)
  rw [if_neg fun h => h4 (w2.1 h)] at mm
  refine .inr (.inr ⟨by omega, by show Quiets _; rw [mm]; exact nxt_q (rcd_q (rcd_q nil_q)), ⟨_, _, _, _, by decide, mm⟩, fun t ht => ?_⟩)
  unfold Sys.Round at ht; rw [mm] at ht
  have gs : ∀ (i : Nat), (Sys.Fixed i) ∨ ((CEL + 224 ≤ i) ∧ (i < CEL + 320)) → (¬ Scrap i) ∧ (CEL + 24 ≤ i) ∧ (i < CEL + 320 ∨ CEL + 328 ≤ i) := fun i h => by
    rcases h with h | h
    · have := (fixed_noted i h).1; unfold Sys.Fixed at h; unfold Noted at this; unfold Scrap; omega
    · unfold Scrap; omega
  obtain ⟨k1, k2⟩ := nxt_k (F := fun i => (Sys.Fixed i) ∨ ((CEL + 224 ≤ i) ∧ (i < CEL + 320))) (by decide) (r12_k (pk_k nil_k fun i h => by rw [c40]; have := gs i h; omega) fun i h => .inr (gs i h).2.1) (fun i h => (gs i h).1) t ht
  have z1 : After (ce s.next 40 (g s.next 40 + 1) []) s (fun t => n8 t.mem (CEL + 320) = n8 s.mem (CEL + 320) + 1) :=
    Sys.pk_st (Q := fun _ => True) (R := fun m => n8 m (CEL + 320) = n8 s.mem (CEL + 320) + 1) (fun _ _ => trivial) fun m m' _ _ v => by
      rw [c40, UInt64.toNat_add, n40] at v; simp only [UInt64.reduceToNat] at v; omega
  exact ⟨Sys.nxt_f (by decide) t ht, ⟨fun i hi => k1 i (.inl hi), k2⟩, fun i h1 h2 => k1 i (.inr ⟨h1, h2⟩), nxt_z (by decide) (r12_z z1) t ht⟩
end Deal
