-- SPDX-License-Identifier: GPL-2.0-only
import Deal
import Sized
import Returns
/-! # One round of `sys` for each case, from the back
Proofs of the last statements of proofs/Deal.lean: the prompt comes back, a command is over, `sys` looks for a key, a process goes on after an interrupt, a process has ended and its parent goes on. -/
set_option autoImplicit false
namespace Deal
open Sys (phase n8 CEL PRC TAB MEM ROW lay table After State rcd cp pk ce run zer nxt say leave quit go reg g rg cell)
open Sandbox (Rights)
/-! ## Outputs in which no process goes on -/
def Quiets (o : List UInt8) : Prop := ∃ (l : List Sys.Rec), (o = l.flatMap Sys.enc) ∧ (∀ r ∈ l, r.1.toNat % 4294967296 ≠ 9)
section
variable {x o : List UInt8}
theorem nil_q : Quiets [] := ⟨[], rfl, by simp⟩
theorem rcd_q {k a b c : UInt64} (h : Quiets o) (hk : k.toNat % 4294967296 ≠ 9 := by decide) : Quiets (rcd x k a b c o) := by
  obtain ⟨l, rfl, hl⟩ := h; refine ⟨l ++ [(k, a, b, c)], by simp [Sys.rcd_eq], fun r hr => ?_⟩
  rcases List.mem_append.1 hr with q | q
  · exact hl r q
  · rw [List.mem_singleton.1 q]; exact hk
theorem pk_q {a v : UInt64} (h : Quiets o) : Quiets (pk x a v o) := rcd_q h
theorem ce_q {i v : UInt64} (h : Quiets o) : Quiets (ce x i v o) := pk_q h
theorem reg_q {i r v : UInt64} (h : Quiets o) : Quiets (reg x i r v o) := pk_q h
theorem nxt_q {f a n : UInt64} (h : Quiets o) : Quiets (nxt x f a n o) := rcd_q (rcd_q (rcd_q (rcd_q h)))
theorem say_q {k a c : UInt64} (h : Quiets o) : Quiets (say x k a c o) := rcd_q (rcd_q (rcd_q (rcd_q h)))
theorem leave_q (h : Quiets o) : Quiets (leave x o) := nxt_q (rcd_q h)
theorem quit_q {k : UInt64} (h : Quiets o) : Quiets (quit x k o) := leave_q (say_q h)
theorem prompt_q (h : Quiets o) : Quiets (Sys.prompt x o) := nxt_q (rcd_q (rcd_q (say_q (rcd_q (rcd_q (rcd_q (rcd_q (rcd_q (rcd_q (rcd_q h))))))))))
end
/-! ## What a record leaves as it was -/
/-- of the bytes `F` none has changed, and nothing on a disk -/
def Keeps (F : Nat → Prop) (s t : State) : Prop := (∀ (i : Nat), F i → t.mem i = s.mem i) ∧ (t.disk = s.disk)
section
variable {x o : List UInt8} {s : State} {F : Nat → Prop}
theorem nil_k : After [] s (Keeps F s) := Sys.after_nil ⟨fun _ _ => rfl, rfl⟩
theorem cp_k {a b n : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → i < b.toNat % 4294967296 ∨ b.toNat % 4294967296 + n.toNat % 4294967296 ≤ i) : After (cp x a b n o) s (Keeps F s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; simp [Sys.Obey] at g; obtain ⟨g1, _, g3, _⟩ := g
  exact ⟨fun i hi => (g3 i (q i hi)).trans (k i hi), g1.trans d⟩
theorem pk_k {a v : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → i < a.toNat % 4294967296 ∨ a.toNat % 4294967296 + 8 ≤ i) : After (pk x a v o) s (Keeps F s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; simp [Sys.Obey] at g; obtain ⟨g1, _, g3, _⟩ := g
  exact ⟨fun i hi => (g3 i (q i hi)).trans (k i hi), g1.trans d⟩
theorem r10_k {a b c : UInt64} (h : After o s (Keeps F s)) : After (rcd x 10 a b c o) s (Keeps F s) := Sys.r10_a h
theorem r8_k {a b c : UInt64} (h : After o s (Keeps F s)) : After (rcd x 8 a b c o) s (Keeps F s) := Sys.r8_a h
theorem r12_k {a b c : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → i < CEL + 16 ∨ CEL + 24 ≤ i) : After (rcd x 12 a b c o) s (Keeps F s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; simp [Sys.Obey] at g; obtain ⟨g1, _, g3⟩ := g
  exact ⟨fun i hi => (g3 i (by have := q i hi; omega)).trans (k i hi), g1.trans d⟩
theorem r14_k {a b c : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → i < CEL + 24 ∨ CEL + 32 ≤ i) : After (rcd x 14 a b c o) s (Keeps F s) := by
  refine Sys.after_rcd h fun t u ⟨k, d⟩ g => ?_; simp [Sys.Obey] at g; obtain ⟨g1, _, g3⟩ := g
  exact ⟨fun i hi => (g3 i (by have := q i hi; omega)).trans (k i hi), g1.trans d⟩
/-- a program of nano runs, or the next round begins -/
theorem run_k {k n : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → (i < 0x200000 ∨ 0x1200000 ≤ i) ∧ (i < CEL + 8 ∨ CEL + 16 ≤ i)) : After (run x k n o) s (Keeps F s) := by
  refine Sys.after_rcd h fun t u ⟨m, d⟩ g => ?_
  by_cases hk : k.toNat % 4294967296 = 0
  · simp [Sys.Obey, hk] at g; obtain ⟨g1, g2, _⟩ := g; exact ⟨fun i hi => by rw [g2]; exact m i hi, g1.trans d⟩
  · simp [Sys.Obey, hk] at g; obtain ⟨g1, _, _, g4⟩ := g; exact ⟨fun i hi => (g4 i (q i hi).1 (q i hi).2).trans (m i hi), g1.trans d⟩
/-- the bytes that `say` and `nxt` may write -/
def Scrap (i : Nat) : Prop := (i < 0x1200000) ∨ (CEL + 8 ≤ i ∧ i < CEL + 40)
theorem say_k {k a c : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → ¬ Scrap i) : After (say x k a c o) s (Keeps F s) := by
  have e : CEL = 0x1200000 := rfl
  have q' : ∀ (i : Nat), F i → (0x1200000 ≤ i) ∧ (i < CEL + 8 ∨ CEL + 40 ≤ i) := fun i hi => by have := q i hi; unfold Scrap at this; omega
  exact r8_k (run_k (pk_k (pk_k h fun i hi => .inr (by have := q' i hi; simp only [UInt64.reduceToNat]; omega)) fun i hi => .inr (by have := q' i hi; simp only [UInt64.reduceToNat]; omega)) fun i hi => by have := q' i hi; omega)
theorem nxt_k {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → ¬ Scrap i) : After (nxt x f a n o) s (Keeps F s) := by
  have e : CEL = 0x1200000 := rfl
  have q' : ∀ (i : Nat), F i → (0x1200000 ≤ i) ∧ (i < CEL + 8 ∨ CEL + 40 ≤ i) := fun i hi => by have := q i hi; unfold Scrap at this; omega
  have c4 : (Sys.cEL x + 8 * 4).toNat % 4294967296 = CEL + 32 := by simp only [Sys.cEL]; decide
  refine run_k (cp_k (cp_k (pk_k h fun i hi => by rw [c4]; have := q' i hi; omega) fun i hi => .inr ?_) fun i hi => .inr ?_) fun i hi => by have := q' i hi; omega
  · have := q' i hi; simp only [UInt64.reduceToNat]; omega
  · have := q' i hi; simp only [UInt64.reduceToNat]; omega
theorem leave_k (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → ¬ Scrap i) : After (leave x o) s (Keeps F s) :=
  nxt_k (by decide) (r14_k h fun i hi => by have := q i hi; unfold Scrap at this; omega) q
theorem quit_k {k : UInt64} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → ¬ Scrap i) : After (quit x k o) s (Keeps F s) := leave_k (say_k h q) q
end
/-! ## What `sys` sees when a process has come back -/
section
variable {b s : State} {j : Nat}
theorem who_at (B : Sys.Start b) (r : Sys.Rounds b s) (e : n8 s.mem (CEL + 112) = j) : ((g s.next 14).toNat = j) ∧ (j ≤ 3) ∧ ((g s.next 4).toNat = phase s) ∧ (∀ (i : UInt64), i.toNat < 64 → g s.next i = UInt64.ofNat (n8 s.mem (CEL + 8 * i.toNat))) := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  exact ⟨(cell G 14 (by decide)).trans e, by rw [← e]; exact G.inv.who, cell G 4 (by decide), fun i hi => by rw [← cell G i hi, UInt64.ofNat_toNat]⟩
theorem rg_at (B : Sys.Start b) (r : Sys.Rounds b s) (e : n8 s.mem (CEL + 112) = j) (f : phase s = 8 ∨ phase s = 12) (k : UInt64) (hk : k.toNat < 58) : (rg s.next k).toNat = Sys.kept s.mem j k.toNat := by
  obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good
  have a : (512 + 8 * k).toNat = 512 + 8 * k.toNat := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  have sh : Sys.shows (n8 s.mem (CEL + 32)) (n8 s.mem (CEL + 112)) = (PRC j + 832, 464) := by rw [e]; unfold Sys.shows; exact if_pos f
  unfold rg Sys.kept; rw [Sys.l8_look _ _ (by omega), a]
  refine Sys.n8_congr fun i hi => ?_
  have := G.shown (8 * k.toNat + i) (by rw [sh]; show _ < 464; omega); rw [sh] at this
  rw [show 512 + 8 * k.toNat + i = 512 + (8 * k.toNat + i) by omega, this]; congr 1; show PRC j + 832 + (8 * k.toNat + i) = _; omega
/-- the clock at the start of the command is noted, if it was not yet -/
def noted (x : List UInt8) : List UInt8 := if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) []) else []
theorem noted_q (x : List UInt8) : Quiets (noted x) := by
  unfold noted; split
  · exact rcd_q (rcd_q nil_q)
  · exact nil_q
theorem noted_k {F : Nat → Prop} (x : List UInt8) (q : ∀ (i : Nat), F i → i < CEL + 120 ∨ CEL + 136 ≤ i) : After (noted x) s (Keeps F s) := by
  have a : (Sys.cEL x + 8 * 15).toNat % 4294967296 = CEL + 120 := by simp only [Sys.cEL]; decide
  have b : (Sys.cEL x + 8 * 16).toNat % 4294967296 = CEL + 128 := by simp only [Sys.cEL]; decide
  unfold noted; split
  · exact pk_k (pk_k nil_k fun i hi => by rw [b]; have := q i hi; omega) fun i hi => by rw [a]; have := q i hi; omega
  · exact nil_k
/-- where the cell with a kept key lies -/
theorem slot_at (x : List UInt8) (n : UInt64) : (Sys.cEL x + 8 * (32 + n % 8)).toNat % 4294967296 = CEL + 256 + 8 * (n.toNat % 8) := by
  have e : CEL = 0x1200000 := rfl
  unfold Sys.cEL; rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
/-- the cells in which something of a key is noted -/
def Noted (i : Nat) : Prop := (CEL + 224 ≤ i) ∧ (i < CEL + 328)
theorem take_q {x o : List UInt8} (h : Quiets o) : Quiets (Sys.take x o) := by
  unfold Sys.take; dsimp only; split
  · exact h
  · exact rcd_q (rcd_q h)
theorem take_k {x o : List UInt8} {F : Nat → Prop} (h : After o s (Keeps F s)) (q : ∀ (i : Nat), F i → ¬ Noted i) : After (Sys.take x o) s (Keeps F s) := by
  have a : (Sys.cEL x + 8 * 29).toNat % 4294967296 = CEL + 232 := by simp only [Sys.cEL]; decide
  unfold Sys.take; dsimp only; split
  · exact h
  · exact pk_k (pk_k h fun i hi => by rw [a]; have := q i hi; unfold Noted at this; omega) fun i hi => by rw [slot_at]; have := q i hi; unfold Noted at this; omega
/-- **the ways of `left`**, by the number of the trap and the clock -/
structure Left (s : State) (j : Nat) : Prop where
  on : Sys.kept s.mem j 18 = 15 → Sys.m s.next = go s.next (g s.next 14) []
  fault : Fault (Sys.kept s.mem j 18) → Sys.m s.next = Sys.over s.next 256 (say s.next (Sys.why s.next) 0 12 [])
  late : 32 ≤ Sys.kept s.mem j 18 → Late s.mem j → ∃ (q : List UInt8), (Sys.m s.next = quit s.next 8 q) ∧ (q = noted s.next ∨ q = rcd s.next 10 (rg s.next 18) 0 0 (noted s.next))
  look : 32 ≤ Sys.kept s.mem j 18 → Sys.kept s.mem j 18 ≠ 128 → ¬ Late s.mem j → Sys.m s.next = nxt s.next 11 0 0 (rcd s.next 12 0 0 0 (rcd s.next 10 (rg s.next 18) 0 0 (noted s.next)))
  due : Sys.kept s.mem j 18 = 128 → ¬ Late s.mem j → Due s.mem j → Sys.m s.next = nxt s.next 12 (Sys.pRC s.next (g s.next 14) + 832) 464 (rcd s.next 12 0 0 0 (ce s.next 40 0 (ce s.next 16 (rg s.next 22) (noted s.next))))
  asks : Sys.kept s.mem j 18 = 128 → ¬ Late s.mem j → ¬ Due s.mem j → Sys.m s.next = Sys.asks s.next (noted s.next)
theorem left_at (B : Sys.Start b) (r : Sys.Rounds b s) (f : phase s = 8) (e : n8 s.mem (CEL + 112) = j) (ring : Sys.kept s.mem j 21 % 4 = 3) : Left s j := by
  obtain ⟨_, _, c4, cg⟩ := who_at B r e
  have k := fun (k : UInt64) hk => rg_at B r e (.inl f) k hk
  have k18 := k 18 (by decide); have k21 := k 21 (by decide); have k22 := k 22 (by decide); simp only [UInt64.reduceToNat] at k18 k21 k22
  have t22 : rg s.next 22 = UInt64.ofNat (Sys.kept s.mem j 22) := by rw [← k22, UInt64.ofNat_toNat]
  have c15 : g s.next 15 = UInt64.ofNat (n8 s.mem (CEL + 8 * 15)) := cg 15 (by decide)
  have c16 : g s.next 16 = UInt64.ofNat (n8 s.mem (CEL + 8 * 16)) := cg 16 (by decide)
  have c6 : g s.next 6 = UInt64.ofNat (n8 s.mem (CEL + 8 * 6)) := cg 6 (by decide)
  have la : Late s.mem j ↔ (g s.next 15 ≠ 0) ∧ (200 * g s.next 6 < rg s.next 22 - g s.next 15) := by unfold Late; rw [t22, c15, c6]
  have k0 := k 0 (by decide); simp only [UInt64.reduceToNat] at k0
  have du : Due s.mem j ↔ (rg s.next 0 = 6) ∨ ((g s.next 15 ≠ 0) ∧ (g s.next 6 < rg s.next 22 - g s.next 16)) := by unfold Due; rw [t22, c15, c16, c6, ← k0, ← UInt64.toNat_inj (a := rg s.next 0)]; rfl
  have r21 : rg s.next 21 % 4 = 3 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod, k21]; exact ring)
  have ne : ∀ (v : UInt64), Sys.kept s.mem j 18 ≠ v.toNat → (rg s.next 18 == v) = false := fun v h => by rw [beq_eq_false_iff_ne]; intro c; exact h (by rw [← k18, c])
  have eq : ∀ (v : UInt64), Sys.kept s.mem j 18 = v.toNat → rg s.next 18 = v := fun v h => UInt64.toNat_inj.1 (k18.trans h)
  have mm : Sys.m s.next = Sys.left s.next [] := Sys.m_8 (c4.trans f)
  have first : Sys.kept s.mem j 18 ≠ 18 → Sys.kept s.mem j 18 ≠ 8 → Sys.kept s.mem j 18 ≠ 2 → (rg s.next 21 % 4 != 3 || rg s.next 18 == 18 || rg s.next 18 == 8 || rg s.next 18 == 2) = false := fun a b c => by
    rw [r21, ne 18 a, ne 8 b, ne 2 c]; rfl
  have big : 32 ≤ Sys.kept s.mem j 18 → ¬ rg s.next 18 < 32 := fun h c => by have := UInt64.lt_iff_toNat_lt.1 c; rw [k18] at this; simp only [UInt64.reduceToNat] at this; omega
  refine ⟨fun h => ?_, fun ⟨h1, h2, h3, h4, h5⟩ => ?_, fun h l => ?_, fun h n l => ?_, fun h l d => ?_, fun h l d => ?_⟩
  · rw [mm]; unfold Sys.left; dsimp only; rw [first (by omega) (by omega) (by omega), if_neg (by simp), eq 15 h]; rfl
  · rw [mm]; unfold Sys.left; dsimp only; rw [first h5 h4 h3, if_neg (by simp), ne 15 h2, if_neg (by simp), if_pos (UInt64.lt_iff_toNat_lt.2 (by rw [k18]; exact h1))]
  all_goals
    rw [mm]; unfold Sys.left; dsimp only
    rw [first (by omega) (by omega) (by omega), if_neg (by simp), ne 15 (by simp only [UInt64.reduceToNat]; omega), if_neg (by simp), if_neg (big (by omega))]
    rw [show (if (g s.next 15 == 0) = true then ce s.next 15 (rg s.next 22) (ce s.next 16 (rg s.next 22) []) else []) = noted s.next from rfl]
  · rw [if_pos (by have := la.1 l; simpa using this)]
    refine ⟨_, rfl, ?_⟩; split
    · exact .inl rfl
    · exact .inr rfl
  · rw [if_neg (by have := fun w => l (la.2 w); simpa using this), if_pos (by rw [bne, ne 128 n]; rfl)]
  · rw [if_neg (by have := fun w => l (la.2 w); simpa using this), eq 128 h, if_neg (by decide), if_pos (by have := du.1 d; simpa using this)]
  · rw [if_neg (by have := fun w => l (la.2 w); simpa using this), eq 128 h, if_neg (by decide), if_neg (by have := fun w => d (du.2 w); simpa using this)]
end
/-! ## The statements -/
theorem fixed_scrap (i : Nat) (h : Sys.Fixed i) : ¬ Scrap i := by unfold Scrap; unfold Sys.Fixed at h; have e : CEL = 0x1200000 := rfl; omega
/-- **the prompt is back** -/
theorem prompt_round : PromptRound := fun b s B r f => by
  obtain ⟨_, _, c4, _⟩ := who_at B r rfl
  have mm : Sys.m s.next = Sys.settled s.next [] := Sys.m_19 (c4.trans f)
  obtain ⟨d, L, G⟩ := Sys.started B r (by show ¬ Sys.starting (phase s); rw [f]; unfold Sys.starting; decide)
  refine ⟨?_, fun t ht => ⟨Sys.round_waits B r (.inl (by omega)) ht ?_, funext fun e => funext fun q => Sys.quiet G (by omega) ht e q⟩⟩
  · show Quiets _; rw [mm]; unfold Sys.settled; split
    · exact prompt_q (Sys.empty_ind (fun _ _ _ h => rcd_q h) nil_q)
    · exact prompt_q (Sys.empty_ind (fun _ _ _ h => rcd_q h) (say_q nil_q))
  · unfold Sys.Round at ht; rw [mm] at ht; unfold Sys.settled at ht; split at ht
    · exact Sys.nxt_f (by decide) t ht
    · exact Sys.nxt_f (by decide) t ht
/-- a number in the cell 40 stays behind the look, and when the next round begins -/
theorem r12_z {s : State} {x o : List UInt8} {a b c : UInt64} {n : Nat} (h : After o s (fun t => n8 t.mem (CEL + 320) = n)) : After (rcd x 12 a b c o) s (fun t => n8 t.mem (CEL + 320) = n) := by
  refine Sys.after_rcd h fun t u q g => ?_; simp [Sys.Obey] at g; exact (Sys.n8_congr fun i hi => g.2.2 _ (by omega)).trans q
theorem nxt_z {s : State} {x o : List UInt8} {f a k : UInt64} {n : Nat} (hk : k.toNat ≤ 4096) (h : After o s (fun t => n8 t.mem (CEL + 320) = n)) : After (nxt x f a k o) s (fun t => n8 t.mem (CEL + 320) = n) := by
  have e : CEL = 0x1200000 := rfl
  have c4 : (Sys.cEL x + 8 * 4).toNat % 4294967296 = CEL + 32 := by simp only [Sys.cEL]; decide
  have h1 := Sys.pk_st (x := x) (a := Sys.cEL x + 8 * 4) (v := f) (Q := fun m => n8 m (CEL + 320) = n) (R := fun m => n8 m (CEL + 320) = n) h fun m m' q g _ => by rw [c4] at g; exact (Sys.n8_congr fun i hi => g _ (by omega)).trans q
  have cpz : ∀ {o : List UInt8} {a b k : UInt64}, b.toNat % 4294967296 + k.toNat % 4294967296 ≤ CEL → After o s (fun t => n8 t.mem (CEL + 320) = n) → After (cp x a b k o) s (fun t => n8 t.mem (CEL + 320) = n) := fun w h => by
    refine Sys.after_rcd h fun t u q g => ?_; simp [Sys.Obey] at g; exact (Sys.n8_congr fun i hi => g.2.2.1 _ (by omega)).trans q
  unfold nxt Sys.run
  refine Sys.after_rcd (cpz (b := 512) (by simp only [UInt64.reduceToNat]; omega) (cpz (b := 0) (by simp only [UInt64.reduceToNat]; omega) h1)) fun t u q g => ?_
  simp [Sys.Obey] at g; obtain ⟨_, g2, _⟩ := g; rw [g2]; exact q
/-- **`sys` looks for a key first** -/
theorem look_round : LookRound := fun b s j B r f e ring big l du => by
  have H := left_at B r f e ring
  have c : CEL = 0x1200000 := rfl
  let G : Nat → Prop := fun i => (Sys.Fixed i) ∨ ((CEL + 224 ≤ i) ∧ (i < CEL + 320))
  have gs : ∀ (i : Nat), G i → ¬ Scrap i := fun i h => h.elim (fixed_scrap i) fun h => by unfold Scrap; omega
  have keep : After (noted s.next) s (Keeps G s) := noted_k _ fun i h => by rcases h with h | h; unfold Sys.Fixed at h; omega; omega
  have c40 : (Sys.cEL s.next + 8 * 40).toNat % 4294967296 = CEL + 320 := by simp only [Sys.cEL]; decide
  have c16 : (Sys.cEL s.next + 8 * 16).toNat % 4294967296 = CEL + 128 := by simp only [Sys.cEL]; decide
  by_cases h : Sys.kept s.mem j 18 = 128
  · have mm := H.due h l (du h)
    refine ⟨by show Quiets _; rw [mm]; exact nxt_q (rcd_q (rcd_q (rcd_q (noted_q _)))), ⟨_, _, _, _, by decide, mm⟩, fun t ht => ?_⟩
    unfold Sys.Round at ht; rw [mm] at ht; rw [if_pos h]
    obtain ⟨k1, k2⟩ := nxt_k (by decide) (r12_k (pk_k (pk_k keep fun i h => by rw [c16]; rcases h with h | h; unfold Sys.Fixed at h; omega; omega) fun i h => by rw [c40]; rcases h with h | h; unfold Sys.Fixed at h; omega; omega) fun i h => by rcases h with h | h; unfold Sys.Fixed at h; omega; omega) gs t ht
    -- the count of the waits begins with 0
    let Z : Nat → Prop := fun i => (CEL + 320 ≤ i) ∧ (i < CEL + 328)
    have z1 : After (ce s.next 40 0 (ce s.next 16 (rg s.next 22) (noted s.next))) s (fun t => n8 t.mem (CEL + 320) = 0) :=
      Sys.pk_st (Q := fun _ => True) (R := fun m => n8 m (CEL + 320) = 0) (fun _ _ => trivial) fun m m' _ _ v => by rw [c40] at v; exact v
    have z2 := nxt_z (x := s.next) (f := 12) (a := Sys.pRC s.next (g s.next 14) + 832) (k := 464) (by decide) (r12_z (a := 0) (b := 0) (c := 0) z1) t ht
    exact ⟨Sys.nxt_f (by decide) t ht, ⟨fun i hi => k1 i (.inl hi), k2⟩, fun i h1 h2 => k1 i (.inr ⟨h1, h2⟩), fun _ => z2⟩
  · have mm := H.look big h l
    have v10 : (10 : UInt64).toNat % 4294967296 ≠ 9 := by decide
    refine ⟨by show Quiets _; rw [mm]; exact nxt_q (rcd_q (rcd_q (noted_q _))), ⟨_, _, _, _, by decide, mm⟩, fun t ht => ?_⟩
    unfold Sys.Round at ht; rw [mm] at ht; rw [if_neg h]
    obtain ⟨k1, k2⟩ := nxt_k (by decide) (r12_k (r10_k keep) fun i h => by rcases h with h | h; unfold Sys.Fixed at h; omega; omega) gs t ht
    exact ⟨Sys.nxt_f (by decide) t ht, ⟨fun i hi => k1 i (.inl hi), k2⟩, fun i h1 h2 => k1 i (.inr ⟨h1, h2⟩), fun e => absurd e h⟩
/-! ## A process goes on -/
section
variable {s : State} {i : Nat}
/-- the output is a `go`: record 9 for process `i`, and before it only records in which no process runs -/
theorem go_goes {o : List UInt8} {w : UInt64} {post : State → Prop} (hi : i ≤ 3) (hw : w.toNat = i) (m : Sys.m s.next = go s.next w o) (q : Quiets o) (h : After o s post) : GoesOn s i fun _ v => post v := by
  have a1 : Sys.pRC s.next w = UInt64.ofNat (PRC i) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega)
  have a2 : Sys.tAB s.next w = UInt64.ofNat (TAB i) := UInt64.toNat_inj.1 (by rw [UInt64.toNat_ofNat']; unfold Sys.tAB TAB; rw [UInt64.toNat_add, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega)
  refine ⟨o, _, by rw [m]; unfold go; rw [Sand.nxt_behind, Sys.rcd_eq, a1, a2], ?_, fun bad v l g => h v (Sys.log_exec g.log)⟩
  obtain ⟨l, rfl, _⟩ := q; rw [Sys.records_length]; omega
/-- a register of process `i` gets a value -/
theorem reg_v {x o : List UInt8} {F : Nat → Prop} {P Q : Sys.Mem → Prop} {w r v : UInt64} (hi : i ≤ 3) (hw : w.toNat = i) (hr : r.toNat < 24) (h : After o s (fun t => (Keeps F s t) ∧ (P t.mem))) (off : ∀ (a : Nat), F a → a < PRC i + 832 + 8 * r.toNat ∨ PRC i + 840 + 8 * r.toNat ≤ a)
    (q : ∀ (m m' : Sys.Mem), P m → (∀ (a : Nat), (a < PRC i + 832 + 8 * r.toNat ∨ PRC i + 840 + 8 * r.toNat ≤ a) → m' a = m a) → Sys.kept m' i r.toNat = v.toNat → Q m') : After (reg x w r v o) s (fun t => (Keeps F s t) ∧ (Q t.mem)) := by
  have ea : (Sys.pRC x w + 832 + 8 * r).toNat % 4294967296 = PRC i + 832 + 8 * r.toNat := by
    unfold Sys.pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mul, hw]; simp only [UInt64.reduceToNat]; omega
  have k := pk_k (x := x) (a := Sys.pRC x w + 832 + 8 * r) (v := v) (fun t ht => (h t ht).1) fun a ha => by rw [ea]; have := off a ha; omega
  have y := Sys.pk_st (x := x) (a := Sys.pRC x w + 832 + 8 * r) (v := v) (Q := P) (R := Q) (fun t ht => (h t ht).2) fun m m' p g hv => q m m' p (fun a ha => g a (by rw [ea]; omega)) (by rw [ea] at hv; exact hv)
  exact fun t ht => ⟨k t ht, y t ht⟩
end
/-- what `over` is given when process `j` ends: the status, and the records before -/
theorem over_at {b s : State} {j : Nat} (B : Sys.Start b) (r : Sys.Rounds b s) (e : n8 s.mem (CEL + 112) = j) (ring : Sys.kept s.mem j 21 % 4 = 3) (w : (Asks b s j ∧ Sys.kept s.mem j 0 = 0) ∨ (phase s = 8 ∧ Fault (Sys.kept s.mem j 18))) :
    ∃ (v : UInt64) (o : List UInt8), (Sys.m s.next = Sys.over s.next v o) ∧ (v.toNat = if Sys.kept s.mem j 18 = 128 then Sys.kept s.mem j 7 % 256 else 256) ∧ (Quiets o) ∧
      (∀ (F : Nat → Prop), (∀ (i : Nat), F i → (¬ Scrap i) ∧ (i < CEL + 120 ∨ CEL + 328 ≤ i)) → After o s (Keeps F s)) := by
  rcases w with ⟨a, k0⟩ | ⟨f, w⟩
  · have f : phase s = 8 ∨ phase s = 12 := a.now.imp (fun h => h.1) fun h => h.1
    have g0 : rg s.next 0 = 0 := UInt64.toNat_inj.1 ((rg_at B r e f 0 (by decide)).trans k0)
    have g7 := rg_at B r e f 7 (by decide)
    have end' : ∀ (o : List UInt8), Sys.asks s.next o = Sys.over s.next (rg s.next 7 % 256) o := fun o => by unfold Sys.asks; dsimp only; rw [if_pos (by rw [g0]; rfl)]
    have st : (rg s.next 7 % 256).toNat = if Sys.kept s.mem j 18 = 128 then Sys.kept s.mem j 7 % 256 else 256 := by rw [if_pos a.why, UInt64.toNat_mod, g7]; rfl
    rcases a.now with ⟨f8, l, d⟩ | ⟨f12, n3, _⟩
    · exact ⟨_, _, ((left_at B r f8 e ring).asks a.why l d).trans (end' _), st, noted_q _, fun F q => noted_k _ fun i h => by have := (q i h).2; omega⟩
    · obtain ⟨_, _, c4, cg⟩ := who_at B r e
      have g2 : ¬ (g s.next 2 / 65536 == 3) = true := fun h => n3 (by
        have := congrArg UInt64.toNat (beq_iff_eq.1 h); obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good; rw [UInt64.toNat_div, cell G 2 (by decide)] at this; exact this)
      exact ⟨_, _, by rw [Sys.m_12 (c4.trans f12), if_neg g2, if_neg (by rw [g0]; decide)]; exact end' _, st, take_q nil_q, fun F q => take_k nil_k fun i h => by have := (q i h).2; unfold Noted; omega⟩
  · refine ⟨256, _, (left_at B r f e ring).fault w, by rw [if_neg (by have := w.1; omega)]; rfl, say_q nil_q, fun F q => say_k nil_k fun i h => (q i h).1⟩
/-- **an interrupt: it goes on as it was** -/
theorem on_round : OnRound := fun b s j B r e w => by
  obtain ⟨c14, j3, c4, _⟩ := who_at B r e
  have fix : ∀ (i : Nat), Sys.Fixed i → ¬ Noted i := fun i h => by unfold Sys.Fixed at h; unfold Noted; have e : CEL = 0x1200000 := rfl; omega
  obtain ⟨o, mm, q, k⟩ : ∃ (o : List UInt8), (Sys.m s.next = go s.next (g s.next 14) o) ∧ (Quiets o) ∧ (After o s (Keeps Sys.Fixed s)) := by
    rcases w with ⟨f, ring, h⟩ | ⟨f, n3⟩
    · exact ⟨[], (left_at B r f e ring).on h, nil_q, nil_k⟩
    · refine ⟨Sys.take s.next [], ?_, take_q nil_q, take_k nil_k fix⟩
      rw [Sys.m_11 (c4.trans f)]; unfold Sys.resume; refine if_neg fun h => n3 ?_
      have := congrArg UInt64.toNat (beq_iff_eq.1 h); obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good; rw [UInt64.toNat_div, cell G 2 (by decide)] at this; exact this
  exact go_goes j3 c14 mm q fun t ht => by obtain ⟨k1, k2⟩ := k t ht; exact ⟨k1, k2⟩
/-- **it has ended, and its parent goes on** -/
theorem ended_round : EndedRound := fun b s j B r e j0 ring w => by
  obtain ⟨c14, j3, _, _⟩ := who_at B r e
  obtain ⟨v, o, mm, hv, q, k⟩ := over_at B r e ring w
  have c : CEL = 0x1200000 := rfl
  have hw : (g s.next 14 - 1).toNat = j - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [c14]; exact j0)), c14]; rfl
  have n0 : ¬ (g s.next 14 == 0) = true := fun h => by have := congrArg UInt64.toNat (beq_iff_eq.1 h); rw [c14] at this; have : (0 : UInt64).toNat = 0 := rfl; omega
  have mm' : Sys.m s.next = go s.next (g s.next 14 - 1) (ce s.next 14 (g s.next 14 - 1) (reg s.next (g s.next 14 - 1) 2 v (reg s.next (g s.next 14 - 1) 0 0 o))) := by rw [mm]; unfold Sys.over; dsimp only; exact if_neg n0
  obtain ⟨w1, e1⟩ : ∃ (w1 : UInt64), w1 = g s.next 14 - 1 := ⟨_, rfl⟩
  rw [← e1] at hw mm'; clear e1
  let F : Nat → Prop := fun i => ((PRC 0 ≤ i ∧ i < PRC j) ∨ (MEM 0 ≤ i ∧ i < MEM j)) ∧ (i < PRC (j - 1) + 832 ∨ PRC (j - 1) + 840 ≤ i) ∧ (i < PRC (j - 1) + 848 ∨ PRC (j - 1) + 856 ≤ i)
  have low : ∀ (i : Nat), F i → (¬ Scrap i) ∧ (i < CEL + 120 ∨ CEL + 328 ≤ i) := fun i ⟨h, _⟩ => by unfold PRC MEM at h; unfold Scrap; omega
  have k1 := reg_v (x := s.next) (i := j - 1) (w := w1) (r := 0) (v := 0) (F := F) (P := fun _ => True) (Q := fun m => Sys.kept m (j - 1) 0 = 0) (by omega) hw (by decide) (fun t ht => ⟨k F low t ht, trivial⟩) (fun a h => by have := h.2.1; simp only [UInt64.reduceToNat]; omega) fun _ _ _ _ h => h
  have k2 := reg_v (x := s.next) (i := j - 1) (w := w1) (r := 2) (v := v) (F := F) (P := fun m => Sys.kept m (j - 1) 0 = 0) (Q := fun m => (Sys.kept m (j - 1) 0 = 0) ∧ (Sys.kept m (j - 1) 2 = v.toNat)) (by omega) hw (by decide) k1 (fun a h => by have := h.2.2; simp only [UInt64.reduceToNat]; omega)
    fun m m' p g hv => ⟨(Sys.n8_congr fun a ha => g _ (by simp only [UInt64.reduceToNat]; omega)).trans p, hv⟩
  have c14' : (Sys.cEL s.next + 8 * 14).toNat % 4294967296 = CEL + 112 := by simp only [Sys.cEL]; decide
  have k3 := pk_k (x := s.next) (a := Sys.cEL s.next + 8 * 14) (v := w1) (fun t ht => (k2 t ht).1) fun a h => by rw [c14']; have := h.1; unfold PRC MEM at this; omega
  have k4 := Sys.pk_st (x := s.next) (a := Sys.cEL s.next + 8 * 14) (v := w1) (Q := fun m => (Sys.kept m (j - 1) 0 = 0) ∧ (Sys.kept m (j - 1) 2 = v.toNat)) (R := fun m => (Sys.kept m (j - 1) 0 = 0) ∧ (Sys.kept m (j - 1) 2 = v.toNat)) (fun t ht => (k2 t ht).2)
    fun m m' ⟨p, p'⟩ g _ => by
      rw [c14'] at g; exact ⟨(Sys.n8_congr fun a ha => g _ (by unfold PRC; omega)).trans p, (Sys.n8_congr fun a ha => g _ (by unfold PRC; omega)).trans p'⟩
  have qq : Quiets (ce s.next 14 w1 (reg s.next w1 2 v (reg s.next w1 0 0 o))) := ce_q (reg_q (reg_q q))
  have k5 : After (ce s.next 14 w1 (reg s.next w1 2 v (reg s.next w1 0 0 o))) s (fun v => (v.disk = s.disk) ∧ (Sys.kept v.mem (j - 1) 0 = 0) ∧ (Sys.kept v.mem (j - 1) 2 = if Sys.kept s.mem j 18 = 128 then Sys.kept s.mem j 7 % 256 else 256) ∧
    (∀ (i : Nat), (PRC 0 ≤ i ∧ i < PRC j) ∨ (MEM 0 ≤ i ∧ i < MEM j) → (i < PRC (j - 1) + 832 ∨ PRC (j - 1) + 840 ≤ i) → (i < PRC (j - 1) + 848 ∨ PRC (j - 1) + 856 ≤ i) → v.mem i = s.mem i)) := fun t ht => by
    obtain ⟨a1, a2⟩ := k3 t ht; obtain ⟨b1, b2⟩ := k4 t ht
    exact ⟨a2, b1, b2.trans hv, fun i h h' h'' => a1 i ⟨h, h', h''⟩⟩
  have jj : j - 1 ≤ 3 := by omega
  exact go_goes jj hw mm' qq k5
/-- **the command is over** -/
theorem over_round : OverRound := fun b s j B r e w => by
  obtain ⟨c14, j3, c4, _⟩ := who_at B r e
  suffices h : ∃ (o : List UInt8), (Sys.m s.next = leave s.next o) ∧ (Quiets o) ∧ (After o s (Keeps (fun _ => False) s)) by
    obtain ⟨o, mm, q, k⟩ := h
    refine ⟨by show Quiets _; rw [mm]; exact leave_q q, fun t ht => ?_⟩
    unfold Sys.Round at ht; rw [mm] at ht
    exact ⟨Sys.nxt_f (by decide) t ht, (leave_k k (fun _ h => h.elim) t ht).2⟩
  have g2 : n8 s.mem (CEL + 16) / 65536 = 3 → (g s.next 2 / 65536 == 3) = true := fun h => by
    obtain ⟨_, _, _, _, G⟩ := (Sys.always r B).good; exact beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [UInt64.toNat_div, cell G 2 (by decide)]; exact h))
  rcases w with ⟨j0, w⟩ | ⟨f, ring, big, l⟩ | ⟨f, h⟩
  · have ring : Sys.kept s.mem j 21 % 4 = 3 := w.elim (fun h => h.1.ring) fun h => h.2.1
    obtain ⟨v, o, mm, _, q, k⟩ := over_at B r e ring (w.imp id fun h => ⟨h.1, h.2.2⟩)
    have i0 : (g s.next 14 == 0) = true := beq_iff_eq.2 (UInt64.toNat_inj.1 (c14.trans j0))
    refine ⟨_, by rw [mm]; unfold Sys.over; dsimp only; exact if_pos i0, ?_, ?_⟩
    · split
      · exact q
      · exact say_q q
    · split
      · exact k _ fun _ h => h.elim
      · exact say_k (k _ fun _ h => h.elim) fun _ h => h.elim
  · obtain ⟨q, mm, w⟩ := (left_at B r f e ring).late big l
    refine ⟨say s.next 8 0 12 q, by rw [mm]; unfold quit; exact rfl, ?_, ?_⟩
    · rcases w with w | w <;> rw [w]
      · exact say_q (noted_q _)
      · exact say_q (rcd_q (noted_q _))
    · rcases w with w | w <;> rw [w]
      · exact say_k (noted_k _ fun _ h => h.elim) fun _ h => h.elim
      · exact say_k (r10_k (noted_k _ fun _ h => h.elim)) fun _ h => h.elim
  · refine ⟨say s.next 9 0 12 [], ?_, say_q nil_q, say_k nil_k fun _ h => h.elim⟩
    rcases f with f | f
    · rw [Sys.m_11 (c4.trans f)]; unfold Sys.resume; rw [if_pos (g2 h)]; unfold quit; exact rfl
    · rw [Sys.m_12 (c4.trans f), if_pos (g2 h)]; unfold quit; exact rfl
end Deal
