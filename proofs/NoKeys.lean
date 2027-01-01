-- SPDX-License-Identifier: GPL-2.0-only
import Named
import Keyed
/-! # At the prompt no key is kept, and nobody has the right to them
The cells of `keys:`: 28, the right, and 32 to 39, the kept keys. `no_keys`: whenever `sys` waits for a key of the line they are 0: each new prompt makes them 0 (`clean`), and the keys of the line do not touch them. So when a command begins the right is there only if `keys:` was typed, and no key that was pressed before is handed over (`typed_keys28`). -/
set_option autoImplicit false
namespace Sys
def None28 (m : Mem) : Prop := ∀ (i : Nat), (CEL + 224 ≤ i ∧ i < CEL + 232) ∨ (CEL + 256 ≤ i ∧ i < CEL + 320) → m i = 0
theorem zero8 {m : Mem} {a : Nat} (g : ∀ (j : Nat), j < 8 → m (a + j) = 0) : n8 m a = 0 := by
  have g0 := g 0 (by decide); rw [Nat.add_zero] at g0
  unfold n8; rw [g0, g 1 (by decide), g 2 (by decide), g 3 (by decide), g 4 (by decide), g 5 (by decide), g 6 (by decide), g 7 (by decide)]; rfl
theorem None28.cell {m : Mem} (h : None28 m) : (n8 m (CEL + 224) = 0) ∧ (∀ (i : Nat), i < 8 → n8 m (CEL + 256 + 8 * i) = 0) :=
  ⟨zero8 fun j hj => h _ (by omega), fun i hi => zero8 fun j hj => h _ (by omega)⟩
/-- the `n` bytes from `a` on are not among them -/
def Off28 (a n : Nat) : Prop := (a + n ≤ CEL + 224) ∨ (CEL + 232 ≤ a ∧ a + n ≤ CEL + 256) ∨ (CEL + 320 ≤ a)
section
variable {x o : List UInt8} {s : State}
theorem off_keep {m m' : Mem} {a n : Nat} (q : None28 m) (h : ∀ (i : Nat), (i < a ∨ a + n ≤ i) → m' i = m i) (w : Off28 a n) : None28 m' := fun i hi => (h i (by unfold Off28 at w; omega)).trans (q i hi)
theorem cp_28 {a b n : UInt64} (h : After o s fun t => None28 t.mem) (w : Off28 (b.toNat % 4294967296) (n.toNat % 4294967296)) : After (cp x a b n o) s fun t => None28 t.mem := cp_st (Q := None28) (R := None28) h fun _ _ q g _ => off_keep q g w
theorem pk_28 {a v : UInt64} (h : After o s fun t => None28 t.mem) (w : Off28 (a.toNat % 4294967296) 8) : After (pk x a v o) s fun t => None28 t.mem := pk_st (Q := None28) (R := None28) h fun _ _ q g _ => off_keep q g w
theorem zer_28 {a n : UInt64} (h : After o s fun t => None28 t.mem) (e : n.toNat % 4294967296 % 8 = 0) (w : Off28 (a.toNat % 4294967296) (n.toNat % 4294967296)) : After (zer x a n o) s fun t => None28 t.mem := zer_st (Q := None28) (R := None28) h e fun _ _ q g _ => off_keep q g w
theorem run_28 {k n : UInt64} (h : After o s fun t => None28 t.mem) : After (run x k n o) s fun t => None28 t.mem := by
  refine after_rcd h fun t u q g => ?_
  have C : CEL = 0x1200000 := rfl
  by_cases hk : k.toNat % 4294967296 = 0
  · simp [Obey, hk] at g; obtain ⟨_, g2, _⟩ := g; rw [g2]; exact q
  · simp [Obey, hk] at g; obtain ⟨_, _, _, g4⟩ := g; exact fun i hi => (g4 i (by omega) (by omega)).trans (q i hi)
theorem show_28 {a b c : UInt64} (h : After o s fun t => None28 t.mem) : After (rcd x 8 a b c o) s fun t => None28 t.mem := print_st (Q := None28) h
theorem wipe_28 {a b c : UInt64} (h : After o s fun t => None28 t.mem) : After (rcd x 16 a b c o) s fun t => None28 t.mem := after_rcd h fun t u q g => by simp [Obey] at g; rw [g]; exact q
theorem wait_28 {a b c : UInt64} (h : After o s fun t => None28 t.mem) : After (rcd x 5 a b c o) s fun t => None28 t.mem := after_rcd h fun t u q g => by
  have C : CEL = 0x1200000 := rfl
  simp [Obey] at g; exact off_keep (a := CEL + 16) (n := 8) q g.2.2 (by unfold Off28; omega)
theorem load_28 {b : UInt64} (h : After o s fun t => None28 t.mem) : After (load x b o) s fun t => None28 t.mem := after_rcd h fun t u q g => by
  have C : CEL = 0x1200000 := rfl
  have B : BLK = 0x1320000 := rfl
  simp [Obey] at g; exact off_keep (a := BLK) (n := 512) q g.2.2.1 (by unfold Off28; omega)
theorem nxt_28 {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : After o s fun t => None28 t.mem) : After (nxt x f a n o) s fun t => None28 t.mem := by
  have C : CEL = 0x1200000 := rfl
  have c4 : (cEL x + 8 * 4).toNat % 4294967296 = CEL + 32 := by simp only [cEL]; decide
  refine run_28 (cp_28 (cp_28 (pk_28 h (by rw [c4]; unfold Off28; omega)) ?_) ?_) <;> (simp only [UInt64.reduceToNat]; unfold Off28; omega)
theorem raw_28 {a n c : UInt64} (hn : n.toNat ≤ 4096) (h : After o s fun t => None28 t.mem) : After (raw x a n c o) s fun t => None28 t.mem := by
  have C : CEL = 0x1200000 := rfl
  refine show_28 (run_28 (cp_28 (pk_28 h ?_) ?_)) <;> (simp only [UInt64.reduceToNat]; unfold Off28; omega)
theorem say_28 {k a c : UInt64} (h : After o s fun t => None28 t.mem) : After (say x k a c o) s fun t => None28 t.mem := by
  have C : CEL = 0x1200000 := rfl
  refine show_28 (run_28 (pk_28 (pk_28 h ?_) ?_)) <;> (simp only [UInt64.reduceToNat]; unfold Off28; omega)
/-- **a prompt makes them 0**, whatever was there -/
theorem prompt_28 : After (prompt x o) s fun t => None28 t.mem := by
  have C : CEL = 0x1200000 := rfl
  have a0 : (cEL x + 224).toNat % 4294967296 = CEL + 224 := by simp only [cEL]; decide
  have a1 : (cEL x + 8 * 12).toNat % 4294967296 = CEL + 96 := by simp only [cEL]; decide
  have h : After (zer x (cEL x + 224) 288 (zer x (cEL x + 88) 96 (zer x (cEL x + 24) 8 (zer x 0 0x1200000 o)))) s fun t => None28 t.mem :=
    zer_st (Q := fun _ => True) (R := None28) (fun _ _ => trivial) (by decide) fun m m' _ _ z i hi => by
      rw [a0] at z; simp only [UInt64.reduceToNat, Nat.reduceMod] at z
      have := z (i - (CEL + 224)) (by omega); rw [show CEL + 224 + (i - (CEL + 224)) = i by omega] at this; exact this
  unfold prompt clean
  exact nxt_28 (by decide) (wait_28 (pk_28 (say_28 (wipe_28 (zer_28 (zer_28 h (by decide) (.inr (.inr (by decide)))) (by decide) (.inr (.inr (by simp only [aSK]; decide)))))) (by rw [a1]; unfold Off28; omega)))
/-- a key of the line -/
theorem key_28 (h : None28 s.mem) (k13 : ¬ (g s.next 2 == 13) = true) : After (key s.next []) s fun t => None28 t.mem := by
  have C : CEL = 0x1200000 := rfl
  have h0 : After [] s fun t => None28 t.mem := after_nil h
  have a1 : (cEL s.next + 8 * 12).toNat % 4294967296 = CEL + 96 := by simp only [cEL]; decide
  have c12 : ∀ {v : UInt64} {o : List UInt8}, After o s (fun t => None28 t.mem) → After (ce s.next 12 v o) s fun t => None28 t.mem := fun h => pk_28 h (by rw [a1]; unfold Off28; omega)
  unfold key; dsimp only; rw [if_neg k13]
  split
  · exact nxt_28 (by decide) (wait_28 (c12 (say_28 h0)))
  split
  · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq] at q
    have n : (g s.next 12).toNat < 200 := UInt64.lt_iff_toNat_lt.1 q.2
    have l : (lIN s.next + g s.next 12).toNat % 4294967296 = 0x1321000 - 0x1321000 + (lIN s.next).toNat + (g s.next 12).toNat := by rw [UInt64.toNat_add]; simp only [lIN, UInt64.reduceToNat]; omega
    exact nxt_28 (by decide) (wait_28 (c12 (raw_28 (by decide) (pk_28 h0 (by rw [l]; refine .inr (.inr ?_); simp only [lIN, UInt64.reduceToNat]; omega)))))
  · exact nxt_28 (by decide) (wait_28 h0)
end
/-- **at the prompt all of them are 0** -/
theorem no_keys {b s : State} (B : Start b) (r : Rounds b s) (p : phase s = 3) : None28 s.mem := by
  induction r with
  | none =>
    have z : n8 b.mem (CEL + 32) = 0 := zero8 fun j hj => B.1 _ (.inl (by unfold CEL; omega))
    unfold phase at p; omega
  | @more s t r h ih =>
    obtain ⟨l1, l4, l2⟩ := Keyed.long B r
    have x := h; unfold Round at x
    by_cases f : phase s = 3 ∧ Keyed.keyOf s ≠ 13
    · have k13 : ¬ (g s.next 2 == 13) = true := fun q => f.2 (l2.symm.trans (congrArg UInt64.toNat (beq_iff_eq.1 q)))
      rw [m_3 (l4.trans f.1)] at x; exact key_28 (ih f.1) k13 t x
    · rcases Keyed.m_ends l1 (by rw [l4, l2]; exact Decidable.or_iff_not_not_and_not.2 fun q => f ⟨Classical.not_not.1 q.1, q.2⟩) with ⟨o', e⟩ | ⟨f', a, n, o', h3, hn, _, e⟩ | ⟨o', e⟩
      · rw [e] at x; exact prompt_28 t x
      · rw [e] at x; exact absurd (UInt64.toNat_inj.1 ((Keyed.nxt_phase hn t x).symm.trans (p.trans (show 3 = (3 : UInt64).toNat from rfl)))) h3
      · rw [e] at x; exact (halt_a (Q := fun _ => True) (R := fun _ => False) (fun _ _ => trivial) t x).elim
/-- **the three rounds from Enter on**: in state 17 the right is there only if `keys:` was typed, and no key is kept -/
theorem typed_keys28 {b s t u v : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (big : n8 s.mem (CEL + 80) + 1 < 18446744073709551616)
    (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) {k : Sandbox.Rights} {w : List UInt8} {ws : List (List UInt8)} (e : Sandbox.line (layoutOf s) (lineOf s) = .runs k w ws) :
    (n8 v.mem (CEL + 224) = if k.keys = true then 1 else 0) ∧ (∀ (i : Nat), i < 8 → n8 v.mem (CEL + 256 + 8 * i) = 0) := by
  have C : CEL = 0x1200000 := rfl
  obtain ⟨_, _, _, _, _, _, h1, h2⟩ := typed_all B r f key n0 n2 z big r1 r2 r3 e
  have N := no_keys B r f
  obtain ⟨l1, l4, l2⟩ := Keyed.long B r
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => by obtain ⟨_, _, _, _, G⟩ := (always r B).good; exact cell G i hi
  have c12 := c 12 (by decide); simp only [UInt64.reduceToNat, Nat.reduceMul] at c12
  have N1 : None28 t.mem := by
    have x := r1; unfold Round at x; rw [m_3 (l4.trans f)] at x; unfold Sys.key at x; dsimp only at x
    have k13 : (g s.next 2 == 13) = true := beq_iff_eq.2 (UInt64.toNat_inj.1 (l2.trans key))
    have a30 : (cEL s.next + 8 * 30).toNat % 4294967296 = CEL + 240 := by simp only [cEL]; decide
    rw [if_pos k13, if_neg fun q => by have := congrArg UInt64.toNat (beq_iff_eq.1 q); rw [c12] at this; simp only [UInt64.reduceToNat] at this; omega,
      if_neg fun q => by have := UInt64.lt_iff_toNat_lt.1 q; rw [c12] at this; simp only [UInt64.reduceToNat] at this; omega] at x
    exact nxt_28 (by decide) (run_28 (cp_28 (raw_28 (by decide) (pk_28 (after_nil N) (by rw [a30]; unfold Off28; omega))) (by rw [c12]; simp only [UInt64.reduceToNat]; unfold Off28; omega))) t x
  have N2 : None28 u.mem := by
    have r' := Rounds.more r r1
    obtain ⟨d, L, G⟩ := started B r (by rw [show n8 s.mem (CEL + 32) = 3 from f]; unfold starting; decide)
    have p4 : phase t = 4 := (enter_round G f key n0 n2 t r1).1
    obtain ⟨_, l4', _⟩ := Keyed.long B r'
    have x := r2; unfold Round at x; rw [m_4 (l4'.trans p4)] at x; unfold line at x; split at x
    · exact (halt_a (Q := fun _ => True) (R := fun _ => False) (fun _ _ => trivial) u x).elim
    · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt] at q
      have q2 : (g t.next 1).toNat ≤ 256 := by have := q.2; simp only [UInt64.reduceToNat] at this; omega
      have a13 : (cEL t.next + 8 * 13).toNat % 4294967296 = CEL + 104 := by simp only [cEL]; decide
      refine nxt_28 (by decide) (load_28 (cp_28 (cp_28 (load_28 (pk_28 (cp_28 (zer_28 (zer_28 (after_nil N1) (by decide) (.inr (.inr ?_))) (by decide) (.inr (.inr ?_))) (.inr (.inr ?_))) (by rw [a13]; unfold Off28; omega))) (.inr (.inr ?_))) (.inr (.inr ?_)))) u x
      · simp only [wRD]; decide
      · simp only [nEW]; decide
      · simp only [wRD]; decide
      · simp only [bLK]; decide
      · simp only [bLK]; decide
  obtain ⟨z1, z2⟩ := N2.cell
  exact ⟨by rw [h1, z1], fun i hi => (h2 i hi).trans (z2 i hi)⟩
end Sys
