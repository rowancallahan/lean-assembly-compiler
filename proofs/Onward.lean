-- SPDX-License-Identifier: GPL-2.0-only
import Told
/-! # From the start through every round
`Stage`: what holds between two rounds: first the page tables come, then our disk is found, then its limits are read, then commands run for ever. `onward`: every round leads from a stage to a stage. `never`: what that means for the disks; over restarts and power cuts: `limits_hold` in Cut.lean. The only assumption is `Obey` (Rounds.lean). -/
namespace Sys
open Sandbox (Space Rights)
section
variable {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {M : Mem} {B T R : Nat} {E : Mem → Prop} {Z : Prop} {L : Rights}
/-! ## The stages -/
/-- what holds between two rounds -/
inductive Stage (M : Mem) (B T R : Nat) (D : Nat → Nat → List UInt8) (t : State) : Prop where
  | begins : Good (fun _ => True) True NO D 0 t → n8 t.mem (CEL + 32) = 0 → n8 t.mem 0x1300010 = B → n8 t.mem 0x1300018 = T → (∀ (i : Nat), 0x1300000 ≤ i → i < 0x1308000 → t.mem i = M i) → Stage M B T R D t
  | first (d : Nat) : Good (EQ M B T R 0) True NO D d t → n8 t.mem (CEL + 32) = 15 → Stage M B T R D t
  | tables (d i : Nat) : i ≤ 3 → Good (EQ M B T R i) True NO D d t → n8 t.mem (CEL + 32) = 1 → Told B R i t.mem → Stage M B T R D t
  | gates (d : Nat) : Good (EQ M B T R 4) True NO D d t → n8 t.mem (CEL + 32) = 2 → GTold B t.mem → Stage M B T R D t
  | search (d : Nat) : Good (ED M D B T R d) True NO D d t → (n8 t.mem (CEL + 32) = 13 ∨ n8 t.mem (CEL + 32) = 16) → Stage M B T R D t
  | mark (d : Nat) : Good (ED M D B T R d) True NO D d t → n8 t.mem (CEL + 32) = 14 → (∀ (j : Nat), j < 512 → t.mem (BLK + j) = look (D (n8 t.mem (CEL + 88) % 4294967296) 0) j) → Stage M B T R D t
  | limits (d : Nat) : Good (ED M D B T R d) True NO D d t → n8 t.mem (CEL + 32) = 18 → d < 600 → (∀ (j : Nat), j < 512 → t.mem (BLK + j) = look (D (d % 4294967296) 1) j) → n8 t.mem (BLK + 528) = behind (D (d % 4294967296) 0) → (∀ (j : Nat), j < 16 → t.mem (BLK + 544 + j) = M (0x1300040 + 48 * d + j)) → Stage M B T R D t
  | runs (d : Nat) (L : Rights) : Good (EL M D B T R d) False L D d t → Ours (D (d % 4294967296) 0) → L = table (look (D (d % 4294967296) 1)) 16 → (∀ (b : Nat), Sandbox.may L.write b → behind (D (d % 4294967296) 0) ≤ b) → Whole (lowOf M d) (perOf M d) L.write → d < 600 → Stage M B T R D t
theorem Stage.good {M : Mem} {B T R : Nat} {D : Nat → Nat → List UInt8} {t : State} (h : Stage M B T R D t) : ∃ (E : Mem → Prop) (Z : Prop) (L : Rights) (d : Nat), (Good E Z L D d t) := by
  cases h <;> exact ⟨_, _, _, _, by assumption⟩
theorem inv_new {E' : Mem → Prop} {t u : State} (h : Inv E L D d t) (hd : u.disk = t.disk) (hm : ∀ (i : Nat), Kept i → ¬ Extra i → u.mem i = t.mem i) (e : E' u.mem) (l : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → E' m → E' m') : Inv E' L D d u := by
  refine ⟨?_, fun j hj => ?_, ?_, ?_, ?_, e, fun m m' h => l m m' fun i k => h i (.inl k), by rw [hd]; exact h.disk⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => hm i (by unfold Kept; unfold LIM at h1 h2; omega) (by unfold Extra; unfold LIM at h1 h2; omega)) h.limit.2; exact ⟨e.trans h.limit.1, f⟩
  · obtain ⟨f, w⟩ := h.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => hm i (row_kept hj h1 h2) (by unfold Extra; unfold ROW PRC at h1 h2; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => hm i (by unfold Kept; unfold CEL at h1 h2; omega) (by unfold Extra; unfold CEL at h1 h2; omega)]; exact h.who
  · rw [n8_same (m := t.mem) fun i h1 h2 => hm i (by unfold Kept; unfold CEL at h1 h2; omega) (by unfold Extra; unfold CEL at h1 h2; omega)]; exact h.long
  · rw [n8_same (m := t.mem) fun i h1 h2 => hm i (by unfold Kept; unfold CEL at h1 h2; omega) (by unfold Extra; unfold CEL at h1 h2; omega)]; exact h.ours
theorem nxt_p {f a n : UInt64} (h : After o s (I E L D d Any)) (hf : f.toNat < 4294967296) (hn : n.toNat ≤ 16777216) (hs : ∀ i, (shows f.toNat i).2 = 0) (he : starting f.toNat → Z) : After (nxt x f a n o) s (fun t => (Good E Z L D d t) ∧ (n8 t.mem (CEL + 32) = f.toNat)) :=
  fun t ht => (nxt_s h (fun _ _ _ _ => trivial) hf hn (fun i _ _ _ _ => Or.inl (hs i)) he t ht).imp id And.left
theorem after_mono {Q Q' : State → Prop} (h : After o s Q) (w : ∀ t, Q t → Q' t) : After o s Q' := fun t ht => w t (h t ht)
/-- phase 0: the cells 5 to 8 come from the base -/
theorem zero_stage (G : Good (fun _ => True) True NO D 0 s) (hB : n8 s.mem 0x1300010 = B) (hT : n8 s.mem 0x1300018 = T) (hM : ∀ (i : Nat), 0x1300000 ≤ i → i < 0x1308000 → s.mem i = M i) : After (nxt x 15 0 0 (cp x (iNF x) (cEL x + 40) 32 [])) s (Stage M B T R D) := by
  refine after_mono (nxt_p (E := EQ M B T R 0) (Z := True) (L := NO) (D := D) (d := 0) ?a (by decide) (by decide) (fun _ => rfl) (fun _ => trivial)) fun t h => .first 0 h.1 h.2
  refine after_rcd (after_nil (Q := fun t => t = s) rfl) fun t u q g => ?_; subst q; rw [show (iNF x).toNat % 4294967296 = 19922944 from rfl, show (cEL x + 40).toNat % 4294967296 = 18874408 from rfl] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨inv_new G.inv g1 (fun i k k' => g3 i (by unfold Kept Extra at k; unfold Extra at k'; omega)) ⟨?_, ?_, fun j k hj => absurd hj (by omega), fun i h1 h2 => (g3 i (by omega)).trans (hM i h1 h2), ?_⟩ (eq_last (by omega)), trivial⟩
  · rw [← hB]; exact n8_congr fun i hi => by have := g4 (16 + i) (by omega); rw [show CEL + 56 + i = 18874408 + (16 + i) by unfold CEL; omega, show 0x1300010 + i = 19922944 + (16 + i) by omega]; exact this
  · rw [← hT]; exact n8_congr fun i hi => by have := g4 (24 + i) (by omega); rw [show CEL + 64 + i = 18874408 + (24 + i) by unfold CEL; omega, show 0x1300018 + i = 19922944 + (24 + i) by omega]; exact this
  · refine n8_congr fun i hi => ?_; have := g4 (8 + i) (by omega); rw [← hM _ (by omega) (by omega), show CEL + 48 + i = 18874408 + (8 + i) by unfold CEL; omega, show 0x1300008 + i = 19922944 + (8 + i) by omega]; exact this
/-- the answer of `boxtables` goes to its place -/
theorem kept_table {i : UInt64} (hi : i.toNat ≤ 3) (G : Good (EQ M B T R i.toNat) True NO D d s) (k : Told B R i.toNat s.mem) (h1 : n8 s.mem (CEL + 8) = 16384) : After (cp x (oUT x) (tAB x i) 16384 []) s (I (EQ M B T R (i.toNat + 1)) NO D d Any) := by
  have t0 : (tAB x i).toNat % 4294967296 = 0x1340000 + 16384 * i.toNat := by num_
  refine after_rcd (after_nil (Q := fun t => t = s) rfl) fun t u q g => ?_; subst q; rw [t0] at g; simp [Obey, oUT] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  obtain ⟨a, b, c, e4, u4⟩ := G.inv.more
  refine ⟨inv_new G.inv g1 (fun i k k' => g3 i (by unfold Kept Extra at k; unfold Extra at k'; omega)) ⟨?_, ?_, fun j n hj hn => ?_, fun i h1 h2 => (g3 i (by omega)).trans (e4 i h1 h2), (n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)).trans u4⟩ (eq_last (by omega)), trivial⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact a
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact b
  · by_cases e : j = i.toNat
    · subst e; have q := k.2 h1 n hn; exact ⟨q.1, (g4 n hn).trans q.2⟩
    · rw [g3 _ (by unfold TAB; omega)]; exact c j n (by omega) hn
theorem made_stage {i : Nat} (hB : B + 0x200000 < 18446744073709551616) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) (hi : i ≤ 3) (G : Good (EQ M B T R i) True NO D d s) (k : Told B R i s.mem) : After (made s.next []) s (Stage M B T R D) := by
  have e : (g s.next 11).toNat = i := (cell G 11 (by decide)).trans k.1
  subst e; have c1 := cell G 1 (by decide)
  unfold made; dsimp only; split
  · exact halt_a (after_nil (Q := fun _ => True) trivial)
  · rename_i q; simp only [Bool.or_eq_true, bne_iff_ne, not_or, decide_eq_true_eq, ne_eq, Decidable.not_not] at q; rw [q.1] at c1
    have w := kept_table (x := s.next) hi G k c1.symm
    split
    · rename_i l; have l' := UInt64.lt_iff_toNat_lt.1 l; simp only [UInt64.reduceToNat] at l'
      have i1 : (g s.next 11 + 1).toNat = (g s.next 11).toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      rw [← i1] at w
      exact after_mono (asked_all R B _ ((cell G 7 (by decide)).trans G.inv.more.1) ((cell G 8 (by decide)).trans G.inv.more.2.1) hR hr (by omega) w) fun t h => .tables d _ (by omega) h.1 h.2.1 h.2.2
    · rename_i l; have l' : ¬ (g s.next 11).toNat < (3 : UInt64).toNat := fun h => l (UInt64.lt_iff_toNat_lt.2 h); simp only [UInt64.reduceToNat] at l'
      rw [show (g s.next 11).toNat + 1 = 4 by omega] at w
      exact after_mono (asked_gates B ((cell G 7 (by decide)).trans G.inv.more.1) hB w) fun t h => .gates d h.1 h.2.1 h.2.2
/-! ## The search for our disk -/
theorem pk_new {P : Mem → Prop} {a v : UInt64} (h : After o s (I E L D d P)) (c : Clear (a.toNat % 4294967296) 8) : After (pk x a v o) s (I E L D d (fun m => n8 m (a.toNat % 4294967296) = v.toNat)) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  exact ⟨inv_of i g1 fun i k => g3 i (clear_kept c i k), n8_poke (fun j hj => (g4 j hj).trans (value v j hj)) v.toNat_lt⟩
/-- a block that is read, while nothing was written -/
theorem load_new {P : Mem → Prop} {a b c : UInt64} (e b' : Nat) (ha : a.toNat % 4294967296 = e) (hb : b.toNat % 4294967296 + 4294967296 * (c.toNat % 4294967296) = b') (h : After o s (I E NO D d P)) (q : Still P BLK 512) : After (rcd x 4 a b c o) s (I E NO D d (fun m => (P m) ∧ (∀ (j : Nat), j < 512 → m (BLK + j) = look (D e b') j))) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; rw [ha] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; unfold BLK; omega), q _ _ g3 p, fun j hj => ?_⟩
  rw [← i.disk e b' (Or.inr (no_may _)), ← hb]; have := g4 j hj; unfold look; rw [List.getD_eq_getElem?_getD]; exact this
theorem weak_more {E' : Mem → Prop} {P : Mem → Prop} (h : After o s (I E L D d P)) (w : ∀ m, E m → E' m) (l : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → E' m → E' m') : After o s (I E' L D d P) :=
  fun t ht => ⟨inv_new (h t ht).1 rfl (fun _ _ _ => rfl) (w _ (h t ht).1.more) l, (h t ht).2⟩
theorem weak_both {E' : Mem → Prop} {P : Mem → Prop} (h : After o s (I E L D d P)) (w : ∀ m, E m → P m → E' m) (l : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → E' m → E' m') : After o s (I E' L D d Any) :=
  fun t ht => ⟨inv_new (h t ht).1 rfl (fun _ _ _ => rfl) (w _ (h t ht).1.more (h t ht).2) l, trivial⟩
/-- another disk, while nobody has a right -/
theorem cell9 {P : Mem → Prop} {v : UInt64} (h : After o s (I E NO D d P)) : After (ce x 9 v o) s (I E NO D v.toNat Any) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨⟨?_, fun j hj => ?_, ?_, ?_, n8_poke (fun i hi => (g4 i hi).trans (value v i hi)) v.toNat_lt, i.last _ _ (fun j k => g3 j (by unfold Lasting Extra LIM at k; omega)) i.more, i.last, fun e b _ => by rw [g1]; exact i.disk e b (Or.inr (no_may b))⟩, trivial⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold LIM at h1; omega)) i.limit.2; exact ⟨e.trans i.limit.1, f⟩
  · obtain ⟨f, w⟩ := i.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold ROW PRC at h1; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.who
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.long
theorem gates_stage (G : Good (EQ M B T R 4) True NO D d s) (k : GTold B s.mem) : After (gates s.next []) s (Stage M B T R D) := by
  unfold gates; split
  · exact halt_a (after_nil (Q := fun _ => True) trivial)
  · rename_i q; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at q
    have c1 := cell G 1 (by decide); rw [q] at c1; have k := k c1.symm
    let out := Gat.m (ways B).write
    have a : After [] s (I (EQ M B T R 4) NO D d (fun m => ∀ (k : Nat), k < 4256 → m (0x200000 + k) = out.getD k 0)) := after_nil ⟨G.inv, k⟩
    have low : ∀ (b n : Nat), ∀ (m m' : Mem), (∀ (i : Nat), (i < BOS + b ∨ BOS + b + n ≤ i) → m' i = m i) → EQ M B T R 4 m → EQ M B T R 4 m' := fun b n m m' h ⟨a, b, c, e4, u4⟩ => by
      refine ⟨?_, ?_, fun j k hj hk => ?_, fun i h1 h2 => (h i (Or.inl (by unfold BOS; omega))).trans (e4 i h1 h2), (n8_same (m := m) fun i h1 h2 => h i (Or.inl (by unfold CEL at h2; unfold BOS; omega))).trans u4⟩
      · rw [n8_same (m := m) fun i h1 h2 => h i (Or.inl (by unfold CEL at h2; unfold BOS; omega))]; exact a
      · rw [n8_same (m := m) fun i h1 h2 => h i (Or.inl (by unfold CEL at h2; unfold BOS; omega))]; exact b
      · rw [h _ (Or.inl (by unfold TAB BOS; omega))]; exact c j k hj hk
    have a1 := r13_a (x := s.next) (a := oUT s.next) (b := 0x8000) (c := 56) (R := fun m => (∀ (k : Nat), k < 4256 → m (0x200000 + k) = out.getD k 0) ∧ (∀ (k : Nat), k < 56 → m (BOS + 0x8000 + k) = out.getD k 0)) a (by decide) (low _ _)
      fun m m' h c p => ⟨fun k hk => (h _ (Or.inl (by unfold BOS; omega))).trans (p k hk), fun k hk => (c k hk).trans (p k (by omega))⟩
    have a2 := r13_a (x := s.next) (a := oUT s.next + 56) (b := 0x8100) (c := 104) (R := fun m => ((∀ (k : Nat), k < 4256 → m (0x200000 + k) = out.getD k 0) ∧ (∀ (k : Nat), k < 56 → m (BOS + 0x8000 + k) = out.getD k 0)) ∧ (∀ (k : Nat), k < 104 → m (BOS + 0x8100 + k) = out.getD (56 + k) 0)) a1 (by decide) (low _ _)
      fun m m' h c ⟨p, p1⟩ => ⟨⟨fun k hk => (h _ (Or.inl (by unfold BOS; omega))).trans (p k hk), fun k hk => (h _ (Or.inl (by simp only [UInt64.reduceToNat]; omega))).trans (p1 k hk)⟩, fun k hk => (c k hk).trans (by have := p (56 + k) (by omega); rw [← Nat.add_assoc] at this; exact this)⟩
    have a3 := r13_a (x := s.next) (a := oUT s.next + 160) (b := 0x9000) (c := 4096) (R := EG B) a2 (by decide) (low _ _)
      fun m m' h c ⟨⟨p, p1⟩, p2⟩ => by
        unfold EG ways; refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩ <;> dsimp only
        · rw [show B + 0x8000 + k - B = 0x8000 + k by omega, ← Nat.add_assoc]; exact (h _ (Or.inl (by simp only [UInt64.reduceToNat]; omega))).trans (p1 k hk)
        · rw [show B + 0x8100 + k - B = 0x8100 + k by omega, ← Nat.add_assoc]; exact (h _ (Or.inl (by simp only [UInt64.reduceToNat]; omega))).trans (p2 k hk)
        · rw [show B + 0x9000 + k - B = 0x9000 + k by omega, ← Nat.add_assoc]; exact (c k hk).trans (by have := p (160 + k) (by omega); rw [← Nat.add_assoc] at this; exact this)
    have a4 := weak_both (E' := fun m => (EQ M B T R 4 m) ∧ (EG B m)) a3 (fun _ h k => ⟨h, k⟩) (fun m m' h k => ⟨eq_last (by omega) m m' h k.1, eg_last m m' h k.2⟩)
    exact after_mono (nxt_p (ce_ (weak_more (E' := ED M D B T R (0xFFFFFFFF : UInt64).toNat) (cell9 a4) (fun _ h => ⟨h.1, h.2, Or.inl rfl⟩) ed_last)) (by decide) (by decide) (fun _ => rfl) (fun _ => trivial)) fun t h => .search _ h.1 (Or.inr h.2)
/-- what the base says about the sectors of our disk goes to the input of the next round -/
theorem said_a {P : Mem → Prop} {a : UInt64} (ha : a.toNat % 4294967296 = 0x1300040 + 48 * d) (q6 : d < 600) (hP : Still P 20054560 16) (h : After o s (I (ED M D B T R d) NO D d P)) : After (cp x a (bLK x + 544) 16 o) s (I (ED M D B T R d) NO D d (fun m => (P m) ∧ (∀ (j : Nat), j < 16 → m (BLK + 544 + j) = M (0x1300040 + 48 * d + j)))) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_
  rw [ha, show (bLK x + 544).toNat % 4294967296 = 20054560 from rfl] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; omega), hP _ _ (fun j hj => g3 j (by omega)) p, fun j hj => ?_⟩
  exact (g4 j hj).trans (i.more.1.2.2.2.1 _ (by omega) (by omega))
theorem disk_stage {i : UInt64} (G : Good (ED M D B T R d) True NO D d s) : After (disk s.next i []) s (Stage M B T R D) := by
  have a : After [] s (I (ED M D B T R d) NO D d Any) := after_nil ⟨G.inv, trivial⟩
  have h9 : (g s.next 9).toNat = d := (cell G 9 (by decide)).trans G.inv.ours
  have h23 := cell G 23 (by decide)
  unfold disk; split
  · exact after_mono (nxt_p (ce_ a) (by decide) (by decide) (fun _ => rfl) (fun _ => trivial)) fun t h => .search _ h.1 (Or.inl h.2)
  split
  · exact halt_a a
  · rename_i q; have q6 : d < 600 := by rw [← h9]; exact Nat.lt_of_not_le fun l => q (UInt64.le_iff_toNat_le.2 l)
    have q' : d ≠ 4294967295 := by omega
    have b := (G.inv.more.2.2.resolve_left q').1; have k := pk_new (x := s.next) (a := bLK s.next + 528) (v := g s.next 23) (pk_ (pk_ a) : After (pk s.next (bLK s.next + 520) (g s.next 10 + 1) (pk s.next (bLK s.next + 512) 0 [])) s (I (ED M D B T R d) NO D d Any)) (by num_)
    rw [show (bLK s.next + 528).toNat % 4294967296 = BLK + 528 from rfl, h23.trans b] at k
    have st : ∀ a n, (a + n ≤ BLK + 528 ∨ BLK + 536 ≤ a) → Still (fun m => n8 m (BLK + 528) = behind (D (d % 4294967296) 0)) a n := fun a n c m m' h p => by dsimp only at p ⊢; rw [n8_same (m := m) fun j h1 h2 => h j (by omega)]; exact p
    have k2 := load_new (x := s.next) (a := g s.next 9) (b := 1) (c := (1 : UInt64) >>> 32) (d % 4294967296) 1 (by rw [h9]) rfl (pk_a (x := s.next) (a := bLK s.next + 536) (v := g s.next 10 + 1 - g s.next 23) k (by num_) (st _ _ (Or.inr (show BLK + 536 ≤ BLK + 536 by omega)))) (st _ _ (Or.inl (by omega)))
    have ha : (iNF s.next + 64 + 48 * g s.next 9).toNat % 4294967296 = 0x1300040 + 48 * d := by
      unfold iNF; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h9]; simp only [UInt64.reduceToNat]; omega
    have k3 := said_a (x := s.next) ha q6 (fun m m' h ⟨p1, p2⟩ => ⟨by rw [n8_same (m := m) fun i h1 h2 => h i (by unfold BLK at h1 h2; omega)]; exact p1, fun j hj => (h _ (by unfold BLK; omega)).trans (p2 j hj)⟩) k2
    refine after_mono (nxt_s (Z := True) k3 (fun m m' h ⟨⟨p1, p2⟩, p3⟩ => ⟨⟨?_, fun j hj => ?_⟩, fun j hj => ?_⟩) (by decide) (by decide) (fun _ _ _ _ _ => Or.inr ⟨rfl, show 0x1200028 ≤ BLK by decide, show BLK < 4294967296 by decide⟩) (fun _ => trivial)) fun t h => .limits d h.1 h.2.1 q6 h.2.2.1.2 h.2.2.1.1 h.2.2.2
    · rw [n8_same (m := m) fun j h1 h2 => h j (by simp only [UInt64.reduceToNat]; unfold BLK at h1; omega) (by unfold BLK at h1; omega)]; exact p1
    · rw [h _ (by simp only [UInt64.reduceToNat]; unfold BLK; omega) (by unfold BLK; omega)]; exact p2 j hj
    · rw [h _ (by simp only [UInt64.reduceToNat]; unfold BLK; omega) (by unfold BLK; omega)]; exact p3 j hj
theorem dev_stage (G : Good (ED M D B T R d) True NO D d s) : After (dev s.next []) s (Stage M B T R D) := by
  have c := cell G 11 (by decide)
  have a : After [] s (I (ED M D B T R d) NO D d (fun m => n8 m (CEL + 88) = (g s.next 11).toNat)) := after_nil ⟨G.inv, c.symm⟩
  have st : ∀ a n, (a + n ≤ CEL + 88 ∨ CEL + 96 ≤ a) → Still (fun m => n8 m (CEL + 88) = (g s.next 11).toNat) a n := fun a n c m m' h p => by dsimp only at p ⊢; rw [n8_same (m := m) fun j h1 h2 => h j (by omega)]; exact p
  unfold dev; split
  · have k := load_new (x := s.next) (a := g s.next 11) (b := 0) (c := 0) ((g s.next 11).toNat % 4294967296) 0 rfl rfl (ce_a (x := s.next) (i := 24) (v := l8 s.next 536) (ce_a (x := s.next) (i := 22) (v := l8 s.next 528) a (by num_) (st _ _ (Or.inr (show CEL + 96 ≤ CEL + 176 by omega)))) (by num_) (st _ _ (Or.inr (show CEL + 96 ≤ CEL + 192 by omega)))) (st _ _ (Or.inr (by decide)))
    refine after_mono (nxt_s (Z := True) k (fun m m' h ⟨p1, p2⟩ => ⟨?_, fun j hj => ?_⟩) (by decide) (by decide) (fun _ _ _ _ _ => Or.inr ⟨rfl, show 0x1200028 ≤ BLK by decide, show BLK < 4294967296 by decide⟩) (fun _ => trivial)) fun t h => .mark d h.1 h.2.1 (by rw [h.2.2.1]; exact h.2.2.2)
    · rw [n8_same (m := m) fun j h1 h2 => h j (by simp only [UInt64.reduceToNat]; unfold CEL at h1; omega) (by unfold CEL at h1; omega)]; exact p1
    · rw [h _ (by simp only [UInt64.reduceToNat]; unfold BLK; omega) (by unfold BLK; omega)]; exact p2 j hj
  · exact disk_stage G
theorem note_a (h : After o s (I E L D d Any)) : After (note x o) s (I E L D d Any) := by
  unfold note; split
  · exact say_a h
  · exact h
theorem l4_look (x : List UInt8) (p : UInt64) (h : p.toNat + 4 < 18446744073709551616) : (l4 x p).toNat = p32 x p.toNat := by
  have q : ∀ (k : UInt64), k.toNat < 4 → (p + k).toNat = p.toNat + k.toNat := by intro k hk; rw [UInt64.toNat_add]; omega
  have b : ∀ i, (x.getD i 0).toNat < 256 := fun i => UInt8.toNat_lt _
  unfold l4 rd; rw [q 1 (by decide), q 2 (by decide), q 3 (by decide)]
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; unfold p32
  have b0 := b p.toNat; have b1 := b (p.toNat + 1); have b2 := b (p.toNat + 2); have b3 := b (p.toNat + 3); omega
theorem p32_lt (b : List UInt8) (a : Nat) : p32 b a < 4294967296 := by
  have k : ∀ i, (b.getD i 0).toNat < 256 := fun i => UInt8.toNat_lt _
  unfold p32; have b0 := k a; have b1 := k (a + 1); have b2 := k (a + 2); have b3 := k (a + 3); omega
theorem p32_congr {x b : List UInt8} {p a : Nat} (h : ∀ i, i < 4 → look x (p + i) = look b (a + i)) : p32 x p = p32 b a := by
  unfold look at h; unfold p32; have h0 := h 0 (by omega); rw [Nat.add_zero, Nat.add_zero] at h0; rw [h0, h 1 (by omega), h 2 (by omega), h 3 (by omega)]
theorem mark_stage (G : Good (ED M D B T R d) True NO D d s) (hf : n8 s.mem (CEL + 32) = 14) (hb : ∀ j, j < 512 → s.mem (BLK + j) = look (D (n8 s.mem (CEL + 88) % 4294967296) 0) j) : After (mark s.next []) s (Stage M B T R D) := by
  have a : After [] s (I (ED M D B T R d) NO D d Any) := after_nil ⟨G.inv, trivial⟩
  have c := cell G 11 (by decide); rw [show CEL + 8 * (11 : UInt64).toNat = CEL + 88 from rfl] at c; rw [← c] at hb
  have sh : ∀ j, j < 512 → look s.next (512 + j) = look (D ((g s.next 11).toNat % 4294967296) 0) j := by
    intro j hj; rw [G.shown j (by unfold shows; rw [hf]; simp; omega), ← hb j hj]; unfold shows; rw [hf]; simp
  generalize he : D ((g s.next 11).toNat % 4294967296) 0 = b at sh
  have p : ∀ (q : UInt64) (a : Nat), a ≤ 508 → q.toNat = 512 + a → (l4 s.next q).toNat = p32 b a := by
    intro q a ha hq; rw [l4_look _ _ (by omega), hq]; exact p32_congr fun i hi => by rw [Nat.add_assoc]; exact sh _ (by omega)
  unfold mark; dsimp only; split
  · rename_i e; simp only [Bool.and_eq_true, beq_iff_eq] at e; obtain ⟨e1, e2⟩ := e
    split
    · exact halt_a a
    · rename_i q; simp only [Bool.or_eq_true, not_or, decide_eq_true_eq] at q; have q2 : ¬ (l4 s.next 966).toNat < (2 : UInt64).toNat := fun h => q.1.2 (UInt64.lt_iff_toNat_lt.2 h); simp only [UInt64.reduceToNat] at q2; rw [p 966 454 (by omega) rfl] at q2
      have o : Ours b := by
        refine ⟨?_, ?_, by omega⟩
        · have := congrArg UInt64.toNat e1; rw [l8_look _ _ (by decide)] at this; exact (n8_congr fun i hi => by rw [Nat.zero_add]; exact (sh i (by omega)).symm).trans this
        · have := congrArg UInt64.toNat e2; rw [p 520 8 (by omega) rfl] at this; exact this
      have sum : (l4 s.next 966 + l4 s.next 970).toNat = behind b := by
        have l1 := p32_lt b 454; have l2 := p32_lt b 458; rw [UInt64.toNat_add, p 966 454 (by omega) rfl, p 970 458 (by omega) rfl]; unfold behind; omega
      generalize l4 s.next 966 + l4 s.next 970 = v at sum ⊢
      have k : After (ce s.next 11 (g s.next 11 + 1) (ce s.next 9 (g s.next 11) (ce s.next 10 (g s.next 22) (ce s.next 25 (g s.next 24) [])))) s (I (fun m => (EQ M B T R 4 m) ∧ (EG B m)) NO D (g s.next 11).toNat Any) := ce_ (cell9 (ce_ (ce_ (weak_more a (fun _ h => ⟨h.1, h.2.1⟩) (fun m m' h k => ⟨eq_last (by omega) m m' h k.1, eg_last m m' h k.2⟩)))))
      have k2 : After (ce s.next 23 v (ce s.next 11 (g s.next 11 + 1) (ce s.next 9 (g s.next 11) (ce s.next 10 (g s.next 22) (ce s.next 25 (g s.next 24) []))))) s (I (ED M D B T R (g s.next 11).toNat) NO D (g s.next 11).toNat Any) := by
        refine after_rcd k fun t u ⟨i, _⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
        refine ⟨inv_new i g1 (fun j k k' => g3 j (by unfold Kept Extra at k; unfold Extra at k'; omega)) ⟨?_, ?_, Or.inr ?_⟩ ed_last, trivial⟩
        · obtain ⟨⟨a, b, c, e4, u4⟩, _⟩ := i.more; refine ⟨?_, ?_, fun j k hj hk => ?_, fun i h1 h2 => (g3 i (by omega)).trans (e4 i h1 h2), (n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)).trans u4⟩
          · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact a
          · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact b
          · rw [g3 _ (by unfold TAB; omega)]; exact c j k hj hk
        · exact eg_same (fun i hi => g3 i (by omega)) i.more.2
        · rw [he]; exact ⟨(n8_poke (fun j hj => (g4 j hj).trans (value v j hj)) v.toNat_lt).trans sum, o⟩
      exact after_mono (nxt_p k2 (by decide) (by decide) (fun _ => rfl) (fun _ => trivial)) fun t h => .search _ h.1 (Or.inr h.2)
  · exact disk_stage G
/-- the cells 26 and 27 get what the base said about our disk -/
theorem sectors_a {l z : UInt64} (hl : l.toNat = lowOf M d) (hz : z.toNat = perOf M d) (hP : Still P 0x12000D0 16) (h : After [] s (I (ED M D B T R d) NO D d P)) : After (ce x 26 l (ce x 27 z [])) s (I (EP M D B T R d) NO D d P) := by
  have k : After (ce x 27 z []) s (I (ED M D B T R d) NO D d (fun m => (P m) ∧ (n8 m (CEL + 216) = perOf M d))) := by
    refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
    refine ⟨inv_new i g1 (fun j k k' => g3 j (by unfold Extra at k'; omega)) (ed_same (fun j hj => g3 j (by omega)) i.more) ed_last, hP _ _ (fun j hj => g3 j (by omega)) p, ?_⟩
    rw [← hz]; exact n8_poke (fun i hi => (g4 i hi).trans (value z i hi)) z.toNat_lt
  refine after_rcd k fun t u ⟨i, p, e⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨inv_new i g1 (fun j k k' => g3 j (by unfold Extra at k'; omega)) ⟨ed_same (fun j hj => g3 j (by omega)) i.more, ?_, ?_⟩ ep_last, hP _ _ (fun j hj => g3 j (by omega)) p⟩
  · rw [← hl]; exact n8_poke (fun i hi => (g4 i hi).trans (value l i hi)) l.toNat_lt
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact e
/-- the limits as they stand on the disk come into force; nothing to write lies before the end of partition 1 -/
theorem limits_stage (G : Good (ED M D B T R d) True NO D d s) (hf : n8 s.mem (CEL + 32) = 18) (q6 : d < 600) (hb : ∀ j, j < 512 → s.mem (BLK + j) = look (D (d % 4294967296) 1) j) (h5 : n8 s.mem (BLK + 528) = behind (D (d % 4294967296) 0)) (h6 : ∀ (j : Nat), j < 16 → s.mem (BLK + 544 + j) = M (0x1300040 + 48 * d + j)) : After (limits s.next []) s (fun t => (Stage M B T R D t) ∧ (n8 t.mem (CEL + 72) = d)) := by
  have sh : ∀ j, j < 560 → look s.next (512 + j) = s.mem (BLK + j) := by intro j hj; rw [G.shown j (by unfold shows; rw [hf]; simp; omega)]; unfold shows; rw [hf]; simp
  have a : After [] s (I (ED M D B T R d) NO D d (fun m => ∀ j, j < 560 → m (BLK + j) = look s.next (512 + j))) := after_nil ⟨G.inv, fun j hj => (sh j hj).symm⟩
  have hd : d ≠ 4294967295 := by omega
  have b5 : ∀ (j : Nat), j < 16 → look s.next (1056 + j) = M (0x1300040 + 48 * d + j) := by intro j hj; rw [show 1056 + j = 512 + (544 + j) by omega, sh _ (by omega), ← Nat.add_assoc]; exact h6 j hj
  have w0 : (l8 s.next 1056).toNat = n8 M (0x1300040 + 48 * d) := by rw [l8_look _ _ (by decide)]; exact n8_congr fun i hi => b5 i (by omega)
  have w2 : (l4 s.next 1064).toNat = q32 M (0x1300048 + 48 * d) := by
    rw [l4_look _ _ (by decide)]; unfold p32 q32; have := b5 8 (by omega); have := b5 9 (by omega); have := b5 10 (by omega); have := b5 11 (by omega)
    unfold look at *; simp only [UInt64.reduceToNat] at *; rw [show 0x1300048 + 48 * d = 0x1300040 + 48 * d + 8 by omega]; simp only [Nat.reduceAdd, Nat.add_assoc] at *; simp only [*]
  have w1 : (if l4 s.next 1064 == 0 then 0 else l8 s.next 1056 % l4 s.next 1064).toNat = lowOf M d := by
    unfold lowOf; rw [← w2, ← w0]; split
    · rename_i c; have c' := congrArg UInt64.toNat (beq_iff_eq.1 c); simp only [UInt64.reduceToNat] at c'; rw [if_pos c']; rfl
    · rename_i c; have c' : ¬ (l4 s.next 1064).toNat = 0 := fun h => c (beq_iff_eq.2 (UInt64.toNat_inj.1 h)); rw [if_neg c', UInt64.toNat_mod]
  have w3 : (if l4 s.next 1064 < 8 then 8 else l4 s.next 1064).toNat = perOf M d := by
    unfold perOf; rw [← w2]; split
    · rename_i c; have c' := UInt64.lt_iff_toNat_lt.1 c; simp only [UInt64.reduceToNat] at c'; rw [if_pos c']; rfl
    · rename_i c; have c' : ¬ (l4 s.next 1064).toNat < 8 := fun h => c (UInt64.lt_iff_toNat_lt.2 h); rw [if_neg c']
  unfold limits; dsimp only; generalize (if l4 s.next 1064 == 0 then 0 else l8 s.next 1056 % l4 s.next 1064) = lo at w1 ⊢; generalize (if l4 s.next 1064 < 8 then 8 else l4 s.next 1064) = per at w3 ⊢; split
  · rename_i e; simp only [Bool.and_eq_true] at e; have m1 := beq_iff_eq.1 e.1.1.1.1.1; have m2 := beq_iff_eq.1 e.1.1.1.1.2; have e1 := e.1.1.1.2; have e2 := e.1.1.2; have e3 := beq_iff_eq.1 e.2; clear e
    have n1 := UInt64.le_iff_toNat_le.1 (of_decide_eq_true e1); have n2 := UInt64.le_iff_toNat_le.1 (of_decide_eq_true e2); simp only [UInt64.reduceToNat] at n1 n2
    obtain ⟨t1, t2⟩ := table_look s.next 528 536 544 672 rfl rfl rfl (by decide) n1 n2
    have t3 := (table_congr (m := look s.next) (m' := look (D (d % 4294967296) 1)) (a := 528) (a' := 16) (fun i hi => by rw [show 528 + i = 512 + (16 + i) by omega, sh _ (by omega), hb _ (by omega)]) t2).1
    have a' := sectors_a (x := s.next) (P := fun m => ∀ j, j < 560 → m (BLK + j) = look s.next (512 + j)) w1 w3 (fun m m' h p j hj => (h _ (by unfold BLK; omega)).trans (p j hj)) a
    have k : After (cp s.next (bLK s.next + 16) (lIM s.next) 272 (ce s.next 26 lo (ce s.next 27 per []))) s (I (EL M D B T R d) (table (look s.next) 528) D d Any) := by
      refine after_rcd a' fun t u ⟨i, p⟩ g => ?_
      rw [show (bLK s.next + 16).toNat % 4294967296 = BLK + 16 from rfl, show (lIM s.next).toNat % 4294967296 = LIM from rfl] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
      have c : ∀ j, j < 272 → u.mem (LIM + j) = look s.next (528 + j) := by
        intro j hj; have q := p (16 + j) (by omega); rw [show 512 + (16 + j) = 528 + j by omega, ← Nat.add_assoc] at q; exact (g4 j hj).trans q
      have more := ep_last _ _ (fun j k => g3 j (by unfold LIM; unfold Extra at k; omega)) i.more
      have b1 : ∀ (j : Nat), j < 272 → look s.next (528 + j) = look (D (d % 4294967296) 1) (16 + j) := fun j hj => by rw [show 528 + j = 512 + (16 + j) by omega, sh _ (by omega), hb _ (by omega)]
      have k1 : n8 (look (D (d % 4294967296) 1)) 0 = 0x20584F42444E4153 := by
        have e := congrArg UInt64.toNat m1; rw [l8_look _ _ (by decide)] at e; refine Eq.trans (n8_congr fun j hj => ?_) e
        rw [show (512 : UInt64).toNat + j = 512 + j from rfl, sh _ (by omega), hb _ (by omega), Nat.zero_add]
      have k2 : n8 (look (D (d % 4294967296) 1)) 8 = 0x5354494D494C := by
        have e := congrArg UInt64.toNat m2; rw [l8_look _ _ (by decide)] at e; refine Eq.trans (n8_congr fun j hj => ?_) e
        rw [show (520 : UInt64).toNat + j = 512 + (8 + j) by show 520 + j = _; omega, sh _ (by omega), hb _ (by omega)]
      refine ⟨⟨from_input c t2, fun j hj => ?_, ?_, ?_, ?_, ⟨more.1, more.2.1, more.2.2, k1, k2, fun j hj => (c j hj).trans (b1 j hj)⟩, el_last, fun e b _ => by rw [g1]; exact i.disk e b (Or.inr (no_may b))⟩, trivial⟩
      · obtain ⟨f, w⟩ := i.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold LIM; unfold ROW PRC at h1 h2; omega)) f; refine ⟨g, ?_⟩; rw [e]
        exact ⟨fun q hq => by obtain ⟨_, m, _⟩ := w.1 q hq; simp at m, fun q hq => by obtain ⟨_, m, _⟩ := w.2 q hq; simp at m⟩
      · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold LIM; unfold CEL at h1 h2; omega)]; exact i.who
      · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold LIM; unfold CEL at h1 h2; omega)]; exact i.long
      · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold LIM; unfold CEL at h1 h2; omega)]; exact i.ours
    split
    rotate_left
    · exact halt_a (say_a (any a))
    rename_i wh
    refine after_mono (prompt_a (Z := False) (P := Any) (note_a (say_a k))) fun t h => ⟨.runs d _ h (G.inv.more.2.2.resolve_left hd).2 t3 (fun b hb => ?_) ?_ q6, h.inv.ours⟩
    rotate_left
    · have w := whole_of 9 _ _ _ _ _ (by omega) (beq_iff_eq.1 wh); rw [w1, w3] at w; have e : (table (look s.next) 528).write = _ := (congrArg Rights.write t1).symm; rw [e]; exact w
    replace hb : Sandbox.may (Rights.mk (spaces (l8 s.next 528).toNat s.next 544) (spaces (l8 s.next 536).toNat s.next 672) false false false).write b := by rw [t1]; exact hb
    have w := (part_iff 9 s.next 1040 1 672 (l8 s.next 536) (by decide) (by omega)).1 e3
    obtain ⟨z, hz, z1, z2⟩ := Sandbox.may_part _ _ _ w hb
    simp only [show (1 : UInt64).toNat = 1 from rfl, spaces, List.mem_singleton] at hz; subst hz
    rw [← h5]; refine Nat.le_trans (Nat.le_of_eq ?_) z1; show _ = (l8 s.next 1040).toNat; rw [l8_look _ _ (by decide)]
    exact n8_congr fun i hi => by rw [show (1040 : UInt64).toNat + i = 512 + (528 + i) by simp only [UInt64.reduceToNat]; omega, sh _ (by omega), Nat.add_assoc]
  · exact halt_a (say_a (any a))
/-! ## One round, and any number of them -/
theorem ite_e {a b : List UInt8} {c : Prop} [Decidable c] {Q : List UInt8 → Prop} (h : c → Q a) (k : Q b) : Q (if c then a else b) := by
  split
  · rename_i e; exact h e
  · exact k
/-- what `sys` sees at 704, when a process has asked: its table, within the limits -/
theorem row_of (G : Good E Z L D d s) (h14 : (g s.next 14).toNat ≤ 3) : (n8 s.mem (CEL + 32) = 8 ∨ n8 s.mem (CEL + 32) = 12 ∨ n8 s.mem (CEL + 32) = 10) → (((l8 s.next 704).toNat ≤ 8) ∧ ((l8 s.next 712).toNat ≤ 8)) ∧ ((rights' s.next).within L) := by
  have c14 : (g s.next 14).toNat = n8 s.mem (CEL + 112) := cell G 14 (by decide)
  intro f; have sh : ∀ j, j < 272 → look s.next (704 + j) = s.mem (ROW (g s.next 14).toNat + j) := by
    intro j hj; have := G.shown (192 + j) (by unfold shows; rcases f with f | f | f <;> rw [f] <;> simp <;> omega)
    rw [show 704 + j = 512 + (192 + j) by omega, this, c14]; congr 1; unfold ROW shows; rcases f with f | f | f <;> rw [f] <;> simp <;> omega
  obtain ⟨r1, r2⟩ := G.inv.rows _ (show (g s.next 14).toNat < 4 by omega); obtain ⟨e, f'⟩ := from_input (m := look s.next) (x := s.next) (a := 704) (b := 704) (fun _ _ => rfl) ((table_congr (fun i hi => (sh i hi).symm) r1).2)
  have q1 := l8_look s.next 704 (by decide); have q2 := l8_look s.next 712 (by decide); have n1 : (l8 s.next 704).toNat ≤ 8 := by rw [q1]; exact f'.1
  have n2 : (l8 s.next 712).toNat ≤ 8 := by rw [q2]; exact f'.2
  refine ⟨⟨n1, n2⟩, ?_⟩; have t := (table_look s.next 704 712 720 848 rfl rfl rfl (by decide) n1 n2).1; have := (table_congr (fun i hi => (sh i hi).symm) r1).1; exact spaces_within (t.symm ▸ (this ▸ r2 : (table (look s.next) 704).within L))
/-- while commands run: everything stays -/
theorem run_stage (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (G : Good E False L D d s) : After (m s.next) s (Good E False L D d) := by
  have c14 : (g s.next 14).toNat = n8 s.mem (CEL + 112) := cell G 14 (by decide)
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have h14 : (g s.next 14).toNat ≤ 3 := by rw [c14]; exact G.inv.who
  have h1 : (g s.next 1).toNat ≤ 16777216 := by rw [cell G 1 (by decide)]; exact G.inv.long
  have h9 : (g s.next 9).toNat = d := by rw [cell G 9 (by decide)]; exact G.inv.ours
  have w : After [] s (I E L D d (who (g s.next 14))) := after_nil ⟨G.inv, c14.symm⟩
  have a : After [] s (I E L D d Any) := any w
  have ph : ∀ f : UInt64, (g s.next 4 == f) = true → n8 s.mem (CEL + 32) = f.toNat := by intro f e; rw [← c4, beq_iff_eq.1 e]
  have row := row_of G h14
  let F : List UInt8 → Prop := fun o => After o s (Good E False L D d)
  have none' : ∀ f : UInt64, (g s.next 4 == f) = true → starting f.toNat → False := fun f e h => G.early (by rw [ph f e]; exact h)
  show F (m s.next); delta m; extract_lets f0
  refine ite_e (Q := F) ?_ ?_
  · intro e; obtain ⟨_, r⟩ := row (Or.inl (ph _ e)); exact (left_a hE h14 h9 r w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (resume_a hE h14 w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; obtain ⟨_, r⟩ := row (Or.inr (Or.inl (ph _ e))); split
    · exact (quit_a w)
    split
    · exact (waits_a hE h14 w)
    · exact (asks_a hE h14 h9 r (take_w w))
  refine ite_e (Q := F) ?_ ?_
  · intro e; have f := ph _ e; obtain ⟨n, r⟩ := row (Or.inr (Or.inr f)); refine (child_a hE h14 n r (after_nil ⟨G.inv, c14.symm, fun j hj => ?_⟩))
    have := G.shown (504 + j) (by unfold shows; rw [f]; simp; omega); rw [show 1016 + j = 512 + (504 + j) by omega, this, c14]; congr 1; unfold shows; rw [f]; simp; omega
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (key_a w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (line_a w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (again_a a)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (fat_a h1 w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (more_a w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (program_a hE w)
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (none' _ e (by unfold starting; decide)).elim
  refine ite_e (Q := F) ?_ ?_
  · intro e; have f := ph _ e
    have sh : ∀ j, j < 544 → look s.next (512 + j) = s.mem (NEW + j) := by intro j hj; rw [G.shown j (by unfold shows; rw [f]; simp; omega)]; unfold shows; rw [f]; simp
    have tl : ∀ i, i < 272 → s.mem (LIM + i) = look s.next (784 + i) := by intro i hi; rw [show 784 + i = 512 + (272 + i) by omega, sh _ (by omega)]; congr 1; unfold LIM NEW; omega
    obtain ⟨t1, t2⟩ := table_congr tl G.inv.limit.2
    have n1 : (l8 s.next 784).toNat ≤ 8 := by rw [l8_look s.next 784 (by decide)]; exact t2.1
    have n2 : (l8 s.next 792).toNat ≤ 8 := by rw [l8_look s.next 792 (by decide)]; exact t2.2
    refine (grant_a ⟨n1, n2⟩ ?_ (after_nil ⟨G.inv, fun j hj => (sh j (by omega)).symm⟩))
    unfold limit; rw [(table_look s.next 784 792 800 928 rfl rfl rfl (by decide) n1 n2).1]; exact t1.symm.trans G.inv.limit.1
  refine ite_e (Q := F) ?_ ?_
  · intro e; exact (settled_a w)
  · exact halt_a a
theorem m_0 {x : List UInt8} (h : (g x 4).toNat = ((0 : UInt64)).toNat) : m x = nxt x 15 0 0 (cp x (iNF x) (cEL x + 40) 32 []) := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((0 : UInt64) == 8) = true by decide), if_neg (show ¬ ((0 : UInt64) == 11) = true by decide), if_neg (show ¬ ((0 : UInt64) == 12) = true by decide), if_neg (show ¬ ((0 : UInt64) == 10) = true by decide), if_neg (show ¬ ((0 : UInt64) == 3) = true by decide), if_neg (show ¬ ((0 : UInt64) == 4) = true by decide), if_neg (show ¬ ((0 : UInt64) == 6) = true by decide), if_neg (show ¬ ((0 : UInt64) == 5) = true by decide), if_neg (show ¬ ((0 : UInt64) == 7) = true by decide), if_neg (show ¬ ((0 : UInt64) == 9) = true by decide), if_pos (show ((0 : UInt64) == 0) = true by decide)]
theorem m_15 {x : List UInt8} (h : (g x 4).toNat = ((15 : UInt64)).toNat) : m x = tables x 0 [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((15 : UInt64) == 8) = true by decide), if_neg (show ¬ ((15 : UInt64) == 11) = true by decide), if_neg (show ¬ ((15 : UInt64) == 12) = true by decide), if_neg (show ¬ ((15 : UInt64) == 10) = true by decide), if_neg (show ¬ ((15 : UInt64) == 3) = true by decide), if_neg (show ¬ ((15 : UInt64) == 4) = true by decide), if_neg (show ¬ ((15 : UInt64) == 6) = true by decide), if_neg (show ¬ ((15 : UInt64) == 5) = true by decide), if_neg (show ¬ ((15 : UInt64) == 7) = true by decide), if_neg (show ¬ ((15 : UInt64) == 9) = true by decide), if_neg (show ¬ ((15 : UInt64) == 0) = true by decide), if_pos (show ((15 : UInt64) == 15) = true by decide)]
theorem m_1 {x : List UInt8} (h : (g x 4).toNat = ((1 : UInt64)).toNat) : m x = made x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((1 : UInt64) == 8) = true by decide), if_neg (show ¬ ((1 : UInt64) == 11) = true by decide), if_neg (show ¬ ((1 : UInt64) == 12) = true by decide), if_neg (show ¬ ((1 : UInt64) == 10) = true by decide), if_neg (show ¬ ((1 : UInt64) == 3) = true by decide), if_neg (show ¬ ((1 : UInt64) == 4) = true by decide), if_neg (show ¬ ((1 : UInt64) == 6) = true by decide), if_neg (show ¬ ((1 : UInt64) == 5) = true by decide), if_neg (show ¬ ((1 : UInt64) == 7) = true by decide), if_neg (show ¬ ((1 : UInt64) == 9) = true by decide), if_neg (show ¬ ((1 : UInt64) == 0) = true by decide), if_neg (show ¬ ((1 : UInt64) == 15) = true by decide), if_pos (show ((1 : UInt64) == 1) = true by decide)]
theorem m_2 {x : List UInt8} (h : (g x 4).toNat = ((2 : UInt64)).toNat) : m x = gates x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((2 : UInt64) == 8) = true by decide), if_neg (show ¬ ((2 : UInt64) == 11) = true by decide), if_neg (show ¬ ((2 : UInt64) == 12) = true by decide), if_neg (show ¬ ((2 : UInt64) == 10) = true by decide), if_neg (show ¬ ((2 : UInt64) == 3) = true by decide), if_neg (show ¬ ((2 : UInt64) == 4) = true by decide), if_neg (show ¬ ((2 : UInt64) == 6) = true by decide), if_neg (show ¬ ((2 : UInt64) == 5) = true by decide), if_neg (show ¬ ((2 : UInt64) == 7) = true by decide), if_neg (show ¬ ((2 : UInt64) == 9) = true by decide), if_neg (show ¬ ((2 : UInt64) == 0) = true by decide), if_neg (show ¬ ((2 : UInt64) == 15) = true by decide), if_neg (show ¬ ((2 : UInt64) == 1) = true by decide), if_pos (show ((2 : UInt64) == 2) = true by decide)]
theorem m_13 {x : List UInt8} (h : (g x 4).toNat = ((13 : UInt64)).toNat) : m x = dev x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((13 : UInt64) == 8) = true by decide), if_neg (show ¬ ((13 : UInt64) == 11) = true by decide), if_neg (show ¬ ((13 : UInt64) == 12) = true by decide), if_neg (show ¬ ((13 : UInt64) == 10) = true by decide), if_neg (show ¬ ((13 : UInt64) == 3) = true by decide), if_neg (show ¬ ((13 : UInt64) == 4) = true by decide), if_neg (show ¬ ((13 : UInt64) == 6) = true by decide), if_neg (show ¬ ((13 : UInt64) == 5) = true by decide), if_neg (show ¬ ((13 : UInt64) == 7) = true by decide), if_neg (show ¬ ((13 : UInt64) == 9) = true by decide), if_neg (show ¬ ((13 : UInt64) == 0) = true by decide), if_neg (show ¬ ((13 : UInt64) == 15) = true by decide), if_neg (show ¬ ((13 : UInt64) == 1) = true by decide), if_neg (show ¬ ((13 : UInt64) == 2) = true by decide), if_pos (show ((13 : UInt64) == 13) = true by decide)]
theorem m_14 {x : List UInt8} (h : (g x 4).toNat = ((14 : UInt64)).toNat) : m x = mark x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((14 : UInt64) == 8) = true by decide), if_neg (show ¬ ((14 : UInt64) == 11) = true by decide), if_neg (show ¬ ((14 : UInt64) == 12) = true by decide), if_neg (show ¬ ((14 : UInt64) == 10) = true by decide), if_neg (show ¬ ((14 : UInt64) == 3) = true by decide), if_neg (show ¬ ((14 : UInt64) == 4) = true by decide), if_neg (show ¬ ((14 : UInt64) == 6) = true by decide), if_neg (show ¬ ((14 : UInt64) == 5) = true by decide), if_neg (show ¬ ((14 : UInt64) == 7) = true by decide), if_neg (show ¬ ((14 : UInt64) == 9) = true by decide), if_neg (show ¬ ((14 : UInt64) == 0) = true by decide), if_neg (show ¬ ((14 : UInt64) == 15) = true by decide), if_neg (show ¬ ((14 : UInt64) == 1) = true by decide), if_neg (show ¬ ((14 : UInt64) == 2) = true by decide), if_neg (show ¬ ((14 : UInt64) == 13) = true by decide), if_pos (show ((14 : UInt64) == 14) = true by decide)]
theorem m_16 {x : List UInt8} (h : (g x 4).toNat = ((16 : UInt64)).toNat) : m x = disk x (g x 11) [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((16 : UInt64) == 8) = true by decide), if_neg (show ¬ ((16 : UInt64) == 11) = true by decide), if_neg (show ¬ ((16 : UInt64) == 12) = true by decide), if_neg (show ¬ ((16 : UInt64) == 10) = true by decide), if_neg (show ¬ ((16 : UInt64) == 3) = true by decide), if_neg (show ¬ ((16 : UInt64) == 4) = true by decide), if_neg (show ¬ ((16 : UInt64) == 6) = true by decide), if_neg (show ¬ ((16 : UInt64) == 5) = true by decide), if_neg (show ¬ ((16 : UInt64) == 7) = true by decide), if_neg (show ¬ ((16 : UInt64) == 9) = true by decide), if_neg (show ¬ ((16 : UInt64) == 0) = true by decide), if_neg (show ¬ ((16 : UInt64) == 15) = true by decide), if_neg (show ¬ ((16 : UInt64) == 1) = true by decide), if_neg (show ¬ ((16 : UInt64) == 2) = true by decide), if_neg (show ¬ ((16 : UInt64) == 13) = true by decide), if_neg (show ¬ ((16 : UInt64) == 14) = true by decide), if_pos (show ((16 : UInt64) == 16) = true by decide)]
theorem m_18 {x : List UInt8} (h : (g x 4).toNat = ((18 : UInt64)).toNat) : m x = limits x [] := by unfold m; dsimp only; rw [UInt64.toNat_inj.1 h, if_neg (show ¬ ((18 : UInt64) == 8) = true by decide), if_neg (show ¬ ((18 : UInt64) == 11) = true by decide), if_neg (show ¬ ((18 : UInt64) == 12) = true by decide), if_neg (show ¬ ((18 : UInt64) == 10) = true by decide), if_neg (show ¬ ((18 : UInt64) == 3) = true by decide), if_neg (show ¬ ((18 : UInt64) == 4) = true by decide), if_neg (show ¬ ((18 : UInt64) == 6) = true by decide), if_neg (show ¬ ((18 : UInt64) == 5) = true by decide), if_neg (show ¬ ((18 : UInt64) == 7) = true by decide), if_neg (show ¬ ((18 : UInt64) == 9) = true by decide), if_neg (show ¬ ((18 : UInt64) == 0) = true by decide), if_neg (show ¬ ((18 : UInt64) == 15) = true by decide), if_neg (show ¬ ((18 : UInt64) == 1) = true by decide), if_neg (show ¬ ((18 : UInt64) == 2) = true by decide), if_neg (show ¬ ((18 : UInt64) == 13) = true by decide), if_neg (show ¬ ((18 : UInt64) == 14) = true by decide), if_neg (show ¬ ((18 : UInt64) == 16) = true by decide), if_pos (show ((18 : UInt64) == 18) = true by decide)]
/-- what is known from the start on is what record 9 needs -/
theorem right_of {M : Mem} {B T R d : Nat} {D : Nat → Nat → List UInt8} (hB' : B + 0x200000 < 18446744073709551616) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) : ∀ (m : Mem), ED M D B T R d m → ∀ (j : Nat), j < 4 → Right m j := fun m ⟨⟨a, b, c, _⟩, k, _⟩ j hj => by
  unfold Right real Gated; rw [a, b, ← hR]; exact ⟨hr, (c j 0 hj (by omega)).1, fun k hk => (c j k hj hk).2, hB', k⟩
/-- **every round leads from a stage to a stage** -/
theorem onward (hB' : B + 0x200000 < 18446744073709551616) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) (h : Stage M B T R D s) : After (m s.next) s (Stage M B T R D) := by
  have c4 : ∀ {E Z L d}, Good E Z L D d s → (g s.next 4).toNat = n8 s.mem (CEL + 32) := fun G => cell G 4 (by decide)
  cases h with
  | begins G f hB hT hM => rw [m_0 ((c4 G).trans f)]; exact zero_stage G hB hT hM
  | first d G f =>
    rw [m_15 ((c4 G).trans f)]; exact after_mono (asked_all R B 0 ((cell G 7 (by decide)).trans G.inv.more.1) ((cell G 8 (by decide)).trans G.inv.more.2.1) hR hr (by decide) (after_nil ⟨G.inv, trivial⟩)) fun t h => .tables d 0 (by omega) h.1 h.2.1 h.2.2
  | tables d i hi G f k => rw [m_1 ((c4 G).trans f)]; exact made_stage hB' hR hr hi G k
  | gates d G f k => rw [m_2 ((c4 G).trans f)]; exact gates_stage G k
  | search d G f =>
    rcases f with f | f
    · rw [m_13 ((c4 G).trans f)]; exact dev_stage G
    · rw [m_16 ((c4 G).trans f)]; exact disk_stage G
  | mark d G f hb => rw [m_14 ((c4 G).trans f)]; exact mark_stage G f hb
  | limits d G f hd hb h5 h6 => rw [m_18 ((c4 G).trans f)]; exact after_mono (limits_stage G f hd hb h5 h6) fun t h => h.1
  | runs d L G o l b w q => exact after_mono (run_stage (fun m h => right_of hB' hR hr m h.1) G) fun t h => .runs d L h o l b w q
end
inductive Rounds : State → State → Prop where
  | none (s) : Rounds s s
  | more {s t u} : Rounds s t → Round t u → Rounds s u
/-- the real address of the memory of `sys`, as the base gives it -/
def Real (s : State) : Nat := n8 s.mem 0x1300018
/-- how the base starts `sys`: the cells and the tables of rights are zero, and so is the input; neither the memory nor BOSS goes over the end of the addresses -/
def Start (s : State) : Prop := (∀ (i : Nat), (0x1200000 ≤ i ∧ i < 0x1200200) ∨ ((Kept i) ∧ (¬ Extra i)) → s.mem i = 0) ∧ (∀ (i : Nat), look s.next i = 0) ∧ (Real s + 0x12000000 < 18446744073709551616) ∧ (n8 s.mem 0x1300010 + 0x200000 < 18446744073709551616)
theorem start_good {s : State} (h : Start s) : Good (fun _ => True) True NO s.disk 0 s := by
  obtain ⟨z, n, _⟩ := h
  have k : ∀ a, (∀ i, a ≤ i → i < a + 8 → s.mem i = 0) → n8 s.mem a = 0 := by
    intro a h; unfold n8; rw [h a (by omega) (by omega), h (a + 1) (by omega) (by omega), h (a + 2) (by omega) (by omega), h (a + 3) (by omega) (by omega), h (a + 4) (by omega) (by omega), h (a + 5) (by omega) (by omega), h (a + 6) (by omega) (by omega), h (a + 7) (by omega) (by omega)]; rfl
  have t : ∀ a, (∀ i, a ≤ i → i < a + 272 → s.mem i = 0) → (table s.mem a = NO) ∧ (Few s.mem a) := by
    intro a h; have e0 := k a fun i h1 h2 => h i h1 (by omega); have e8 := k (a + 8) fun i h1 h2 => h i (by omega) (by omega); unfold table Few; rw [e0, e8]; exact ⟨rfl, by omega, by omega⟩
  have c : ∀ j, j < 64 → n8 s.mem (CEL + 8 * j) = 0 := fun j hj => k _ fun i h1 h2 => z i (Or.inl (by unfold CEL at h1 h2; omega))
  have c4 : n8 s.mem (CEL + 32) = 0 := c 4 (by decide); have c14 : n8 s.mem (CEL + 112) = 0 := c 14 (by decide)
  refine ⟨⟨t _ fun i h1 h2 => z i (Or.inr ⟨by unfold Kept; unfold LIM at h1 h2; omega, by unfold Extra; unfold LIM at h1 h2; omega⟩), fun j hj => ?_, by omega, by have : n8 s.mem (CEL + 8) = 0 := c 1 (by decide); omega, c 9 (by decide), trivial, fun _ _ _ _ => trivial, fun _ _ _ => rfl⟩, fun i hi => by rw [n, z _ (Or.inl (by unfold CEL; omega))], ?_, fun _ => trivial⟩
  · obtain ⟨e, f⟩ := t (ROW j) fun i h1 h2 => z i (Or.inr ⟨row_kept hj h1 h2, by unfold Extra; unfold ROW PRC at h1 h2; omega⟩); refine ⟨f, ?_⟩; rw [e]; exact ⟨fun _ h => absurd h (by simp), fun _ h => absurd h (by simp)⟩
  · intro i hi; rw [c4, c14] at hi; simp [shows] at hi
theorem always {s t : State} (h : Rounds s t) (b : Start s) : Stage s.mem (n8 s.mem 0x1300010) (n8 s.mem 0x1300018) (Real s) s.disk t := by
  induction h with
  | none =>
    refine .begins (start_good b) ?_ rfl rfl (fun _ _ _ => rfl); have G := start_good b; have := b.1; unfold n8
    rw [this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega)), this _ (Or.inl (by unfold CEL; omega))]; rfl
  | more _ r ih => exact onward b.2.2.2 rfl b.2.2.1 ih _ r
/-- **the unit of time** (cell 6) is what the base has measured and left at the start, in every round but the first -/
theorem unit_kept {s t : State} (h : Rounds s t) (b : Start s) (n : n8 t.mem (CEL + 32) ≠ 0) : n8 t.mem (CEL + 48) = n8 s.mem 0x1300008 := by
  cases always h b with
  | begins _ z => exact absurd z n
  | first d G => exact G.inv.more.2.2.2.2
  | tables d i _ G => exact G.inv.more.2.2.2.2
  | gates d G => exact G.inv.more.2.2.2.2
  | search d G => exact G.inv.more.1.2.2.2.2
  | mark d G => exact G.inv.more.1.2.2.2.2
  | limits d G => exact G.inv.more.1.2.2.2.2
  | runs d L G => exact G.inv.more.1.1.2.2.2.2
/-- what may be written on a disk, as its own blocks 0 and 1 say: it is one of ours, the table of limits allows the block, and the block lies behind partition 1 -/
def Allowed (b0 b1 : List UInt8) (c : Nat) : Prop := (Ours b0) ∧ (Sandbox.may (table (look b1) 16).write c) ∧ (behind b0 ≤ c)
/-- **From the start on, after any number of rounds, whatever the programs, the keys and the processes do: block `c` of disk `e` is as it was at the start, or the disk itself allows to write it.** -/
theorem never {s t : State} (h : Rounds s t) (b : Start s) (e c : Nat) : (t.disk e c = s.disk e c) ∨ (Allowed (s.disk e 0) (s.disk e 1) c) := by
  cases always h b with
  | begins G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | first d G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | tables d i _ G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | gates d G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | search d G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | mark d G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | limits d G => exact Or.inl (G.inv.disk e c (Or.inr (no_may c)))
  | runs d L G o l w =>
    by_cases q : e = d % 4294967296 ∧ Sandbox.may L.write c
    · obtain ⟨q1, q2⟩ := q; subst q1; exact Or.inr ⟨o, by rw [← l]; exact q2, w c q2⟩
    · exact Or.inl (G.inv.disk e c (by by_cases r : e = d % 4294967296; exact Or.inr fun h => q ⟨r, h⟩; exact Or.inl r))
end Sys
