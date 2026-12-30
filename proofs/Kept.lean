-- SPDX-License-Identifier: GPL-2.0-only
import Rounds
/-! # Every round keeps the tables: function by function through sandbox/sys.lean -/
namespace Sys
open Sandbox (Space Rights)
/-- the `n` bytes from `a` on have nothing of the tables, nor of the cells 1, 7, 8, 9, 14 and 23 -/
def Clear (a n : Nat) : Prop := (a + n ≤ 0x1330400 ∨ 0x1330510 ≤ a) ∧ (a + n ≤ 0x1330C00 ∨ 0x1330D10 ≤ a) ∧ (a + n ≤ 0x1331400 ∨ 0x1331510 ≤ a) ∧ (a + n ≤ 0x1331C00 ∨ 0x1331D10 ≤ a) ∧ (a + n ≤ 0x1338110 ∨ 0x1338220 ≤ a) ∧ (a + n ≤ 0x1200008 ∨ 0x1200010 ≤ a) ∧ (a + n ≤ 0x1200048 ∨ 0x1200050 ≤ a) ∧ (a + n ≤ 0x1200070 ∨ 0x1200078 ≤ a) ∧ (a + n ≤ 0x1340000 ∨ 0x1350000 ≤ a) ∧ (a + n ≤ 0x1200038 ∨ 0x1200048 ≤ a) ∧ (a + n ≤ 0x12000B8 ∨ 0x12000C0 ≤ a)
/-- the places of the tables and of these cells -/
def Kept (i : Nat) : Prop := (0x1330400 ≤ i ∧ i < 0x1330510) ∨ (0x1330C00 ≤ i ∧ i < 0x1330D10) ∨ (0x1331400 ≤ i ∧ i < 0x1331510) ∨ (0x1331C00 ≤ i ∧ i < 0x1331D10) ∨ (0x1338110 ≤ i ∧ i < 0x1338220) ∨ (0x1200008 ≤ i ∧ i < 0x1200010) ∨ (0x1200048 ≤ i ∧ i < 0x1200050) ∨ (0x1200070 ≤ i ∧ i < 0x1200078) ∨ Extra i
theorem clear_kept {a n : Nat} (h : Clear a n) : ∀ i, Kept i → (i < a ∨ a + n ≤ i) := by intro i k; unfold Kept Extra at k; unfold Clear at h; omega
theorem row_kept {j i : Nat} (hj : j < 4) (h1 : ROW j ≤ i) (h2 : i < ROW j + 272) : Kept i := by unfold ROW PRC at h1 h2; unfold Kept; omega
abbrev who (i : UInt64) : Mem → Prop := fun m => n8 m (CEL + 112) = i.toNat
def Any : Mem → Prop := fun _ => True
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {Q : State → Prop}
theorem few_same {m m' : Mem} {a : Nat} (h : ∀ i, a ≤ i → i < a + 272 → m' i = m i) (f : Few m a) : (table m' a = table m a) ∧ (Few m' a) := by
  obtain ⟨e, g⟩ := table_congr (m := m) (m' := m') (a := a) (a' := a) (fun i hi => (h _ (by omega) (by omega)).symm) f; exact ⟨e.symm, g⟩
theorem n8_same {m m' : Mem} {a : Nat} (h : ∀ i, a ≤ i → i < a + 8 → m' i = m i) : n8 m' a = n8 m a := n8_congr fun i hi => h _ (by omega) (by omega)
theorem inv_of {t u : State} (h : Inv E L D d t) (hd : u.disk = t.disk) (hm : ∀ i, Kept i → u.mem i = t.mem i) : Inv E L D d u := by
  refine ⟨?_, fun j hj => ?_, ?_, ?_, ?_, h.last _ _ (fun i k => hm i (by unfold Kept; simp [k])) h.more, h.last, by rw [hd]; exact h.disk⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => hm i (by unfold Kept; unfold LIM at h1 h2; omega)) h.limit.2; exact ⟨e.trans h.limit.1, f⟩
  · obtain ⟨f, w⟩ := h.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => hm i (row_kept hj h1 h2)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => hm i (by unfold Kept; unfold CEL at h1 h2; omega)]; exact h.who
  · rw [n8_same (m := t.mem) fun i h1 h2 => hm i (by unfold Kept; unfold CEL at h1 h2; omega)]; exact h.long
  · rw [n8_same (m := t.mem) fun i h1 h2 => hm i (by unfold Kept; unfold CEL at h1 h2; omega)]; exact h.ours
/-- a fact about the memory that lasts if the `n` bytes from `a` on change -/
def Still (P : Mem → Prop) (a n : Nat) : Prop := ∀ m m' : Mem, (∀ i, (i < a ∨ a + n ≤ i) → m' i = m i) → P m → P m'
theorem still_any (a n : Nat) : Still Any a n := fun _ _ _ _ => trivial
theorem still_who {i : UInt64} {a n : Nat} (c : Clear a n) : Still (who i) a n := fun m m' h p => by
  unfold who at *; rw [n8_same (m := m) fun j h1 h2 => h j (clear_kept c j (by unfold Kept; unfold CEL at h1 h2; omega))]; exact p
def I (E : Mem → Prop) (L : Rights) (D : Nat → Nat → List UInt8) (d : Nat) (P : Mem → Prop) (s : State) : Prop := (Inv E L D d s) ∧ (P s.mem)
variable {P : Mem → Prop}
theorem weak {R : Mem → Prop} (h : After o s (I E L D d P)) (w : ∀ m, P m → R m) : After o s (I E L D d R) := fun t ht => ⟨(h t ht).1, w _ (h t ht).2⟩
theorem cp_a {a b n : UInt64} (h : After o s (I E L D d P)) (c : Clear (b.toNat % 4294967296) (n.toNat % 4294967296)) (q : Still P (b.toNat % 4294967296) (n.toNat % 4294967296)) : After (cp x a b n o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (clear_kept c i k), q _ _ g3 p⟩
theorem pk_a {a v : UInt64} (h : After o s (I E L D d P)) (c : Clear (a.toNat % 4294967296) 8) (q : Still P (a.toNat % 4294967296) 8) : After (pk x a v o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (clear_kept c i k), q _ _ g3 p⟩
theorem zer_a {a n : UInt64} (h : After o s (I E L D d P)) (c : Clear (a.toNat % 4294967296) (n.toNat % 4294967296)) (q : Still P (a.toNat % 4294967296) (n.toNat % 4294967296)) : After (zer x a n o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (clear_kept c i k), q _ _ g3 p⟩
theorem halt_a {R : State → Prop} (h : After o s Q) : After (halt x o) s R := after_rcd h fun t u _ g => by simp [Obey] at g
theorem r4_a {a b c : UInt64} (h : After o s (I E L D d P)) (q : Still P BLK 512) : After (rcd x 4 a b c o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3, _⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; unfold BLK; omega), q _ _ g3 p⟩
theorem r5_a {a b c : UInt64} (h : After o s (I E L D d P)) (q : Still P (CEL + 16) 8) : After (rcd x 5 a b c o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; unfold CEL; omega), q _ _ g3 p⟩
theorem r12_a {a b c : UInt64} (h : After o s (I E L D d P)) (q : Still P (CEL + 16) 8) : After (rcd x 12 a b c o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; unfold CEL; omega), q _ _ g3 p⟩
theorem r8_a {a b c : UInt64} (h : After o s Q) : After (rcd x 8 a b c o) s Q := after_rcd h fun t u i g => by simp [Obey] at g; rw [g]; exact i
theorem r10_a {a b c : UInt64} (h : After o s Q) : After (rcd x 10 a b c o) s Q := after_rcd h fun t u i g => by simp [Obey] at g; rw [g]; exact i
theorem r13_a {a b c : UInt64} (h : After o s Q) : After (rcd x 13 a b c o) s Q := after_rcd h fun t u i g => by simp [Obey] at g; rw [g]; exact i
theorem r14_a {a b c : UInt64} (h : After o s (I E L D d P)) (q : Still P (CEL + 24) 8) : After (rcd x 14 a b c o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g; exact ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; unfold CEL; omega), q _ _ g3 p⟩
/-- a block for a process; the disk may say that it did not work -/
theorem r15_a {a b c : UInt64} (h : After o s (I E L D d P)) (q : Still P BLK 512) (q' : Still P (CEL + 24) 8) : After (rcd x 15 a b c o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
  refine ⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; unfold BLK; omega) (by unfold Kept Extra at k; unfold CEL; omega), q' (fun j => if j < BLK ∨ BLK + 512 ≤ j then t.mem j else u.mem j) _ (fun j hj => ?_) (q t.mem _ (fun j hj => by rw [if_pos hj]) p)⟩
  split
  · rename_i r; exact g3 j r (by omega)
  · rfl
/-- a program runs: its output, and cell 1 -/
theorem run_a {k n : UInt64} (hk : k.toNat % 4294967296 ≠ 0) (h : After o s (I E L D d P)) (q : Still P 0x200000 0x1000010) : After (run x k n o) s (I E L D d P) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey, hk] at g; obtain ⟨g1, g2, ⟨out, hn, _, _, g3⟩, g4⟩ := g
  have z : ∀ i, (i < 0x200000 ∨ 0x1200000 ≤ i) → (i < CEL + 8 ∨ CEL + 16 ≤ i) → u.mem i = t.mem i := g4
  refine ⟨⟨?_, fun j hj => ?_, ?_, ?_, ?_, i.last _ _ (fun j k => z j (by unfold Extra at k; omega) (by unfold Extra at k; unfold CEL; omega)) i.more, i.last, by rw [g1]; exact i.disk⟩, q _ _ (fun j hj => z j (by omega) (by unfold CEL; omega)) p⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => z i (by unfold LIM at h1; omega) (by unfold LIM at h1; unfold CEL; omega)) i.limit.2; exact ⟨e.trans i.limit.1, f⟩
  · obtain ⟨f, w⟩ := i.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => z i (by unfold ROW PRC at h1; omega) (by unfold ROW PRC at h1; unfold CEL; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => z i (by unfold CEL at h1; omega) (by omega)]; exact i.who
  · rw [n8_poke g3 (by omega)]; exact hn
  · rw [n8_same (m := t.mem) fun i h1 h2 => z i (by unfold CEL at h1; omega) (by omega)]; exact i.ours
theorem value (v : UInt64) (i : Nat) (h : i < 8) : (((v.toNat % 4294967296 + 4294967296 * ((v >>> 32).toNat % 4294967296)) / 256 ^ i).toUInt8) = (v.toNat / 256 ^ i).toUInt8 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := v.toNat_lt; congr 2; omega
/-- cell 14: the process that runs -/
theorem who_a {v : UInt64} (hv : v.toNat ≤ 3) (h : After o s (I E L D d P)) : After (ce x 14 v o) s (I E L D d (who v)) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  have e : n8 u.mem (CEL + 112) = v.toNat := n8_poke (fun i hi => (g4 i hi).trans (value v i hi)) v.toNat_lt
  refine ⟨⟨?_, fun j hj => ?_, by omega, ?_, ?_, i.last _ _ (fun j k => g3 j (by unfold Extra at k; omega)) i.more, i.last, by rw [g1]; exact i.disk⟩, e⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold LIM at h1; omega)) i.limit.2; exact ⟨e.trans i.limit.1, f⟩
  · obtain ⟨f, w⟩ := i.rows j hj; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold ROW PRC at h1; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.long
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.ours
/-- a table comes to row `j`: 272 bytes that `P` knows -/
theorem row_a {a b : UInt64} (j : Nat) (hj : j < 4) (hb : b.toNat = ROW j) (h : After o s (I E L D d P)) (p : ∀ m, P m → (Few m (a.toNat % 4294967296)) ∧ ((table m (a.toNat % 4294967296)).within L)) : After (cp x a b 272 o) s (I E L D d Any) := by
  have hr : ROW j < 0x1332000 ∧ 0x1330400 ≤ ROW j := by unfold ROW PRC; omega
  refine after_rcd h fun t u ⟨i, q⟩ g => ?_; rw [hb, Nat.mod_eq_of_lt (a := ROW j) (by omega)] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g; obtain ⟨p1, p2⟩ := p _ q
  refine ⟨⟨?_, fun k hk => ?_, ?_, ?_, ?_, i.last _ _ (fun j k => g3 j (by unfold Extra at k; omega)) i.more, i.last, by rw [g1]; exact i.disk⟩, trivial⟩
  · obtain ⟨e, f⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold LIM at h1; omega)) i.limit.2; exact ⟨e.trans i.limit.1, f⟩
  · by_cases e : k = j
    · subst e; obtain ⟨e, f⟩ := table_congr (m := t.mem) (m' := u.mem) (a' := ROW k) (fun i hi => (g4 i hi).symm) p1; exact ⟨f, by rw [← e]; exact p2⟩
    · obtain ⟨f, w⟩ := i.rows k hk; obtain ⟨e, g⟩ := few_same (m' := u.mem) (fun i h1 h2 => g3 i (by unfold ROW PRC at *; omega)) f; exact ⟨g, by rw [e]; exact w⟩
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.who
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.long
  · rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1 h2; omega)]; exact i.ours
theorem slice_look (m : Mem) (n i : Nat) (h : i < n) : look (slice m 0 n) i = m i := by unfold look slice; simp [List.getD_eq_getElem?_getD, h]
/-- the end of a round: phase `f` comes next, and sees `n` bytes from `a` on -/
theorem nxt_s {f a n : UInt64} (h : After o s (I E L D d P)) (q : ∀ m m' : Mem, (∀ i, 512 + n.toNat ≤ i → (i < 0x1200020 ∨ 0x1200028 ≤ i) → m' i = m i) → P m → P m') (hf : f.toNat < 4294967296) (hn : n.toNat ≤ 16777216)
    (hs : ∀ i, i ≤ 3 → (∀ m, P m → n8 m (CEL + 112) = i → ((shows f.toNat i).2 = 0) ∨ ((shows f.toNat i = (a.toNat, n.toNat)) ∧ (0x1200028 ≤ a.toNat) ∧ (a.toNat < 4294967296)))) (he : starting f.toNat → Z) : After (nxt x f a n o) s (fun t => (Good E Z L D d t) ∧ (n8 t.mem (CEL + 32) = f.toNat) ∧ (P t.mem)) := by
  have h1 : After (ce x 4 f o) s (fun t => (I E L D d P t) ∧ (n8 t.mem (CEL + 32) = f.toNat)) := by
    refine after_rcd h fun t u ⟨i, p⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
    exact ⟨⟨inv_of i g1 fun i k => g3 i (by unfold Kept Extra at k; omega), q _ _ (fun i _ hi => g3 i (by omega)) p⟩, n8_poke (fun i hi => (g4 i hi).trans (value f i hi)) f.toNat_lt⟩
  have hn' : n.toNat % 4294967296 = n.toNat := by omega
  have h2 : After (cp x (cEL x) 0 512 (ce x 4 f o)) s (fun t => (I E L D d P t) ∧ (n8 t.mem (CEL + 32) = f.toNat) ∧ (∀ i, i < 512 → t.mem i = t.mem (CEL + i))) := by
    refine after_rcd h1 fun t u ⟨⟨i, p⟩, e⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
    have z : ∀ i, 512 ≤ i → u.mem i = t.mem i := fun i hi => g3 i (by omega)
    exact ⟨⟨inv_of i g1 fun i k => z i (by unfold Kept Extra at k; omega), q _ _ (fun i hi _ => z i (by omega)) p⟩, by rw [n8_same (m := t.mem) fun i h1 h2 => z i (by unfold CEL at h1; omega)]; exact e, fun i hi => by rw [g4 i hi, z _ (by unfold CEL; omega)]; rfl⟩
  have h3 : After (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o))) s (fun t => (I E L D d P t) ∧ (n8 t.mem (CEL + 32) = f.toNat) ∧ (∀ i, i < 512 → t.mem i = t.mem (CEL + i)) ∧ (0x1200028 ≤ a.toNat → a.toNat < 4294967296 → ∀ i, i < n.toNat → t.mem (512 + i) = t.mem (a.toNat + i))) := by
    refine after_rcd h2 fun t u ⟨⟨i, p⟩, e, c⟩ g => ?_; rw [hn'] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
    have z : ∀ i, (i < 512 ∨ 512 + n.toNat ≤ i) → u.mem i = t.mem i := fun i hi => g3 i (by omega)
    exact ⟨⟨inv_of i g1 fun i k => z i (by unfold Kept Extra at k; omega), q _ _ (fun i hi _ => z i (by omega)) p⟩, by rw [n8_same (m := t.mem) fun i h1 h2 => z i (by unfold CEL at h1; omega)]; exact e, fun i hi => by rw [z i (by omega), z _ (by unfold CEL; omega)]; exact c i hi,
      fun h1 h2 i hi => by rw [g4 i hi, z (a.toNat + i) (by omega), Nat.mod_eq_of_lt h2]⟩
  have e512 : (512 + n).toNat % 4294967296 = 512 + n.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  refine after_rcd h3 fun t u ⟨⟨i, p⟩, e, c, w⟩ g => ?_; rw [e512] at g; simp [Obey] at g; obtain ⟨g1, g2, g3⟩ := g
  refine ⟨⟨inv_of i g1 fun i _ => by rw [g2], fun j hj => by rw [g3, slice_look _ _ _ (by omega), g2]; exact c j hj, ?_, by rw [g2, e]; exact he⟩, by rw [g2]; exact e, by rw [g2]; exact p⟩
  rw [g2, e]; intro j hj; rcases hs _ i.who _ p rfl with r | ⟨r1, r2, r3⟩
  · omega
  · rw [r1] at hj ⊢; dsimp only at hj ⊢; rw [g3, slice_look _ _ _ (by omega)]; exact w r2 r3 j hj
theorem nxt_a {f a n : UInt64} (h : After o s (I E L D d P)) (q : ∀ m m' : Mem, (∀ i, (0x1200028 ≤ i) → m' i = m i) → P m → P m') (hf : f.toNat < 4294967296) (hn : n.toNat ≤ 16777216)
    (hs : ∀ i, i ≤ 3 → (∀ m, P m → n8 m (CEL + 112) = i → ((shows f.toNat i).2 = 0) ∨ ((shows f.toNat i = (a.toNat, n.toNat)) ∧ (0x1200028 ≤ a.toNat) ∧ (a.toNat < 4294967296)))) (he : starting f.toNat → Z) : After (nxt x f a n o) s (Good E Z L D d) :=
  fun t ht => (nxt_s h (fun m m' e => q m m' fun i hi => e i (by omega) (by omega)) hf hn hs he t ht).1
end
end Sys
