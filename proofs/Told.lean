-- SPDX-License-Identifier: GPL-2.0-only
import Unwritten
/-! # The question about the page tables of a process, and what `boxtables` answers -/
namespace Sys
open Sandbox (Space Rights)
/-- byte `k` of the tables of process `j`, to which `boxtables` said yes -/
def Byte (R B j k : Nat) (b : UInt8) : Prop := ((tb R B j).length = 16384) ∧ (b = (tb R B j).getD k 0)
/-- cells 7 and 8 tell where the memory is, cell 6 how long a unit of time is (the base has measured it: `M`), and the first `n` page tables are there; and what the base said about the disks is as it was at the start, `M`. `T` is the real address, too -/
def EQ (M : Mem) (B T R n : Nat) (m : Mem) : Prop := (n8 m (CEL + 56) = B) ∧ (n8 m (CEL + 64) = T) ∧ (∀ (j k : Nat), j < n → k < 16384 → Byte R B j k (m (TAB j + k))) ∧ (∀ (i : Nat), 0x1300000 ≤ i → i < 0x1308000 → m i = M i) ∧ (n8 m (CEL + 48) = n8 M 0x1300008)
/-- a number of 4 bytes -/
def p32 (b : List UInt8) (a : Nat) : Nat := (b.getD a 0).toNat + 256 * (b.getD (a + 1) 0).toNat + 65536 * (b.getD (a + 2) 0).toNat + 16777216 * (b.getD (a + 3) 0).toNat
/-- the first block behind partition 1, as block 0 says: its first block and its length -/
def behind (b : List UInt8) : Nat := p32 b 454 + p32 b 458
/-- a disk of ours: block 0 begins with `SANDBOX DISK`, and partition 1 does not begin at block 0 or 1 -/
def Ours (b : List UInt8) : Prop := (n8 (look b) 0 = 0x20584F42444E4153) ∧ (p32 b 8 = 0x4B534944) ∧ (2 ≤ p32 b 454)
/-- the disk that is block after block `D (d % 2^32)`; no disk yet: 4294967295 -/
def ED (M : Mem) (D : Nat → Nat → List UInt8) (B T R d : Nat) (m : Mem) : Prop := (EQ M B T R 4 m) ∧ (EG B m) ∧ ((d = 4294967295) ∨ ((n8 m (CEL + 184) = behind (D (d % 4294967296) 0)) ∧ (Ours (D (d % 4294967296) 0))))
/-- 4 bytes of the memory -/
def q32 (m : Mem) (a : Nat) : Nat := (m a).toNat + 256 * (m (a + 1)).toNat + 65536 * (m (a + 2)).toNat + 16777216 * (m (a + 3)).toNat
/-- what the base says about disk `d` (`M`: the memory at the start): the first block that begins a physical sector (less than such a sector has: for NVMe the firmware says 1 of 1); how many blocks such a sector has, at least 8, because some firmware says 0 or 1 where the disk has more -/
def lowOf (M : Mem) (d : Nat) : Nat := if q32 M (0x1300048 + 48 * d) = 0 then 0 else n8 M (0x1300040 + 48 * d) % q32 M (0x1300048 + 48 * d)
def perOf (M : Mem) (d : Nat) : Nat := if q32 M (0x1300048 + 48 * d) < 8 then 8 else q32 M (0x1300048 + 48 * d)
/-- the same in the cells 26 and 27, when the limits are in force -/
def EP (M : Mem) (D : Nat → Nat → List UInt8) (B T R d : Nat) (m : Mem) : Prop := (ED M D B T R d m) ∧ (n8 m (CEL + 208) = lowOf M d) ∧ (n8 m (CEL + 216) = perOf M d)
/-- a block 1 of ours, `b`, begins with `SANDBOX LIMITS`, and the 272 bytes behind that stand in the memory, too -/
def Copied (b : List UInt8) (m : Mem) : Prop := (n8 (look b) 0 = 0x20584F42444E4153) ∧ (n8 (look b) 8 = 0x5354494D494C) ∧ (∀ (i : Nat), i < 272 → m (LIM + i) = look b (16 + i))
/-- and the limits themselves -/
def EL (M : Mem) (D : Nat → Nat → List UInt8) (B T R d : Nat) (m : Mem) : Prop := (ED M D B T R d m) ∧ (n8 m (CEL + 208) = lowOf M d) ∧ (n8 m (CEL + 216) = perOf M d) ∧ (Copied (D (d % 4294967296) 1) m)
/-- what `boxgates` wrote stays where it is -/
theorem eg_same {B : Nat} {m m' : Mem} (h : ∀ (i : Nat), (0x20008000 ≤ i ∧ i < 0x2000A000) → m' i = m i) : EG B m → EG B m' := by
  intro ⟨a, b, c⟩; refine ⟨fun k hk => (h _ ?_).trans (a k hk), fun k hk => (h _ ?_).trans (b k hk), fun k hk => (h _ ?_).trans (c k hk)⟩ <;> unfold ways BOS <;> dsimp only <;> omega
theorem eg_last {B : Nat} : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → EG B m → EG B m' := fun _ _ h => eg_same fun i hi => h i (by unfold Extra; omega)
theorem eq_last {M : Mem} {B T R n : Nat} (hn : n ≤ 4) : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → EQ M B T R n m → EQ M B T R n m' := by
  intro m m' h ⟨a, b, c, e, u⟩; refine ⟨?_, ?_, fun j k hj hk => ?_, fun i h1 h2 => (h i (by unfold Extra; omega)).trans (e i h1 h2), (n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)).trans u⟩
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)]; exact a
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)]; exact b
  · rw [h _ (by unfold Extra TAB; omega)]; exact c j k hj hk
theorem ed_last {D : Nat → Nat → List UInt8} {M : Mem} {B T R d : Nat} : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → ED M D B T R d m → ED M D B T R d m' := by
  intro m m' h ⟨a, k, b⟩; refine ⟨eq_last (by omega) m m' h a, eg_last m m' h k, b.imp id fun e => ⟨?_, e.2⟩⟩; rw [n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)]; exact e.1
/-- the cells 26 and 27 are not among what `ED` speaks of -/
theorem ed_same {M : Mem} {D : Nat → Nat → List UInt8} {B T R d : Nat} {m m' : Mem} (h : ∀ (i : Nat), (i < 0x12000D0 ∨ 0x12000E0 ≤ i) → m' i = m i) : ED M D B T R d m → ED M D B T R d m' := by
  intro ⟨⟨a, b, c, e, u⟩, k, q⟩
  refine ⟨⟨?_, ?_, fun j k hj hk => by rw [h (TAB j + k) (by unfold TAB; omega)]; exact c j k hj hk, fun i h1 h2 => (h i (by omega)).trans (e i h1 h2), (n8_same (m := m) fun i h1 h2 => h i (by unfold CEL at h1 h2; omega)).trans u⟩, eg_same (fun i hi => h i (by omega)) k, q.imp id fun e => ⟨?_, e.2⟩⟩
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold CEL at h1 h2; omega)]; exact a
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold CEL at h1 h2; omega)]; exact b
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold CEL at h1 h2; omega)]; exact e.1
theorem ep_last {M : Mem} {D : Nat → Nat → List UInt8} {B T R d : Nat} : ∀ (m m' : Mem), (∀ (i : Nat), Extra i → m' i = m i) → EP M D B T R d m → EP M D B T R d m' := by
  intro m m' h ⟨a, b, c⟩; refine ⟨ed_last m m' h a, ?_, ?_⟩
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)]; exact b
  · rw [n8_same (m := m) fun i h1 h2 => h i (by unfold Extra; unfold CEL at h1 h2; omega)]; exact c
theorem el_last {M : Mem} {D : Nat → Nat → List UInt8} {B T R d : Nat} : ∀ (m m' : Mem), (∀ (i : Nat), Lasting i → m' i = m i) → EL M D B T R d m → EL M D B T R d m' := by
  intro m m' h ⟨a, b, c, e1, e2, e3⟩; obtain ⟨a, b, c⟩ := ep_last m m' (fun i k => h i (.inl k)) ⟨a, b, c⟩
  exact ⟨a, b, c, e1, e2, fun i hi => (h _ (.inr ⟨by omega, by omega⟩)).trans (e3 i hi)⟩
abbrev NO : Rights := ⟨[], [], false, false, false⟩
theorem no_may (b : Nat) : ¬ Sandbox.may NO.write b := by rintro ⟨_, m, _⟩; simp at m
/-! ## One question to `boxtables` -/
theorem write_get (p : Box.Places) (t : Nat) (h : t < 56) : p.write.getD t 0 = (if t < 8 then .ofNat (p.tables / 256 ^ (7 - t)) else if t < 16 then .ofNat (p.boss / 256 ^ (15 - t)) else if t < 24 then .ofNat (p.code / 256 ^ (23 - t)) else if t < 32 then .ofNat (p.input / 256 ^ (31 - t)) else
    if t < 40 then .ofNat (p.output / 256 ^ (39 - t)) else if t < 48 then .ofNat (p.work / 256 ^ (47 - t)) else if t = 48 then .ofNat (p.pages / 256) else if t = 49 then .ofNat p.pages else 0) := by
  have : ∀ t, t < 56 → t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 ∨ t = 16 ∨ t = 17 ∨ t = 18 ∨ t = 19 ∨ t = 20 ∨ t = 21 ∨ t = 22 ∨ t = 23 ∨ t = 24 ∨ t = 25 ∨ t = 26 ∨ t = 27 ∨ t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 31 ∨ t = 32 ∨ t = 33 ∨ t = 34 ∨ t = 35 ∨ t = 36 ∨ t = 37 ∨ t = 38 ∨ t = 39 ∨ t = 40 ∨ t = 41 ∨ t = 42 ∨ t = 43 ∨ t = 44 ∨ t = 45 ∨ t = 46 ∨ t = 47 ∨ t = 48 ∨ t = 49 ∨ t = 50 ∨ t = 51 ∨ t = 52 ∨ t = 53 ∨ t = 54 ∨ t = 55 := by omega
  rcases this t h with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst q <;> first | rfl | (show UInt8.ofNat _ = UInt8.ofNat (_ / 1); rw [Nat.div_one])
theorem write_length (p : Box.Places) : p.write.length = 50 := rfl
theorem rev4_nat (x : List UInt8) (a : UInt64) (h : a.toNat < 4294967296) : (rev4 x a).toNat = (a.toNat / 16777216 % 256) + 256 * (a.toNat / 65536 % 256) + 65536 * (a.toNat / 256 % 256) + 16777216 * (a.toNat % 256) := by
  unfold rev4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, UInt64.reduceToNat]
  have h0 := Nat.mod_lt (a.toNat / 16777216) (show 0 < 256 by omega); have h1 := Nat.mod_lt (a.toNat / 65536) (show 0 < 256 by omega); have h2 := Nat.mod_lt (a.toNat / 256) (show 0 < 256 by omega); have h3 := Nat.mod_lt a.toNat (show 0 < 256 by omega)
  generalize a.toNat / 16777216 % 256 = b0 at *; generalize a.toNat / 65536 % 256 = b1 at *; generalize a.toNat / 256 % 256 = b2 at *; generalize a.toNat % 256 = b3 at *; omega
/-- `rev8` turns the 8 bytes around -/
theorem rev8_byte (x : List UInt8) (a : UInt64) (i : Nat) (h : i < 8) : ((rev8 x a).toNat / 256 ^ i).toUInt8 = UInt8.ofNat (a.toNat / 256 ^ (7 - i)) := by
  have l := a.toNat_lt
  have hi := rev4_nat x (a / 4294967296) (by rw [UInt64.toNat_div]; simp only [UInt64.reduceToNat]; omega); have lo := rev4_nat x (a % 4294967296) (by rw [UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega)
  rw [UInt64.toNat_div] at hi; rw [UInt64.toNat_mod] at lo; simp only [UInt64.reduceToNat] at hi lo
  have q3 : a.toNat % 4294967296 / 16777216 % 256 = a.toNat / 256 ^ 3 % 256 := by simp only [Nat.reducePow]; omega
  have q2 : a.toNat % 4294967296 / 65536 % 256 = a.toNat / 256 ^ 2 % 256 := by simp only [Nat.reducePow]; omega
  have q1 : a.toNat % 4294967296 / 256 % 256 = a.toNat / 256 ^ 1 % 256 := by simp only [Nat.reducePow]; omega
  have q0 : a.toNat % 4294967296 % 256 = a.toNat / 256 ^ 0 % 256 := by simp only [Nat.reducePow]; omega
  have q7 : a.toNat / 4294967296 / 16777216 % 256 = a.toNat / 256 ^ 7 % 256 := by rw [Nat.div_div_eq_div_mul]
  have q6 : a.toNat / 4294967296 / 65536 % 256 = a.toNat / 256 ^ 6 % 256 := by rw [Nat.div_div_eq_div_mul]
  have q5 : a.toNat / 4294967296 / 256 % 256 = a.toNat / 256 ^ 5 % 256 := by rw [Nat.div_div_eq_div_mul]
  have q4 : a.toNat / 4294967296 % 256 = a.toNat / 256 ^ 4 % 256 := rfl
  rw [q3, q2, q1, q0] at lo; rw [q7, q6, q5, q4] at hi
  have k : ∀ u v : Nat, u % 256 = v % 256 → u.toUInt8 = UInt8.ofNat v := by intro u v h; apply UInt8.toNat_inj.1; simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.reducePow]; exact h
  apply k
  have b : ∀ n, a.toNat / 256 ^ n % 256 < 256 := fun n => Nat.mod_lt _ (by omega)
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b3 := b 3; have b4 := b 4; have b5 := b 5; have b6 := b 6; have b7 := b 7
  have e : (rev8 x a).toNat = (rev4 x (a / 4294967296)).toNat + 4294967296 * (rev4 x (a % 4294967296)).toNat := by
    unfold rev8; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; rw [hi, lo]; omega
  rw [e, hi, lo]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with q | q | q | q | q | q | q | q <;> subst q <;> simp only [Nat.reduceSub]
  all_goals
    generalize a.toNat / 256 ^ 0 % 256 = c0 at *; generalize a.toNat / 256 ^ 1 % 256 = c1 at *; generalize a.toNat / 256 ^ 2 % 256 = c2 at *; generalize a.toNat / 256 ^ 3 % 256 = c3 at *
    generalize a.toNat / 256 ^ 4 % 256 = c4 at *; generalize a.toNat / 256 ^ 5 % 256 = c5 at *; generalize a.toNat / 256 ^ 6 % 256 = c6 at *; generalize a.toNat / 256 ^ 7 % 256 = c7 at *
    simp only [Nat.reducePow]; clear hi lo e b q0 q1 q2 q3 q4 q5 q6 q7 l; omega
section
variable {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {M : Mem} {B T R : Nat} {E : Mem → Prop} {Z : Prop} {L : Rights}
/-- the first `n` bytes of the question are there -/
def Asked (w : List UInt8) (n : Nat) (m : Mem) : Prop := ∀ (t : Nat), t < n → m t = w.getD t 0
theorem piece {w : List UInt8} {a v : UInt64} (n : Nat) (hn : n ≤ 48) (ha : a.toNat = n) (hv : ∀ i, i < 8 → (v.toNat / 256 ^ i).toUInt8 = w.getD (n + i) 0) (h : After o s (I E L D d (Asked w n))) : After (pk x a v o) s (I E L D d (Asked w (n + 8))) := by
  refine after_rcd h fun t u ⟨i, p⟩ g => ?_; rw [ha, Nat.mod_eq_of_lt (show n < 4294967296 by omega)] at g; simp [Obey] at g; obtain ⟨g1, g2, g3, g4⟩ := g
  refine ⟨inv_of i g1 fun j k => g3 j (by unfold Kept Extra at k; omega), fun j hj => ?_⟩
  by_cases q : j < n
  · rw [g3 j (Or.inl q)]; exact p j q
  · have := g4 (j - n) (by omega); have e := (value v (j - n) (by omega)).trans (hv (j - n) (by omega)); rw [show n + (j - n) = j by omega] at this e; rw [UInt64.toNat_shiftRight] at e; simp only [UInt64.reduceToNat, Nat.reduceMod] at e
    first | exact this.trans e | (simp only [UInt64.toNat_shiftRight] at this; exact this.trans e)
/-- cells, as numbers -/
theorem cell (G : Good E Z L D d s) (i : UInt64) (hi : i.toNat < 64) : (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := by
  have e : (8 * i).toNat = 8 * i.toNat := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  unfold g; rw [l8_look _ _ (by omega), e]; exact n8_congr fun j hj => by rw [G.cells _ (by omega)]; congr 1; omega
/-- the state behind a question about process `i`: the answer is in the output area, if its length says so -/
def Told (B R i : Nat) (m : Mem) : Prop := (n8 m (CEL + 88) = i) ∧ (n8 m (CEL + 8) = 16384 → ∀ (k : Nat), k < 16384 → Byte R B i k (m (0x200000 + k)))
theorem asked_all (R B : Nat) (i : UInt64) (h7 : (g x 7).toNat = B) (h8 : (g x 8).toNat = T) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) (hi : i.toNat ≤ 3) (h : After o s (I E L D d Any)) :
    After (tables x i o) s (fun t => (Good E True L D d t) ∧ (n8 t.mem (CEL + 32) = 1) ∧ (Told B R i.toNat t.mem)) := by
  let w := (pl R B i.toNat).write
  have r : ∀ (a : UInt64) (v : Nat), a.toNat < 0x12000000 → v = R + a.toNat → (g x 8 + a).toNat = v := by intro a v h1 h2; rw [UInt64.toNat_add]; omega
  have m0 : (mEM x i).toNat = MEM i.toNat := by unfold MEM; num_
  have hm : MEM i.toNat ≤ 0xE000000 := by unfold MEM; omega
  have m1 : ∀ c : UInt64, c.toNat ≤ 0x1400000 → (mEM x i + c).toNat = MEM i.toNat + c.toNat := by intro c hc; rw [UInt64.toNat_add, m0]; omega
  have t0 : (tAB x i).toNat = TAB i.toNat := by unfold TAB; num_
  have ht : TAB i.toNat < 0x1350000 := by unfold TAB; omega
  have a5 : (g x 8 + mEM x i + 0x1400000).toNat = R + MEM i.toNat + 0x1400000 := by rw [UInt64.add_assoc]; exact r _ _ (by rw [m1 _ (by decide)]; simp only [UInt64.reduceToNat]; omega) (by rw [m1 _ (by decide)]; simp only [UInt64.reduceToNat]; omega)
  have a4 : (g x 8 + mEM x i + 0x400000).toNat = R + MEM i.toNat + 0x400000 := by rw [UInt64.add_assoc]; exact r _ _ (by rw [m1 _ (by decide)]; simp only [UInt64.reduceToNat]; omega) (by rw [m1 _ (by decide)]; simp only [UInt64.reduceToNat]; omega)
  have a3 : (g x 8 + mEM x i + 0x200000).toNat = R + MEM i.toNat + 0x200000 := by rw [UInt64.add_assoc]; exact r _ _ (by rw [m1 _ (by decide)]; simp only [UInt64.reduceToNat]; omega) (by rw [m1 _ (by decide)]; simp only [UInt64.reduceToNat]; omega)
  have a2 : (g x 8 + mEM x i).toNat = R + MEM i.toNat := r _ _ (by omega) (by rw [m0])
  have a0 : (g x 8 + tAB x i).toNat = R + TAB i.toNat := r _ _ (by omega) (by rw [t0])
  have by8 : ∀ (n : Nat) (a : UInt64), (∀ j, j < 8 → w.getD (n + j) 0 = UInt8.ofNat (a.toNat / 256 ^ (7 - j))) → ∀ j, j < 8 → ((rev8 x a).toNat / 256 ^ j).toUInt8 = w.getD (n + j) 0 := fun n a h j hj => (rev8_byte x a j hj).trans (h j hj).symm
  have h0 : After o s (I E L D d (Asked w 0)) := weak h fun _ _ t ht => absurd ht (by omega)
  have k := piece (x := x) (a := 48) (v := 5632) 48 (by omega) rfl (fun j hj => by
      show _ = w.getD (48 + j) 0; rw [write_get _ _ (by omega)]; have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with q | q | q | q | q | q | q | q <;> subst q <;> first | rfl | simp [pl] | (simp [pl]; rfl))
    (piece (x := x) (a := 40) 40 (by omega) rfl (by8 40 _ fun j hj => by rw [a5]; refine (write_get _ _ (by omega)).trans ?_; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 47 - (40 + j) = 7 - j by omega]; rfl)
    (piece (x := x) (a := 32) 32 (by omega) rfl (by8 32 _ fun j hj => by rw [a4]; refine (write_get _ _ (by omega)).trans ?_; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 39 - (32 + j) = 7 - j by omega]; rfl)
    (piece (x := x) (a := 24) 24 (by omega) rfl (by8 24 _ fun j hj => by rw [a3]; refine (write_get _ _ (by omega)).trans ?_; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show 31 - (24 + j) = 7 - j by omega]; rfl)
    (piece (x := x) (a := 16) 16 (by omega) rfl (by8 16 _ fun j hj => by rw [a2]; refine (write_get _ _ (by omega)).trans ?_; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 23 - (16 + j) = 7 - j by omega]; rfl)
    (piece (x := x) (a := 8) 8 (by omega) rfl (by8 8 _ fun j hj => by rw [h7]; refine (write_get _ _ (by omega)).trans ?_; rw [if_neg (by omega), if_pos (by omega), show 15 - (8 + j) = 7 - j by omega]; rfl)
    (piece (x := x) (a := 0) 0 (by omega) rfl (by8 0 _ fun j hj => by rw [a0]; refine (write_get _ _ (by omega)).trans ?_; rw [if_pos (by omega), show 7 - (0 + j) = 7 - j by omega]; rfl) h0))))))
  have k1 := fun t ht => And.intro (run_a (x := x) (k := 4) (n := 50) (by decide) (any k) (still_any _ _) t ht) (after_rcd k (fun t u (⟨_, p⟩ : I E L D d (Asked w 56) t) g => show (n8 u.mem (CEL + 8) = 16384 → ∀ k, k < 16384 → Byte R B i.toNat k (u.mem (0x200000 + k))) from by
      simp [Obey] at g; obtain ⟨_, _, ⟨out, hl, h4, h5, h6, _⟩, _⟩ := g; intro e
      have e' : out.length = 16384 := by rw [← n8_poke h6 (by omega)]; exact e
      have sl : slice t.mem 0 50 = w := by
        apply List.ext_getElem?; intro n; unfold slice; by_cases q : n < 50
        · have e2 : w[n]? = some (w.getD n 0) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < w.length by rw [write_length]; exact q)]; rfl
          rw [e2, ← p n (by omega)]; simp [q]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [write_length]; omega)]
      rw [sl] at h4; intro k hk; refine ⟨by rw [tb_eq, ← h4]; exact e', ?_⟩; rw [h5 k (by omega), h4, tb_eq]; exact List.getD_eq_getElem?_getD.symm) t ht)
  unfold tables; dsimp only
  refine nxt_s (P := Told B R i.toNat) ?_ (fun m m' e ⟨p1, p2⟩ => ⟨by rw [n8_same (m := m) fun j h1 h2 => e j (by simp only [UInt64.reduceToNat]; unfold CEL at h1; omega) (by unfold CEL at h1; omega)]; exact p1, fun q k hk => by
    rw [e _ (by simp only [UInt64.reduceToNat]; omega) (by omega)]; exact p2 (by rw [← n8_same (m' := m') (m := m) fun j h1 h2 => e j (by simp only [UInt64.reduceToNat]; unfold CEL at h1; omega) (by unfold CEL at h1 h2; omega)]; exact q) k hk⟩)
    (by decide) (by decide) (fun _ _ _ _ _ => Or.inl rfl) (fun _ => trivial)
  · refine after_rcd k1 fun t u ⟨⟨v, _⟩, p⟩ g => ?_; simp [Obey, cEL] at g; obtain ⟨g1, g2, g3, g4⟩ := g
    refine ⟨inv_of v g1 fun j k => g3 j (by unfold Kept Extra at k; omega), n8_poke (fun j hj => (g4 j hj).trans (value i j hj)) i.toNat_lt, fun e k hk => ?_⟩
    rw [g3 _ (by omega)]; exact p (by rw [← n8_same (m' := u.mem) (m := t.mem) fun j h1 h2 => g3 j (by unfold CEL at h1 h2; omega)]; exact e) k hk
/-! ## The question to `boxgates` -/
def GTold (B : Nat) (m : Mem) : Prop := n8 m (CEL + 8) = 4256 → ∀ (k : Nat), k < 4256 → m (0x200000 + k) = (Gat.m (ways B).write).getD k 0
theorem ways_get (B : Nat) (i t : Nat) (hi : i < 3) (h : t < 8) : (ways B).write.getD (8 * i + t) 0 = UInt8.ofNat ((if i = 0 then B + 0x8100 else if i = 1 then B + 0x21000 else B + 0x4000) / 256 ^ (7 - t)) := by
  have c : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with e | e | e <;> subst e <;> rcases c with q | q | q | q | q | q | q | q <;> subst q <;> first | rfl | (show UInt8.ofNat _ = UInt8.ofNat (_ / 1); rw [Nat.div_one]; rfl)
theorem asked_gates (B : Nat) (h7 : (g x 7).toNat = B) (hB : B + 0x200000 < 18446744073709551616) (h : After o s (I E L D d Any)) :
    After (nxt x 2 0 0 (run x 5 24 (pk x 16 (rev8 x (g x 7 + 0x4000)) (pk x 8 (rev8 x (g x 7 + 0x21000)) (pk x 0 (rev8 x (g x 7 + 0x8100)) o))))) s (fun t => (Good E True L D d t) ∧ (n8 t.mem (CEL + 32) = 2) ∧ (GTold B t.mem)) := by
  let w := (ways B).write
  have r : ∀ (a : UInt64), a.toNat ≤ 0x21000 → (g x 7 + a).toNat = B + a.toNat := by intro a h1; rw [UInt64.toNat_add]; omega
  have by8 : ∀ (i : Nat) (a : UInt64), i < 3 → a.toNat = (if i = 0 then B + 0x8100 else if i = 1 then B + 0x21000 else B + 0x4000) → ∀ j, j < 8 → ((rev8 x a).toNat / 256 ^ j).toUInt8 = w.getD (8 * i + j) 0 := fun i a hi h j hj => by
    rw [rev8_byte x a j hj, h]; exact (ways_get B i j hi hj).symm
  have h0 : After o s (I E L D d (Asked w 0)) := weak h fun _ _ t ht => absurd ht (by omega)
  have k := piece (x := x) (a := 16) 16 (by omega) rfl (by8 2 _ (by omega) (r 0x4000 (by decide)))
    (piece (x := x) (a := 8) 8 (by omega) rfl (by8 1 _ (by omega) (r 0x21000 (by decide)))
    (piece (x := x) (a := 0) 0 (by omega) rfl (by8 0 _ (by omega) (r 0x8100 (by decide))) h0))
  have wl : w.length = 24 := rfl
  have k1 := fun t ht => And.intro (run_a (x := x) (k := 5) (n := 24) (by decide) (any k) (still_any _ _) t ht).1 (after_rcd k (fun t u (⟨_, p⟩ : I E L D d (Asked w 24) t) g => show GTold B u.mem from by
      simp [Obey] at g; obtain ⟨_, _, ⟨out, hl, h4, h5, h6, _⟩, _⟩ := g; intro e
      have e' : out.length = 4256 := by rw [← n8_poke h6 (by omega)]; exact e
      have sl : slice t.mem 0 24 = w := by
        apply List.ext_getElem?; intro n; unfold slice; by_cases q : n < 24
        · have e2 : w[n]? = some (w.getD n 0) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < w.length by rw [wl]; exact q)]; rfl
          rw [e2, ← p n (by omega)]; simp [q]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [wl]; omega)]
      rw [sl] at h4; intro k hk; rw [h5 k (by omega), h4]; exact List.getD_eq_getElem?_getD.symm) t ht)
  refine nxt_s (P := GTold B) k1 (fun m m' e p q k hk => by
    rw [e _ (by simp only [UInt64.reduceToNat]; omega) (by omega)]; exact p (by rw [← n8_same (m' := m') (m := m) fun j h1 h2 => e j (by simp only [UInt64.reduceToNat]; unfold CEL at h1; omega) (by unfold CEL at h1 h2; omega)]; exact q) k hk)
    (by decide) (by decide) (fun _ _ _ _ _ => Or.inl rfl) (fun _ => trivial)
end
end Sys
