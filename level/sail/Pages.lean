-- SPDX-License-Identifier: GPL-2.0-only
import Iret
import Down
/-! # The page tables of Level.lean and those of the model lead to the same place -/
set_option autoImplicit false
open Sail Sail.ArchSem X86S X86S.Functions
namespace Runs
set_option maxRecDepth 100000
theorem bit_eq {w : Nat} (x : BitVec w) (i : Nat) : Level.bit i x.toNat = x.getLsbD i := by
  simp [Level.bit, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
theorem access_eq {w : Nat} (x : BitVec w) (i : Nat) (h : i < w) : (BitVec.access x i = 1#1) = (Level.bit i x.toNat = true) := by
  have e : x[i]! = x.getLsbD i := by simp [getElem!_def, BitVec.getLsbD_eq_getElem, h]
  rw [bit_eq, Sail.BitVec.access, e]; cases x.getLsbD i <;> simp
theorem bits_bit (i n a j : Nat) : (Level.bits i n a).testBit j = (decide (j < n) && a.testBit (i + j)) := by
  simp [Level.bits, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
theorem bits_lt (i n a : Nat) : Level.bits i n a < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
/-- the bits `i` to `i + n` of `a` are 0: so is each of them -/
theorem bits_zero {i n a : Nat} (h : Level.bits i n a = 0) (j : Nat) (h1 : i ≤ j) (h2 : j < i + n) : a.testBit j = false := by
  have := bits_bit i n a (j - i); rw [h] at this
  simpa [show j - i < n by omega, show i + (j - i) = j by omega] using this.symm
theorem index (x t : BitVec 64) (l : Nat) (hl : l ≤ 3) (ht : t.toNat < 2 ^ 52) : (place x l t).toNat = t.toNat + Level.bits (12 + 9 * l) 9 x.toNat * 8 := by
  have a : (12 + 9 * (l : Int)).toNat = 12 + 9 * l := by omega
  have b := bits_lt (12 + 9 * l) 9 x.toNat
  have c : (shiftr x (12 + 9 * l) &&& 511#64).toNat = Level.bits (12 + 9 * l) 9 x.toNat := by
    simp only [shiftr, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 9
  simp only [place, a, BitVec.toNat_add, shiftl, BitVec.toNat_shiftLeft, c, Nat.shiftLeft_eq]
  omega
/-- the two memories hold the same -/
def Same (m : BitVec 64 → BitVec 8) (n : Level.Mem) : Prop := ∀ (q : BitVec 64), (n q.toNat).toNat = (m q).toNat
theorem get_succ (s : St) (a : BitVec 64) (n : Nat) : (s.get a (n + 1)).toNat = (s.mem a).toNat + 256 * (s.get (a + 1#64) n).toNat := by
  have := (s.mem a).isLt
  simp only [St.get, BitVec.toNat_cast, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by simpa using this), Nat.shiftLeft_eq]
  change _ + _ = _ + 256 * (s.get (a + 1) n).toNat
  omega
theorem word_eq {s : St} {n : Level.Mem} (h : Same s.mem n) (q : BitVec 64) (w : q.toNat + 8 ≤ 2 ^ 64) : (s.get q 8).toNat = Level.word n q.toNat := by
  have e (k : Nat) (hk : k < 8) : (s.mem (q + BitVec.ofNat 64 k)).toNat = (n (q.toNat + k)).toNat := by
    rw [← h]; congr 2; simp; omega
  have z (k : Nat) : q + BitVec.ofNat 64 k + 1#64 = q + BitVec.ofNat 64 (k + 1) := by rw [BitVec.add_assoc, BitVec.ofNat_add]
  have g (j k : Nat) (hk : k + (j + 1) ≤ 8) : (s.get (q + BitVec.ofNat 64 k) (j + 1)).toNat = (n (q.toNat + k)).toNat + 256 * (s.get (q + BitVec.ofNat 64 (k + 1)) j).toNat := by
    rw [get_succ, e k (by omega), z]
  have f : (s.get q 8).toNat = (s.get (q + BitVec.ofNat 64 0) 8).toNat := by simp
  rw [f, g 7 0 (by omega), g 6 1 (by omega), g 5 2 (by omega), g 4 3 (by omega), g 3 4 (by omega), g 2 5 (by omega), g 1 6 (by omega), g 0 7 (by omega)]
  simp [Level.word, List.range, List.range.loop, St.get]
/-- an entry of ours is one that the model takes, and writes nothing into -/
theorem quiet_good {m : Tables} (b : m.big = true) {phys l : Nat} {last w : Bool} {e : BitVec 64} (hp : phys ≤ 39) (h0 : Level.bit 0 e.toNat = true) (hl : last = leaf l e) (h3 : l ≤ 3) (q : Level.quiet phys l last w e.toNat = true) : m.good l e := by
  simp only [Level.quiet, Bool.and_eq_true, decide_eq_true_eq] at q
  obtain ⟨⟨⟨⟨q5, _⟩, qp⟩, q7⟩, qz⟩ := q
  have top (j : Nat) (h1 : 39 ≤ j) (h2 : j < 52) : e.getLsbD j = false := by
    have a : Level.bits 0 52 e.toNat < 2 ^ j := Nat.lt_of_lt_of_le qp (Nat.pow_le_pow_right (by omega) (by omega))
    have c := Nat.testBit_lt_two_pow a
    rw [bits_bit] at c; change e.toNat.testBit j = false; simpa [h2] using c
  have big0 (l' : Nat) (e1 : l = l') (e2 : l' = 1 ∨ l' = 2) (b7 : BitVec.access e 7 = 1#1) (j : Nat) (h1 : 13 ≤ j) (h2 : j < 12 + 9 * l') : e.getLsbD j = false := by
    have lt : last = true := by rw [hl]; simp [leaf, b7]; omega
    have n0 : l ≠ 0 := by omega
    simp [lt, n0] at qz
    exact bits_zero qz j h1 (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [access_eq _ _ (by omega)]; exact h0
  · rw [access_eq _ _ (by omega)]; exact q5
  · have z (M : BitVec 64) (h : ∀ j, j < 64 → M.getLsbD j = true → e.getLsbD j = false) : e &&& M = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      rw [BitVec.getLsbD_and]; cases c : M.getLsbD j <;> simp [h j hj, c]
    have c1 : ∀ j, j < 64 → (0xFFF8000000000#64).getLsbD j = true → 39 ≤ j ∧ j < 52 := by decide
    have c2 : ∀ j, j < 64 → (0x3FFFE000#64).getLsbD j = true → 13 ≤ j ∧ j < 30 := by decide
    have c3 : ∀ j, j < 64 → (0x1FE000#64).getLsbD j = true → 13 ≤ j ∧ j < 21 := by decide
    have y1 : e &&& 0xFFF8000000000#64 = 0#64 := z _ fun j hj c => top j (c1 j hj c).1 (c1 j hj c).2
    have y2 (a : l = 2) (b : BitVec.access e 7 = 1#1) : e &&& 0x3FFFE000#64 = 0#64 := z _ fun j hj c => big0 2 a (.inr rfl) b j (c2 j hj c).1 (c2 j hj c).2
    have y3 (a : l = 1) (b : BitVec.access e 7 = 1#1) : e &&& 0x1FE000#64 = 0#64 := z _ fun j hj c => big0 1 a (.inl rfl) b j (c3 j hj c).1 (c3 j hj c).2
    have y4 : ¬ (3 ≤ l ∧ BitVec.access e 7 = 1#1) := by
      rintro ⟨a, b7⟩
      have : l = 3 := by omega
      rw [access_eq _ _ (by omega)] at b7; simp [this, b7] at q7
    simp only [reserved, decide_eq_false_iff_not, not_or]
    refine ⟨fun h => h y1, y4, ?_, ?_⟩
    · rintro ⟨a, c, d | d⟩
      · rw [b] at d; cases d
      · exact d (y2 a c)
    · rintro ⟨a, c, d⟩; exact d (y3 a c)
theorem field (e : BitVec 64) : (e &&& 0xFFFFFFFFFF000#64).toNat = Level.bits 12 40 e.toNat * 4096 := by
  have c : ∀ j, j < 64 → (0xFFFFFFFFFF000#64).getLsbD j = decide (12 ≤ j ∧ j < 52) := by decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [show 4096 = 2 ^ 12 from rfl, Nat.testBit_mul_two_pow, bits_bit]
  change (e &&& 0xFFFFFFFFFF000#64).getLsbD j = _
  rw [BitVec.getLsbD_and]
  by_cases h : j < 64
  · rw [c j h]
    by_cases a : 12 ≤ j
    · simp [a, show 12 + (j - 12) = j by omega, show (j - 12 < 40) = (j < 52) by simp; omega]; exact Bool.and_comm _ _
    · simp [a]
  · simp [BitVec.getLsbD_of_ge e j (by omega)]; intro _; omega
/-- the last step: the real address -/
theorem landing (e x : BitVec 64) (l : Nat) : ((e &&& 0xFFFFFFFFFF000#64 &&& mask l) ||| (x &&& ~~~ mask l)).toNat = Level.bits 0 52 e.toNat / 2 ^ (12 + 9 * l) * 2 ^ (12 + 9 * l) + x.toNat % 2 ^ (12 + 9 * l) := by
  have c : ∀ j, j < 64 → (0xFFFFFFFFFF000#64).getLsbD j = decide (12 ≤ j ∧ j < 52) := by decide
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, bits_bit]
  change BitVec.getLsbD _ j = _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit]
  by_cases h : j < 64
  · rw [c j h]
    by_cases a : j < 12 + 9 * l
    · simp [h, a, show ¬ (12 + 9 * l ≤ j) by omega]; rfl
    · simp [h, a, show 12 + 9 * l ≤ j by omega, show j - (12 + 9 * l) + (12 + 9 * l) = j by omega, show 12 ≤ j by omega]; exact Bool.and_comm _ _
  · rw [BitVec.getLsbD_of_ge e j (by omega), BitVec.getLsbD_of_ge x j (by omega)]
    have : ¬ (12 + 9 * l ≤ j ∧ j < 52) := by omega
    by_cases a : j < 12 + 9 * l <;> simp [a, show ¬ (j - (12 + 9 * l) + (12 + 9 * l) < 52) by omega]
    have := BitVec.getLsbD_of_ge x j (by omega); simpa [BitVec.getLsbD] using this
/-- what the lemma below says of level `l` -/
def Finds (s : St) (n : Level.Mem) (phys tlo thi : Nat) (free : Nat → Nat → Bool) (x : BitVec 64) (l : Nat) : Prop :=
  l ≤ 3 → ∀ (T r : BitVec 64) (p g : Level.Page), T.toNat < 2 ^ 52 → (p.write = true → BitVec.access r 1 = 1#1) → Level.closed phys tlo thi free n (l + 1) T.toNat p = true → Level.walk n (l + 1) T.toNat x.toNat p = some g →
    ∃ q r' d, (Ends s.tables x l T r q r' d) ∧ (q.toNat = g.place) ∧ (g.place < 2 ^ 53) ∧ (g.write = true → (BitVec.access r' 1 = 1#1) ∧ (d = true))
theorem one_right (r e : BitVec 64) (w : Bool) (h : w = true → BitVec.access r 1 = 1#1) (g : (w && Level.bit 1 e.toNat) = true) : BitVec.access (combine_rights r e) 1 = 1#1 := by
  rw [Bool.and_eq_true] at g
  have a := h g.1; rw [access_eq _ _ (by omega)] at a
  rw [access_eq _ _ (by omega)]
  have b := g.2
  rw [bit_eq] at a b ⊢
  simp only [combine_rights, BitVec.getLsbD_or, BitVec.getLsbD_and, a, b]; decide
theorem walk_step {s : St} {n : Level.Mem} (h : Same s.mem n) (b : s.regs .has_page1gb = true) {phys tlo thi : Nat} {free : Nat → Nat → Bool} (hp : phys ≤ 39) (x : BitVec 64) (l : Nat)
    (ih : ∀ k, l = k + 1 → Finds s n phys tlo thi free x k) : Finds s n phys tlo thi free x l := by
  intro hl T r p g ht wr c w
  have bl := bits_lt (12 + 9 * l) 9 x.toNat
  have e0 : (s.tables.at x l T).toNat = Level.word n (T.toNat + Level.bits (12 + 9 * l) 9 x.toNat * 8) := by
    have := index x T l hl ht
    rw [← this]; exact word_eq h _ (by omega)
  simp only [Level.closed, Bool.and_eq_true, List.all_eq_true, List.mem_range] at c
  have c := c.2 _ bl
  simp only [Level.walk] at w
  rw [← e0] at c w
  generalize he : s.tables.at x l T = e at *
  have lf : leaf l e = decide (l = 0 ∨ (Level.bit 7 e.toNat = true ∧ l ≤ 2)) := by simp only [leaf, access_eq e 7 (by omega)]
  by_cases h0 : Level.bit 0 e.toNat = true
  · simp only [h0, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false] at c w
    by_cases f : l = 0 ∨ (Level.bit 7 e.toNat = true ∧ l ≤ 2)
    · rw [ite_eq_left f] at c w
      have g1 := quiet_good (m := s.tables) b hp h0 (by rw [lf]; simp [f]) hl (Bool.and_eq_true _ _ ▸ c).1
      have g2 : leaf l e = true := by rw [lf]; simp [f]
      have pg := Ends.page (m := s.tables) (x := x) l T r (by rw [he]; exact g1) (by rw [he]; exact g2)
      rw [he] at pg
      cases w
      have dd : (Level.bit 1 e.toNat && p.write) = true → Level.bit 6 e.toNat = true := fun z => by
        have := (Bool.and_eq_true _ _ ▸ c).1
        rw [Bool.and_comm] at z
        simp only [Level.quiet, z, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true, Bool.false_eq_true, false_or] at this
        exact this.1.1.1.2
      refine ⟨_, _, _, pg, landing e x l, ?_, fun z => ⟨one_right r e p.write wr z, by rw [beq_iff_eq, access_eq _ _ (by omega)]; exact dd (by rw [Bool.and_comm]; exact z)⟩⟩
      have := bits_lt 0 52 e.toNat
      have := Nat.div_mul_le_self (Level.bits 0 52 e.toNat) (2 ^ (12 + 9 * l))
      have := Nat.mod_lt x.toNat (Nat.two_pow_pos (12 + 9 * l))
      have : 2 ^ (12 + 9 * l) ≤ 2 ^ 39 := Nat.pow_le_pow_right (by omega) (by omega)
      dsimp only; omega
    · rw [ite_eq_right f] at c w
      have c := Bool.and_eq_true _ _ ▸ c
      have g2 : leaf l e = false := by rw [lf]; simp only [f, decide_false]
      have g1 := quiet_good (m := s.tables) b hp h0 g2.symm hl c.1
      obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
      have t : (e &&& 0xFFFFFFFFFF000#64).toNat = Level.bits 12 40 e.toNat * 4096 := field e
      have lt : (e &&& 0xFFFFFFFFFF000#64).toNat < 2 ^ 52 := by have := bits_lt 12 40 e.toNat; omega
      obtain ⟨q, r', d, en, eq, le⟩ := ih k rfl (by omega) (e &&& 0xFFFFFFFFFF000#64) (combine_rights r e) _ g lt (one_right r e p.write wr) (by rw [t]; exact c.2) (by rw [t]; exact w)
      exact ⟨q, r', d, Ends.next k T r q r' d (by rw [he]; exact g1) (by rw [he]; exact g2) (by rw [he]; exact en), eq, le⟩
  · simp [h0] at w
theorem walk_ends {s : St} {n : Level.Mem} (h : Same s.mem n) (b : s.regs .has_page1gb = true) {phys tlo thi : Nat} {free : Nat → Nat → Bool} (hp : phys ≤ 39) (x : BitVec 64) :
    ∀ (l : Nat), Finds s n phys tlo thi free x l := by
  intro l
  induction l with
  | zero => exact walk_step h b hp x 0 (fun _ h => absurd h (by omega))
  | succ l ih => exact walk_step h b hp x (l + 1) fun k hk => by cases hk; exact ih
end Runs
