-- SPDX-License-Identifier: GPL-2.0-only
import Rounds
/-! # Bytes into the planes and out of them -/
set_option autoImplicit false
namespace Seal
theorem num_lt {k : Nat} (h : k < 64) : (UInt64.ofNat k).toNat = k := by simp; omega
theorem bit_one (n : Nat) : Nat.testBit 1 n = decide (n = 0) := by cases n <;> simp [Nat.testBit_succ]
/-- bit i of `((a >>> k) &&& 1) <<< j` -/
theorem one_bit (a : UInt64) {k j i : Nat} (hk : k < 64) (hj : j < 64) (hi : i < 64) : (((a >>> UInt64.ofNat k) &&& 1) <<< UInt64.ofNat j).toNat.testBit i = (decide (i = j) && a.toNat.testBit k) := by
  rw [UInt64.toNat_shiftLeft, num_lt hj, Nat.mod_eq_of_lt hj, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt64.toNat_and, UInt64.toNat_shiftRight, num_lt hk, Nat.mod_eq_of_lt hk, Nat.testBit_and, Nat.testBit_shiftRight, show (1 : UInt64).toNat = 1 from rfl, bit_one]
  by_cases e : i = j
  · subst e; simp [hi]
  · by_cases l : j ≤ i
    · simp [e, show ¬ i - j = 0 by omega]
    · simp [e, l]
theorem into_cells (x : List UInt8) (a : UInt64) (j : UInt64) (n : Nat) (k : UInt64) (b : Buf) (l : 32 ≤ b.length) (h : k.toNat + n ≤ 8) (i : UInt64) :
    bget (into n x a j k b) i = if k.toNat ≤ i.toNat ∧ i.toNat < k.toNat + n then bget b i ^^^ (((a >>> i) &&& 1) <<< j) else bget b i := by
  induction n generalizing k b with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [into, ih _ _ (by simpa [bset] using l) (by omega), k1, bget_set]
    by_cases e : i = k
    · subst e; rw [ite_eq_right (by omega), ite_eq_left ⟨rfl, by omega⟩, ite_eq_left (by omega)]
    · have e' : i.toNat ≠ k.toNat := fun q => e (UInt64.toNat_inj.1 q)
      rw [ite_eq_right (c := k = i ∧ _) fun q => e q.1.symm]
      by_cases q : k.toNat + 1 ≤ i.toNat ∧ i.toNat < k.toNat + 1 + n
      · rw [ite_eq_left q, ite_eq_left (by omega)]
      · rw [ite_eq_right q, ite_eq_right (by omega)]
theorem into_length (x : List UInt8) (n : Nat) (a j k : UInt64) (b : Buf) : (into n x a j k b).length = b.length := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih => rw [into, ih]; simp [bset]
/-- byte `a` is added to byte j -/
theorem into_goes (x : List UInt8) (a : UInt8) {b : Buf} {f : Nat → UInt8} (l : 32 ≤ b.length) (s : Shows (low8 b) f) {j : Nat} (hj : j < 64) :
    Goes b (into 8 x a.toUInt64 (UInt64.ofNat j) 0 b) fun i => if i = j then f i ^^^ a else f i := by
  have c := into_cells x a.toUInt64 (UInt64.ofNat j) 8 0 b l (by decide)
  refine ⟨_, ⟨rfl, into_length .., fun i hi => by rw [c i, ite_eq_right (by simp; omega)]⟩, fun i hi => ?_⟩
  have e := s i hi
  unfold low8; rw [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7]
  have q : ∀ (k : Nat), k < 64 → (((a.toUInt64 >>> UInt64.ofNat k) &&& 1) <<< UInt64.ofNat j).toNat.testBit i = (decide (i = j) && a.toNat.testBit k) := fun k hk => by rw [one_bit _ hk hj hi, UInt8.toNat_toUInt64]
  have q0 := q 0 (by decide); have q1 := q 1 (by decide); have q2 := q 2 (by decide); have q3 := q 3 (by decide); have q4 := q 4 (by decide); have q5 := q 5 (by decide); have q6 := q 6 (by decide); have q7 := q 7 (by decide)
  simp only [show UInt64.ofNat 0 = 0 from rfl, show UInt64.ofNat 1 = 1 from rfl, show UInt64.ofNat 2 = 2 from rfl, show UInt64.ofNat 3 = 3 from rfl, show UInt64.ofNat 4 = 4 from rfl, show UInt64.ofNat 5 = 5 from rfl, show UInt64.ofNat 6 = 6 from rfl, show UInt64.ofNat 7 = 7 from rfl] at q0 q1 q2 q3 q4 q5 q6 q7
  simp only [lane, V.map, low8, bits, V.mk.injEq] at e; obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
  have w : ∀ (k : UInt64), k.toNat < 8 → ((0 : UInt64).toNat ≤ k.toNat ∧ k.toNat < (0 : UInt64).toNat + 8) := fun k hk => by simp; omega
  rw [ite_eq_left (w 0 (by decide)), ite_eq_left (w 1 (by decide)), ite_eq_left (w 2 (by decide)), ite_eq_left (w 3 (by decide)), ite_eq_left (w 4 (by decide)), ite_eq_left (w 5 (by decide)), ite_eq_left (w 6 (by decide)), ite_eq_left (w 7 (by decide))]
  simp only [lane, V.map, UInt64.toNat_xor, Nat.testBit_xor, q0, q1, q2, q3, q4, q5, q6, q7, e0, e1, e2, e3, e4, e5, e6, e7]
  by_cases h : i = j
  · simp only [h, decide_true, Bool.true_and, ite_true, bits, UInt8.toNat_xor, Nat.testBit_xor]
  · simp only [h, decide_false, Bool.false_and, ite_false, bits, Bool.xor_false]
theorem empty_goes (x : List UInt8) (b : Buf) (l : 32 ≤ b.length) : Goes b (empty x b) fun _ => 0 := by
  rw [show empty x b = set8 b ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ from rfl]
  exact ⟨_, set8_low _ _ l, fun j _ => by simp [lane, V.map, bits]⟩
/-! ## Out again -/
theorem bit_out (a : UInt64) {j : Nat} (h : j < 64) : (a >>> UInt64.ofNat j) &&& 1 = if a.toNat.testBit j then 1 else 0 := by
  apply UInt64.toNat_inj.1; rw [UInt64.toNat_and, UInt64.toNat_shiftRight, num_lt h, Nat.mod_eq_of_lt h, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  have := Nat.mod_two_eq_zero_or_one (a.toNat / 2 ^ j); rcases this with q | q <;> simp [q]
def glue (a : V Bool) : UInt64 :=
  let o := fun (t : Bool) (k : UInt64) => (if t then (1 : UInt64) else 0) <<< k
  o a.p0 0 ^^^ (o a.p1 1 ^^^ (o a.p2 2 ^^^ (o a.p3 3 ^^^ (o a.p4 4 ^^^ (o a.p5 5 ^^^ (o a.p6 6 ^^^ (o a.p7 7 ^^^ 0)))))))
theorem glue_bits (a : UInt8) : glue (bits a) = a.toUInt64 := by simpa using each_byte (fun a => glue (bits a) == a.toUInt64) (by decide +kernel) a
theorem from_is (x : List UInt8) {b : Buf} {f : Nat → UInt8} (s : Shows (low8 b) f) {j : Nat} (h : j < 64) : from' 8 x (UInt64.ofNat j) 0 b = (f j).toUInt64 := by
  rw [← glue_bits, ← s j h]; simp only [from', bit_out _ h]; rfl
/-- **the S-box on one byte**, by way of the planes; the answer goes to cell j -/
theorem sbox_is (x : List UInt8) (a : UInt8) (j : UInt64) (b : Buf) (l : 32 ≤ b.length) :
    ((sbox x a.toUInt64 j b).length = b.length) ∧ (∀ (i : UInt64), 32 ≤ i.toNat → bget (sbox x a.toUInt64 j b) i = if j = i ∧ j.toNat < b.length then (AES.sbox a).toUInt64 else bget b i) := by
  obtain ⟨a0, L0, s0⟩ := empty_goes x b l
  obtain ⟨a1, L1, s1⟩ := into_goes x a (by rw [L0.length]; exact l) (by rw [L0.is]; exact s0) (j := 0) (by decide)
  obtain ⟨a2, L2, s2⟩ := sub_goes x (by rw [L1.length, L0.length]; exact l) (by rw [L1.is]; exact s1)
  have L := (L0.trans L1).trans L2
  have v := from_is x (by rw [L2.is]; exact s2) (j := 0) (by decide)
  have e : sbox x a.toUInt64 j b = bset (sub x (into 8 x a.toUInt64 (UInt64.ofNat 0) 0 (empty x b))) j (from' 8 x (UInt64.ofNat 0) 0 (sub x (into 8 x a.toUInt64 (UInt64.ofNat 0) 0 (empty x b)))) := rfl
  rw [e, v]; refine ⟨by rw [← L.length]; simp [bset], fun i hi => ?_⟩
  rw [bget_set, L.length, L.rest i hi]; simp
end Seal
