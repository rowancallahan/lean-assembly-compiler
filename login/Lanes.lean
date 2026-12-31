-- SPDX-License-Identifier: GPL-2.0-only
import Planes
import AES.Spec
/-! # 64 bytes at once: `Shows w f`, the planes `w` hold the bytes `f 0` to `f 63`
Each straight piece of `seal.lean` does with each of the 64 bytes what FIPS 197 says: the S-box and its inverse (checked on all 256 bytes), the turned rows, the mixed columns -/
set_option autoImplicit false
namespace Seal
instance : XorOp Bool := ⟨Bool.xor⟩
instance : AndOp Bool := ⟨Bool.and⟩
theorem bool_xor (a b : Bool) : a ^^^ b = (a ^^ b) := rfl
def bits (a : UInt8) : V Bool := ⟨a.toNat.testBit 0, a.toNat.testBit 1, a.toNat.testBit 2, a.toNat.testBit 3, a.toNat.testBit 4, a.toNat.testBit 5, a.toNat.testBit 6, a.toNat.testBit 7⟩
/-- bit j of each plane -/
def lane (w : W) (j : Nat) : V Bool := w.map fun a => a.toNat.testBit j
def Shows (w : W) (f : Nat → UInt8) : Prop := ∀ (j : Nat), j < 64 → lane w j = bits (f j)
/-! ## A piece on 64 bytes is the same piece on each -/
theorem lane_mul (a c : W) (j : Nat) : lane (a.mul c) j = (lane a j).mul (lane c j) := by
  simp only [lane, V.map, V.mul, UInt64.toNat_xor, UInt64.toNat_and, Nat.testBit_xor, Nat.testBit_and]; rfl
theorem lane_sqr (a : W) (j : Nat) : lane a.sqr j = (lane a j).sqr := by simp only [lane, V.map, V.sqr, UInt64.toNat_xor, Nat.testBit_xor]; rfl
theorem lane_inv (a : W) (j : Nat) : lane a.inv j = (lane a j).inv := by simp only [V.inv, lane_mul, lane_sqr]
theorem ones_bit {j : Nat} (h : j < 64) : ones.toNat.testBit j = true := by
  have : ∀ (i : Fin 64), ones.toNat.testBit i.1 = true := by decide +kernel
  exact this ⟨j, h⟩
theorem lane_aff (a : W) {j : Nat} (h : j < 64) : lane (a.aff ones) j = (lane a j).aff true := by simp only [lane, V.map, V.aff, UInt64.toNat_xor, Nat.testBit_xor, ones_bit h]; rfl
theorem lane_unaff (a : W) {j : Nat} (h : j < 64) : lane (a.unaff ones) j = (lane a j).unaff true := by simp only [lane, V.map, V.unaff, UInt64.toNat_xor, Nat.testBit_xor, ones_bit h]; rfl
theorem lane_add (a c : W) (j : Nat) : lane (a.add c) j = (lane a j).add (lane c j) := by simp only [lane, V.map, V.add, UInt64.toNat_xor, Nat.testBit_xor]; rfl
theorem lane_two (a : W) (j : Nat) : lane a.two j = (lane a j).two := by simp only [lane, V.map, V.two, UInt64.toNat_xor, Nat.testBit_xor]; rfl
theorem lane_plus4 (a u : W) (j : Nat) : lane (a.plus4 u) j = (lane a j).plus4 (lane u j) := by simp only [lane, V.map, V.plus4, UInt64.toNat_xor, Nat.testBit_xor]; rfl
/-! ## One byte: all 256 are tried -/
theorem each_byte (p : UInt8 → Bool) (h : AES.allBytes p = true) (a : UInt8) : p a = true := AES.allBytes_spec h a
theorem sbox_bits (a : UInt8) : ((bits a).inv).aff true = bits (AES.sbox a) := by
  simpa using each_byte (fun a => ((bits a).inv).aff true == bits (AES.sbox a)) (by decide +kernel) a
theorem unsbox_bits (a : UInt8) : ((bits a).unaff true).inv = bits (AES.invSbox a) := by
  simpa using each_byte (fun a => ((bits a).unaff true).inv == bits (AES.invSbox a)) (by decide +kernel) a
theorem two_bits (a : UInt8) : (bits a).two = bits (AES.xtime a) := by simpa using each_byte (fun a => (bits a).two == bits (AES.xtime a)) (by decide +kernel) a
theorem four_bits (a u : UInt8) : (bits a).plus4 (bits u) = bits (a ^^^ AES.xtime (AES.xtime u)) := by
  have h : ∀ (u : UInt8), bits (AES.xtime (AES.xtime u)) = V.plus4 ⟨false, false, false, false, false, false, false, false⟩ (bits u) := fun u => by
    simpa using each_byte (fun u => bits (AES.xtime (AES.xtime u)) == V.plus4 ⟨false, false, false, false, false, false, false, false⟩ (bits u)) (by decide +kernel) u
  have e := h u; simp only [bits, V.plus4, V.mk.injEq, UInt8.toNat_xor, Nat.testBit_xor] at e ⊢; obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := e
  rw [e0, e1, e2, e3, e4, e5, e6, e7]; simp only [bool_xor, Bool.false_xor, Bool.xor_assoc, and_self]
theorem add_bits (a c : UInt8) : (bits a).add (bits c) = bits (a ^^^ c) := by simp only [bits, V.add, UInt8.toNat_xor, Nat.testBit_xor]; rfl
/-! ## The places: which byte comes to place j -/
def turned (j : Nat) : Nat := j / 16 * 16 + (j % 16 + 4 * (j % 4)) % 16
def unturned (j : Nat) : Nat := j / 16 * 16 + (j % 16 + 12 * (j % 4)) % 16
def after (k j : Nat) : Nat := j / 4 * 4 + (j + k) % 4
theorem bit_shr (a k m : UInt64) (j : Nat) (hk : k.toNat < 64) : ((a >>> k) &&& m).toNat.testBit j = (a.toNat.testBit (k.toNat + j) && m.toNat.testBit j) := by
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.testBit_shiftRight]
theorem bit_shl (a k m : UInt64) (j : Nat) (hk : k.toNat < 64) (hj : j < 64) : ((a <<< k) &&& m).toNat.testBit j = ((decide (k.toNat ≤ j) && a.toNat.testBit (j - k.toNat)) && m.toNat.testBit j) := by
  rw [UInt64.toNat_and, Nat.testBit_and, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt hk, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [hj]
/-- the 64 cases, one by one -/
theorem below64 {P : Nat → Prop} (h : ∀ (j : Nat), j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] → P j) : ∀ {j : Nat}, j < 64 → P j := fun {j} l => h j (List.mem_range.2 l)
theorem rows_bit (x : List UInt8) (a : UInt64) {j : Nat} (h : j < 64) : (rows x a).toNat.testBit j = a.toNat.testBit (turned j) := by
  unfold rows; dsimp only; simp only [UInt64.toNat_xor, Nat.testBit_xor, bit_shr _ _ _ _ (show (4 : UInt64).toNat < 64 by decide), bit_shr _ _ _ _ (show (8 : UInt64).toNat < 64 by decide), bit_shr _ _ _ _ (show (12 : UInt64).toNat < 64 by decide), bit_shl _ _ _ _ (show (12 : UInt64).toNat < 64 by decide) h, bit_shl _ _ _ _ (show (8 : UInt64).toNat < 64 by decide) h, bit_shl _ _ _ _ (show (4 : UInt64).toNat < 64 by decide) h]; simp only [UInt64.toNat_and, Nat.testBit_and]
  generalize a.toNat.testBit = A
  revert j; apply below64
  simp [turned, unturned, after, Nat.testBit]
theorem unrows_bit (x : List UInt8) (a : UInt64) {j : Nat} (h : j < 64) : (unrows x a).toNat.testBit j = a.toNat.testBit (unturned j) := by
  unfold unrows; dsimp only; simp only [UInt64.toNat_xor, Nat.testBit_xor, bit_shr _ _ _ _ (show (12 : UInt64).toNat < 64 by decide), bit_shr _ _ _ _ (show (8 : UInt64).toNat < 64 by decide), bit_shr _ _ _ _ (show (4 : UInt64).toNat < 64 by decide), bit_shl _ _ _ _ (show (4 : UInt64).toNat < 64 by decide) h, bit_shl _ _ _ _ (show (8 : UInt64).toNat < 64 by decide) h, bit_shl _ _ _ _ (show (12 : UInt64).toNat < 64 by decide) h]; simp only [UInt64.toNat_and, Nat.testBit_and]
  generalize a.toNat.testBit = A
  revert j; apply below64
  simp [turned, unturned, after, Nat.testBit]
theorem next_bit (x : List UInt8) (a : UInt64) {j : Nat} (h : j < 64) : (next x a).toNat.testBit j = a.toNat.testBit (after 1 j) := by
  unfold next; dsimp only; simp only [UInt64.toNat_xor, Nat.testBit_xor, bit_shr _ _ _ _ (show (1 : UInt64).toNat < 64 by decide), bit_shl _ _ _ _ (show (3 : UInt64).toNat < 64 by decide) h]
  generalize a.toNat.testBit = A
  revert j; apply below64
  simp [turned, unturned, after, Nat.testBit]
theorem second_bit (x : List UInt8) (a : UInt64) {j : Nat} (h : j < 64) : (second x a).toNat.testBit j = a.toNat.testBit (after 2 j) := by
  unfold second; dsimp only; simp only [UInt64.toNat_xor, Nat.testBit_xor, bit_shr _ _ _ _ (show (2 : UInt64).toNat < 64 by decide), bit_shl _ _ _ _ (show (2 : UInt64).toNat < 64 by decide) h]
  generalize a.toNat.testBit = A
  revert j; apply below64
  simp [turned, unturned, after, Nat.testBit]
theorem lane_rows (x : List UInt8) (a : W) {j : Nat} (h : j < 64) : lane (a.map (rows x)) j = lane a (turned j) := by simp only [lane, V.map, rows_bit x _ h]
theorem lane_unrows (x : List UInt8) (a : W) {j : Nat} (h : j < 64) : lane (a.map (unrows x)) j = lane a (unturned j) := by simp only [lane, V.map, unrows_bit x _ h]
theorem lane_next (x : List UInt8) (a : W) {j : Nat} (h : j < 64) : lane (a.map (next x)) j = lane a (after 1 j) := by simp only [lane, V.map, next_bit x _ h]
theorem lane_second (x : List UInt8) (a : W) {j : Nat} (h : j < 64) : lane (a.map (second x)) j = lane a (after 2 j) := by simp only [lane, V.map, second_bit x _ h]
theorem after_lt {k j : Nat} (h : j < 64) : after k j < 64 := by unfold after; omega
theorem turned_lt {j : Nat} (h : j < 64) : turned j < 64 := by unfold turned; omega
theorem unturned_lt {j : Nat} (h : j < 64) : unturned j < 64 := by unfold unturned; omega
/-! ## The steps of the program -/
variable {b c : Buf} {f : Nat → UInt8} (x : List UInt8)
theorem Low.trans {b c e : Buf} {a a' : W} (h : Low b c a) (h' : Low c e a') : Low b e a' := ⟨h'.is, h'.length.trans h.length, fun j hj => (h'.rest j hj).trans (h.rest j hj)⟩
/-- the program goes from b to c, and there the planes hold g; the cells from 32 on stay -/
def Goes (b c : Buf) (g : Nat → UInt8) : Prop := ∃ (a : W), (Low b c a) ∧ (Shows a g)
theorem sub_goes (l : 32 ≤ b.length) (s : Shows (low8 b) f) : Goes b (sub x b) fun j => AES.sbox (f j) := by
  have L := inv_low x b l; rw [sub_is]
  exact ⟨_, L.trans (set8_low _ _ (by rw [L.length]; exact l)), fun j h => by rw [lane_aff _ h, L.is, lane_inv, s j h, sbox_bits]⟩
theorem unsub_goes (l : 32 ≤ b.length) (s : Shows (low8 b) f) : Goes b (unsub x b) fun j => AES.invSbox (f j) := by
  have L := set8_low b ((low8 b).unaff ones) l; rw [unsub_is]
  exact ⟨_, L.trans (inv_low x _ (by rw [L.length]; exact l)), fun j h => by rw [lane_inv, L.is, lane_unaff _ h, s j h, unsbox_bits]⟩
theorem shift_goes (l : 32 ≤ b.length) (s : Shows (low8 b) f) : Goes b (shift x b) fun j => f (turned j) := by
  rw [shift_is]; exact ⟨_, set8_low _ _ l, fun j h => by rw [lane_rows x _ h, s _ (turned_lt h)]⟩
theorem unshift_goes (l : 32 ≤ b.length) (s : Shows (low8 b) f) : Goes b (unshift x b) fun j => f (unturned j) := by
  rw [unshift_is]; exact ⟨_, set8_low _ _ l, fun j h => by rw [lane_unrows x _ h, s _ (unturned_lt h)]⟩
theorem mix_goes (l : 32 ≤ b.length) (s : Shows (low8 b) f) : Goes b (mix x b) fun j => AES.xtime (f j ^^^ f (after 1 j)) ^^^ f (after 1 j) ^^^ (f (after 2 j) ^^^ f (after 1 (after 2 j))) := by
  rw [mix_is]; refine ⟨_, set8_low _ _ l, fun j h => ?_⟩
  dsimp only; rw [lane_add, lane_add, lane_two, lane_second x _ h, lane_add, lane_add, lane_next x _ h, lane_next x _ (after_lt h), s j h, s _ (after_lt h), s _ (after_lt h), s _ (after_lt (after_lt h)), add_bits, two_bits, add_bits, add_bits, add_bits]
theorem premix_goes (l : 32 ≤ b.length) (s : Shows (low8 b) f) : Goes b (premix x b) fun j => f j ^^^ AES.xtime (AES.xtime (f j ^^^ f (after 2 j))) := by
  rw [premix_is]; refine ⟨_, set8_low _ _ l, fun j h => ?_⟩
  rw [lane_plus4, lane_add, lane_second x _ h, s j h, s _ (after_lt h), add_bits, four_bits]
end Seal
