-- SPDX-License-Identifier: GPL-2.0-only
import Lanes
import Xts
/-! # The rounds of `seal.lean` are `Cipher` and `InvCipher` of FIPS 197, on four states at once -/
set_option autoImplicit false
namespace Seal
open AES (State Word)
/-- piece g of the 64 bytes, 16 of them, as a state -/
def piece (f : Nat → UInt8) (g : Nat) : State :=
  ⟨⟨f (16 * g), f (16 * g + 1), f (16 * g + 2), f (16 * g + 3)⟩, ⟨f (16 * g + 4), f (16 * g + 5), f (16 * g + 6), f (16 * g + 7)⟩, ⟨f (16 * g + 8), f (16 * g + 9), f (16 * g + 10), f (16 * g + 11)⟩, ⟨f (16 * g + 12), f (16 * g + 13), f (16 * g + 14), f (16 * g + 15)⟩⟩
theorem four {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) {g : Nat} (h : g < 4) : P g := by
  rcases (show g = 0 ∨ g = 1 ∨ g = 2 ∨ g = 3 by omega) with rfl | rfl | rfl | rfl <;> assumption
variable (f k : Nat → UInt8)
theorem piece_sub (g : Nat) : piece (fun j => AES.sbox (f j)) g = AES.subBytes (piece f g) := rfl
theorem piece_unsub (g : Nat) : piece (fun j => AES.invSbox (f j)) g = AES.invSubBytes (piece f g) := rfl
theorem piece_add (g : Nat) : piece (fun j => f j ^^^ k j) g = AES.addRoundKey (piece f g) (piece k g) := rfl
theorem piece_shift {g : Nat} (h : g < 4) : piece (fun j => f (turned j)) g = AES.shiftRows (piece f g) := four (P := fun g => piece (fun j => f (turned j)) g = AES.shiftRows (piece f g)) rfl rfl rfl rfl h
theorem piece_unshift {g : Nat} (h : g < 4) : piece (fun j => f (unturned j)) g = AES.invShiftRows (piece f g) := four (P := fun g => piece (fun j => f (unturned j)) g = AES.invShiftRows (piece f g)) rfl rfl rfl rfl h
/-! ## The columns -/
abbrev X := AES.xtime
theorem by2 (a : UInt8) : AES.mul 2 a = X a := by simpa using each_byte (fun a => AES.mul 2 a == X a) (by decide +kernel) a
theorem by3 (a : UInt8) : AES.mul 3 a = X a ^^^ a := by simpa using each_byte (fun a => AES.mul 3 a == X a ^^^ a) (by decide +kernel) a
/-- what the program does with a column; what it does before that on the way back -/
def mixed (w : Word) : Word :=
  let m := fun (a b c d : UInt8) => X (a ^^^ b) ^^^ b ^^^ (c ^^^ d)
  ⟨m w.b0 w.b1 w.b2 w.b3, m w.b1 w.b2 w.b3 w.b0, m w.b2 w.b3 w.b0 w.b1, m w.b3 w.b0 w.b1 w.b2⟩
def premixed (w : Word) : Word := ⟨w.b0 ^^^ X (X (w.b0 ^^^ w.b2)), w.b1 ^^^ X (X (w.b1 ^^^ w.b3)), w.b2 ^^^ X (X (w.b2 ^^^ w.b0)), w.b3 ^^^ X (X (w.b3 ^^^ w.b1))⟩
theorem mixed_eq (w : Word) : mixed w = AES.mixColumn w := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [mixed, AES.mixColumn, by2, by3, AES.xtime_xor, Word.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl
theorem by4 (a : UInt8) : AES.mul 4 a = X (X a) := by simpa using each_byte (fun a => AES.mul 4 a == X (X a)) (by decide +kernel) a
theorem by5 (a : UInt8) : AES.mul 5 a = a ^^^ X (X a) := by simpa using each_byte (fun a => AES.mul 5 a == a ^^^ X (X a)) (by decide +kernel) a
def pre : AES.Mat := ⟨⟨5, 0, 4, 0⟩, ⟨0, 5, 0, 4⟩, ⟨4, 0, 5, 0⟩, ⟨0, 4, 0, 5⟩⟩
theorem premixed_pre (w : Word) : premixed w = pre.apply w := by
  obtain ⟨a, b, c, d⟩ := w
  simp only [premixed, pre, AES.Mat.apply, AES.dot, by4, by5, AES.zero_mul, AES.xtime_xor, Word.mk.injEq, UInt8.xor_zero, UInt8.zero_xor]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ac_rfl
theorem premixed_eq (w : Word) : mixed (premixed w) = AES.invMixColumn w := by
  rw [mixed_eq, premixed_pre, AES.mixColumn_eq, AES.invMixColumn_eq, AES.Mat.apply_apply, show AES.mixMat.mul pre = AES.invMixMat by decide +kernel]
def mixer (j : Nat) : UInt8 := X (f j ^^^ f (after 1 j)) ^^^ f (after 1 j) ^^^ (f (after 2 j) ^^^ f (after 1 (after 2 j)))
def premixer (j : Nat) : UInt8 := f j ^^^ X (X (f j ^^^ f (after 2 j)))
theorem piece_mix {g : Nat} (h : g < 4) : piece (mixer f) g = AES.mixColumns (piece f g) := by
  have e : piece (mixer f) g = (piece f g).mapCols mixed := four (P := fun g => piece (mixer f) g = (piece f g).mapCols mixed) rfl rfl rfl rfl h
  rw [e, show mixed = AES.mixColumn from funext mixed_eq]; rfl
theorem piece_unmix {g : Nat} (h : g < 4) : piece (mixer (premixer f)) g = AES.invMixColumns (piece f g) := by
  have e : piece (premixer f) g = (piece f g).mapCols premixed := four (P := fun g => piece (premixer f) g = (piece f g).mapCols premixed) rfl rfl rfl rfl h
  rw [piece_mix _ h, e]; show State.mapCols AES.mixColumn (State.mapCols premixed (piece f g)) = State.mapCols AES.invMixColumn (piece f g)
  rw [← show mixed = AES.mixColumn from funext mixed_eq]; unfold State.mapCols; simp only [premixed_eq]
/-! ## The round keys -/
/-- the planes from 40 on are the round keys, each one four times -/
def Keyed (b : Buf) (rk : Nat → State) : Prop := (400 ≤ b.length) ∧ (∀ (r : Nat), r < 15 → ∃ (k : Nat → UInt8), (Shows (get8 b (40 + 8 * UInt64.ofNat r)) k) ∧ (∀ (g : Nat), g < 4 → piece k g = rk r))
theorem get8_same {b c : Buf} {d : UInt64} (hd : 32 ≤ d.toNat ∧ d.toNat < 2 ^ 32) (h : ∀ (j : UInt64), 32 ≤ j.toNat → bget c j = bget b j) : get8 c d = get8 b d := by
  have e : ∀ (k : UInt64), k.toNat < 8 → bget c (d + k) = bget b (d + k) := fun k hk => h _ (by rw [UInt64.toNat_add]; omega)
  unfold get8; rw [e 0 (by decide), e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide)]
theorem place {r : Nat} (h : r < 15) : (40 + 8 * UInt64.ofNat r).toNat = 40 + 8 * r := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega
theorem Low.keyed {b c : Buf} {a : W} {rk : Nat → State} (L : Low b c a) (K : Keyed b rk) : Keyed c rk :=
  ⟨by rw [L.length]; exact K.1, fun r hr => by obtain ⟨k, s, e⟩ := K.2 r hr; exact ⟨k, by rw [get8_same (by rw [place hr]; omega) L.rest]; exact s, e⟩⟩
theorem key_cells (x : List UInt8) {r : Nat} (hr : r < 15) (n : Nat) (k : UInt64) (b : Buf) (l : 32 ≤ b.length) (h : k.toNat + n ≤ 8) (j : UInt64) :
    bget (key n x (UInt64.ofNat r) k b) j = if k.toNat ≤ j.toNat ∧ j.toNat < k.toNat + n then bget b j ^^^ bget b (40 + 8 * UInt64.ofNat r + j) else bget b j := by
  induction n generalizing k b with
  | zero => rw [ite_eq_right (by omega)]; rfl
  | succ n ih =>
    have p := place hr
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have far : ∀ (i : UInt64), i.toNat < 8 → k ≠ 40 + 8 * UInt64.ofNat r + i := fun i hi e => by have := congrArg UInt64.toNat e; rw [UInt64.toNat_add, p] at this; omega
    rw [key, ih _ _ (by simpa [bset] using l) (by omega), k1]
    by_cases e : j = k
    · subst e; rw [ite_eq_right (by omega), ite_eq_left (by omega), bget_set, ite_eq_left ⟨rfl, by omega⟩]
    · have e' : j.toNat ≠ k.toNat := fun q => e (UInt64.toNat_inj.1 q)
      have s : bget (bset b k (bget b k ^^^ bget b (40 + 8 * UInt64.ofNat r + k))) j = bget b j := by rw [bget_set, ite_eq_right fun q => e q.1.symm]
      by_cases q : k.toNat + 1 ≤ j.toNat ∧ j.toNat < k.toNat + 1 + n
      · rw [ite_eq_left q, ite_eq_left (by omega), s, bget_set, ite_eq_right fun q' => far j (by omega) q'.1]
      · rw [ite_eq_right q, ite_eq_right (by omega), s]
theorem key_length (x : List UInt8) (n : Nat) (r k : UInt64) (b : Buf) : (key n x r k b).length = b.length := by
  induction n generalizing k b with
  | zero => rfl
  | succ n ih => rw [key, ih]; simp [bset]
theorem key_goes (x : List UInt8) {b : Buf} {f : Nat → UInt8} {rk : Nat → State} (K : Keyed b rk) (s : Shows (low8 b) f) {r : Nat} (hr : r < 15) :
    ∃ (k : Nat → UInt8), (Goes b (key 8 x (UInt64.ofNat r) 0 b) fun j => f j ^^^ k j) ∧ (∀ (g : Nat), g < 4 → piece k g = rk r) := by
  obtain ⟨l, K⟩ := K; obtain ⟨k, sk, e⟩ := K r hr
  have c := key_cells x hr 8 0 b (by omega) (by decide)
  refine ⟨k, ⟨(low8 b).add (get8 b (40 + 8 * UInt64.ofNat r)), ⟨?_, key_length .., fun j hj => ?_⟩, fun j h => by rw [lane_add, s j h, sk j h, add_bits]⟩, e⟩
  · unfold low8; rw [c 0, c 1, c 2, c 3, c 4, c 5, c 6, c 7]; rfl
  · rw [c j, ite_eq_right (by simp; omega)]
/-! ## The whole of it -/
/-- from b the program goes to c, and there the four states are S 0 to S 3 -/
def Makes (b c : Buf) (S : Nat → State) : Prop := ∃ (a : W) (f : Nat → UInt8), (Low b c a) ∧ (Shows a f) ∧ (∀ (g : Nat), g < 4 → piece f g = S g)
section
variable {b c : Buf} {rk : Nat → State} {S : Nat → State} (x : List UInt8)
theorem Makes.start {f : Nat → UInt8} (s : Shows (low8 b) f) (e : ∀ (g : Nat), g < 4 → piece f g = S g) : Makes b b S := ⟨_, f, ⟨rfl, rfl, fun _ _ => rfl⟩, s, e⟩
theorem Makes.keyed (M : Makes b c S) (K : Keyed b rk) : Keyed c rk := by obtain ⟨a, f, L, _⟩ := M; exact L.keyed K
/-- one more step, that does G with the bytes and T with a state -/
theorem Makes.step (M : Makes b c S) (l : 32 ≤ b.length) {e : Buf} {T : State → State} {G : (Nat → UInt8) → Nat → UInt8} (h : ∀ (f : Nat → UInt8), 32 ≤ c.length → Shows (low8 c) f → Goes c e (G f)) (t : ∀ (f : Nat → UInt8) (g : Nat), g < 4 → piece (G f) g = T (piece f g)) :
    Makes b e fun g => T (S g) := by
  obtain ⟨a, f, L, s, q⟩ := M; obtain ⟨a', L', s'⟩ := h f (by rw [L.length]; exact l) (by rw [L.is]; exact s)
  exact ⟨a', _, L.trans L', s', fun g hg => by rw [t f g hg, q g hg]⟩
theorem Makes.key (M : Makes b c S) (K : Keyed b rk) {r : Nat} (hr : r < 15) : Makes b (Seal.key 8 x (UInt64.ofNat r) 0 c) fun g => AES.addRoundKey (S g) (rk r) := by
  have K' := M.keyed K; obtain ⟨a, f, L, s, q⟩ := M; obtain ⟨k, ⟨a', L', s'⟩, e⟩ := key_goes x K' (by rw [L.is]; exact s) hr
  exact ⟨a', _, L.trans L', s', fun g hg => by rw [piece_add, q g hg, e g hg]⟩
theorem forth_makes (n r : Nat) (e : r + n = 14) (l : 32 ≤ b.length) (K : Keyed b rk) (M : Makes b c S) :
    Makes b (forth n x (UInt64.ofNat r) c) fun g => AES.addRoundKey (AES.shiftRows (AES.subBytes (AES.cipherRounds rk n r (S g)))) (rk 14) := by
  induction n generalizing c r S with
  | zero =>
    obtain rfl : r = 14 := by omega
    exact ((M.step l (fun f l s => sub_goes x l s) fun f g _ => piece_sub f g).step l (fun f l s => shift_goes x l s) fun f g h => piece_shift f h).key x K (by omega)
  | succ n ih =>
    rw [forth, show UInt64.ofNat r + 1 = UInt64.ofNat (r + 1) by simp]
    exact ih (r + 1) (by omega) ((((M.step l (fun f l s => sub_goes x l s) fun f g _ => piece_sub f g).step l (fun f l s => shift_goes x l s) fun f g h => piece_shift f h).step l (fun f l s => mix_goes x l s) fun f g h => piece_mix f h).key x K (by omega))
theorem back_makes (n : Nat) (hn : n ≤ 13) (l : 32 ≤ b.length) (K : Keyed b rk) (M : Makes b c S) :
    Makes b (back n x (UInt64.ofNat n) c) fun g => AES.addRoundKey (AES.invSubBytes (AES.invShiftRows (AES.invCipherRounds rk n n (S g)))) (rk 0) := by
  induction n generalizing c S with
  | zero => exact ((M.step l (fun f l s => unshift_goes x l s) fun f g h => piece_unshift f h).step l (fun f l s => unsub_goes x l s) fun f g _ => piece_unsub f g).key x K (r := 0) (by omega)
  | succ n ih =>
    rw [back, show UInt64.ofNat (n + 1) - 1 = UInt64.ofNat n by simp]
    refine ih (by omega) ?_
    have M1 := ((M.step l (fun f l s => unshift_goes x l s) fun f g h => piece_unshift f h).step l (fun f l s => unsub_goes x l s) fun f g _ => piece_unsub f g).key x K (r := n + 1) (by omega)
    obtain ⟨a, f, L, s, q⟩ := M1
    obtain ⟨a1, L1, s1⟩ := premix_goes x (by rw [L.length]; exact l) (by rw [L.is]; exact s)
    obtain ⟨a2, L2, s2⟩ := mix_goes x (by rw [L1.length, L.length]; exact l) (by rw [L1.is]; exact s1)
    exact ⟨a2, _, (L.trans L1).trans L2, s2, fun g hg => (piece_unmix f hg).trans (congrArg AES.invMixColumns (q g hg))⟩
/-- **with the round keys `rk` in their cells the program does four times `Cipher`, or `InvCipher`** -/
theorem all_makes (e : UInt64) (l : 32 ≤ b.length) (K : Keyed b rk) (M : Makes b c S) : Makes b (all x e c) fun g => if e = 0 then AES.cipher rk (S g) else AES.invCipher rk (S g) := by
  unfold all; by_cases h : e = 0
  · subst h; simp only [ite_true]; exact forth_makes x 13 1 rfl l K (M.key x K (r := 0) (by omega))
  · simp only [h, beq_iff_eq, ite_false]; exact back_makes x 13 (by omega) l K (M.key x K (r := 14) (by omega))
end
end Seal
