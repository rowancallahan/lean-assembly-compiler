-- SPDX-License-Identifier: GPL-2.0-only
import Expand
/-! # `seal.lean` is AES-256 in mode XTS: `seal_is`, at the end -/
set_option autoImplicit false
namespace Seal
open AES (State Word Key)
/-! ## What XTS adds -/
/-- `t`, doubled i times -/
def tw (t : State) : Nat → State | 0 => t | i + 1 => Xts.double (tw t i)
/-- the bytes of all of them, one after the other -/
def tb (t : State) (i : Nat) : UInt8 := (tw t (i / 16)).toList.getD (i % 16) 0
theorem list_piece (f : Nat → UInt8) (g : Nat) {i : Nat} (h : i < 16) : (piece f g).toList.getD i 0 = f (16 * g + i) := by
  have : ∀ (j : Nat), j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] → (piece f g).toList.getD j 0 = f (16 * g + j) := by simp [piece, State.toList]
  exact this i (List.mem_range.2 h)
theorem piece_list (s : State) (f : Nat → UInt8) (g : Nat) (h : ∀ (i : Nat), i < 16 → f (16 * g + i) = s.toList.getD i 0) : piece f g = s := by
  unfold piece; rw [show f (16 * g) = _ from h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide), h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide), h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]; rfl
theorem tb_next (t : State) {i : Nat} (h : 16 ≤ i) : tb t i = (tb t (i - 16) <<< 1) ^^^ (if i % 16 = 0 then (if tb t (i - 1) < 128 then (0 : UInt8) else 0x87) else tb t (i - 17) >>> 7) := by
  have a : tw t (i / 16) = Xts.double (tw t (i / 16 - 1)) := by rw [show i / 16 = i / 16 - 1 + 1 by omega]; rfl
  have b0 : tb t (i - 16) = (tw t (i / 16 - 1)).toList.getD (i % 16) 0 := by unfold tb; rw [show (i - 16) / 16 = i / 16 - 1 by omega, show (i - 16) % 16 = i % 16 by omega]
  rw [b0]; unfold tb; rw [a]; generalize hT : tw t (i / 16 - 1) = T
  have q : ∀ (j : Nat), j < 16 → (Xts.double T).toList.getD j 0 = (T.toList.getD j 0 <<< 1) ^^^ (if j = 0 then (if T.toList.getD 15 0 < 128 then (0 : UInt8) else 0x87) else T.toList.getD (j - 1) 0 >>> 7) := fun j hj => by
    have : ∀ (j : Nat), j ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15] → (Xts.double T).toList.getD j 0 = (T.toList.getD j 0 <<< 1) ^^^ (if j = 0 then (if T.toList.getD 15 0 < 128 then (0 : UInt8) else 0x87) else T.toList.getD (j - 1) 0 >>> 7) := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact this j (List.mem_range.2 hj)
  rw [q _ (Nat.mod_lt _ (by decide))]; congr 1
  by_cases c : i % 16 = 0
  · rw [ite_eq_left c, ite_eq_left c, show (i - 1) / 16 = i / 16 - 1 by omega, show (i - 1) % 16 = 15 by omega, hT]
  · rw [ite_eq_right c, ite_eq_right c, show (i - 17) / 16 = i / 16 - 1 by omega, show (i - 17) % 16 = i % 16 - 1 by omega, hT]
theorem left_byte (a : UInt8) : (a.toUInt64 <<< (1 : UInt64)) &&& (255 : UInt64) = (a <<< 1).toUInt64 := by simpa using each_byte (fun a => (a.toUInt64 <<< (1 : UInt64)) &&& (255 : UInt64) == (a <<< 1).toUInt64) (by decide +kernel) a
theorem out_byte (a : UInt8) : (a.toUInt64 >>> 7) * 0x87 = (if a < 128 then (0 : UInt8) else 0x87).toUInt64 := by simpa using each_byte (fun a => (a.toUInt64 >>> 7) * 0x87 == (if a < 128 then (0 : UInt8) else 0x87).toUInt64) (by decide +kernel) a
theorem right_byte (a : UInt8) : a.toUInt64 >>> (7 : UInt64) = (a >>> 7).toUInt64 := by simp
/-- a step that writes the next byte of a row of bytes from cell 400 on -/
theorem Has.more {b : Buf} (l : b.length = 912) {a : Nat} {f : Nat → UInt8} {t : Nat} (H : Has b a f t) (h : a + t < 912) (j : UInt64) (e : j.toNat = a + t) : Has (bset b j (f t).toUInt64) a f (t + 1) := fun s i hs hi => by
  rw [bget_set]; by_cases q : s = t
  · subst q; rw [ite_eq_left ⟨UInt64.toNat_inj.1 (by omega), by omega⟩]
  · rw [ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega]; exact H s i (by omega) hi
theorem double_is (x : List UInt8) (T : State) (n i : Nat) (h : 16 ≤ i) (e : i + n = 512) {b : Buf} (l : b.length = 912) (H : Has b 400 (tb T) i) : ((double n x (UInt64.ofNat i) b).length = 912) ∧ (Has (double n x (UInt64.ofNat i) b) 400 (tb T) 512) := by
  induction n generalizing i b with
  | zero => obtain rfl : i = 512 := by omega
            exact ⟨l, H⟩
  | succ n ih =>
    have m := num (show i < 2 ^ 64 by omega)
    have at' : ∀ (c : UInt64) (s : Nat), c.toNat < 1000 → s < i → c.toNat + i = 400 + s → bget b (c + UInt64.ofNat i) = (tb T s).toUInt64 := fun c s h1 h2 h3 => H s _ h2 (by rw [UInt64.toNat_add, m]; omega)
    have z : (UInt64.ofNat i % 16 = 0) = (i % 16 = 0) := propext ⟨fun q => by have := congrArg UInt64.toNat q; rw [UInt64.toNat_mod, m] at this; exact this, fun q => UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod, m]; exact q)⟩
    have c : carry x (UInt64.ofNat i) b = (if i % 16 = 0 then (if tb T (i - 1) < 128 then (0 : UInt8) else 0x87) else tb T (i - 17) >>> 7).toUInt64 := by
      unfold carry; simp only [beq_iff_eq, z]; by_cases q : i % 16 = 0
      · rw [ite_eq_left q, ite_eq_left q, at' 399 (i - 1) (by decide) (by omega) (by simp; omega), out_byte]
      · rw [ite_eq_right q, ite_eq_right q, at' 383 (i - 17) (by decide) (by omega) (by simp; omega), right_byte]
    have v : ((bget b (384 + UInt64.ofNat i) <<< 1) &&& 255) ^^^ carry x (UInt64.ofNat i) b = (tb T i).toUInt64 := by
      rw [c, at' 384 (i - 16) (by decide) (by omega) (by simp; omega), left_byte, tb_next T h, UInt8.toUInt64_xor]
    rw [double, v, show UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) by simp]
    exact ih (i + 1) (by omega) (by omega) (by simp [bset, l]) (H.more l (by omega) _ (by rw [UInt64.toNat_add, m]; simp; omega))
/-! ## The number of the block, encrypted -/
theorem zeros_is (x : List UInt8) (n : Nat) (b : Buf) : (zeros n x b).length = b.length + n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [zeros, ih]; simp [bpush]; omega
/-- n bytes go into the planes, that held 0 there -/
theorem Goes.trans {b c e : Buf} {f g : Nat → UInt8} (h : Goes b c f) (h' : Shows (low8 c) f → Goes c e g) : Goes b e g := by
  obtain ⟨a, L, s⟩ := h; obtain ⟨a', L', s'⟩ := h' (by rw [L.is]; exact s); exact ⟨a', L.trans L', s'⟩
theorem number_goes (x : List UInt8) (n j : Nat) (e : j + n = 8) {b : Buf} (l : 32 ≤ b.length) (s : Shows (low8 b) fun i => if i < j then x.getD (72 + i) 0 else 0) :
    Goes b (number n x (UInt64.ofNat j) b) fun i => if i < 8 then x.getD (72 + i) 0 else 0 := by
  induction n generalizing j b with
  | zero => obtain rfl : j = 8 := by omega
            exact ⟨_, ⟨rfl, rfl, fun _ _ => rfl⟩, s⟩
  | succ n ih =>
    have p : (72 + UInt64.ofNat j).toNat = 72 + j := by rw [UInt64.toNat_add, num (show j < 2 ^ 64 by omega)]; simp; omega
    rw [number, rd_is, p, show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) by simp]
    have g := into_goes x (x.getD (72 + j) 0) l s (j := j) (by omega)
    have g' : Goes b (into 8 x (x.getD (72 + j) 0).toUInt64 (UInt64.ofNat j) 0 b) fun i => if i < j + 1 then x.getD (72 + i) 0 else 0 := by
      obtain ⟨a, L, s'⟩ := g; refine ⟨a, L, fun i hi => (s' i hi).trans (congrArg bits ?_)⟩
      by_cases q : i = j
      · subst q; simp
      · simp only [q, ite_false, show (i < j + 1) = (i < j) from propext (by omega)]
    exact g'.trans fun s' => ih (j + 1) (by omega) (by obtain ⟨_, L, _⟩ := g; rw [L.length]; exact l) s'
theorem first_is (x : List UInt8) {f : Nat → UInt8} (n j : Nat) (e : j + n = 16) {b : Buf} (l : b.length = 912) (s : Shows (low8 b) f) (H : Has b 400 f j) : ((first n x (UInt64.ofNat j) b).length = 912) ∧ (Has (first n x (UInt64.ofNat j) b) 400 f 16) := by
  induction n generalizing j b with
  | zero => obtain rfl : j = 16 := by omega
            exact ⟨l, H⟩
  | succ n ih =>
    have p : (400 + UInt64.ofNat j).toNat = 400 + j := by rw [UInt64.toNat_add, num (show j < 2 ^ 64 by omega)]; simp; omega
    rw [first, from_is x s (by omega), show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) by simp]
    refine ih (j + 1) (by omega) (by simp [bset, l]) ?_ (H.more l (by omega) _ p)
    have o : ∀ (i : UInt64), i.toNat < 8 → bget (bset b (400 + UInt64.ofNat j) (f j).toUInt64) i = bget b i := fun i hi => by rw [bget_set, ite_eq_right fun q' => by have := congrArg UInt64.toNat q'.1; omega]
    unfold low8; rw [o 0 (by decide), o 1 (by decide), o 2 (by decide), o 3 (by decide), o 4 (by decide), o 5 (by decide), o 6 (by decide), o 7 (by decide)]; exact s
/-- the cells before the groups: the round keys of the first key, and what XTS adds -/
theorem ready (x : List UInt8) :
    let T := AES.encrypt (Xts.key x 40) (piece (fun i => if i < 8 then x.getD (72 + i) 0 else 0) 0)
    let b := expand x 8 (double 496 x 16 (first 16 x 0 (all x 0 (number 8 x 0 (empty x (expand x 40 (zeros 912 x bnew)))))))
    (b.length = 912) ∧ (Keyed b (AES.roundKey (AES.keyExpansion (Xts.key x 8)))) ∧ (Has b 400 (tb T) 512) := by
  dsimp only
  obtain ⟨a1, a2, _⟩ := expand_is x 40 (by decide) (b := zeros 912 x bnew) (by rw [zeros_is]; rfl)
  rw [show UInt64.ofNat 40 = 40 from rfl] at a1 a2; revert a1 a2; generalize expand x 40 (zeros 912 x bnew) = b0; intro a1 a2
  obtain ⟨p, L, s⟩ := (empty_goes x b0 (by omega)).trans fun s => number_goes x 8 0 rfl (by obtain ⟨_, L, _⟩ := empty_goes x b0 (by omega); rw [L.length]; omega) fun i hi => by rw [s i hi]; simp
  rw [show UInt64.ofNat 0 = 0 from rfl] at L; revert L; generalize number 8 x 0 (empty x b0) = b1; intro L
  obtain ⟨p', f, L', s', q⟩ := all_makes x 0 (by omega) a2 (⟨p, _, L, s, fun _ _ => rfl⟩ : Makes b0 b1 fun g => piece (fun i => if i < 8 then x.getD (72 + i) 0 else 0) g)
  have q0 := q 0 (by decide); simp only [ite_true] at q0
  revert L' ; generalize all x 0 b1 = b2; intro L'
  obtain ⟨c1, c2⟩ := first_is x 16 0 rfl (b := b2) (by rw [L'.length]; exact a1) (by rw [L'.is]; exact s') fun t _ h => absurd h (Nat.not_lt_zero _)
  rw [show UInt64.ofNat 0 = 0 from rfl] at c1 c2; revert c1 c2; generalize first 16 x 0 b2 = b3; intro c1 c2
  obtain ⟨d1, d2⟩ := double_is x (AES.encrypt (Xts.key x 40) (piece (fun i => if i < 8 then x.getD (72 + i) 0 else 0) 0)) 496 16 (by decide) rfl c1 fun t i ht hi => by
    rw [c2 t i ht hi]; congr 1; unfold tb; rw [show t / 16 = 0 by omega, Nat.mod_eq_of_lt ht]; show f t = (AES.cipher _ _).toList.getD t 0; rw [← q0, list_piece f 0 ht, Nat.zero_add]
  rw [show UInt64.ofNat 16 = 16 from rfl] at d1 d2; revert d1 d2; generalize double 496 x 16 b3 = b4; intro d1 d2
  obtain ⟨e1, e2, e3⟩ := expand_is x 8 (by decide) d1
  exact ⟨e1, e2, fun t i ht hi => (e3 i (by omega)).trans (d2 t i ht hi)⟩
/-! ## 64 bytes at a time -/
theorem Low.has {b c : Buf} {a : W} (L : Low b c a) {f : Nat → UInt8} {n : Nat} (H : Has b 400 f n) : Has c 400 f n := fun t i ht hi => (L.rest i (by omega)).trans (H t i ht hi)
theorem take_goes (x : List UInt8) (T : State) (i0 : Nat) (h0 : i0 + 64 ≤ 512) (n j : Nat) (e : j + n = 64) {b : Buf} (l : 32 ≤ b.length) (H : Has b 400 (tb T) 512) (s : Shows (low8 b) fun i => if i < j then x.getD (80 + i0 + i) 0 ^^^ tb T (i0 + i) else 0) :
    Goes b (take n x (UInt64.ofNat i0) (UInt64.ofNat j) b) fun i => x.getD (80 + i0 + i) 0 ^^^ tb T (i0 + i) := by
  induction n generalizing j b with
  | zero => exact ⟨_, ⟨rfl, rfl, fun _ _ => rfl⟩, fun i hi => by rw [show take 0 x _ _ b = b from rfl, s i hi]; dsimp only; rw [ite_eq_left (by omega)]⟩
  | succ n ih =>
    have m0 := num (show i0 < 2 ^ 64 by omega); have m1 := num (show j < 2 ^ 64 by omega)
    have p : (80 + UInt64.ofNat i0 + UInt64.ofNat j).toNat = 80 + i0 + j := by rw [UInt64.toNat_add, UInt64.toNat_add, m0, m1]; simp; omega
    have c : bget b (400 + UInt64.ofNat i0 + UInt64.ofNat j) = (tb T (i0 + j)).toUInt64 := H _ _ (by omega) (by rw [UInt64.toNat_add, UInt64.toNat_add, m0, m1]; simp; omega)
    rw [take, rd_is, p, c, ← UInt8.toUInt64_xor, show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) by simp]
    obtain ⟨a, L, s'⟩ := into_goes x (x.getD (80 + i0 + j) 0 ^^^ tb T (i0 + j)) l s (j := j) (by omega)
    have g' : Goes b (into 8 x (x.getD (80 + i0 + j) 0 ^^^ tb T (i0 + j)).toUInt64 (UInt64.ofNat j) 0 b) fun i => if i < j + 1 then x.getD (80 + i0 + i) 0 ^^^ tb T (i0 + i) else 0 := by
      refine ⟨a, L, fun i hi => (s' i hi).trans (congrArg bits ?_)⟩
      by_cases q : i = j
      · subst q; simp
      · simp only [q, ite_false, show (i < j + 1) = (i < j) from propext (by omega)]
    exact g'.trans fun s' => ih (j + 1) (by omega) (by rw [L.length]; exact l) (L.has H) s'
theorem give_is (x : List UInt8) (T : State) (i0 : Nat) (h0 : i0 + 64 ≤ 512) {b : Buf} {f : Nat → UInt8} (s : Shows (low8 b) f) (H : Has b 400 (tb T) 512) (n j : Nat) (e : j + n = 64) (o : List UInt8) :
    give n x (UInt64.ofNat i0) (UInt64.ofNat j) b o = o ++ (List.range' j n).map fun i => f i ^^^ tb T (i0 + i) := by
  induction n generalizing j o with
  | zero => simp [give]
  | succ n ih =>
    have c : bget b (400 + UInt64.ofNat i0 + UInt64.ofNat j) = (tb T (i0 + j)).toUInt64 := H _ _ (by omega) (by rw [UInt64.toNat_add, UInt64.toNat_add, num (show i0 < 2 ^ 64 by omega), num (show j < 2 ^ 64 by omega)]; simp; omega)
    rw [give, from_is x s (by omega), c, ← UInt8.toUInt64_xor, show UInt64.ofNat j + 1 = UInt64.ofNat (j + 1) by simp, ih (j + 1) (by omega), List.range'_succ, List.map_cons]
    simp [put]
theorem block_drop (l : List UInt8) (a i : Nat) : Xts.block (l.drop a) i = Xts.block l (a + i) := by
  have e : ∀ (k : Nat), (l.drop a).getD (i + k) 0 = l.getD (a + i + k) 0 := fun k => by simp [List.getD_eq_getElem?_getD, Nat.add_assoc]
  unfold Xts.block; simp only [e]
theorem four_out (h : Nat → UInt8) : (List.range' 0 64).map h = (piece h 0).toList ++ ((piece h 1).toList ++ ((piece h 2).toList ++ ((piece h 3).toList ++ []))) := rfl
theorem pieces4 (F : State → State) (m : Nat) (t : State) (p : List UInt8) : Xts.pieces F (m + 4) t p =
    (F (Xts.block p 0 ^^^ t) ^^^ t).toList ++ ((F (Xts.block (p.drop 16) 0 ^^^ Xts.double t) ^^^ Xts.double t).toList ++ ((F (Xts.block ((p.drop 16).drop 16) 0 ^^^ Xts.double (Xts.double t)) ^^^ Xts.double (Xts.double t)).toList ++
      ((F (Xts.block (((p.drop 16).drop 16).drop 16) 0 ^^^ Xts.double (Xts.double (Xts.double t))) ^^^ Xts.double (Xts.double (Xts.double t))).toList ++ Xts.pieces F m (Xts.double (Xts.double (Xts.double (Xts.double t)))) ((((p.drop 16).drop 16).drop 16).drop 16)))) := rfl
theorem piece_tb (T : State) (k g : Nat) : piece (fun i => tb T (64 * k + i)) g = tw T (4 * k + g) := piece_list _ _ _ fun i hi => by unfold tb; rw [show (64 * k + (16 * g + i)) / 16 = 4 * k + g by omega, show (64 * k + (16 * g + i)) % 16 = i by omega]
theorem piece_in (x : List UInt8) (k g : Nat) : piece (fun i => x.getD (80 + 64 * k + i) 0) g = Xts.block x (80 + 64 * k + 16 * g) := by unfold piece Xts.block; simp only [Nat.add_assoc]; rfl
theorem groups_is (x : List UInt8) (e : UInt64) (T : State) (rk : Nat → State) (G : Nat) (hG : G ≤ 8) (len' : x.length = 80 + 64 * G) (n k : Nat) (hk : k + n = 8) (h : k ≤ G) {b : Buf} (l : b.length = 912) (K : Keyed b rk) (H : Has b 400 (tb T) 512) (o : List UInt8) :
    groups n x e (UInt64.ofNat (64 * k)) b o = o ++ Xts.pieces (fun s => if e = 0 then AES.cipher rk s else AES.invCipher rk s) (4 * (G - k)) (tw T (4 * k)) (x.drop (80 + 64 * k)) := by
  induction n generalizing k b o with
  | zero => obtain rfl : k = G := by omega
            rw [Nat.sub_self]; simp [groups, Xts.pieces]
  | succ n ih =>
    have c : (80 + UInt64.ofNat (64 * k) < len x) = (k < G) := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, num (show 64 * k < 2 ^ 64 by omega), show (len x).toNat = x.length % 2 ^ 64 by simp [len], len']; simp; omega
    rw [groups]; simp only [c]
    by_cases q : k < G
    · rw [ite_eq_left q]
      obtain ⟨a1, L1, s1⟩ := (empty_goes x b (by omega)).trans fun s => take_goes x T (64 * k) (by omega) 64 0 rfl (by obtain ⟨_, L, _⟩ := empty_goes x b (by omega); rw [L.length]; omega) (by obtain ⟨_, L, _⟩ := empty_goes x b (by omega); exact L.has H) fun i hi => by rw [s i hi]; simp
      rw [show UInt64.ofNat 0 = 0 from rfl] at L1; revert L1; generalize take 64 x (UInt64.ofNat (64 * k)) 0 (empty x b) = b1; intro L1
      obtain ⟨a2, f, L2, s2, p2⟩ := all_makes x e (by omega) K (⟨a1, _, L1, s1, fun _ _ => rfl⟩ : Makes b b1 fun g => piece (fun i => x.getD (80 + 64 * k + i) 0 ^^^ tb T (64 * k + i)) g)
      revert L2; generalize all x e b1 = b2; intro L2
      have gv := give_is x T (64 * k) (by omega) (by rw [L2.is]; exact s2) (L2.has H) 64 0 rfl o
      rw [show UInt64.ofNat 0 = 0 from rfl] at gv
      rw [gv, show UInt64.ofNat (64 * k) + 64 = UInt64.ofNat (64 * (k + 1)) by rw [Nat.mul_add]; simp, ih (k + 1) (by omega) (by omega) (by rw [L2.length]; exact l) (L2.keyed K) (L2.has H)]
      have S : ∀ (g : Nat), g < 4 → piece (fun i => f i ^^^ tb T (64 * k + i)) g = (if e = 0 then AES.cipher rk (Xts.block x (80 + 64 * k + 16 * g) ^^^ tw T (4 * k + g)) else AES.invCipher rk (Xts.block x (80 + 64 * k + 16 * g) ^^^ tw T (4 * k + g))) ^^^ tw T (4 * k + g) := fun g hg => by
        have a := piece_add f (fun i => tb T (64 * k + i)) g; have a' := piece_add (fun i => x.getD (80 + 64 * k + i) 0) (fun i => tb T (64 * k + i)) g
        rw [piece_tb] at a a'; rw [piece_in] at a'; rw [a, p2 g hg]; dsimp only; rw [a']; rfl
      rw [show 4 * (G - k) = 4 * (G - (k + 1)) + 4 by omega, pieces4, four_out, S 0 (by decide), S 1 (by decide), S 2 (by decide), S 3 (by decide)]
      simp only [block_drop, List.drop_drop, List.append_assoc, List.nil_append, Nat.add_zero, Nat.mul_zero, Nat.mul_one, Nat.reduceMul]
      rw [show 4 * (k + 1) = 4 * k + 4 by omega, show 80 + 64 * (k + 1) = 80 + 64 * k + 64 by omega]; rfl
    · obtain rfl : k = G := by omega
      rw [ite_eq_right q, Nat.sub_self]; simp [Xts.pieces]
/-! ## The whole program -/
/-- the input: what to do, 7 zeros, the key, the number of the block, the bytes -/
def input (e : UInt8) (k : List UInt8) (n : Nat) (p : List UInt8) : List UInt8 := e :: List.replicate 7 0 ++ (k ++ ((List.range 8).map (fun i => (n / 256 ^ i).toUInt8) ++ p))
theorem at_input (e : UInt8) {k : List UInt8} (hk : k.length = 64) (n : Nat) (p : List UInt8) :
    ((input e k n p).getD 0 0 = e) ∧ (∀ (i : Nat), i < 64 → (input e k n p).getD (8 + i) 0 = k.getD i 0) ∧ (∀ (i : Nat), i < 8 → (input e k n p).getD (72 + i) 0 = (n / 256 ^ i).toUInt8) ∧ ((input e k n p).drop 80 = p) ∧ ((input e k n p).length = 80 + p.length) := by
  have l : (e :: List.replicate 7 0).length = 8 := rfl
  have a : ∀ (i : Nat), (input e k n p).getD (8 + i) 0 = (k ++ ((List.range 8).map (fun i => (n / 256 ^ i).toUInt8) ++ p)).getD i 0 := fun i => by
    unfold input; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [l]; omega), l, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  refine ⟨rfl, fun i hi => ?_, fun i hi => ?_, ?_, by simp [input, hk]; omega⟩
  · rw [a, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
  · rw [show 72 + i = 8 + (64 + i) by omega, a, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hk, Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hi), List.getElem?_map, List.getElem?_range hi]; rfl
  · have z : (List.map (fun i => (n / 256 ^ i).toUInt8) (List.range 8)).length = 8 := rfl
    unfold input; rw [List.drop_append, List.drop_append, List.drop_append, l, hk, z, List.drop_eq_nil_of_le (by rw [l]; decide), List.drop_eq_nil_of_le (by rw [hk]; decide), List.drop_eq_nil_of_le (by rw [z]; decide)]; rfl
/-- what the program has made before it looks at it -/
theorem seal_core (e : UInt8) {k p : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hp : p.length % 64 = 0) (small : p.length ≤ 512) :
    m (input e k n p) = let o := if e = 0 then Xts.encrypt k n p else Xts.decrypt k n p; if e = 2 then look (input e k n p) o else o := by
  obtain ⟨i0, ik, inum, ip, il⟩ := at_input e hk n p
  revert i0 ik inum ip il; generalize input e k n p = x; intro i0 ik inum ip il
  obtain ⟨G, hG⟩ : ∃ (G : Nat), p.length = 64 * G := ⟨p.length / 64, by omega⟩
  have ln : (len x).toNat = 80 + 64 * G := by simp [len, il, hG]; omega
  have good : (len x < 80 || 592 < len x || (len x - 80) % 64 != 0) = false := by
    have h1 : ¬ len x < 80 := by rw [UInt64.lt_iff_toNat_lt, ln]; simp
    have h2 : ¬ 592 < len x := by rw [UInt64.lt_iff_toNat_lt, ln]; simp; omega
    have h3 : (len x - 80) % 64 = 0 := UInt64.toNat_inj.1 (by rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [ln]; simp)), ln]; simp)
    simp [h1, h2, h3]
  have key_same : ∀ (a c : Nat), (∀ (i : Nat), i < 32 → x.getD (a + i) 0 = k.getD (c + i) 0) → Xts.key x a = Xts.key k c := fun a c h => by
    have q : ∀ (i j : Nat), 4 * i + j < 32 → x.getD (a + 4 * i + j) 0 = k.getD (c + 4 * i + j) 0 := fun i j hij => by rw [Nat.add_assoc, h _ hij, Nat.add_assoc]
    have q0 : ∀ (i : Nat), 4 * i < 32 → x.getD (a + 4 * i) 0 = k.getD (c + 4 * i) 0 := fun i hi => h _ hi
    unfold Xts.key; simp only [q0 0 (by decide), q0 1 (by decide), q0 2 (by decide), q0 3 (by decide), q0 4 (by decide), q0 5 (by decide), q0 6 (by decide), q0 7 (by decide),
      q 0 1 (by decide), q 0 2 (by decide), q 0 3 (by decide), q 1 1 (by decide), q 1 2 (by decide), q 1 3 (by decide), q 2 1 (by decide), q 2 2 (by decide), q 2 3 (by decide), q 3 1 (by decide), q 3 2 (by decide), q 3 3 (by decide),
      q 4 1 (by decide), q 4 2 (by decide), q 4 3 (by decide), q 5 1 (by decide), q 5 2 (by decide), q 5 3 (by decide), q 6 1 (by decide), q 6 2 (by decide), q 6 3 (by decide), q 7 1 (by decide), q 7 2 (by decide), q 7 3 (by decide)]
  have k0 : Xts.key x 8 = Xts.key k 0 := key_same 8 0 fun i hi => by rw [ik i (by omega), Nat.zero_add]
  have k1 : Xts.key x 40 = Xts.key k 32 := key_same 40 32 fun i hi => by rw [show 40 + i = 8 + (32 + i) by omega, ik _ (by omega)]
  have num' : piece (fun i => if i < 8 then x.getD (72 + i) 0 else 0) 0 = Xts.number n := by
    have big : ∀ (i : Nat), 8 ≤ i → n / 256 ^ i = 0 := fun i hi => Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hn (Nat.le_trans (by decide : 2 ^ 64 ≤ 256 ^ 8) (Nat.pow_le_pow_right (by decide) hi)))
    have e : (fun i => if i < 8 then x.getD (72 + i) 0 else 0) = fun i => (n / 256 ^ i).toUInt8 := funext fun i => by
      by_cases h : i < 8
      · rw [ite_eq_left h, inum i h]
      · rw [ite_eq_right h, big i (by omega)]; rfl
    rw [e]; rfl
  have R := ready x; dsimp only at R; obtain ⟨r1, r2, r3⟩ := R
  have g := groups_is x (rd x 0) _ _ G (by omega) (by rw [il, hG]) 8 0 rfl (Nat.zero_le _) r1 r2 r3 []
  have y : (rd x 0 = 2) = (e = 2) := by rw [rd_is, show x.getD (0 : UInt64).toNat 0 = e from i0]; exact propext ⟨fun q => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat q), fun q => by rw [q]; rfl⟩
  unfold m; rw [good]; simp only [Bool.false_eq_true, ite_false, beq_iff_eq, y]
  suffices q : groups 8 x (rd x 0) 0 (expand x 8 (double 496 x 16 (first 16 x 0 (all x 0 (number 8 x 0 (empty x (expand x 40 (zeros 912 x bnew)))))))) [] = if e = 0 then Xts.encrypt k n p else Xts.decrypt k n p by rw [q]
  refine Eq.trans g ?_
  have z : (rd x 0 = 0) = (e = 0) := by rw [rd_is, show x.getD (0 : UInt64).toNat 0 = e from i0]; exact propext ⟨fun q => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat q), fun q => by rw [q]; rfl⟩
  simp only [z, List.nil_append, Nat.sub_zero, Nat.mul_zero, Nat.add_zero, ip, k0, k1, num']
  unfold Xts.encrypt Xts.decrypt Xts.tweak; rw [show p.length / 16 = 4 * G by omega]
  by_cases q : e = 0
  · simp only [q, ite_true]; rfl
  · simp only [q, ite_false]; rfl
/-- **`seal.lean` is AES-256 in mode XTS**, for each key of 64 bytes, each number of a block below 2^64, and up to 512 bytes, a multiple of 64. `e` is 0 or 1 -/
theorem seal_is (e : UInt8) (e2 : e ≠ 2) {k p : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hp : p.length % 64 = 0) (small : p.length ≤ 512) :
    m (input e k n p) = if e = 0 then Xts.encrypt k n p else Xts.decrypt k n p := by rw [seal_core e hk hn hp small]; simp only [e2, ite_false]
/-! ## The look at the header -/
theorem any_is (x : List UInt8) (o : List UInt8) (n i : Nat) (h : i + n < 2 ^ 32) (a : UInt64) : (any n x o (UInt64.ofNat i) a = 0) = ((a = 0) ∧ (∀ (j : Nat), j < n → o.getD (i + j) 0 = 0)) := by
  induction n generalizing i a with
  | zero => simp [any]
  | succ n ih =>
    rw [any, show UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) by simp, ih (i + 1) (by omega), rd_is, num (show i < 2 ^ 64 by omega)]
    have o' : (a ||| (o.getD i 0).toUInt64 = 0) = ((a = 0) ∧ (o.getD i 0 = 0)) := propext ⟨fun q => by
        have := congrArg UInt64.toNat q; rw [UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl, Nat.or_eq_zero_iff] at this
        exact ⟨UInt64.toNat_inj.1 this.1, UInt8.toNat_inj.1 (by simpa using this.2)⟩, fun q => by rw [q.1, q.2]; rfl⟩
    rw [o']; refine propext ⟨fun q => ⟨q.1.1, fun j hj => ?_⟩, fun q => ⟨⟨q.1, q.2 0 (by omega)⟩, fun j hj => by have := q.2 (j + 1) (by omega); rwa [show i + (j + 1) = i + 1 + j by omega] at this⟩⟩
    rcases Nat.eq_zero_or_pos j with rfl | z
    · exact q.1.2
    · have := q.2 (j - 1) (by omega); rwa [show i + 1 + (j - 1) = i + j by omega] at this
theorem tell_is (x : List UInt8) (o : List UInt8) (n i : Nat) (h : i + n ≤ o.length) (h' : i + n < 2 ^ 32) (r : List UInt8) : tell n x o (UInt64.ofNat i) r = r ++ (o.drop i).take n := by
  induction n generalizing i r with
  | zero => simp [tell]
  | succ n ih =>
    rw [tell, show UInt64.ofNat i + 1 = UInt64.ofNat (i + 1) by simp, ih (i + 1) (by omega) (by omega), rd_is, num (show i < 2 ^ 64 by omega), List.drop_eq_getElem_cons (show i < o.length by omega), List.take_succ_cons]
    simp [put, List.getD_eq_getElem?_getD, show i < o.length by omega]
/-- the last 384 of 448 bytes are zeros -/
def Zeros (d : List UInt8) : Prop := d.drop 64 = List.replicate 384 0
instance (d : List UInt8) : Decidable (Zeros d) := inferInstanceAs (Decidable (_ = _))
theorem look_is (x d : List UInt8) (h : d.length = 448) : look x d = if Zeros d then 1 :: d.take 64 else [0] := by
  have a : (any 384 x d 64 0 = 0) = Zeros d := by
    rw [show (64 : UInt64) = UInt64.ofNat 64 from rfl, any_is x d 384 64 (by decide)]
    refine propext ⟨fun q => List.ext_getElem? fun j => ?_, fun q => ⟨rfl, fun j hj => ?_⟩⟩
    · by_cases hj : j < 384
      · have := q.2 j hj; rw [List.getElem?_drop, List.getElem?_replicate, ite_eq_left hj]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this; rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some this
      · rw [List.getElem?_eq_none (by rw [List.length_drop]; omega), List.getElem?_eq_none (by rw [List.length_replicate]; omega)]
    · have := congrArg (fun (l : List UInt8) => l.getD j 0) q; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_replicate, hj, ite_true] at this; rw [List.getD_eq_getElem?_getD]; exact this
  unfold look; simp only [beq_iff_eq, a]; split
  · rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, tell_is x d 64 0 (by omega) (by decide)]; rfl
  · rfl
/-- **with 2 the program decrypts 448 bytes, and answers 1 and the first 64 of them exactly if the others are zeros, else 0** -/
theorem look_at {k c : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hc : c.length = 448) : m (input 2 k n c) = if Zeros (Xts.decrypt k n c) then 1 :: (Xts.decrypt k n c).take 64 else [0] := by
  rw [seal_core 2 hk hn (by rw [hc]) (by omega)]; show look _ (Xts.decrypt k n c) = _
  exact look_is _ _ (by rw [Xts.decrypt, Xts.pieces_length, hc])
end Seal
