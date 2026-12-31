-- SPDX-License-Identifier: GPL-2.0-only
import ProgramSeal
import AES.SBox
/-! # The planes of `seal.lean`: bit j of plane k is bit k of byte j
The straight pieces of the program, on eight numbers `V α`, for each type with `xor` and `and`. For `UInt64` this is the program (`mul_is` and the others: both sides are the same by definition). For `Bool` it is one byte, and `lane j` leads from the first to the second: so what a piece does with the 64 bytes at once is what it does with each of them -/
set_option autoImplicit false
set_option maxRecDepth 100000
namespace Seal
structure V (α : Type) where
  (p0 p1 p2 p3 p4 p5 p6 p7 : α)
deriving DecidableEq
namespace V
variable {α : Type} [XorOp α] [AndOp α]
def map {β : Type} (f : α → β) (a : V α) : V β := ⟨f a.p0, f a.p1, f a.p2, f a.p3, f a.p4, f a.p5, f a.p6, f a.p7⟩
def add (a b : V α) : V α := ⟨a.p0 ^^^ b.p0, a.p1 ^^^ b.p1, a.p2 ^^^ b.p2, a.p3 ^^^ b.p3, a.p4 ^^^ b.p4, a.p5 ^^^ b.p5, a.p6 ^^^ b.p6, a.p7 ^^^ b.p7⟩
/-- the product in GF(2^8) -/
def mul (a c : V α) : V α :=
  let h14 := (a.p7 &&& c.p7)
  let h13 := (a.p6 &&& c.p7) ^^^ (a.p7 &&& c.p6)
  let h12 := (a.p5 &&& c.p7) ^^^ (a.p6 &&& c.p6) ^^^ (a.p7 &&& c.p5)
  let h11 := (a.p4 &&& c.p7) ^^^ (a.p5 &&& c.p6) ^^^ (a.p6 &&& c.p5) ^^^ (a.p7 &&& c.p4)
  let h10 := (a.p3 &&& c.p7) ^^^ (a.p4 &&& c.p6) ^^^ (a.p5 &&& c.p5) ^^^ (a.p6 &&& c.p4) ^^^ (a.p7 &&& c.p3) ^^^ h14
  let h9 := (a.p2 &&& c.p7) ^^^ (a.p3 &&& c.p6) ^^^ (a.p4 &&& c.p5) ^^^ (a.p5 &&& c.p4) ^^^ (a.p6 &&& c.p3) ^^^ (a.p7 &&& c.p2) ^^^ h13 ^^^ h14
  let h8 := (a.p1 &&& c.p7) ^^^ (a.p2 &&& c.p6) ^^^ (a.p3 &&& c.p5) ^^^ (a.p4 &&& c.p4) ^^^ (a.p5 &&& c.p3) ^^^ (a.p6 &&& c.p2) ^^^ (a.p7 &&& c.p1) ^^^ h12 ^^^ h13
  ⟨(a.p0 &&& c.p0) ^^^ h8, (a.p0 &&& c.p1) ^^^ (a.p1 &&& c.p0) ^^^ h8 ^^^ h9, (a.p0 &&& c.p2) ^^^ (a.p1 &&& c.p1) ^^^ (a.p2 &&& c.p0) ^^^ h9 ^^^ h10, (a.p0 &&& c.p3) ^^^ (a.p1 &&& c.p2) ^^^ (a.p2 &&& c.p1) ^^^ (a.p3 &&& c.p0) ^^^ h8 ^^^ h10 ^^^ h11, (a.p0 &&& c.p4) ^^^ (a.p1 &&& c.p3) ^^^ (a.p2 &&& c.p2) ^^^ (a.p3 &&& c.p1) ^^^ (a.p4 &&& c.p0) ^^^ h8 ^^^ h9 ^^^ h11 ^^^ h12, (a.p0 &&& c.p5) ^^^ (a.p1 &&& c.p4) ^^^ (a.p2 &&& c.p3) ^^^ (a.p3 &&& c.p2) ^^^ (a.p4 &&& c.p1) ^^^ (a.p5 &&& c.p0) ^^^ h9 ^^^ h10 ^^^ h12 ^^^ h13, (a.p0 &&& c.p6) ^^^ (a.p1 &&& c.p5) ^^^ (a.p2 &&& c.p4) ^^^ (a.p3 &&& c.p3) ^^^ (a.p4 &&& c.p2) ^^^ (a.p5 &&& c.p1) ^^^ (a.p6 &&& c.p0) ^^^ h10 ^^^ h11 ^^^ h13 ^^^ h14, (a.p0 &&& c.p7) ^^^ (a.p1 &&& c.p6) ^^^ (a.p2 &&& c.p5) ^^^ (a.p3 &&& c.p4) ^^^ (a.p4 &&& c.p3) ^^^ (a.p5 &&& c.p2) ^^^ (a.p6 &&& c.p1) ^^^ (a.p7 &&& c.p0) ^^^ h11 ^^^ h12 ^^^ h14⟩
def sqr (a : V α) : V α := ⟨a.p0 ^^^ a.p4 ^^^ a.p6, a.p4 ^^^ a.p6 ^^^ a.p7, a.p1 ^^^ a.p5, a.p4 ^^^ a.p5 ^^^ a.p6 ^^^ a.p7, a.p2 ^^^ a.p4 ^^^ a.p7, a.p5 ^^^ a.p6, a.p3 ^^^ a.p5, a.p6 ^^^ a.p7⟩
/-- a^254 -/
def inv (a : V α) : V α :=
  let a2 := sqr a; let a3 := mul a2 a; let a12 := sqr (sqr a3); let a15 := mul a12 a3
  mul (mul (sqr (sqr (sqr (sqr a15)))) a12) a2
/-- the affine maps of FIPS 197, (5.1) and (5.16); `e`: all bits are 1 -/
def aff (e : α) (a : V α) : V α := ⟨a.p0 ^^^ a.p4 ^^^ a.p5 ^^^ a.p6 ^^^ a.p7 ^^^ e, a.p1 ^^^ a.p5 ^^^ a.p6 ^^^ a.p7 ^^^ a.p0 ^^^ e, a.p2 ^^^ a.p6 ^^^ a.p7 ^^^ a.p0 ^^^ a.p1, a.p3 ^^^ a.p7 ^^^ a.p0 ^^^ a.p1 ^^^ a.p2, a.p4 ^^^ a.p0 ^^^ a.p1 ^^^ a.p2 ^^^ a.p3, a.p5 ^^^ a.p1 ^^^ a.p2 ^^^ a.p3 ^^^ a.p4 ^^^ e, a.p6 ^^^ a.p2 ^^^ a.p3 ^^^ a.p4 ^^^ a.p5 ^^^ e, a.p7 ^^^ a.p3 ^^^ a.p4 ^^^ a.p5 ^^^ a.p6⟩
def unaff (e : α) (a : V α) : V α := ⟨a.p2 ^^^ a.p5 ^^^ a.p7 ^^^ e, a.p3 ^^^ a.p6 ^^^ a.p0, a.p4 ^^^ a.p7 ^^^ a.p1 ^^^ e, a.p5 ^^^ a.p0 ^^^ a.p2, a.p6 ^^^ a.p1 ^^^ a.p3, a.p7 ^^^ a.p2 ^^^ a.p4, a.p0 ^^^ a.p3 ^^^ a.p5, a.p1 ^^^ a.p4 ^^^ a.p6⟩
/-- times 2; `a` plus 4 times `u` -/
def two (t : V α) : V α := ⟨t.p7, t.p0 ^^^ t.p7, t.p1, t.p2 ^^^ t.p7, t.p3 ^^^ t.p7, t.p4, t.p5, t.p6⟩
def plus4 (a u : V α) : V α := ⟨a.p0 ^^^ u.p6, a.p1 ^^^ u.p6 ^^^ u.p7, a.p2 ^^^ u.p0 ^^^ u.p7, a.p3 ^^^ u.p1 ^^^ u.p6, a.p4 ^^^ u.p2 ^^^ u.p6 ^^^ u.p7, a.p5 ^^^ u.p3 ^^^ u.p7, a.p6 ^^^ u.p4, a.p7 ^^^ u.p5⟩
end V
/-! ## The program is this, on the cells of its buffer -/
abbrev W := V UInt64
def get8 (b : Buf) (d : UInt64) : W := ⟨bget b (d + 0), bget b (d + 1), bget b (d + 2), bget b (d + 3), bget b (d + 4), bget b (d + 5), bget b (d + 6), bget b (d + 7)⟩
def put8 (b : Buf) (d : UInt64) (a : W) : Buf := bset (bset (bset (bset (bset (bset (bset (bset b (d + 0) a.p0) (d + 1) a.p1) (d + 2) a.p2) (d + 3) a.p3) (d + 4) a.p4) (d + 5) a.p5) (d + 6) a.p6) (d + 7) a.p7
def ones : UInt64 := 0xFFFFFFFFFFFFFFFF
def low8 (b : Buf) : W := ⟨bget b 0, bget b 1, bget b 2, bget b 3, bget b 4, bget b 5, bget b 6, bget b 7⟩
def set8 (b : Buf) (a : W) : Buf := bset (bset (bset (bset (bset (bset (bset (bset b 0 a.p0) 1 a.p1) 2 a.p2) 3 a.p3) 4 a.p4) 5 a.p5) 6 a.p6) 7 a.p7
theorem low8_get (b : Buf) : low8 b = get8 b 0 := rfl
theorem set8_put (b : Buf) (a : W) : set8 b a = put8 b 0 a := rfl
theorem mul_is (x : List UInt8) (d p q : UInt64) (b : Buf) : mul x d p q b = put8 b d ((get8 b p).mul (get8 b q)) := rfl
theorem sqr_is (x : List UInt8) (d p : UInt64) (b : Buf) : sqr x d p b = put8 b d (get8 b p).sqr := rfl
seal inv in
theorem sub_is (x : List UInt8) (b : Buf) : sub x b = set8 (inv x b) ((low8 (inv x b)).aff ones) := rfl
seal inv in
theorem unsub_is (x : List UInt8) (b : Buf) : unsub x b = inv x (set8 b ((low8 b).unaff ones)) := rfl
theorem shift_is (x : List UInt8) (b : Buf) : shift x b = set8 b ((low8 b).map (rows x)) := rfl
theorem unshift_is (x : List UInt8) (b : Buf) : unshift x b = set8 b ((low8 b).map (unrows x)) := rfl
theorem premix_is (x : List UInt8) (b : Buf) : premix x b = set8 b (V.plus4 (low8 b) (V.add (low8 b) ((low8 b).map (second x)))) := rfl
theorem mix_is (x : List UInt8) (b : Buf) : mix x b = set8 b (let n := (low8 b).map (next x); let t := V.add (low8 b) n; V.add (V.add t.two n) (t.map (second x))) := rfl
/-! ## Cells -/
theorem bget_set (b : Buf) (i j v : UInt64) : bget (bset b i v) j = if i = j ∧ i.toNat < b.length then v else bget b j := by
  unfold bget bset; rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases e : i = j
  · subst e; by_cases l : i.toNat < b.length
    · simp [l]
    · simp [l]
  · rw [ite_eq_right (fun h => e (UInt64.toNat_inj.1 h)), ite_eq_right (fun h => e h.1)]
theorem put8_length (b : Buf) (d : UInt64) (a : W) : (put8 b d a).length = b.length := by simp [put8, bset]
/-- a cell that is none of the eight -/
theorem put8_other (b : Buf) (d : UInt64) (a : W) (j : UInt64) (hd : d.toNat < 2 ^ 32) (h : j.toNat < d.toNat ∨ d.toNat + 8 ≤ j.toNat) : bget (put8 b d a) j = bget b j := by
  have ne : ∀ (k : UInt64), k.toNat < 8 → d + k ≠ j := fun k hk e => by have := congrArg UInt64.toNat e; rw [UInt64.toNat_add] at this; omega
  unfold put8; simp only [bget_set, ne 0 (by decide), ne 1 (by decide), ne 2 (by decide), ne 3 (by decide), ne 4 (by decide), ne 5 (by decide), ne 6 (by decide), ne 7 (by decide), false_and, ite_false]
theorem get8_put (b : Buf) (d : UInt64) (a : W) (h : d.toNat + 8 ≤ b.length) (hd : d.toNat < 2 ^ 32) : get8 (put8 b d a) d = a := by
  have l : ∀ (k : UInt64), k.toNat < 8 → (d + k).toNat < b.length := fun k hk => by rw [UInt64.toNat_add]; omega
  have s : ∀ (c : Buf) (i v : UInt64), (bset c i v).length = c.length := fun c i v => by simp [bset]
  have yes : ∀ (c : Buf) (i v : UInt64), i.toNat < c.length → bget (bset c i v) i = v := fun c i v h => by rw [bget_set, ite_eq_left ⟨rfl, h⟩]
  have no : ∀ (c : Buf) (i k v : UInt64), i ≠ k → bget (bset c (d + i) v) (d + k) = bget c (d + k) := fun c i k v h => by rw [bget_set, ite_eq_right fun q => h ((UInt64.add_right_inj d).1 q.1)]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := a
  have c0 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 0) = a0 := by unfold put8; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (l 0 (by decide))
  have c1 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 1) = a1 := by unfold put8; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (by simp only [s]; exact l 1 (by decide))
  have c2 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 2) = a2 := by unfold put8; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (by simp only [s]; exact l 2 (by decide))
  have c3 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 3) = a3 := by unfold put8; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (by simp only [s]; exact l 3 (by decide))
  have c4 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 4) = a4 := by unfold put8; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (by simp only [s]; exact l 4 (by decide))
  have c5 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 5) = a5 := by unfold put8; rw [no _ _ _ _ (by decide)]; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (by simp only [s]; exact l 5 (by decide))
  have c6 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 6) = a6 := by unfold put8; rw [no _ _ _ _ (by decide)]; exact yes _ _ _ (by simp only [s]; exact l 6 (by decide))
  have c7 : bget (put8 b d ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩) (d + 7) = a7 := by unfold put8; exact yes _ _ _ (by simp only [s]; exact l 7 (by decide))
  unfold get8; rw [c0, c1, c2, c3, c4, c5, c6, c7]
theorem get8_other (b : Buf) (d p : UInt64) (a : W) (hd : d.toNat < 2 ^ 32) (hp : p.toNat < 2 ^ 32) (h : p.toNat + 8 ≤ d.toNat ∨ d.toNat + 8 ≤ p.toNat) : get8 (put8 b d a) p = get8 b p := by
  have k : ∀ (k : UInt64), k.toNat < 8 → bget (put8 b d a) (p + k) = bget b (p + k) := fun k hk => put8_other b d a _ hd (by rw [UInt64.toNat_add]; omega)
  unfold get8; rw [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide), k 4 (by decide), k 5 (by decide), k 6 (by decide), k 7 (by decide)]
/-- a step that changes only the cells below 32 -/
structure Low (b c : Buf) (a : W) : Prop where
  is : low8 c = a
  length : c.length = b.length
  rest : ∀ (j : UInt64), 32 ≤ j.toNat → bget c j = bget b j
theorem set8_low (b : Buf) (a : W) (h : 32 ≤ b.length) : Low b (set8 b a) a := by
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [set8_put]; exact ⟨by rw [low8_get]; exact get8_put b 0 a (by omega) (by omega), put8_length .., fun j hj => put8_other b 0 a j (by omega) (.inr (by omega))⟩
/-- the four sets of planes, at 0, 8, 16 and 24 -/
structure Regs (b c : Buf) (r : Nat → W) : Prop where
  is : ∀ (i : Nat), i < 4 → get8 c (8 * UInt64.ofNat i) = r i
  length : c.length = b.length
  rest : ∀ (j : UInt64), 32 ≤ j.toNat → bget c j = bget b j
def upd (r : Nat → W) (d : Nat) (a : W) (i : Nat) : W := if i = d then a else r i
theorem eight {i : Nat} (h : i < 4) : (8 * UInt64.ofNat i).toNat = 8 * i := by rw [UInt64.toNat_mul]; simp; omega
theorem Regs.put {b c : Buf} {r : Nat → W} (R : Regs b c r) (h : 32 ≤ b.length) {d : Nat} (hd : d < 4) (a : W) : Regs b (put8 c (8 * UInt64.ofNat d) a) (upd r d a) := by
  have e := eight hd; have l := R.length
  refine ⟨fun i hi => ?_, (put8_length ..).trans l, fun j hj => (put8_other _ _ _ _ (by omega) (.inr (by omega))).trans (R.rest j hj)⟩
  unfold upd; by_cases q : i = d
  · subst q; rw [ite_eq_left rfl]; exact get8_put _ _ _ (by omega) (by omega)
  · rw [ite_eq_right q, get8_other _ _ _ _ (by omega) (by rw [eight hi]; omega) (by rw [eight hi]; omega)]; exact R.is i hi
theorem Regs.mul {b c : Buf} {r : Nat → W} (R : Regs b c r) (h : 32 ≤ b.length) (x : List UInt8) {d p q : Nat} (hd : d < 4) (hp : p < 4) (hq : q < 4) :
    Regs b (Seal.mul x (8 * UInt64.ofNat d) (8 * UInt64.ofNat p) (8 * UInt64.ofNat q) c) (upd r d ((r p).mul (r q))) := by rw [mul_is, R.is p hp, R.is q hq]; exact R.put h hd _
theorem Regs.sqr {b c : Buf} {r : Nat → W} (R : Regs b c r) (h : 32 ≤ b.length) (x : List UInt8) {d p : Nat} (hd : d < 4) (hp : p < 4) :
    Regs b (Seal.sqr x (8 * UInt64.ofNat d) (8 * UInt64.ofNat p) c) (upd r d (r p).sqr) := by rw [sqr_is, R.is p hp]; exact R.put h hd _
seal mul sqr V.mul V.sqr in
/-- **the program's inverse** -/
theorem inv_low (x : List UInt8) (b : Buf) (h : 32 ≤ b.length) : Low b (inv x b) (low8 b).inv := by
  unfold inv; dsimp only
  have R0 : Regs b b (fun i => get8 b (8 * UInt64.ofNat i)) := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  have R := ((((((((((R0.sqr h x (d := 1) (p := 0) (by decide) (by decide)).mul h x (d := 2) (p := 1) (q := 0) (by decide) (by decide) (by decide)).sqr h x (d := 3) (p := 2) (by decide) (by decide)).sqr h x (d := 3) (p := 3) (by decide) (by decide)).mul h x (d := 2) (p := 3) (q := 2) (by decide) (by decide) (by decide)).sqr h x (d := 2) (p := 2) (by decide) (by decide)).sqr h x (d := 2) (p := 2) (by decide) (by decide)).sqr h x (d := 2) (p := 2) (by decide) (by decide)).sqr h x (d := 2) (p := 2) (by decide) (by decide)).mul h x (d := 3) (p := 2) (q := 3) (by decide) (by decide) (by decide)).mul h x (d := 0) (p := 3) (q := 1) (by decide) (by decide) (by decide)
  exact ⟨by have := R.is 0 (by decide); simp only [upd] at this; exact this, R.length, R.rest⟩
end Seal
