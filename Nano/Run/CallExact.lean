/- Exactness for the call/IF templates of Call.lean and Templates.lean: what Gen emits (g29 epilogue copy, the
epilogue tail, the IF head, popSlot) is `template.map encG`.  Position-independent templates only. -/
import Nano.Run.ExprExact
import Nano.Run.Templates
import Nano.Run.CallA
namespace CallProbe
open C

/-- the copy loop from index j on (the tail of `copy p q q`) -/
def copyR (p q j : Nat) : Nat → List J
  | 0 => []
  | r + 1 => copyJ p q j ++ copyR p q (j + 1) r

theorem copy_eq_copyR (p q : Nat) : ∀ k, copy p q k = copyR p q 0 k := by
  have gen : ∀ k j, copy p q (j + k) = copy p q j ++ copyR p q j k := by
    intro k; induction k with
    | zero => intro j; simp [copyR]
    | succ k ih => intro j; rw [show j + (k + 1) = (j + 1) + k by omega, ih (j + 1)]; simp [copy, copyR, List.append_assoc]
  intro k; have := gen k 0; simp [copy] at this; exact this

theorem u_ld (q j : Nat) (hj : j < q) :
    ((q.toUInt64 - 1 - j.toUInt64) <<< 3) = iu (8 * ((q - 1 - j : Nat) : Int)) := by
  apply UInt64.toNat.inj; rw [iu_toNat]
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_sub, Nat.shiftLeft_eq, Nat.toUInt64]
  omega

theorem u_sd (p j : Nat) :
    (p.toUInt64 <<< 3) + g_16 - ((j + 1).toUInt64 <<< 3) = iu (8 * (p : Int) + 16 - 8 * ((j + 1 : Nat) : Int)) := by
  apply UInt64.toNat.inj; rw [iu_toNat]
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_sub, UInt64.toNat_add, Nat.shiftLeft_eq, g_16, Nat.toUInt64]
  omega

def epiTail (p q : Nat) : List J := [.addi 31 8 (8 * (p : Int) + 16 - 8 * (q : Int)), .addi 8 15 0, .jalr 0 14]

theorem u_sd' (p j : Nat) :
    (UInt64.ofNat p <<< 3) + g_16 - ((UInt64.ofNat j + 1) <<< 3) = iu (8 * (p : Int) + 16 - 8 * ((j : Int) + 1)) := by
  have := u_sd p j
  simpa [Nat.toUInt64, UInt64.ofNat_add] using this

theorem u_tail' (p q : Nat) :
    (UInt64.ofNat p <<< 3) + g_16 - (UInt64.ofNat q <<< 3) = iu (8 * (p : Int) + 16 - 8 * (q : Int)) := by
  apply UInt64.toNat.inj; rw [iu_toNat]
  simp [UInt64.toNat_shiftLeft, UInt64.toNat_sub, UInt64.toNat_add, Nat.shiftLeft_eq, g_16]; omega

/-- the copy from word j on: the last word is in t0 -/
def copyZ (p q j : Nat) : List J := if j < q then copyR p q j (q - 1 - j) ++ [.sd 5 8 (8 * (p : Int) + 16 - 8 * ((q - 1 + 1 : Nat) : Int))] else []

theorem g29_exact (p q : Nat) (hp : p < 251) (hq : q < 251) : ∀ (n j : Nat) (o : Buf), j ≤ q → q - j + 1 ≤ n →
    g29 n p.toUInt64 q.toUInt64 j.toUInt64 o = o ++ (copyZ p q j ++ epiTail p q).map encG
  | 0, j, o, _, h => by omega
  | n + 1, j, o, hj, hn => by
    have e : j.toUInt64 + 1 = (j + 1).toUInt64 := by simp [Nat.toUInt64, UInt64.ofNat_add]
    have lt : ∀ a : Nat, a ≤ 251 → (a.toUInt64 < q.toUInt64 ↔ a < q) := fun a ha => by
      rw [UInt64.lt_iff_toNat_lt]; simp [Nat.toUInt64]; omega
    simp only [g29]; rw [e]
    by_cases h2 : j + 1 < q
    · rw [ite_eq_left ((lt _ (by omega)).2 h2), g29_exact p q hp hq n (j + 1) _ (by omega) (by omega)]
      rw [copyZ, copyZ, ite_eq_left h2, ite_eq_left (show j < q by omega), show q - 1 - j = (q - 1 - (j + 1)) + 1 by omega]
      simp [copyR, copyJ, encG, g83, bpush, u_ld q j (by omega)]
      rw [u_sd' p j]
    · rw [ite_eq_right (fun h => h2 ((lt _ (by omega)).1 h))]
      by_cases hlt : j < q
      · rw [ite_eq_left ((lt _ (by omega)).2 hlt), g29_exact p q hp hq n (j + 1) _ (by omega) (by omega)]
        obtain rfl : q = j + 1 := by omega
        simp [copyZ, copyR, encG, g83, bpush]
        rw [u_sd' p j]
      · obtain rfl : j = q := by omega
        rw [ite_eq_right (fun h => hlt ((lt _ (by omega)).1 h))]
        simp [copyZ, epiTail, encG, g83, bpush, g10, g2]
        rw [u_tail' p j]
        have i0 : iu 0 = 0 := by decide
        simp [i0]

theorem copyZ_eq (p q : Nat) : copyZ p q 0 = copyS p q := by
  cases q <;> simp [copyZ, copyS, copy_eq_copyR]

/-- the whole epilogue as emitted by g37 (`g29 512 p q 0` after the two loads of ra/s0) -/
theorem epi_exact (o : Buf) (p q : Nat) (hp : p < 251) (hq : q < 251) :
    g29 512 p.toUInt64 q.toUInt64 0 (g83 (g83 o (g11 14 8 8)) (g11 15 8 0)) = o ++ (epi p q).map encG := by
  have h := g29_exact p q hp hq 512 0 (g83 (g83 o (g11 14 8 8)) (g11 15 8 0)) (by omega) (by omega)
  have e0 : (0 : Nat).toUInt64 = 0 := rfl
  rw [e0] at h
  rw [h, show epi p q = [.ld 14 8 8, .ld 15 8 0] ++ (copyZ p q 0 ++ epiTail p q) by
    simp [epi, epiTail, copyZ_eq]]
  have i8 : iu 8 = 8 := by decide
  have i0 : iu 0 = 0 := by decide
  simp [encG, g83, bpush, i8, i0]

theorem u_neg16 (r : Nat) (hr : r < 251) : g_0 - ((r.toUInt64 <<< 3) + 16) = iu (-(8 * (r : Int)) - 16) := by
  apply UInt64.toNat.inj; rw [iu_toNat]
  have hsz : UInt64.size = 18446744073709551616 := rfl
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, g_0, Nat.toUInt64, hsz]; omega
theorem u_pos (r c : Nat) (_hr : r < 251) (_hc : c < 2048) : (r.toUInt64 <<< 3) + UInt64.ofNat c = iu (8 * (r : Int) + (c : Int)) := by
  apply UInt64.toNat.inj; rw [iu_toNat]
  simp [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.toUInt64]; omega

/-- the prologue as g38 emits it (`proW` with ns − p = r): `addi t6 t6 −(8r + 16)`, `addi t0 t5 2000`, `bgeu t6 t0 +8`, `jal` to the stub, the two stores, s0 -/
theorem pro_exact (o : Buf) (r : Nat) (hr : r < 251) (ho : o.length + 6 < 2 ^ 32) :
    g83 (g83 (g83 (g83 (g83 (g83 (g83 o (g10 31 31 (g_0 - ((r.toUInt64 <<< 3) + 16)))) (g10 5 30 2000)) (g4 7 31 5 8)) (g13 0 (bsize o + 3) 1))
      (g12 1 31 ((r.toUInt64 <<< 3) + 8))) (g12 8 31 (r.toUInt64 <<< 3))) (g10 8 31 (r.toUInt64 <<< 3)) = o ++ (proA 1 o.length r).map encG := by
  have ju := jal_off (o.length + 1) (by omega)
  have jw : g13 0 (bsize o + 3) 1 = encG (.jal 0 (((1 : Nat) : Int) - ((o.length : Int) + 3))) := by
    have e : ((o.length + 1 : Nat) : Int) + 2 = (o.length : Int) + 3 := by omega
    have e' : UInt64.ofNat (o.length + 1) + 2 = bsize o + 3 := by
      rw [UInt64.ofNat_add, UInt64.add_assoc]; rfl
    rw [e, e'] at ju; simp only [g13, encG, ← ju]; rfl
  have p8 : (r.toUInt64 <<< 3) + 8 = iu (8 * (r : Int) + 8) := u_pos r 8 hr (by omega)
  have p0 : r.toUInt64 <<< 3 = iu (8 * (r : Int)) := by have := u_pos r 0 hr (by omega); simpa using this
  have i8 : iu 8 = 8 := by decide
  have i2 : iu 2000 = 2000 := by decide
  rw [u_neg16 r hr, p8, p0, jw]
  simp [proA, encG, g83, bpush, i8, i2]

end CallProbe
