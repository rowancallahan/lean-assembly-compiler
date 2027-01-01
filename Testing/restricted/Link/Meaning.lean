/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The tree of nano's program (`BoxCert.PC.all`) means the Lean function `m` of Box/Program.lean. -/
import Link.Cert.All
import Box.Program

namespace Link

theorem w8_eq (x : List UInt8) (p : UInt64) : Mirror.w8 x p = w8 x p := rfl
theorem p8_eq (x o : List UInt8) (v : UInt64) : Mirror.p8 x o v = p8 x o v := rfl
theorem out_eq (x : List UInt8) (k p q : UInt64) : Mirror.out x k p q = out x k p q := rfl

theorem has_eq : ∀ n x p k b, Mirror.has n x p k b = has n x p k b
  | 0, _, _, _, _ => by simp only [Mirror.has, has]
  | n + 1, x, p, k, b => by
    simp only [Mirror.has, has, w8_eq, has_eq n]
    by_cases k0 : (k == 0) = true
    · simp only [k0, ite_true]
    · have le : (w8 x p ≤ b) ↔ ¬ b < w8 x p := UInt64.not_lt.symm
      by_cases h : b < w8 x p <;> by_cases h' : b - w8 x p < w8 x (p + 8) <;> simp [k0, h, h', le]

theorem inside_eq (x : List UInt8) (a n : UInt64) : Mirror.inside x a n = inside x a n := by
  unfold Mirror.inside inside
  simp only [w8_eq]
  have l1 : (w8 x 0 ≤ a) ↔ ¬ a < w8 x 0 := UInt64.not_lt.symm
  have l2 : (n ≤ w8 x 8) ↔ ¬ w8 x 8 < n := UInt64.not_lt.symm
  have l3 : (a - w8 x 0 ≤ w8 x 8 - n) ↔ ¬ w8 x 8 - n < a - w8 x 0 := UInt64.not_lt.symm
  by_cases h1 : a < w8 x 0 <;> by_cases h2 : w8 x 8 < n <;>
    by_cases h3 : w8 x 8 - n < a - w8 x 0 <;> simp [h1, h2, h3, l1, l2, l3]

theorem blk_eq (x : List UInt8) (p k kind : UInt64) : Mirror.blk x p k kind = blk x p k kind := by
  unfold Mirror.blk blk
  simp only [Mirror.letId, w8_eq, out_eq, has_eq, inside_eq]
  have le : (w8 x 16 ≤ w8 x 120) ↔ ¬ w8 x 120 < w8 x 16 := UInt64.not_lt.symm
  by_cases h : w8 x 120 < w8 x 16 <;> simp [h, le]

theorem m_eq (x : List UInt8) : Mirror.m x = m x := by
  have ne : ∀ a : UInt64, ((if a == 1 then (0 : UInt64) else 1) == 1) = (a != 1) := fun a => by
    by_cases h : a = 1 <;> simp [h]
  unfold Mirror.m m
  simp only [ne, Mirror.letId]
  simp only [w8_eq, out_eq, inside_eq, blk_eq]

/-- GAP B closed: the meaning of nano's tree is `m`, up to nano's buffer capacity -/
theorem sem_m (inp : List UInt8) (hin : inp.length < 2 ^ 64) :
    Cert.Ref (NanoMain.Sem NanoMain.κC BoxCert.PC.all inp) (m inp) := by
  have h := BoxCert.sem_box inp hin
  rwa [m_eq] at h

end Link
