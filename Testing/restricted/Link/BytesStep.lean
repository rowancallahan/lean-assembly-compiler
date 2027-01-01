/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- The main loop of nano's code generator in pieces, so that the kernel can run it. -/
import Nano.Codegen.Gen

namespace Link
open C

structure GS where
  (r o k t f : Buf)
deriving DecidableEq

def gStep (x : Buf) (s : GS) : GS :=
  let (r1, y) := g54 x s.r s.o s.k s.t s.f
  let (o1, y1) := y
  let (k1, y2) := y1
  let (t1, f1) := y2
  ⟨r1, o1, k1, t1, f1⟩

/-- `k` steps, or fewer if the loop is done -/
def gIter (x : Buf) : Nat → GS → GS
  | 0, s => s
  | k + 1, s => if g55 x s.r s.o == 1 then s else gIter x k (gStep x s)

theorem gIter_stop (x : Buf) (k : Nat) (s : GS) (h : (g55 x s.r s.o == 1) = true) : gIter x k s = s := by
  cases k <;> simp [gIter, h]

/-- the first summand is the outer piece of the sum as written: `25 + 25 + 25` -/
theorem gIter_add (x : Buf) (a : Nat) : ∀ b s, gIter x (a + b) s = gIter x b (gIter x a s) := by
  induction a with
  | zero => intro b s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s
    rw [Nat.add_right_comm]
    by_cases h : (g55 x s.r s.o == 1) = true
    · simp only [gIter, h, ite_true, gIter_stop x b s h]
    · simp only [gIter, h]
      exact ih b (gStep x s)

theorem g39_iter (x : Buf) (n : Nat) : ∀ k s,
    g39 (n + 1 + k) x s.r s.o s.k s.t s.f =
      g39 (n + 1) x (gIter x k s).r (gIter x k s).o (gIter x k s).k (gIter x k s).t (gIter x k s).f
  | 0, _ => rfl
  | k + 1, s => by
    by_cases h : (g55 x s.r s.o == 1) = true
    · simp only [gIter, h, ite_true]
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 from rfl, g39.eq_2, ite_eq_left h, g39.eq_2, ite_eq_left h]
    · simp only [gIter, h]
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 from rfl, g39.eq_2, ite_eq_right h]
      exact g39_iter x n k (gStep x s)

theorem g39_done (x : Buf) (n : Nat) (s : GS) (h : (g55 x s.r s.o == 1) = true) :
    g39 (n + 1) x s.r s.o s.k s.t s.f = g56 s.r s.o s.t := by
  rw [g39.eq_2, ite_eq_left h]

end Link
