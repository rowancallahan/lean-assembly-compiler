/- TRIAL: as CE.lean, for what the ARM and x86-64 back ends share. -/
import CE
import Nano.Codegen.JArmTop
namespace CE
/-- the words before the translation -/
theorem e70_eq {x x2 r1 o : Buf} (N : Nat) (hN : N = 16777216) (h6 : C.g53 x = (x2, 1)) (h7 : C.g39 N x2 r0 (C.g34 bnew C.g_999) bnew bnew bnew = (r1, o))
    (p1 : (bget x 0 == 2) = true) (p2 : ¬ 2147483647 < bsize x) (p3 : (bget r1 4 == 1) = false) (p4 : ¬ 16777215 < bsize o) (p5 : ¬ 262143 < bsize o) :
    C.e70 x C.g_999 = o := by
  have e1 : ((1 : UInt64) == 0) = false := by decide
  unfold C.e70; rw [← hN]; unfold r0 at h7
  simp only [h6, h7, p1, p2, p3, p4, p5, e1, ite_true, ite_false, Bool.false_eq_true]
end CE
