/- TRIAL: as CE.lean, for nano's ARM back end: from the results of the stages on a text to `compileNano (SrcC.mk text) = some code`. -/
import CE
import Nano.Main.NativeNano
namespace CE
open NanoMain Proven.Top Proven.Top.Alloc
/-- the words before the translation -/
theorem e70_eq {x x2 r1 o : Buf} (N : Nat) (hN : N = 16777216) (h6 : C.g53 x = (x2, 1)) (h7 : C.g39 N x2 r0 (C.g34 bnew) bnew bnew bnew = (r1, o))
    (p1 : (bget x 0 == 2) = true) (p2 : ¬ 2147483647 < bsize x) (p3 : (bget r1 4 == 1) = false) (p4 : ¬ 16777215 < bsize o) (p5 : ¬ 262143 < bsize o) :
    C.e70 x C.g_999 = o := by
  have e1 : ((1 : UInt64) == 0) = false := by decide
  unfold C.e70; rw [← hN]; unfold r0 at h7
  simp only [h6, h7, p1, p2, p3, p4, p5, e1, ite_true, ite_false, Bool.false_eq_true]
theorem compiled_arm {x g : List UInt8} {a b c d e x2 o r1 w : Buf} (hl : C.l10 x = 1) (h1 : C.s10 x = a) (h2 : C.t10 a = b)
    (h3 : (PT.toL (PT.ofL b) = b) ∧ (PT.toL (PT.y16 (PT.ofL b)) = c)) (h4 : C.u10 c = d) (h5 : C.o41 d = e) (h6 : C.g53 e = (x2, 1))
    (h7 : C.g39 16777216 x2 r0 (C.g34 bnew) bnew bnew bnew = (r1, o))
    (h8 : ((bget e 0 == 2) = true) ∧ (¬ 2147483647 < bsize e) ∧ ((bget r1 4 == 1) = false) ∧ (¬ 16777215 < bsize o) ∧ (¬ 262143 < bsize o) ∧ (o.length < 16777216))
    (h11 : (C.e72 16777216 o 0 == 0) = false) (h12 : C.e64 o = w) (h13 : ((bsize w == 0) = false) ∧ (w.length < 16777216))
    (h9 : w.flatMap le4 = g) (h10 : (g ≠ []) ∧ (x.length ≤ 2 ^ 20)) :
    compileNano (SrcC.mk x) = some ⟨g, 1, fun inp => [.alloc (spaceC x inp)]⟩ := by
  have hy : C.y16 b = c := by rw [← h3.1, PT.y16_h, h3.2]
  have hg : genNano x = g := by
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h8
    have z : ∀ N, N = 16777216 → C.e49 N x w 0 [] = g := by
      intro N hN; rw [e49_g40, g40_eq x w (by omega) _ _ _ (by rw [UInt64.toNat_zero]; omega) (by rw [UInt64.toNat_zero]; omega), ← h9]; rfl
    unfold genNano; rw [if_pos (by rw [hl]; rfl), h1, h2, hy, h4, h5]
    unfold C.e71; simp only [e70_eq _ rfl h6 h7 p1 p2 p3 p4 p5, h11, h12, h13.1, Bool.false_eq_true, ite_false]; exact z _ rfl
  unfold compileNano compileGen; simp only [hg]; rw [if_pos h10]
def arm : Tgt := ⟨C.e64, fun w => w.flatMap le4, [("h11", "(C.e72 16777216 o 0 == 0) = false"), ("h12", "C.e64 o = w"), ("h13", "((bsize w == 0) = false) ∧ (w.length < 16777216)"),
  ("h9", "w.flatMap CE.le4 = code")], "CE.compiled_arm hl h1 h2 h3 h4 h5 h6 h7 h8 h11 h12 h13 h9 h10", "compileNano"⟩
end CE
