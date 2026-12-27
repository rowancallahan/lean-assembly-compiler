/- TRIAL: as CE.lean, for nano's x86-64 back end: from the results of the stages on a text to `X86K.compileNanoX86 (SrcC.mk text) = some code`. -/
import CEarm
import X86K.XTop
namespace CE
open NanoMain Proven.Top Proven.Top.Alloc
theorem compiled_x86 {x g : List UInt8} {a b c d e x2 o r1 w : Buf} (hl : C.l10 x = 1) (h1 : C.s10 x = a) (h2 : C.t10 a = b)
    (h3 : (PT.toL (PT.ofL b) = b) ∧ (PT.toL (PT.y16 (PT.ofL b)) = c)) (h4 : C.u10 c = d) (h5 : C.o41 d = e) (h6 : C.g53 e = (x2, 1))
    (h7 : C.g39 16777216 x2 r0 (C.g34 bnew) bnew bnew bnew = (r1, o))
    (h8 : ((bget e 0 == 2) = true) ∧ (¬ 2147483647 < bsize e) ∧ ((bget r1 4 == 1) = false) ∧ (¬ 16777215 < bsize o) ∧ (¬ 262143 < bsize o) ∧ (o.length < 16777216))
    (h11 : (C.e72 16777216 o 0 == 0) = false) (h12 : C.e124 o = w) (h13 : w.length < 1073741824)
    (h9 : w.map UInt64.toUInt8 = g) (h10 : (g ≠ []) ∧ (x.length ≤ 2 ^ 20)) :
    X86K.compileNanoX86 (SrcC.mk x) = some ⟨g, 1, fun inp => [.alloc (spaceC x inp)]⟩ := by
  have hy : C.y16 b = c := by rw [← h3.1, PT.y16_h, h3.2]
  have hg : X86K.genNanoX86 x = g := by
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h8
    have z : ∀ N, N = 1073741824 → C.e131 N x w 0 [] = g := by
      intro N hN; have := X86K.e131_gen x w (by omega) N 0 [] (by omega) (by omega)
      rw [show (0 : Nat).toUInt64 = 0 from rfl] at this; rw [this, ← h9]; rfl
    unfold X86K.genNanoX86; rw [if_pos (by rw [hl]; rfl), h1, h2, hy, h4, h5]
    unfold C.e126; simp only [e70_eq _ rfl h6 h7 p1 p2 p3 p4 p5, h11, h12, Bool.false_eq_true, ite_false]; exact z _ rfl
  unfold X86K.compileNanoX86 compileGen; simp only [hg]; rw [if_pos h10]
def x86 : Tgt := ⟨C.e124, fun w => w.map UInt64.toUInt8, [("h11", "(C.e72 16777216 o 0 == 0) = false"), ("h12", "C.e124 o = w"), ("h13", "w.length < 1073741824"),
  ("h9", "w.map UInt64.toUInt8 = code")], "CE.compiled_x86 hl h1 h2 h3 h4 h5 h6 h7 h8 h11 h12 h13 h9 h10", "X86K.compileNanoX86"⟩
end CE
