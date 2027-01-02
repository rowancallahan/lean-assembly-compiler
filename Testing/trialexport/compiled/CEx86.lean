/- TRIAL: as CE.lean, for nano's x86-64 back end: from the results of the stages on a text to `X86K.compileNanoX86 (SrcC.mk text) = some code`. -/
import CE70
import X86K.XTop
namespace CE
open NanoMain Proven.Top Proven.Top.Alloc
/-! `C.e122` and `C.e123` add one byte at a time at the end of a list: quadratic, too much memory for the kernel. Here the same with each block on its own. -/
theorem e121_app (c z o : Buf) (n i : UInt64) : C.e121 c n z o i = o ++ C.e121 c n z [] i := X86K.e141_app ..
def p1 : Nat → Buf → UInt64 → UInt64 → Buf → UInt64 → Buf
  | 0, _, _, _, _, _ => bnew
  | k + 1, c, n, i, z, s =>
    if i < n then if C.e120 c n i == 0 then bnew else
      let s1 := s + bsize (C.e121 c n z [] i); p1 k c n (i + 1) (bpush z s1) s1
    else if bget z n < 1073741824 then z else bnew
def p2 : Nat → Buf → UInt64 → Buf → UInt64 → Buf
  | 0, _, _, _, _ => []
  | k + 1, c, n, z, i => if i < n then C.e121 c n z [] i ++ p2 k c n z (i + 1) else []
theorem p1_eq (c : Buf) (n : UInt64) : ∀ (k : Nat) (i : UInt64) (z o : Buf), C.e122 k c n i z o = p1 k c n i z (bsize o)
  | 0, _, _, _ => rfl
  | k + 1, i, z, o => by
    have hs : bsize (C.e121 c n z o i) = bsize o + bsize (C.e121 c n z [] i) := by
      rw [e121_app]; simp only [bsize, List.length_append]; exact UInt64.ofNat_add ..
    simp only [C.e122, p1, p1_eq c n k, hs]
theorem p2_eq (c z : Buf) (n : UInt64) : ∀ (k : Nat) (i : UInt64) (o : Buf), C.e123 k c n z i o = o ++ p2 k c n z i
  | 0, _, o => (List.append_nil o).symm
  | k + 1, i, o => by
    simp only [C.e123, p2]; split
    · rw [p2_eq c z n k, e121_app, List.append_assoc]
    · rw [List.append_nil]
def e124 (c : Buf) : Buf :=
  let n := bsize c;
  if n == 0 then bnew else if 262144 < n then bnew else
  let z := p1 16777216 c n 0 (bpush bnew 0) 0;
  if bsize z == 0 then bnew else p2 16777216 c n z 0
theorem e124_eq (c : Buf) : C.e124 c = e124 c := by
  have h0 : bsize bnew = 0 := rfl
  have h1 : ∀ b : Buf, bnew ++ b = b := fun b => rfl
  unfold C.e124 e124; simp only [p1_eq, p2_eq, h0, h1]
theorem compiled_x86 {x g : List UInt8} {a b c d e x2 o r1 w : Buf} (hl : C.l10 x = 1) (h1 : C.s10 x = a) (h2 : C.t10 a = b)
    (h3 : (PT.toL (PT.ofL b) = b) ∧ (PT.toL (PT.y16 (PT.ofL b)) = c)) (h4 : C.u10 c = d) (h5 : C.o41 d = e) (h6 : C.g53 e = (x2, 1))
    (h7 : C.g39 16777216 x2 r0 (C.g34 bnew C.g_999) bnew bnew bnew = (r1, o))
    (h8 : ((bget e 0 == 2) = true) ∧ (¬ 2147483647 < bsize e) ∧ ((bget r1 4 == 1) = false) ∧ (¬ 16777215 < bsize o) ∧ (¬ 262143 < bsize o) ∧ (o.length < 16777216))
    (h11 : (C.e72 16777216 o 0 == 0) = false) (h12 : e124 o = w) (h13 : w.length < 1073741824)
    (h9 : w.map UInt64.toUInt8 = g) (h10 : (g ≠ []) ∧ (x.length ≤ 2 ^ 20)) :
    X86K.compileNanoX86 (SrcC.mk x) = some ⟨g, 1, fun inp => [.alloc (spaceC x inp)]⟩ := by
  have hy : C.y16 b = c := by rw [← h3.1, PT.y16_h, h3.2]
  have hg : X86K.genNanoX86 x = g := by
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h8
    have z : ∀ N, N = 1073741824 → C.e131 N x w 0 [] = g := by
      intro N hN; have := X86K.e131_gen x w (by omega) N 0 [] (by omega) (by omega)
      rw [show (0 : Nat).toUInt64 = 0 from rfl] at this; rw [this, ← h9]; rfl
    unfold X86K.genNanoX86; rw [if_pos (by rw [hl]; rfl), h1, h2, hy, h4, h5]
    unfold C.e126; simp only [e70_eq _ rfl h6 h7 p1 p2 p3 p4 p5, h11, e124_eq, h12, Bool.false_eq_true, ite_false]; exact z _ rfl
  unfold X86K.compileNanoX86 compileGen; simp only [hg]; rw [if_pos h10]
def x86 : Tgt := ⟨e124, fun w => w.map UInt64.toUInt8, [("h11", "(C.e72 16777216 o 0 == 0) = false"), ("h12", "CE.e124 o = w"), ("h13", "w.length < 1073741824"),
  ("h9", "w.map UInt64.toUInt8 = code")], "CE.compiled_x86 hl h1 h2 h3 h4 h5 h6 h7 h8 h11 h12 h13 h9 h10", "X86K.compileNanoX86"⟩
end CE
