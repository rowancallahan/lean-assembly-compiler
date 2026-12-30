/- TRIAL: from the results of nano's stages on a text to `compileC (SrcC.mk text) = some code`. Nothing here is trusted: every step is a theorem. -/
import PT
import Nano.Main.Compile
namespace CE
open NanoMain Proven.Top Proven.Top.Alloc
/-- what Mk.lean writes for the last stage of a target: the translated words and their equation (none for RISC-V), the bytes, the theorem and its compile function -/
structure Tgt where
  trans : Buf → Buf
  out : Buf → List UInt8
  hyps : List (String × String)
  thm : String
  comp : String
def le4 (v : UInt64) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8]
theorem g40_eq (c : List UInt8) (w : Buf) (hw : w.length < 2 ^ 63) : ∀ (n : Nat) (i : UInt64) (o : List UInt8), w.length ≤ i.toNat + n → i.toNat ≤ w.length →
    C.g40 n c w i o = o ++ (w.drop i.toNat).flatMap le4 := by
  intro n; induction n with
  | zero => intro i o h h'; rw [List.drop_eq_nil_of_le (by omega)]; simp [C.g40]
  | succ n ih =>
    intro i o h h'
    have hs : (bsize w).toNat = w.length := by simp [bsize]; omega
    by_cases hi : i.toNat < w.length
    · have hc : i < bsize w := by rw [UInt64.lt_iff_toNat_lt, hs]; exact hi
      have h1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have hb : bget w i = w[i.toNat] := by simp [bget, List.getD_eq_getElem?_getD, hi]
      rw [C.g40]; simp only [hc, if_true]; rw [ih _ _ (by omega) (by omega), h1, List.drop_eq_getElem_cons hi, hb]
      simp only [put, le4, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
    · have hc : ¬ i < bsize w := by rw [UInt64.lt_iff_toNat_lt, hs]; exact hi
      rw [C.g40]; simp only [hc, if_false]; rw [List.drop_eq_nil_of_le (by omega)]; simp
def r0 : Buf := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) C.g_999
theorem g42_eq {c : List UInt8} {x x2 r1 o : Buf} (N : Nat) (hN : N = 16777216) (h6 : C.g53 x = (x2, 1)) (h7 : C.g39 N x2 r0 (C.g34 bnew C.g_999) bnew bnew bnew = (r1, o))
    (p1 : (bget x 0 == 2) = true) (p2 : ¬ 2147483647 < bsize x) (p3 : (bget r1 4 == 1) = false) (p4 : ¬ 16777215 < bsize o) (p5 : ¬ 262143 < bsize o) :
    C.g41 c x = C.g40 N c o 0 [] := by
  have e1 : ((1 : UInt64) == 0) = false := by decide
  unfold C.g41 C.g42; rw [← hN]; unfold r0 at h7
  simp only [h6, h7, p1, p2, p3, p4, p5, e1, ite_true, ite_false, Bool.false_eq_true]
/-- the stages, each checked by evaluation, give the code -/
theorem compiled {x g : List UInt8} {a b c d e x2 o r1 : Buf} (hl : C.l10 x = 1) (h1 : C.s10 x = a) (h2 : C.t10 a = b)
    (h3 : (PT.toL (PT.ofL b) = b) ∧ (PT.toL (PT.y16 (PT.ofL b)) = c)) (h4 : C.u10 c = d) (h5 : C.o41 d = e) (h6 : C.g53 e = (x2, 1))
    (h7 : C.g39 16777216 x2 r0 (C.g34 bnew C.g_999) bnew bnew bnew = (r1, o))
    (h8 : ((bget e 0 == 2) = true) ∧ (¬ 2147483647 < bsize e) ∧ ((bget r1 4 == 1) = false) ∧ (¬ 16777215 < bsize o) ∧ (¬ 262143 < bsize o) ∧ (o.length < 16777216))
    (h9 : o.flatMap le4 = g) (h10 : (g ≠ []) ∧ (x.length ≤ 2 ^ 20)) :
    compileC (SrcC.mk x) = some ⟨g, 1, fun inp => [.alloc (spaceC x inp)]⟩ := by
  have hy : C.y16 b = c := by rw [← h3.1, PT.y16_h, h3.2]
  have hg : mC x = g := by
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h8
    have q : C.g41 x e = C.g40 16777216 x o 0 [] := g42_eq _ rfl h6 h7 p1 p2 p3 p4 p5
    have z : ∀ N, N = 16777216 → C.g40 N x o 0 [] = g := by
      intro N hN; rw [g40_eq x o (by omega) _ _ _ (by rw [UInt64.toNat_zero]; omega) (by rw [UInt64.toNat_zero]; omega), ← h9]; rfl
    unfold mC; rw [if_pos (by rw [hl]; rfl), h1, h2, hy, h4, h5, q, z _ rfl]
  unfold compileC; simp only [hg]; rw [if_pos h10]
def riscv : Tgt := ⟨id, fun w => w.flatMap le4, [("h12", "o = w"), ("h9", "o.flatMap CE.le4 = code")], "CE.compiled hl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10", "compileC"⟩
end CE
