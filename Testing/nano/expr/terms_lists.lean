/- terms_lists.lean: the lemmas of the term check about lists that are built.  terms_main.lean elaborates it after terms_lemmas.lean, with the tactic that uses them (a macro finds only the names that stand before it).  A file of its own: it needs nano's prelude (`put`, `rd`, `len'`),
and terms_lemmas.lean is also a module of the proof tool (Testing/trialexport), which has no prelude there.  Nothing here is trusted. -/
namespace TermCheck
/-! lists that are built (Nano/Lexer/BldSpec.lean).  nano's hidden defs must be these defs, as for `@`; `o ++ x` is what a call of them is -/
/-- `%l` and `%k`: the bytes of `x` from `i` on, `n` of them, behind `o`; `%l` for the input, `%k` for a list that the program built -/
def cpI : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, o => o
  | n + 1, x, i, o => cpI n x (i + 1) (put o (rd x i))
def cpB : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, _, _, o => o
  | n + 1, x, i, o => cpB n x (i + 1) (put o (rd x i))
/-- `%j`, `%a`, `%e` -/
def apI (x o : List UInt8) : List UInt8 := cpI (len' x) x 0 o
def apB (x o : List UInt8) : List UInt8 := cpB (len' x) x 0 o
def nilO : List UInt8 := []
theorem cpI_eq (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8) (L : x.length < 2 ^ 64) (h : i.toNat + n = x.length) :
    cpI n x i o = o ++ x.drop i.toNat := by
  induction n generalizing i o with
  | zero => rw [cpI, List.drop_eq_nil_of_le (by omega), List.append_nil]
  | succ n ih =>
    have e : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hx : i.toNat < x.length := by omega
    rw [cpI, ih (i + 1) _ (by omega), e, List.drop_eq_getElem_cons hx]
    simp [put, rd, List.getD_eq_getElem?_getD, hx]
theorem cpB_eq (n : Nat) (x : List UInt8) (i : UInt64) (o : List UInt8) : cpB n x i o = cpI n x i o := by
  induction n generalizing i o with
  | zero => rfl
  | succ n ih => rw [cpB, cpI, ih]
/-- the copy; the index is a `UInt64`, so a list of 2^64 bytes or more would be copied wrong: the bound is needed, and the input and all that a program builds are far below it -/
theorem apI_eq (x o : List UInt8) (L : x.length < 2 ^ 64) : apI x o = o ++ x := by rw [apI, cpI_eq _ x 0 o L (by simp [len'])]; simp
theorem apB_eq (x o : List UInt8) (L : x.length < 2 ^ 64) : apB x o = o ++ x := by rw [apB, cpB_eq, ← apI_eq x o L, apI]
theorem nilO_eq : nilO = [] := rfl
theorem put_eq (o : List UInt8) (b : UInt64) : put o b = o ++ [b.toUInt8] := rfl
theorem toU8_lit (n : Nat) : (no_index (@OfNat.ofNat UInt64 n UInt64.instOfNat)).toUInt8 = @OfNat.ofNat UInt8 n UInt8.instOfNat := by simp
end TermCheck

open TermCheck in
/-- lists: a list that a program builds with `put` and the copies above, and the same list as Lean writes it -/
macro "term_lists" : tactic => `(tactic| (
  try term_rules
  all_goals (simp only [apI_eq, apB_eq, nilO_eq, put_eq, toU8_lit, List.nil_append, List.append_nil, List.cons_append, List.append_assoc, *])))
