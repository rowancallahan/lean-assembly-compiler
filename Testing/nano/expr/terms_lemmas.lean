/- terms_lemmas.lean: the rules of the term check for source rewrites (Testing/notes/TERM_CHECK.md §4). terms_main.lean
elaborates it after the prelude, and a program again after that, only to prove a def's two terms equal (the def's term must
come out as without this file). Nothing
here is trusted: a rule is a lemma, and `term_rules` ends in a proof of `Lean's term = nano's term` that the kernel checks.

`termCheckT p a b` is `if p then a else b` with no `Decidable` argument. Both terms are turned into trees of it whose
conditions are atoms (`a < b`, `k = s`: a `match` literal stands left, as in nano's desugaring), tested in source order; equal programs then give the same tree. -/
noncomputable def termCheckT {α : Sort u} (p : Prop) (a b : α) : α := @ite α p (Classical.propDecidable p) a b
namespace TermCheck
open Classical in
theorem T_eq {α : Sort u} (p : Prop) (a b : α) : termCheckT p a b = if p then a else b := rfl
theorem ite_T {α : Sort u} (p : Prop) (d : Decidable p) (a b : α) : @ite α p d a b = termCheckT p a b := by
  rw [T_eq]; congr
theorem dite_T {α : Sort u} (p : Prop) (d : Decidable p) (a b : α) : @dite α p d (fun _ => a) (fun _ => b) = termCheckT p a b := by
  rw [← ite_T p d]; rfl
theorem lit_T {A : Type} {α : Sort u} (s k : A) (d : Decidable (s = k)) (b r : α) :
    @dite α (s = k) d (Eq.ndrec_symm (motive := fun _ => α) b) (fun _ => r) = termCheckT (k = s) b r := by
  rw [T_eq]; by_cases h : s = k
  · subst h; simp
  · simp [h, Ne.symm h]
theorem T_true {α : Sort u} (a b : α) : termCheckT True a b = a := by simp [T_eq]
theorem T_false {α : Sort u} (a b : α) : termCheckT False a b = b := by simp [T_eq]
theorem T_same {α : Sort u} (p : Prop) (a : α) : termCheckT p a a = a := by simp [T_eq]
theorem T_not {α : Sort u} (p : Prop) (a b : α) : termCheckT (¬ p) a b = termCheckT p b a := by simp [T_eq]
theorem T_and {α : Sort u} (p q : Prop) (a b : α) : termCheckT (p ∧ q) a b = termCheckT p (termCheckT q a b) b := by
  rcases Classical.propComplete p with h | h <;> subst h <;> simp [T_true, T_false]
theorem T_or {α : Sort u} (p q : Prop) (a b : α) : termCheckT (p ∨ q) a b = termCheckT p a (termCheckT q a b) := by
  rcases Classical.propComplete p with h | h <;> subst h <;> simp [T_true, T_false]
theorem T_T1 {α : Sort u} (p : Prop) (x y : Nat) (a b : α) :
    termCheckT (termCheckT p x y = 1) a b = termCheckT p (termCheckT (x = 1) a b) (termCheckT (y = 1) a b) := by
  rcases Classical.propComplete p with h | h <;> subst h <;> simp [T_true, T_false]
theorem T_T1s {α : Sort u} (p : Prop) (x y : Nat) (a b : α) :   -- the same after `T_or1`, which turns `y = 1` around
    termCheckT (1 = termCheckT p x y) a b = termCheckT p (termCheckT (x = 1) a b) (termCheckT (y = 1) a b) := by
  rw [show (1 = termCheckT p x y) = (termCheckT p x y = 1) from propext ⟨Eq.symm, Eq.symm⟩, T_T1]
theorem one_one : ((1 : Nat) = 1) = True := by simp
theorem zero_one : ((0 : Nat) = 1) = False := by simp
theorem one_zero : ((1 : Nat) = 0) = False := by simp
theorem T_or1 {A : Type} {α : Sort u} (p : Prop) (x y : A) (a b : α) :
    termCheckT (termCheckT p x y = x) a b = termCheckT p a (termCheckT (y = x) a b) := by
  rcases Classical.propComplete p with h | h <;> subst h <;> simp [T_true, T_false]
theorem T_or2 {A : Type} {α : Sort u} (p : Prop) (x y : A) (a b : α) :
    termCheckT (x = termCheckT p x y) a b = termCheckT p a (termCheckT (y = x) a b) := by
  rcases Classical.propComplete p with h | h <;> subst h <;> simp [T_true, T_false, eq_comm]
theorem gt64 (a b : UInt64) : (a > b) = (b < a) := rfl
theorem gtN (a b : Nat) : (a > b) = (b < a) := rfl
theorem ge64 (a b : UInt64) : (a ≥ b) = ¬ (a < b) := by simp [UInt64.not_lt]
theorem geN (a b : Nat) : (a ≥ b) = ¬ (a < b) := by simp
theorem le64 (a b : UInt64) : (a ≤ b) = ¬ (b < a) := by simp [UInt64.not_lt]
theorem leN (a b : Nat) : (a ≤ b) = ¬ (b < a) := by simp
theorem xorM (a b : UInt64) : (a ^^^ 18446744073709551615 < b ^^^ 18446744073709551615) = (b < a) := by
  apply propext; rw [UInt64.lt_iff_toBitVec_lt, UInt64.lt_iff_toBitVec_lt, BitVec.lt_def, BitVec.lt_def]
  have h (x : UInt64) : (x ^^^ 18446744073709551615).toBitVec = ~~~ x.toBitVec := by simp; exact BitVec.xor_allOnes
  rw [h, h, BitVec.toNat_not, BitVec.toNat_not]; have := a.toBitVec.isLt; have := b.toBitVec.isLt; omega
theorem neg64 (a : UInt64) : -a = a * 18446744073709551615 := by
  rw [show (18446744073709551615 : UInt64) = -1 by decide, UInt64.mul_neg, UInt64.mul_one]
theorem compl64 (a : UInt64) : ~~~a = a ^^^ 18446744073709551615 := by
  rw [← UInt64.toBitVec_inj]; simp; exact BitVec.xor_allOnes.symm
theorem add64 (a b : UInt64) : UInt64.add a b = a + b := rfl
theorem sub64 (a b : UInt64) : UInt64.sub a b = a - b := rfl
theorem mul64 (a b : UInt64) : UInt64.mul a b = a * b := rfl
theorem div64 (a b : UInt64) : UInt64.div a b = a / b := rfl
theorem mod64 (a b : UInt64) : UInt64.mod a b = a % b := rfl
theorem and64 (a b : UInt64) : UInt64.land a b = a &&& b := rfl
theorem or64 (a b : UInt64) : UInt64.lor a b = a ||| b := rfl
theorem xor64 (a b : UInt64) : UInt64.xor a b = a ^^^ b := rfl
theorem shl64 (a b : UInt64) : UInt64.shiftLeft a b = a <<< b := rfl
theorem shr64 (a b : UInt64) : UInt64.shiftRight a b = a >>> b := rfl
theorem max64 (a b : UInt64) : max a b = termCheckT (a < b) b a := by
  rw [T_eq]; show (if a ≤ b then b else a) = _
  split <;> split <;> simp_all [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega
theorem min64 (a b : UInt64) : min a b = termCheckT (b < a) b a := by
  rw [T_eq]; show (if a ≤ b then a else b) = _
  split <;> split <;> simp_all [← UInt64.toNat_inj, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] <;> omega
theorem maxN (a b : Nat) : max a b = termCheckT (a < b) b a := by rw [T_eq]; split <;> omega
theorem minN (a b : Nat) : min a b = termCheckT (b < a) b a := by rw [T_eq]; split <;> omega
theorem beq64 (a b : UInt64) : ((a == b) = true) = (a = b) := by simp
theorem beqN (a b : Nat) : ((a == b) = true) = (a = b) := by simp
theorem bne64 (a b : UInt64) : ((a != b) = true) = ¬ (a = b) := by simp
theorem bneN (a b : Nat) : ((a != b) = true) = ¬ (a = b) := by simp
theorem and_t (p q : Bool) : ((p && q) = true) = (p = true ∧ q = true) := by simp
theorem or_t (p q : Bool) : ((p || q) = true) = (p = true ∨ q = true) := by simp
theorem not_t (p : Bool) : ((!p) = true) = ¬ (p = true) := by simp
theorem dec_t (p : Prop) (d : Decidable p) : (@decide p d = true) = p := by simp
theorem ne_ {A : Type} (a b : A) : (a ≠ b) = ¬ (a = b) := rfl
theorem T_congr {α : Sort u} {p q : Prop} {a b a' b' : α} (h : p = q) (h1 : q → a = a') (h2 : ¬ q → b = b') :
    termCheckT p a b = termCheckT q a' b' := by
  subst h; simp only [T_eq]; by_cases h : p <;> simp [h, h1, h2]
theorem casesOn_eq {α : Sort u} (n : Nat) {z z' : α} {s s' : Nat → α} (h : z = z') (h' : ∀ k, s k = s' k) :
    (Nat.casesOn (motive := fun _ => α) n z s : α) = Nat.casesOn (motive := fun _ => α) n z' s' := by
  cases n; exact h; exact h' _
/-- Lean's form of the def `@` that nano puts in a text with `let x : UInt64 := E` (Nano/Lexer/AscSpec.lean): nano's
entry `@` must be this def, and a call of it is its argument -/
def idU (a : UInt64) : UInt64 := a
theorem idU_eq (a : UInt64) : idU a = a := rfl
/-- the same for `&` and `let x : Nat := E` -/
def idN (a : Nat) : Nat := a
theorem idN_eq (a : Nat) : idN a = a := rfl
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

set_option allowUnsafeReducibility true in  -- `simp` must not compute with them
attribute [irreducible] UInt64.shiftLeft UInt64.shiftRight UInt64.mul UInt64.div UInt64.mod UInt64.add UInt64.sub
  UInt64.land UInt64.lor UInt64.xor

open TermCheck in
/-- the rules, one line per feature: to drop or change a feature's rule, change its line -/
macro "term_rules" : tactic => `(tactic| set_option simprocs false in simp only [
  ↓lit_T, ↓dite_T, ↓ite_T, T_true, T_false, T_same, beq64, beqN, eq_self,   -- `if`, `match` on a literal
  gt64, gtN, ge64, geN, le64, leN, ne_, bne64, bneN, and_t, or_t, not_t, dec_t,   -- comparisons: Lean's side
  T_not, T_and, T_or, T_T1, T_T1s, one_one, zero_one, one_zero, xorM,   -- comparisons: nano's 0/1 values; xorM: only for the self-test's forms with a mask (nano writes none)
  neg64, compl64,   -- prefix operators: `-a` is `a * M`, `~~~a` is `a ^^^ M`
  add64, sub64, mul64, div64, mod64, and64, or64, xor64, shl64, shr64,   -- names: `UInt64.add a b` is `a + b`
  max64, min64, maxN, minN,   -- `max a b` is `if a < b then b else a`
  idU_eq, idN_eq,   -- ascription: `let x : UInt64 := E` is `let x := @ (E)`, `@` the identity (`idU`); `let x : Nat := E` with `&` (`idN`)
  T_or1, T_or2])   -- or-patterns; two scrutinees: the 0/1 values above

open TermCheck in
/-- the same tests in another order (a `match` on two values): split on every condition; a leaf is closed when both sides
are the same there, or when its conditions contradict each other (`x = 0`, `x = 1`) -/
macro "term_split" : tactic => `(tactic| (
  try term_rules
  all_goals (try (refine casesOn_eq _ ?_ ?_ <;> intros))
  all_goals (simp only [T_eq]; repeat' split)
  all_goals (first | with_reducible rfl | (exfalso; grind -ring -linarith -lia -ac))))

open TermCheck in
/-- lists: a list that a program builds with `put` and the copies above, and the same list as Lean writes it -/
macro "term_lists" : tactic => `(tactic| (
  try term_rules
  all_goals (simp only [apI_eq, apB_eq, nilO_eq, put_eq, toU8_lit, List.nil_append, List.append_nil, List.cons_append, List.append_assoc, *])))
