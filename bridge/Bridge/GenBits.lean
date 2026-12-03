/- Bridge.GenBits: UInt64 `&&&`, `|||`, `<<<`, `>>>` in the general theorem, through Nat (`Nat.land`, `Nat.lor`,
`Nat.shiftLeft`, `Nat.shiftRight`) with DENOTES-4's stored equations (Testing/denotes_real/TinyG.lean: `br_and64`,
`br_or64`, `br_shl64`, `br_shr64`, `land_*`, `lor_*`, `shl_*`, `shr_*`, `div2_*`), by strong induction on literals.
The conversions run in `tabB`: `NanoLDen.tab` plus the heads these equations mention. -/
import Bridge.GenRd

namespace Bridge.GenBits
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases Bridge.GenOps Bridge.GenPrims
open Bridge.Real.NanoDen
open Bridge.Real.NanoLDen
open Bridge.Real.Tiny (natC succC)

universe w
theorem spArgs6 (ii : Nat) (g x1 x2 x3 x4 a b : X) :
    ∃ p1 p2 p3 p4 pa pb, spArgs ii g [x1, x2, x3, x4, a, b] = [(x1, p1), (x2, p2), (x3, p3), (x4, p4), (a, pa), (b, pb)] :=
  ⟨ii + 5 + 1 + size g, ii + 4 + 1 + size (g.app x1), ii + 3 + 1 + size ((g.app x1).app x2),
    ii + 2 + 1 + size (((g.app x1).app x2).app x3), ii + 1 + 1 + size ((((g.app x1).app x2).app x3).app x4),
    ii + 1 + size (((((g.app x1).app x2).app x3).app x4).app a), by simp [spArgs]⟩

variable {V : Type w} [SetTheory V]

/-! ## heads -/

/-- the head of a heterogeneous binary class method (`HAnd.hAnd`, ...), as `HMul.hMul` -/
def hHead (C : Name) : Head := ⟨[AddOne.lu, AddOne.lv, AddOne.lw], [.sort (.succ AddOne.pu), .sort (.succ AddOne.pv),
  .app (.const AddOne.outParamN [.succ (.succ AddOne.pw)]) (.sort (.succ AddOne.pw)),
  Engine.apps (.const C [AddOne.pu, AddOne.pv, AddOne.pw]) [.bvar 2, .bvar 1, .bvar 0], .bvar 3, .bvar 3], .bvar 3⟩

/-- the head of `instHAndOfAndOp` (...): `{α : Type u} → [K α] → C α α α` -/
def iHead (K C : Name) : Head := ⟨[lw], [.sort (.succ (.param lw)), .app (.const K [.param lw]) (.bvar 0)],
  Engine.apps (.const C [.param lw, .param lw, .param lw]) [.bvar 1, .bvar 1, .bvar 1]⟩

def nat2 : Head := ⟨[], [natC, natC], natC⟩

def headsB : List (Name × Head) :=
  [(nm2 "HAnd" "hAnd", hHead (nm "HAnd")), (nm "instHAndOfAndOp", iHead (nm "AndOp") (nm "HAnd")),
   (nm "instAndOpUInt64", ⟨[], [], .app (.const (nm "AndOp") [.zero]) u64C⟩),
   (nm2 "HOr" "hOr", hHead (nm "HOr")), (nm "instHOrOfOrOp", iHead (nm "OrOp") (nm "HOr")),
   (nm "instOrOpUInt64", ⟨[], [], .app (.const (nm "OrOp") [.zero]) u64C⟩),
   (nm2 "HShiftLeft" "hShiftLeft", hHead (nm "HShiftLeft")),
   (nm "instHShiftLeftOfShiftLeft", iHead (nm "ShiftLeft") (nm "HShiftLeft")),
   (nm "instShiftLeftUInt64", ⟨[], [], .app (.const (nm "ShiftLeft") [.zero]) u64C⟩),
   (nm2 "HShiftRight" "hShiftRight", hHead (nm "HShiftRight")),
   (nm "instHShiftRightOfShiftRight", iHead (nm "ShiftRight") (nm "HShiftRight")),
   (nm "instShiftRightUInt64", ⟨[], [], .app (.const (nm "ShiftRight") [.zero]) u64C⟩),
   (nm2 "HDiv" "hDiv", hHead (nm "HDiv")), (nm "instHDiv", iHead (nm "Div") (nm "HDiv")),
   (nm2 "Nat" "instDiv", ⟨[], [], .app (.const (nm "Div") [.zero]) natC⟩),
   (nm2 "Nat" "land", nat2), (nm2 "Nat" "lor", nat2), (nm2 "Nat" "shiftLeft", nat2), (nm2 "Nat" "shiftRight", nat2),
   -- A3/A4: `^^^`, `/`, `%` on UInt64
   (nm2 "HXor" "hXor", hHead (nm "HXor")), (nm "instHXorOfXorOp", iHead (nm "XorOp") (nm "HXor")),
   (nm "instXorOpUInt64", ⟨[], [], .app (.const (nm "XorOp") [.zero]) u64C⟩),
   (nm "instDivUInt64", ⟨[], [], .app (.const (nm "Div") [.zero]) u64C⟩),
   (nm "instModUInt64", ⟨[], [], .app (.const (nm "Mod") [.zero]) u64C⟩),
   (nm2 "Nat" "xor", nat2)]

def tabB : Tab := fun n => match NanoLDen.tab n with | some h => some h | none => headsB.lookup n

theorem tabB_ext : ∀ n hd, NanoLDen.tab n = some hd → tabB n = some hd := fun n hd h => by simp [tabB, h]

abbrev HB (e T : Expr) : Prop := HasTy tabB NanoLDen.eqs [] e T

theorem tyB {e T : Expr} (h : infer tabB NanoLDen.eqs [] 40 e = some T) : HB e T := infer_sound 40 _ _ h

/-- a typing by inference, run after the other arguments are known -/
macro "tyb" : term => `(by exact tyB rfl)

/-! ## terms -/
def two : Expr := ofNatNatC (litC 2)
def bigC : Expr := ofNatNatC (litC big)
def sucC (e : Expr) : Expr := .app succC e
def natDivC (a b : Expr) : Expr := Engine.apps (.const (nm2 "HDiv" "hDiv") [.zero, .zero, .zero])
  [natC, natC, natC, Engine.apps (.const (nm "instHDiv") [.zero]) [natC, .const (nm2 "Nat" "instDiv") []], a, b]
def landC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "land") []) [a, b]
def lorC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "lor") []) [a, b]
def shlC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "shiftLeft") []) [a, b]
def shrC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "shiftRight") []) [a, b]
/-- `@C.f UInt64 UInt64 UInt64 (@inst UInt64 instK) a b` -/
def u64Bin (f i k : Name) (a b : Expr) : Expr := Engine.apps (.const f [.zero, .zero, .zero])
  [u64C, u64C, u64C, Engine.apps (.const i [.zero]) [u64C, .const k []], a, b]
def and64C := u64Bin (nm2 "HAnd" "hAnd") (nm "instHAndOfAndOp") (nm "instAndOpUInt64")
def or64C := u64Bin (nm2 "HOr" "hOr") (nm "instHOrOfOrOp") (nm "instOrOpUInt64")
def shl64C := u64Bin (nm2 "HShiftLeft" "hShiftLeft") (nm "instHShiftLeftOfShiftLeft") (nm "instShiftLeftUInt64")
def shr64C := u64Bin (nm2 "HShiftRight" "hShiftRight") (nm "instHShiftRightOfShiftRight") (nm "instShiftRightUInt64")
def lxorC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "xor") []) [a, b]
def xor64C := u64Bin (nm2 "HXor" "hXor") (nm "instHXorOfXorOp") (nm "instXorOpUInt64")
def div64C := u64Bin (nm2 "HDiv" "hDiv") (nm "instHDiv") (nm "instDivUInt64")
def mod64C := u64Bin (nm2 "HMod" "hMod") (nm "instHMod") (nm "instModUInt64")

/-! ## stored equations (TinyG.lean, same names) -/
def m64 (e : Expr) : Expr := natModC e bigC
def brAnd64 : Thm := ⟨nm "br_and64", [natC, natC], L1, u64C, and64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (landC (m64 (.bvar 1)) (m64 (.bvar 0)))⟩
def brOr64 : Thm := ⟨nm "br_or64", [natC, natC], L1, u64C, or64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (lorC (m64 (.bvar 1)) (m64 (.bvar 0)))⟩
def brShl64 : Thm := ⟨nm "br_shl64", [natC, natC], L1, u64C, shl64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (shlC (m64 (.bvar 1)) (natModC (m64 (.bvar 0)) (ofNatNatC (litC 64))))⟩
def brShr64 : Thm := ⟨nm "br_shr64", [natC, natC], L1, u64C, shr64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (shrC (m64 (.bvar 1)) (natModC (m64 (.bvar 0)) (ofNatNatC (litC 64))))⟩
def shlZero : Thm := ⟨nm "shl_zero", [natC], L1, natC, shlC (.bvar 0) zeroC, .bvar 0⟩
def shlSucc : Thm := ⟨nm "shl_succ", [natC, natC], L1, natC, shlC (.bvar 1) (sucC (.bvar 0)),
  shlC (natMulC two (.bvar 1)) (.bvar 0)⟩
def shrZero : Thm := ⟨nm "shr_zero", [natC], L1, natC, shrC (.bvar 0) zeroC, .bvar 0⟩
def shrSucc : Thm := ⟨nm "shr_succ", [natC, natC], L1, natC, shrC (.bvar 1) (sucC (.bvar 0)),
  natDivC (shrC (.bvar 1) (.bvar 0)) two⟩
def div20 : Thm := ⟨nm "div2_0", [], L1, natC, natDivC (ofNatNatC (litC 0)) two, ofNatNatC (litC 0)⟩
def div21 : Thm := ⟨nm "div2_1", [], L1, natC, natDivC (ofNatNatC (litC 1)) two, ofNatNatC (litC 0)⟩
def div2ss : Thm := ⟨nm "div2_ss", [natC], L1, natC, natDivC (sucC (sucC (.bvar 0))) two, sucC (natDivC (.bvar 0) two)⟩
def landZL : Thm := ⟨nm "land_zero_l", [natC], L1, natC, landC zeroC (.bvar 0), ofNatNatC (litC 0)⟩
def landZR : Thm := ⟨nm "land_zero_r", [natC], L1, natC, landC (sucC (.bvar 0)) zeroC, ofNatNatC (litC 0)⟩
def landSS : Thm := ⟨nm "land_ss", [natC, natC], L1, natC, landC (sucC (.bvar 1)) (sucC (.bvar 0)),
  natAddC (natMulC two (landC (natDivC (sucC (.bvar 1)) two) (natDivC (sucC (.bvar 0)) two)))
    (natMulC (natModC (sucC (.bvar 1)) two) (natModC (sucC (.bvar 0)) two))⟩
def lorZL : Thm := ⟨nm "lor_zero_l", [natC], L1, natC, lorC zeroC (.bvar 0), .bvar 0⟩
def lorZR : Thm := ⟨nm "lor_zero_r", [natC], L1, natC, lorC (sucC (.bvar 0)) zeroC, sucC (.bvar 0)⟩
def lorSS : Thm := ⟨nm "lor_ss", [natC, natC], L1, natC, lorC (sucC (.bvar 1)) (sucC (.bvar 0)),
  natAddC (natMulC two (lorC (natDivC (sucC (.bvar 1)) two) (natDivC (sucC (.bvar 0)) two)))
    (natDivC (natAddC (natAddC (natModC (sucC (.bvar 1)) two) (natModC (sucC (.bvar 0)) two)) (ofNatNatC (litC 1))) two)⟩

def brXor64 : Thm := ⟨nm "br_xor64", [natC, natC], L1, u64C, xor64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (lxorC (m64 (.bvar 1)) (m64 (.bvar 0)))⟩
def brDiv64 : Thm := ⟨nm "br_div64", [natC, natC], L1, u64C, div64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (natDivC (m64 (.bvar 1)) (m64 (.bvar 0)))⟩
def brMod64 : Thm := ⟨nm "br_mod64", [natC, natC], L1, u64C, mod64C (u64ofC (.bvar 1)) (u64ofC (.bvar 0)),
  u64ofC (natModC (m64 (.bvar 1)) (m64 (.bvar 0)))⟩
def lxorZL : Thm := ⟨nm "lxor_zero_l", [natC], L1, natC, lxorC zeroC (.bvar 0), .bvar 0⟩
def lxorZR : Thm := ⟨nm "lxor_zero_r", [natC], L1, natC, lxorC (sucC (.bvar 0)) zeroC, sucC (.bvar 0)⟩
def lxorSS : Thm := ⟨nm "lxor_ss", [natC, natC], L1, natC, lxorC (sucC (.bvar 1)) (sucC (.bvar 0)),
  natAddC (natMulC two (lxorC (natDivC (sucC (.bvar 1)) two) (natDivC (sucC (.bvar 0)) two)))
    (natModC (natAddC (natModC (sucC (.bvar 1)) two) (natModC (sucC (.bvar 0)) two)) two)⟩
def divSmall : Thm := ⟨nm "div_small", [natC, natC], L1, natC, natDivC (.bvar 1) (natAddC (.bvar 1) (sucC (.bvar 0))),
  ofNatNatC (litC 0)⟩
def addDivRight : Thm := ⟨nm "add_div_right'", [natC, natC], L1, natC,
  natDivC (natAddC (.bvar 1) (sucC (.bvar 0))) (sucC (.bvar 0)), sucC (natDivC (.bvar 1) (sucC (.bvar 0)))⟩
def divZero : Thm := ⟨nm "div_zero'", [natC], L1, natC, natDivC (.bvar 0) (ofNatNatC (litC 0)), ofNatNatC (litC 0)⟩
def modZero : Thm := ⟨nm "mod_zero'", [natC], L1, natC, natModC (.bvar 0) (ofNatNatC (litC 0)), .bvar 0⟩

def thmsBits : List Thm := [brAnd64, brOr64, brShl64, brShr64, shlZero, shlSucc, shrZero, shrSucc, div20, div21,
  div2ss, landZL, landZR, landSS, lorZL, lorZR, lorSS,
  brXor64, brDiv64, brMod64, lxorZL, lxorZR, lxorSS, divSmall, addDivRight, divZero, modZero]
def thmsB : List Thm := thmsBits ++ thmsG

/-- the stored records are well-typed in `tabB` -/
theorem thmsBits_ok : thmsBits.all (fun t => t.ok tabB NanoLDen.eqs 40) = true := by decide +kernel

abbrev CB (a b T : Expr) : Prop := Conv tabB NanoLDen.eqs thmsB [] a b T

theorem liftB {a b T : Expr} (c : C a b T) : CB a b T :=
  TabMono.conv_mono tabB_ext (Conv.mono (fun _ ht => List.mem_append_right _ (List.mem_cons_of_mem _ ht)) c)
theorem liftG {a b T : Expr} (c : Conv NanoLDen.tab NanoLDen.eqs thmsG [] a b T) : CB a b T :=
  TabMono.conv_mono tabB_ext (Conv.mono (fun _ ht => List.mem_append_right _ ht) c)

theorem memB {t : Thm} (h : t ∈ thmsBits := by simp [thmsBits]) : t ∈ thmsB := List.mem_append_left _ h

/-! ## congruence -/
theorem cong4 {h A i a b a' b' TC : Expr} (hA : HB A (.sort L1)) (hi : HB i TC) (ht : HB (Engine.apps h [A, A, A, i, a, b]) A)
    (c1 : CB a a' A) (c2 : CB b b' A) : CB (Engine.apps h [A, A, A, i, a, b]) (Engine.apps h [A, A, A, i, a', b']) A :=
  .cong ht (.cons (.refl hA) (.cons (.refl hA) (.cons (.refl hA) (.cons (.refl hi) (.cons c1 (.cons c2 .nil))))))
theorem cong2 {h a b a' b' T : Expr} (ht : HB (Engine.apps h [a, b]) T) (c1 : CB a a' natC) (c2 : CB b b' natC) :
    CB (Engine.apps h [a, b]) (Engine.apps h [a', b']) T := .cong ht (.cons c1 (.cons c2 .nil))
theorem cong1 {h a a' S T : Expr} (ht : HB (Engine.apps h [a]) T) (c : CB a a' S) : CB (Engine.apps h [a]) (Engine.apps h [a']) T :=
  .cong ht (.cons c .nil)

/-- binary Nat operator congruence (`+`, `*`, `%`, `/`) -/
theorem congN {f : Name} {i a b a' b' : Expr} (ht : HB (Engine.apps (.const f [.zero, .zero, .zero]) [natC, natC, natC, i, a, b]) natC)
    {TC : Expr} (hi : HB i TC) (c1 : CB a a' natC) (c2 : CB b b' natC) :
    CB (Engine.apps (.const f [.zero, .zero, .zero]) [natC, natC, natC, i, a, b])
      (Engine.apps (.const f [.zero, .zero, .zero]) [natC, natC, natC, i, a', b']) natC :=
  cong4 tyb hi ht c1 c2

theorem rflB {a T : Expr} (h : HB a T) : CB a a T := .refl h

/-! ## literal arithmetic -/
theorem ofN (k : Nat) : CB (ofNatNatC (litC k)) (litC k) natC := liftB (GenRd.conv_ofNat k)

theorem div2 : ∀ k : Nat, CB (natDivC (litC k) two) (litC (k / 2)) natC
  | 0 => by
    have c1 : CB (natDivC (litC 0) two) (natDivC (ofNatNatC (litC 0)) two) natC :=
      congN tyb tyb (.symm (ofN 0)) (rflB tyb)
    have c2 : CB (natDivC (ofNatNatC (litC 0)) two) (ofNatNatC (litC 0)) natC := .inst (t := div20) (as := []) memB .nil
    exact .trans c1 (.trans c2 (ofN 0))
  | 1 => by
    have c1 : CB (natDivC (litC 1) two) (natDivC (ofNatNatC (litC 1)) two) natC :=
      congN tyb tyb (.symm (ofN 1)) (rflB tyb)
    have c2 : CB (natDivC (ofNatNatC (litC 1)) two) (ofNatNatC (litC 0)) natC := .inst (t := div21) (as := []) memB .nil
    exact .trans c1 (.trans c2 (ofN 0))
  | n + 2 => by
    have s1 : CB (litC (n + 2)) (sucC (sucC (litC n))) natC :=
      .trans .litS (cong1 (h := succC) tyb .litS)
    have c1 : CB (natDivC (litC (n + 2)) two) (natDivC (sucC (sucC (litC n))) two) natC :=
      congN tyb tyb s1 (rflB tyb)
    have c2 : CB (natDivC (sucC (sucC (litC n))) two) (sucC (natDivC (litC n) two)) natC :=
      .inst (t := div2ss) (as := [litC n]) memB (.cons .lit .nil)
    have c3 : CB (sucC (natDivC (litC n) two)) (sucC (litC (n / 2))) natC := cong1 (h := succC) tyb (div2 n)
    have e : (n + 2) / 2 = n / 2 + 1 := by omega
    rw [e]; exact .trans c1 (.trans c2 (.trans c3 (.symm .litS)))

theorem mod2 (k : Nat) : CB (natModC (litC k) two) (litC (k % 2)) natC := liftB (conv_modM 2 (by decide) k)
theorem addL (a b : Nat) : CB (natAddC (litC a) (litC b)) (litC (a + b)) natC := liftB (conv_add a b)
theorem mulL (a b : Nat) : CB (natMulC (litC a) (litC b)) (litC (a * b)) natC := liftB (conv_mul a b)
theorem mul2 (k : Nat) : CB (natMulC two (litC k)) (litC (2 * k)) natC :=
  .trans (congN tyb tyb (ofN 2) (rflB .lit)) (mulL 2 k)

theorem dS (n : Nat) : CB (natDivC (sucC (litC n)) two) (litC ((n + 1) / 2)) natC :=
  .trans (congN tyb tyb (.symm .litS) (rflB tyb)) (div2 (n + 1))
theorem mS (n : Nat) : CB (natModC (sucC (litC n)) two) (litC ((n + 1) % 2)) natC :=
  .trans (congN tyb tyb (.symm .litS) (rflB tyb)) (mod2 (n + 1))

/-! ## Nat facts -/
theorem land_step (a b : Nat) : 2 * (a / 2 &&& b / 2) + a % 2 * (b % 2) = a &&& b := by
  have h1 := Nat.div_add_mod (a &&& b) 2
  have hm : (a &&& b) % 2 = a % 2 * (b % 2) := by
    have h : (a &&& b) % 2 = (a % 2) &&& (b % 2) := by
      rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod a, ← Nat.and_one_is_mod b]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
      cases a.testBit i <;> cases b.testBit i <;> cases Nat.testBit 1 i <;> rfl
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
      rw [h1, h2] <;> rfl
  rw [Nat.and_div_two, hm] at h1
  exact h1

theorem lor_step (a b : Nat) : 2 * (a / 2 ||| b / 2) + (a % 2 + b % 2 + 1) / 2 = a ||| b := by
  have h1 := Nat.div_add_mod (a ||| b) 2
  have hm : (a ||| b) % 2 = (a % 2 + b % 2 + 1) / 2 := by
    have h : (a ||| b) % 2 = (a % 2) ||| (b % 2) := by
      rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod a, ← Nat.and_one_is_mod b, Nat.and_or_distrib_right]
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
      rw [h1, h2] <;> rfl
  rw [Nat.or_div_two, hm] at h1
  exact h1

/-! ## bitwise Nat operations on literals -/
theorem landL : ∀ a b : Nat, CB (landC (litC a) (litC b)) (litC (a &&& b)) natC
  | 0, b => by
    have c1 : CB (landC (litC 0) (litC b)) (landC zeroC (litC b)) natC := cong2 tyb .lit0 (rflB .lit)
    have c2 : CB (landC zeroC (litC b)) (ofNatNatC (litC 0)) natC := .inst (t := landZL) (as := [litC b]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 (Conv.trans c2 (ofN 0))
  | n + 1, 0 => by
    have c1 : CB (landC (litC (n + 1)) (litC 0)) (landC (sucC (litC n)) zeroC) natC := cong2 tyb .litS .lit0
    have c2 : CB (landC (sucC (litC n)) zeroC) (ofNatNatC (litC 0)) natC :=
      .inst (t := landZR) (as := [litC n]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 (Conv.trans c2 (ofN 0))
  | n + 1, m + 1 => by
    have c1 : CB (landC (litC (n + 1)) (litC (m + 1))) (landC (sucC (litC n)) (sucC (litC m))) natC := cong2 tyb .litS .litS
    have c2 : CB (landC (sucC (litC n)) (sucC (litC m)))
        (natAddC (natMulC two (landC (natDivC (sucC (litC n)) two) (natDivC (sucC (litC m)) two)))
          (natMulC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two))) natC :=
      .inst (t := landSS) (as := [litC n, litC m]) memB (.cons .lit (.cons .lit .nil))
    have ih := landL ((n + 1) / 2) ((m + 1) / 2)
    have c3 : CB (natMulC two (landC (natDivC (sucC (litC n)) two) (natDivC (sucC (litC m)) two)))
        (litC (2 * ((n + 1) / 2 &&& (m + 1) / 2))) natC :=
      .trans (congN tyb tyb (rflB tyb) (.trans (cong2 tyb (dS n) (dS m)) ih)) (mul2 _)
    have c4 : CB (natMulC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two))
        (litC ((n + 1) % 2 * ((m + 1) % 2))) natC :=
      .trans (congN tyb tyb (mS n) (mS m)) (mulL _ _)
    have c5 := Conv.trans (congN tyb tyb c3 c4) (addL _ _)
    rw [land_step] at c5
    exact .trans c1 (.trans c2 c5)
termination_by a => a
decreasing_by omega

theorem lorL : ∀ a b : Nat, CB (lorC (litC a) (litC b)) (litC (a ||| b)) natC
  | 0, b => by
    have c1 : CB (lorC (litC 0) (litC b)) (lorC zeroC (litC b)) natC := cong2 tyb .lit0 (rflB .lit)
    have c2 : CB (lorC zeroC (litC b)) (litC b) natC := .inst (t := lorZL) (as := [litC b]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 c2
  | n + 1, 0 => by
    have c1 : CB (lorC (litC (n + 1)) (litC 0)) (lorC (sucC (litC n)) zeroC) natC := cong2 tyb .litS .lit0
    have c2 : CB (lorC (sucC (litC n)) zeroC) (sucC (litC n)) natC :=
      .inst (t := lorZR) (as := [litC n]) memB (.cons .lit .nil)
    rw [Nat.or_zero]; exact Conv.trans c1 (Conv.trans c2 (.symm .litS))
  | n + 1, m + 1 => by
    have c1 : CB (lorC (litC (n + 1)) (litC (m + 1))) (lorC (sucC (litC n)) (sucC (litC m))) natC := cong2 tyb .litS .litS
    have c2 : CB (lorC (sucC (litC n)) (sucC (litC m)))
        (natAddC (natMulC two (lorC (natDivC (sucC (litC n)) two) (natDivC (sucC (litC m)) two)))
          (natDivC (natAddC (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two)) (ofNatNatC (litC 1))) two))
        natC :=
      .inst (t := lorSS) (as := [litC n, litC m]) memB (.cons .lit (.cons .lit .nil))
    have ih := lorL ((n + 1) / 2) ((m + 1) / 2)
    have c3 : CB (natMulC two (lorC (natDivC (sucC (litC n)) two) (natDivC (sucC (litC m)) two)))
        (litC (2 * ((n + 1) / 2 ||| (m + 1) / 2))) natC :=
      .trans (congN tyb tyb (rflB tyb) (.trans (cong2 tyb (dS n) (dS m)) ih)) (mul2 _)
    have e1 : CB (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two))
        (litC ((n + 1) % 2 + (m + 1) % 2)) natC := .trans (congN tyb tyb (mS n) (mS m)) (addL _ _)
    have e2 : CB (natAddC (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two)) (ofNatNatC (litC 1)))
        (litC ((n + 1) % 2 + (m + 1) % 2 + 1)) natC := .trans (congN tyb tyb e1 (ofN 1)) (addL _ _)
    have c4 : CB (natDivC (natAddC (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two))
        (ofNatNatC (litC 1))) two) (litC (((n + 1) % 2 + (m + 1) % 2 + 1) / 2)) natC :=
      .trans (congN tyb tyb e2 (rflB tyb)) (div2 _)
    have c5 := Conv.trans (congN tyb tyb c3 c4) (addL _ _)
    rw [lor_step] at c5
    exact .trans c1 (.trans c2 c5)
termination_by a => a
decreasing_by omega

theorem shlL : ∀ k a : Nat, CB (shlC (litC a) (litC k)) (litC (a <<< k)) natC
  | 0, a => by
    have c1 : CB (shlC (litC a) (litC 0)) (shlC (litC a) zeroC) natC := cong2 tyb (rflB .lit) .lit0
    have c2 : CB (shlC (litC a) zeroC) (litC a) natC := .inst (t := shlZero) (as := [litC a]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 c2
  | k + 1, a => by
    have c1 : CB (shlC (litC a) (litC (k + 1))) (shlC (litC a) (sucC (litC k))) natC := cong2 tyb (rflB .lit) .litS
    have c2 : CB (shlC (litC a) (sucC (litC k))) (shlC (natMulC two (litC a)) (litC k)) natC :=
      .inst (t := shlSucc) (as := [litC a, litC k]) memB (.cons .lit (.cons .lit .nil))
    have c3 : CB (shlC (natMulC two (litC a)) (litC k)) (litC ((2 * a) <<< k)) natC :=
      .trans (cong2 tyb (mul2 a) (rflB .lit)) (shlL k (2 * a))
    have e : a <<< (k + 1) = (2 * a) <<< k := rfl
    rw [e]; exact .trans c1 (.trans c2 c3)

theorem shrL : ∀ k a : Nat, CB (shrC (litC a) (litC k)) (litC (a >>> k)) natC
  | 0, a => by
    have c1 : CB (shrC (litC a) (litC 0)) (shrC (litC a) zeroC) natC := cong2 tyb (rflB .lit) .lit0
    have c2 : CB (shrC (litC a) zeroC) (litC a) natC := .inst (t := shrZero) (as := [litC a]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 c2
  | k + 1, a => by
    have c1 : CB (shrC (litC a) (litC (k + 1))) (shrC (litC a) (sucC (litC k))) natC := cong2 tyb (rflB .lit) .litS
    have c2 : CB (shrC (litC a) (sucC (litC k))) (natDivC (shrC (litC a) (litC k)) two) natC :=
      .inst (t := shrSucc) (as := [litC a, litC k]) memB (.cons .lit (.cons .lit .nil))
    have c3 : CB (natDivC (shrC (litC a) (litC k)) two) (litC ((a >>> k) / 2)) natC :=
      .trans (congN tyb tyb (shrL k a) (rflB tyb)) (div2 _)
    have e : a >>> (k + 1) = (a >>> k) / 2 := rfl
    rw [e]; exact .trans c1 (.trans c2 c3)

theorem lxor_step (a b : Nat) : 2 * Nat.xor (a / 2) (b / 2) + (a % 2 + b % 2) % 2 = Nat.xor a b := by
  have h1 := Nat.div_add_mod (a ^^^ b) 2
  have hm : (a ^^^ b) % 2 = (a % 2 + b % 2) % 2 := by
    have h : (a ^^^ b) % 2 = (a % 2) ^^^ (b % 2) := by
      rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod a, ← Nat.and_one_is_mod b]
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor]
      cases a.testBit i <;> cases b.testBit i <;> cases Nat.testBit 1 i <;> rfl
    rw [h]
    rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
      rw [h1, h2] <;> rfl
  rw [Nat.xor_div_two, hm] at h1
  exact h1

theorem lxorL : ∀ a b : Nat, CB (lxorC (litC a) (litC b)) (litC (Nat.xor a b)) natC
  | 0, b => by
    have c1 : CB (lxorC (litC 0) (litC b)) (lxorC zeroC (litC b)) natC := cong2 tyb .lit0 (rflB .lit)
    have c2 : CB (lxorC zeroC (litC b)) (litC b) natC := .inst (t := lxorZL) (as := [litC b]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 c2
  | n + 1, 0 => by
    have c1 : CB (lxorC (litC (n + 1)) (litC 0)) (lxorC (sucC (litC n)) zeroC) natC := cong2 tyb .litS .lit0
    have c2 : CB (lxorC (sucC (litC n)) zeroC) (sucC (litC n)) natC :=
      .inst (t := lxorZR) (as := [litC n]) memB (.cons .lit .nil)
    rw [show Nat.xor (n + 1) 0 = n + 1 from Nat.xor_zero _]; exact Conv.trans c1 (Conv.trans c2 (.symm .litS))
  | n + 1, m + 1 => by
    have c1 : CB (lxorC (litC (n + 1)) (litC (m + 1))) (lxorC (sucC (litC n)) (sucC (litC m))) natC := cong2 tyb .litS .litS
    have c2 : CB (lxorC (sucC (litC n)) (sucC (litC m)))
        (natAddC (natMulC two (lxorC (natDivC (sucC (litC n)) two) (natDivC (sucC (litC m)) two)))
          (natModC (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two)) two)) natC :=
      .inst (t := lxorSS) (as := [litC n, litC m]) memB (.cons .lit (.cons .lit .nil))
    have ih := lxorL ((n + 1) / 2) ((m + 1) / 2)
    have c3 : CB (natMulC two (lxorC (natDivC (sucC (litC n)) two) (natDivC (sucC (litC m)) two)))
        (litC (2 * Nat.xor ((n + 1) / 2) ((m + 1) / 2))) natC :=
      .trans (congN tyb tyb (rflB tyb) (.trans (cong2 tyb (dS n) (dS m)) ih)) (mul2 _)
    have e1 : CB (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two))
        (litC ((n + 1) % 2 + (m + 1) % 2)) natC := .trans (congN tyb tyb (mS n) (mS m)) (addL _ _)
    have c4 : CB (natModC (natAddC (natModC (sucC (litC n)) two) (natModC (sucC (litC m)) two)) two)
        (litC (((n + 1) % 2 + (m + 1) % 2) % 2)) natC :=
      .trans (congN tyb tyb e1 (rflB tyb)) (mod2 _)
    have c5 := Conv.trans (congN tyb tyb c3 c4) (addL _ _)
    rw [lxor_step] at c5
    exact .trans c1 (.trans c2 c5)
termination_by a => a
decreasing_by omega

/-- `x / y` on literals: `div_zero'`, `div_small`, `add_div_right'` (strong induction on `x`) -/
theorem divL : ∀ a b : Nat, CB (natDivC (litC a) (litC b)) (litC (a / b)) natC
  | a, 0 => by
    have c1 : CB (natDivC (litC a) (litC 0)) (natDivC (litC a) (ofNatNatC (litC 0))) natC :=
      congN tyb tyb (rflB .lit) (.symm (ofN 0))
    have c2 : CB (natDivC (litC a) (ofNatNatC (litC 0))) (ofNatNatC (litC 0)) natC :=
      .inst (t := divZero) (as := [litC a]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 (Conv.trans c2 (ofN 0))
  | a, m + 1 => by
    by_cases h : a < m + 1
    · obtain ⟨j, hj⟩ : ∃ j, m + 1 = a + (j + 1) := ⟨m - a, by omega⟩
      have cb : CB (litC (m + 1)) (natAddC (litC a) (sucC (litC j))) natC := by
        rw [hj]; exact .symm (.trans (congN tyb tyb (rflB .lit) (.symm .litS)) (addL a (j + 1)))
      have c1 : CB (natDivC (litC a) (litC (m + 1))) (natDivC (litC a) (natAddC (litC a) (sucC (litC j)))) natC :=
        congN tyb tyb (rflB .lit) cb
      have c2 : CB (natDivC (litC a) (natAddC (litC a) (sucC (litC j)))) (ofNatNatC (litC 0)) natC :=
        .inst (t := divSmall) (as := [litC a, litC j]) memB (.cons .lit (.cons .lit .nil))
      rw [Nat.div_eq_of_lt h]; exact Conv.trans c1 (Conv.trans c2 (ofN 0))
    · obtain ⟨j, rfl⟩ : ∃ j, a = j + (m + 1) := ⟨a - (m + 1), by omega⟩
      have ca : CB (litC (j + (m + 1))) (natAddC (litC j) (sucC (litC m))) natC :=
        .symm (.trans (congN tyb tyb (rflB .lit) (.symm .litS)) (addL j (m + 1)))
      have c1 : CB (natDivC (litC (j + (m + 1))) (litC (m + 1))) (natDivC (natAddC (litC j) (sucC (litC m))) (sucC (litC m))) natC :=
        congN tyb tyb ca .litS
      have c2 : CB (natDivC (natAddC (litC j) (sucC (litC m))) (sucC (litC m))) (sucC (natDivC (litC j) (sucC (litC m)))) natC :=
        .inst (t := addDivRight) (as := [litC j, litC m]) memB (.cons .lit (.cons .lit .nil))
      have ih := divL j (m + 1)
      have c3 : CB (sucC (natDivC (litC j) (sucC (litC m)))) (sucC (litC (j / (m + 1)))) natC :=
        cong1 (h := succC) tyb (.trans (congN tyb tyb (rflB .lit) (.symm .litS)) ih)
      rw [Nat.add_div_right j (Nat.succ_pos m)]
      exact .trans c1 (.trans c2 (.trans c3 (.symm .litS)))
termination_by a => a
decreasing_by omega

/-- `x % y` on literals: `mod_zero'`, else `conv_modM` -/
theorem modL (a b : Nat) : CB (natModC (litC a) (litC b)) (litC (a % b)) natC := by
  rcases b with _ | m
  · have c1 : CB (natModC (litC a) (litC 0)) (natModC (litC a) (ofNatNatC (litC 0))) natC :=
      congN tyb tyb (rflB .lit) (.symm (ofN 0))
    have c2 : CB (natModC (litC a) (ofNatNatC (litC 0))) (litC a) natC :=
      .inst (t := modZero) (as := [litC a]) memB (.cons .lit .nil)
    simpa using Conv.trans c1 c2
  · exact .trans (congN tyb tyb (rflB .lit) (.symm (ofN (m + 1)))) (liftB (conv_modM (m + 1) (by omega) a))

/-! ## the UInt64 operations on encoded operands -/
theorem m64L (x : Nat) : CB (m64 (litC x)) (litC (x % big)) natC := liftB (conv_modM big (by decide) x)
theorem m6464L (y : Nat) : CB (natModC (m64 (litC y)) (ofNatNatC (litC 64))) (litC (y % big % 64)) natC :=
  .trans (congN tyb tyb (m64L y) (rflB tyb)) (liftB (conv_modM 64 (by decide) _))

theorem u64Cong {a a' : Expr} (ha : HB a natC) (c : CB a a' natC) : CB (u64ofC a) (u64ofC a') u64C :=
  cong1 (h := .const (nm2 "UInt64" "ofNat") []) (HasTy.head (n := nm2 "UInt64" "ofNat") (us := []) (h := ⟨[], [natC], u64C⟩)
    (as := [a]) (by decide +kernel) rfl (.cons ha .nil)) c

theorem conv_and64 (x y : Nat) :
    CB (and64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC (x % big &&& y % big))) u64C :=
  .trans (.inst (t := brAnd64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (u64Cong tyb (.trans (cong2 tyb (m64L x) (m64L y)) (landL _ _)))

theorem conv_or64 (x y : Nat) :
    CB (or64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC (x % big ||| y % big))) u64C :=
  .trans (.inst (t := brOr64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (u64Cong tyb (.trans (cong2 tyb (m64L x) (m64L y)) (lorL _ _)))

theorem conv_shl64 (x y : Nat) :
    CB (shl64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC (((x % big) <<< (y % big % 64)) % big))) u64C :=
  .trans (.inst (t := brShl64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (.trans (u64Cong tyb (.trans (cong2 tyb (m64L x) (m6464L y)) (shlL _ _))) (liftG (conv_wrap _)))

theorem conv_shr64 (x y : Nat) :
    CB (shr64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC ((x % big) >>> (y % big % 64)))) u64C :=
  .trans (.inst (t := brShr64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (u64Cong tyb (.trans (cong2 tyb (m64L x) (m6464L y)) (shrL _ _)))

theorem conv_xor64 (x y : Nat) :
    CB (xor64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC (Nat.xor (x % big) (y % big)))) u64C :=
  .trans (.inst (t := brXor64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (u64Cong tyb (.trans (cong2 tyb (m64L x) (m64L y)) (lxorL _ _)))

theorem conv_div64 (x y : Nat) :
    CB (div64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC (x % big / (y % big)))) u64C :=
  .trans (.inst (t := brDiv64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (u64Cong tyb (.trans (congN tyb tyb (m64L x) (m64L y)) (divL _ _)))

theorem conv_mod64 (x y : Nat) :
    CB (mod64C (u64ofC (litC x)) (u64ofC (litC y))) (u64ofC (litC (x % big % (y % big)))) u64C :=
  .trans (.inst (t := brMod64) (as := [litC x, litC y]) memB (.cons .lit (.cons .lit .nil)))
    (u64Cong tyb (.trans (congN tyb tyb (m64L x) (m64L y)) (modL _ _)))

theorem trName_u64b : trName "UInt64" = nm "UInt64" := by decide +kernel
theorem trName_and_f : trName "HAnd.hAnd" = nm2 "HAnd" "hAnd" := by decide +kernel
theorem trName_and_i : trName "instHAndOfAndOp" = nm "instHAndOfAndOp" := by decide +kernel
theorem trName_and_j : trName "instAndOpUInt64" = nm "instAndOpUInt64" := by decide +kernel
theorem trName_or_f : trName "HOr.hOr" = nm2 "HOr" "hOr" := by decide +kernel
theorem trName_or_i : trName "instHOrOfOrOp" = nm "instHOrOfOrOp" := by decide +kernel
theorem trName_or_j : trName "instOrOpUInt64" = nm "instOrOpUInt64" := by decide +kernel
theorem trName_shl_f : trName "HShiftLeft.hShiftLeft" = nm2 "HShiftLeft" "hShiftLeft" := by decide +kernel
theorem trName_shl_i : trName "instHShiftLeftOfShiftLeft" = nm "instHShiftLeftOfShiftLeft" := by decide +kernel
theorem trName_shl_j : trName "instShiftLeftUInt64" = nm "instShiftLeftUInt64" := by decide +kernel
theorem trName_shr_f : trName "HShiftRight.hShiftRight" = nm2 "HShiftRight" "hShiftRight" := by decide +kernel
theorem trName_shr_i : trName "instHShiftRightOfShiftRight" = nm "instHShiftRightOfShiftRight" := by decide +kernel
theorem trName_shr_j : trName "instShiftRightUInt64" = nm "instShiftRightUInt64" := by decide +kernel
theorem trName_xor_f : trName "HXor.hXor" = nm2 "HXor" "hXor" := by decide +kernel
theorem trName_xor_i : trName "instHXorOfXorOp" = nm "instHXorOfXorOp" := by decide +kernel
theorem trName_xor_j : trName "instXorOpUInt64" = nm "instXorOpUInt64" := by decide +kernel
theorem trName_div_f : trName "HDiv.hDiv" = nm2 "HDiv" "hDiv" := by decide +kernel
theorem trName_div_i : trName "instHDiv" = nm "instHDiv" := by decide +kernel
theorem trName_div_j : trName "instDivUInt64" = nm "instDivUInt64" := by decide +kernel
theorem trName_mod_f : trName "HMod.hMod" = nm2 "HMod" "hMod" := by decide +kernel
theorem trName_mod_i : trName "instHMod" = nm "instHMod" := by decide +kernel
theorem trName_mod_j : trName "instModUInt64" = nm "instModUInt64" := by decide +kernel

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Stores ds env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hps : ProgSh (progOf o) (sigOf o))
  (htabB : ∀ n hd, tabB n = some hd → tab n = some hd) (hG : ∀ t ∈ thmsB, t ∈ thms)
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs)
include acc hP hnat htab heqs hthms hps htabB hG heqsE

theorem bin_and {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HAnd.hAnd" ls) [t1, t2, t3, i, a, b]) (.w (x &&& y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HAnd.hAnd" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HAnd.hAnd") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_and64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HAnd.hAnd" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHAndOfAndOp" [0]) [U, .c "instAndOpUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HAnd" "hAnd") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHAndOfAndOp") [.zero]) [u64C, .const (nm "instAndOpUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHAndOfAndOp") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_and_f, trName_and_i, trName_and_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHAndOfAndOp") [.zero]) [u64C, .const (nm "instAndOpUInt64") []]])
        (by simpa [and64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x &&& y).toNat = x.toNat % big &&& y.toNat % big := by
        rw [mx, my]; exact UInt64.toNat_and x y
      show Denotes M.cval env φ ρ (u64ofC (litC (x &&& y).toNat)) X
      rw [hz]; exact d2

theorem bin_or {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HOr.hOr" ls) [t1, t2, t3, i, a, b]) (.w (x ||| y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HOr.hOr" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HOr.hOr") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_or64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HOr.hOr" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHOrOfOrOp" [0]) [U, .c "instOrOpUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HOr" "hOr") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHOrOfOrOp") [.zero]) [u64C, .const (nm "instOrOpUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHOrOfOrOp") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_or_f, trName_or_i, trName_or_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHOrOfOrOp") [.zero]) [u64C, .const (nm "instOrOpUInt64") []]])
        (by simpa [or64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x ||| y).toNat = x.toNat % big ||| y.toNat % big := by
        rw [mx, my]; exact UInt64.toNat_or x y
      show Denotes M.cval env φ ρ (u64ofC (litC (x ||| y).toNat)) X
      rw [hz]; exact d2

theorem bin_shl {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HShiftLeft.hShiftLeft" ls) [t1, t2, t3, i, a, b]) (.w (x <<< y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HShiftLeft.hShiftLeft" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HShiftLeft.hShiftLeft") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_shl64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HShiftLeft.hShiftLeft" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHShiftLeftOfShiftLeft" [0]) [U, .c "instShiftLeftUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HShiftLeft" "hShiftLeft") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHShiftLeftOfShiftLeft") [.zero]) [u64C, .const (nm "instShiftLeftUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHShiftLeftOfShiftLeft") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_shl_f, trName_shl_i, trName_shl_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHShiftLeftOfShiftLeft") [.zero]) [u64C, .const (nm "instShiftLeftUInt64") []]])
        (by simpa [shl64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x <<< y).toNat = ((x.toNat % big) <<< (y.toNat % big % 64)) % big := by
        rw [mx, my, UInt64.toNat_shiftLeft]; rfl
      show Denotes M.cval env φ ρ (u64ofC (litC (x <<< y).toNat)) X
      rw [hz]; exact d2

theorem bin_shr {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HShiftRight.hShiftRight" ls) [t1, t2, t3, i, a, b]) (.w (x >>> y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HShiftRight.hShiftRight" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HShiftRight.hShiftRight") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_shr64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HShiftRight.hShiftRight" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHShiftRightOfShiftRight" [0]) [U, .c "instShiftRightUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HShiftRight" "hShiftRight") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHShiftRightOfShiftRight") [.zero]) [u64C, .const (nm "instShiftRightUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHShiftRightOfShiftRight") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_shr_f, trName_shr_i, trName_shr_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHShiftRightOfShiftRight") [.zero]) [u64C, .const (nm "instShiftRightUInt64") []]])
        (by simpa [shr64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x >>> y).toNat = (x.toNat % big) >>> (y.toNat % big % 64) := by
        rw [mx, my, UInt64.toNat_shiftRight]
      show Denotes M.cval env φ ρ (u64ofC (litC (x >>> y).toNat)) X
      rw [hz]; exact d2
theorem bin_xor {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HXor.hXor" ls) [t1, t2, t3, i, a, b]) (.w (x ^^^ y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HXor.hXor" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HXor.hXor") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_xor64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HXor.hXor" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHXorOfXorOp" [0]) [U, .c "instXorOpUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HXor" "hXor") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHXorOfXorOp") [.zero]) [u64C, .const (nm "instXorOpUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHXorOfXorOp") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_xor_f, trName_xor_i, trName_xor_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHXorOfXorOp") [.zero]) [u64C, .const (nm "instXorOpUInt64") []]])
        (by simpa [xor64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x ^^^ y).toNat = Nat.xor (x.toNat % big) (y.toNat % big) := by
        rw [mx, my]; exact UInt64.toNat_xor x y
      show Denotes M.cval env φ ρ (u64ofC (litC (x ^^^ y).toNat)) X
      rw [hz]; exact d2
theorem bin_div {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HDiv.hDiv" ls) [t1, t2, t3, i, a, b]) (.w (x / y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HDiv.hDiv" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HDiv.hDiv") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_div64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HDiv.hDiv" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHDiv" [0]) [U, .c "instDivUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HDiv" "hDiv") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHDiv") [.zero]) [u64C, .const (nm "instDivUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHDiv") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_div_f, trName_div_i, trName_div_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHDiv") [.zero]) [u64C, .const (nm "instDivUInt64") []]])
        (by simpa [div64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x / y).toNat = x.toNat % big / (y.toNat % big) := by
        rw [mx, my]; exact UInt64.toNat_div x y
      show Denotes M.cval env φ ρ (u64ofC (litC (x / y).toNat)) X
      rw [hz]; exact d2
theorem bin_mod {vs : List ExprSpec.V} {ls : List Nat} {t1 t2 t3 i a b : X} {x y : UInt64}
    (ha : GenR.R M φ encB o kf thms vs a (.w x)) (hb' : GenR.R M φ encB o kf thms vs b (.w y)) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "HMod.hMod" ls) [t1, t2, t3, i, a, b]) (.w (x % y)) := by
  refine R_spine_intro (by decide) (fun hfl sh hnc hx dd ii haux ρ => ?_)
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    rw [xsh_apps] at hx
    simp [xshApp, Bridge.Real.NanoTiny.spine_c, binInst] at hx
    obtain ⟨p1, p2, p3, p4, pa, pb, hsp⟩ := spArgs6 ii (.c "HMod.hMod" ls) t1 t2 t3 i a b
    obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, hax, hbx⟩, -⟩ := hx
    simp [ExprSpec.apps, noNC, U, outside] at hnc
    have hA : ∀ q ∈ [(a, pa), (b, pb)], ∀ t ∈ auxEqs (sigOf o) (k + 1) dd q.2 (vs.map valSh) q.1, t ∈ thms := by
      intro e he t ht
      apply haux t
      rw [auxEqs_spine_eq (n := "HMod.hMod") (by decide) _ _ rfl]
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, ?_, ht⟩)
      rw [hsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp
    obtain ⟨Xa, da, ea⟩ := R_main hnc.1 ha hfl .uw (xsh_mono hax) dd pa (hA (a, pa) (by simp)) ρ
    obtain ⟨Xb, db, eb⟩ := R_main hnc.2 hb' hfl .uw (xsh_mono hbx) dd pb (hA (b, pb) (by simp)) ρ
    have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
    obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0
      (TabMono.conv_mono2 htabB heqsE (Conv.mono hG (conv_mod64 x.toNat y.toNat)))
    refine ⟨X, ?_, ?_⟩
    · have hN : substB (vs.map (encV encB)) (N dd ii (vs.map valSh)
          (ExprSpec.apps (.c "HMod.hMod" [0, 0, 0]) [U, U, U, ExprSpec.apps (.c "instHMod" [0]) [U, .c "instModUInt64" []], a, b])) =
          Engine.apps (.const (nm2 "HMod" "hMod") [.zero, .zero, .zero]) ([u64C, u64C, u64C,
            Engine.apps (.const (nm "instHMod") [.zero]) [u64C, .const (nm "instModUInt64") []]] ++
            [substB (vs.map (encV encB)) (N dd pa (vs.map valSh) a), substB (vs.map (encV encB)) (N dd pb (vs.map valSh) b)]) := by
        rw [N_spine (by decide) _ _ rfl, hsp]
        simp only [List.map_cons, List.map_nil]
        rw [N_spine (n := "instHMod") (by decide) _ _ rfl]
        simp [spArgs, N, U, trName_mod_f, trName_mod_i, trName_mod_j, trName_u64b, trLevel, substB, Engine.apps, NanoDen.u64C]
      rw [hN]
      exact den_apps_last2 (e1 := u64ofC (litC x.toNat)) (e2 := u64ofC (litC y.toNat))
        (L := [u64C, u64C, u64C, Engine.apps (.const (nm "instHMod") [.zero]) [u64C, .const (nm "instModUInt64") []]])
        (by simpa [mod64C, u64Bin, Engine.apps] using d1) ea da eb db
    · have mx : x.toNat % big = x.toNat := Nat.mod_eq_of_lt (by simpa [big] using x.toNat_lt)
      have my : y.toNat % big = y.toNat := Nat.mod_eq_of_lt (by simpa [big] using y.toNat_lt)
      have hz : (x % y).toNat = x.toNat % big % (y.toNat % big) := by
        rw [mx, my]; exact UInt64.toNat_mod x y
      show Denotes M.cval env φ ρ (u64ofC (litC (x % y).toNat)) X
      rw [hz]; exact d2
end sem

end Bridge.GenBits
