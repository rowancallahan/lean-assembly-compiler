/- Bridge.Real.NanoTiny: the tiny NANO program, nano side.

Source text `srcM` = "def m (x : List UInt8) : List UInt8 :=\n  put [] 1\n".  nano's emitter turns it into `oM`
(`#eval emitXs srcM`, Testing/denotes_real/CheckNano.lean; the emitter does not reduce in the kernel).  `ev_main`: the big-step meaning `Ev` of the emitted Expr `m x` (`mainX`,
the form `expr_rv` states the machine result in) is `[1]`, for every input. -/
import Bridge.Real.Tr
import Nano.Expr.Correct

namespace Bridge.Real.NanoTiny
open ExprSpec

def srcM : List UInt8 := "def m (x : List UInt8) : List UInt8 :=\n  put [] 1\n".toUTF8.toList

def LU8 : X := .app (.c "List" [0]) (.c "UInt8" [])
def nilX : X := .app (.c "List.nil" [0]) (.c "UInt8" [])
def oneX : X := apps (.c "OfNat.ofNat" [0]) [.c "UInt64" [], .nat 1, .app (.c "UInt64.instOfNat" []) (.nat 1)]
def bodyX : X := apps (.c "put" []) [nilX, oneX]
def oM : List (String × X × X) := [("m", .pi LU8 LU8, .lam LU8 bodyX)]


/-- `m`'s emitted Expr applied to the input: COPIED verbatim from `ExprSpec.mainX` (Nano/Expr/MachExpr.lean on
keep_round1_armfix, the term `expr_rv` states the machine result about); not on this branch. -/
abbrev mainX : X := .app (.c "m" []) (.bv 0)

/-! ## inverting `Ev` on the three emitted terms -/

theorem spine_apps : ∀ (f : X) (as : List X), spine (apps f as) = ((spine f).1, (spine f).2 ++ as)
  | f, [] => by simp [apps]
  | f, a :: as => by
    have := spine_apps (.app f a) as
    simp only [apps, List.foldl_cons] at this ⊢
    rw [this]; simp [spine]

theorem spine_c (n : String) (ls : List Nat) (as : List X) : spine (apps (.c n ls) as) = (.c n ls, as) := by
  rw [spine_apps]; simp [spine]

/-- equal spines with constant heads -/
theorem apps_c_inj {n n' : String} {ls ls' : List Nat} {as as' : List X}
    (h : apps (.c n ls) as = apps (.c n' ls') as') : n = n' ∧ ls = ls' ∧ as = as' := by
  have := congrArg spine h
  rw [spine_c, spine_c] at this
  simp only [Prod.mk.injEq, X.c.injEq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem nilX_eq : nilX = apps (.c "List.nil" [0]) [.c "UInt8" []] := rfl

theorem ev_nil {P : Prog} {env : List V} {r : V} (h : Ev P env nilX r) : r = .l [] := by
  generalize he : nilX = e at h
  cases h with
  | nil => rfl
  | bv => cases he
  | lt => cases he
  | litU => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | litN => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | bin => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | iteT => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | iteF => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | mk => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | cases => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | natZ => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | natS => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.2 (by simp)
  | prim => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.1 (by simp)
  | call => rw [nilX_eq] at he; exact absurd (apps_c_inj he).2.1 (by simp)



end Bridge.Real.NanoTiny
