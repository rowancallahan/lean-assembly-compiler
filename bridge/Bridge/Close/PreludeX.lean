/- Bridge.Close.PreludeX (CLOSE-B): the generic ι / unfolding lemmas the checker-free route reads, as con-leche
theorem records with `Eq.refl` proofs (con-leche checks each by one ι- or δ-step). They join the FIXED prelude
stream, which is accepted once. They are stated over bound motives and functions, with no λ in the statement, so
using them at a program's λ-terms needs only `Inhab.piN` at values, never syntactic matching against con-leche's
binder annotations.

* `pcases_mk`: `∀ A B (M : A × B → Type) (f : ∀ a b, M (a, b)) a b, Prod.casesOn (a, b) f = f a b`
* `nrec_zero`: `∀ (M : Nat → Type) z s, Nat.rec z s 0 = z`
* `nrec_succ`: `∀ (M : Nat → Type) z s n, Nat.rec z s (n+1) = s n (Nat.rec z s n)`
* `deq_u64_eq` / `deq_nat_eq`: `∀ a b, deq.u64 a b = instDecidableEqBool (a == b) true`
* `deceq_bool`: `DecidableEq Bool = ∀ a b : Bool, Decidable (a = b)` (in `Sort 1`) -/
import Bridge.Gen.Frag

namespace Bridge.Close
open ConLeche Bridge.Real Bridge.Real.Engine Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 u64C)
open Bridge.Real.Tiny (natC succC)

def L1 : Level := .succ .zero
def T1 : Expr := .sort L1
def pi (t b : Expr) : Expr := .forallE t b ⟨.never⟩
def lam (t b : Expr) : Expr := .lam t b ⟨.never⟩
def eqT (u : Level) (S a b : Expr) : Expr := Engine.apps (.const (nm "Eq") [u]) [S, a, b]
def reflT (u : Level) (S a : Expr) : Expr := Engine.apps (.const Gen.eqNameE [u]) [S, a]
def prodT (A B : Expr) : Expr := Engine.apps (.const (nm "Prod") [.zero, .zero]) [A, B]
def mkT (A B a b : Expr) : Expr := Engine.apps (.const (nm2 "Prod" "mk") [.zero, .zero]) [A, B, a, b]
def pcasesT (A B M p f : Expr) : Expr := Engine.apps (.const (nm2 "Prod" "casesOn") [L1, .zero, .zero]) [A, B, M, p, f]
def nrecT (M z s n : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "rec") [L1]) [M, z, s, n]
def zeroT : Expr := .const (nm2 "Nat" "zero") []
def succT (n : Expr) : Expr := .app succC n

/-- binder types of `pcases_mk` (A, B, M, f, a, b) -/
def pcasesTs : List Expr :=
  [T1, T1, pi (prodT (.bvar 1) (.bvar 0)) T1,
   pi (.bvar 2) (pi (.bvar 2) (.app (.bvar 2) (mkT (.bvar 4) (.bvar 3) (.bvar 1) (.bvar 0)))),
   .bvar 3, .bvar 3]

def piD (Ts : List Expr) (b : Expr) : Expr := Ts.foldr pi b
def lamD (Ts : List Expr) (b : Expr) : Expr := Ts.foldr lam b

def pcasesMkStmt : Expr :=
  let mk := mkT (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)
  piD pcasesTs (eqT L1 (.app (.bvar 3) mk) (pcasesT (.bvar 5) (.bvar 4) (.bvar 3) mk (.bvar 2))
    (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))
def pcasesMkPf : Expr :=
  lamD pcasesTs (reflT L1 (.app (.bvar 3) (mkT (.bvar 5) (.bvar 4) (.bvar 1) (.bvar 0)))
    (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0)))

/-- binder types of the `Nat.rec` lemmas (M, z, s) -/
def nrecTs : List Expr :=
  [pi natC T1, .app (.bvar 0) zeroT,
   pi natC (pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (succT (.bvar 1))))]

def nrecZeroStmt : Expr :=
  piD nrecTs (eqT L1 (.app (.bvar 2) zeroT) (nrecT (.bvar 2) (.bvar 1) (.bvar 0) zeroT) (.bvar 1))
def nrecZeroPf : Expr := lamD nrecTs (reflT L1 (.app (.bvar 2) zeroT) (.bvar 1))

def nrecSuccStmt : Expr :=
  piD (nrecTs ++ [natC]) (eqT L1 (.app (.bvar 3) (succT (.bvar 0)))
    (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (succT (.bvar 0)))
    (.app (.app (.bvar 1) (.bvar 0)) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))
def nrecSuccPf : Expr :=
  lamD (nrecTs ++ [natC]) (reflT L1 (.app (.bvar 3) (succT (.bvar 0)))
    (.app (.app (.bvar 1) (.bvar 0)) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))

/-- `deq.u64 a b = instDecidableEqBool (a == b) true` (and the `Nat` one) -/
def decT (p : Expr) : Expr := .app (.const (nm "Decidable") []) p
def instDEqBoolT (x : Expr) : Expr := Engine.apps (.const (nm "instDecidableEqBool") []) [x, NanoLDen.boolC true]
def deqStmt (T : Expr) (beq deq : Expr → Expr → Expr) : Expr :=
  piD [T, T] (eqT L1 (decT (eqBC (beq (.bvar 1) (.bvar 0)))) (deq (.bvar 1) (.bvar 0))
    (instDEqBoolT (beq (.bvar 1) (.bvar 0))))
def deqPf (T : Expr) (beq : Expr → Expr → Expr) : Expr :=
  lamD [T, T] (reflT L1 (decT (eqBC (beq (.bvar 1) (.bvar 0)))) (instDEqBoolT (beq (.bvar 1) (.bvar 0))))

/-- `DecidableEq Bool = ∀ a b : Bool, Decidable (a = b)`: the unfolding of `DecidableEq` at `Bool`, as an equation
of types (con-leche checks it by one δ-step; the Model has no δ, so the head of `instDecidableEqBool` reads it) -/
def deceqL : Expr := .app (.const (nm "DecidableEq") [L1]) NanoLDen.boolTy
def deceqR : Expr :=
  piD [NanoLDen.boolTy, NanoLDen.boolTy] (decT (eqT L1 NanoLDen.boolTy (.bvar 1) (.bvar 0)))
def deceqStmt : Expr := eqT (.succ L1) T1 deceqL deceqR
def deceqPf : Expr := reflT (.succ L1) T1 deceqL

/-- **the separating theorem** `bool_sep : false = true → False`: the one stored fact that keeps a model from
identifying `Bool.false` with `Bool.true` (and, through the stored equations, distinct byte lists: `Close.Sep`).
Proof: `fun h => Eq.rec (motive := fun b _ => Bool.rec True False b) True.intro h`. -/
def falseC : Expr := .const (nm "False") []
def boolSepStmt : Expr := pi (eqT L1 NanoLDen.boolTy (NanoLDen.boolC false) (NanoLDen.boolC true)) falseC
def boolSepMotive : Expr :=
  lam NanoLDen.boolTy (lam (eqT L1 NanoLDen.boolTy (NanoLDen.boolC false) (.bvar 0))
    (Engine.apps (.const (nm2 "Bool" "rec") [L1])
      [lam NanoLDen.boolTy (.sort .zero), .const (nm "True") [], falseC, .bvar 1]))
def boolSepPf : Expr :=
  lam (eqT L1 NanoLDen.boolTy (NanoLDen.boolC false) (NanoLDen.boolC true))
    (Engine.apps (.const (nm2 "Eq" "rec") [.zero, L1])
      [NanoLDen.boolTy, NanoLDen.boolC false, boolSepMotive, .const (nm2 "True" "intro") [], NanoLDen.boolC true,
       .bvar 0])

/-- the extra prelude records -/
def preludeX : List Declaration :=
  [.thmDecl ⟨nm "pcases_mk", [], pcasesMkStmt⟩ pcasesMkPf,
   .thmDecl ⟨nm "nrec_zero", [], nrecZeroStmt⟩ nrecZeroPf,
   .thmDecl ⟨nm "nrec_succ", [], nrecSuccStmt⟩ nrecSuccPf,
   .thmDecl ⟨nm "deq_u64_eq", [], deqStmt u64C beqUC deqUC⟩ (deqPf u64C beqUC),
   .thmDecl ⟨nm "deq_nat_eq", [], deqStmt natC beqNatC deqNC⟩ (deqPf natC beqNatC),
   .thmDecl ⟨nm "deceq_bool", [], deceqStmt⟩ deceqPf,
   .thmDecl ⟨nm "bool_sep", [], boolSepStmt⟩ boolSepPf]

end Bridge.Close
