/- Nano/Parser/ParLayout: the names of Par1's work-memory layout, for the proofs (Testing/notes/DEF_CAP.md).
`ly% e` = the NUMERAL that `e` evaluates to, where `e` is Nat arithmetic over the names of `Ly` below.  The names are read from Par1's
generated layout block, so a new def cap needs no edit here; omega / simp / decide see the numeral, as if it were written by hand. -/
import Lean.Elab.Term
import Lean.Elab.SyntheticMVars
import Nano.Parser.Par1

namespace Ly
/-- the def cap -/
def cap : Nat := C.d2.toNat
/-- number of parameter codes of all defs together -/
def npar : Nat := C.d8.toNat
/-- parameter codes start -/
def par : Nat := C.d6.toNat
/-- shape rows start -/
def shp : Nat := C.d6.toNat + C.d8.toNat
/-- bindings start (= end of the shape rows) -/
def bnd : Nat := C.d9.toNat
/-- hash buckets start -/
def hsh : Nat := C.d9.toNat + C.d10.toNat
/-- tokens start -/
def tok : Nat := C.d11.toNat
end Ly

/-- `ly% e`: the numeral `e` evaluates to (names of `Ly`) -/
syntax:max (name := lyTerm) "ly%" term:max : term

open Lean Elab Term Meta in
@[term_elab lyTerm] def elabLy : TermElab := fun stx ty? => do
  let e : Term := ⟨← stx[1].replaceM fun  -- names mean `Ly.*` whatever local names are in scope
    | .ident _ _ n _ => return some (mkCIdent (`Ly ++ n))
    | _ => return none⟩
  let x ← withSynthesize (elabTermEnsuringType e (mkConst ``Nat))
  let .lit (.natVal n) ← whnf (← instantiateMVars x) | throwError "ly%: not a closed Nat"
  elabTerm (Syntax.mkNumLit (toString n)) ty?

namespace C
@[simp] theorem d2_toNat : d2.toNat = ly%cap := rfl
@[simp] theorem d8_toNat : d8.toNat = ly%npar := rfl
@[simp] theorem d6_toNat : d6.toNat = ly%par := rfl
@[simp] theorem d68_toNat : (d6 + d8).toNat = ly%shp := rfl

/-- the regions as the proofs use them -/
theorem ly_ok : (147520 + 8 * ly%cap = ly%par) ∧ (ly%par + ly%npar = ly%shp) ∧ (ly%shp + 3 * 8192 = ly%bnd) ∧
    (ly%bnd + 4 * 1024 = ly%hsh) ∧ (ly%hsh + 1024 = ly%tok) := by decide
end C
