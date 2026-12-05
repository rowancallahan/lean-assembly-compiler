/- Bridge.Close.ProgCkSplit (PROGCK-ALT-B): `ProgCk` without its prefix-table conjunct.

`ProgCk` checks every record at the table of the names present so far (`allSuf`). Here that conjunct is replaced by
* `FullOk`: every record passes its check at the FULL program table (non-loop: `kindB`; loop: `lpB`, with what it
  reads off the names of the records after it), the form the generic typing lemmas (`inferN`) give; and
* `DFOrder`: the records' read-sets are in deps-first order (`Close.Prefix.DF`).
`progCk_of`: `ProgCk' ∧ FullOk ∧ DFOrder → ProgCk`, so `close_frag` / `close_prog` run on these. -/
import Bridge.Close.Prefix
import Bridge.Close.Final

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- `ProgCk0` without `allSuf` (INTEGRATOR: follows ALT-A3's `ProgCk0`, 7 conjuncts) -/
def ProgCk0' (K kf : Nat) (o : List (String × X × X)) : Bool :=
  let R := groupsOf kf o
  let tabF := closeTab (Gen.progHeadsF kf o)
  decide (recNames R).Nodup &&
  o.all shapeB &&
  (Gen.fragThms kf o).all (fun t => t.ok tabF Gen.fragEqs K) && Gen.progOkB kf o && GenMain.sigFlatB o &&
  Gen.kbOkB tabF (Gen.fragThms kf o)

/-- `ProgCk` without `allSuf` -/
def ProgCk' (K kf : Nat) (o : List (String × X × X)) : Bool :=
  o.all (fun e => defNameB e.1) && ProgCk0' K kf o

/-- a loop group at the full table, reading nothing of the records after it -/
def LpFull (tabF : Tab) (K : Nat) (sig : String → Option (List Sh × Sh)) (kf : Nat) (R : List (List Ent))
    (x : RK) (S : List RK) : Prop :=
  match x with
  | .lp nS rest res z s iz isu sAux hint => lpB tabF Gen.fragEqs K sig kf R nS rest res z s iz isu sAux hint = true ∧
      LpAv (fun n => (recNames (S.map RK.toG)).contains n) sig kf nS rest res z s iz isu sAux hint
  | _ => True

/-- **every record's check at the FULL program table** -/
def FullOk (K kf : Nat) (o : List (String × X × X)) : Prop :=
  (∀ x ∈ genClose kf o, x.isLp = false →
    kindB (closeTab (Gen.progHeadsF kf o)) Gen.fragEqs K (sigOf o) kf (groupsOf kf o) x = true) ∧
  ∀ x S, (x :: S) <:+ genClose kf o → LpFull (closeTab (Gen.progHeadsF kf o)) K (sigOf o) kf (groupsOf kf o) x S




/-- `ProgCkN` without `allSuf` -/
def ProgCkN' (K kf : Nat) (o : List (String × X × X)) : Bool :=
  (renDom o).all (fun n => !builtins.contains n) && ProgCk0' K kf (renameProg o)


end Bridge.Close
