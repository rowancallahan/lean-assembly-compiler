/- Bridge.Close.FullLpCtx (PROGCK-ALT-C): the context of a loop record of an accepted, renamed program, and the
table / signature / records its `lpB` is checked at. -/
import Bridge.Close.FullLp
import Bridge.Close.Gen

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- a loop def `e` of the renamed program `renameProg o` (`o` accepted by `emitXs`), its signature and body -/
structure LoopCtx (o : List (String × X × X)) (kf : Nat) (e : String × X × X) (ps : List Sh) (res : Sh)
    (ls : List Nat) (Mo : X) (fi : Nat) (z T0 s : X) : Prop where
  emit : ∃ src, emitXs src = .ok o
  prog : Gen.progOkB kf (renameProg o) = true
  mem : e ∈ renameProg o
  sig : sigTy e.2.1 = some (ps, res)
  body : strip ps.length e.2.2 = some (.app (.app (.app (.app (.c "Nat.casesOn" ls) Mo) (.bv fi)) z) (.lam T0 s))
  shape : fi + 1 = ps.length ∧ ps.head? = some .nt

/-- the full table -/
def lpT (o : List (String × X × X)) (kf : Nat) : Tab := closeTab (Gen.progHeadsF kf (renameProg o))

/-- the succ arm's aux records -/
def lpSAux (o : List (String × X × X)) (kf : Nat) (e : String × X × X) (ps : List Sh) (ls : List Nat) (Mo : X)
    (fi : Nat) (z T0 s : X) : List RK :=
  (auxEqs (sigOf (renameProg o)) kf (trName e.1) (loopSPos ls Mo fi z T0) (.nt :: ps.reverse) s).reverse.filterMap
    thmRK

end Bridge.Close
