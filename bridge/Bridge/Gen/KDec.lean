/- Bridge.Gen.KDec: `GenOkF` in a form the kernel evaluates. The stream checks read `ds` with `Array.any`, whose
loop is well-founded recursion (the kernel unfolds it at great cost); `GenOkFL` reads `ds.toList` with `List.any`
(structural), and `GenOkFL_eq` turns `decide +kernel` on it into `GenOkF … ds = true`. -/
import Bridge.Gen.Frag

namespace Bridge.Gen.KDec
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.Gen Bridge.GenNorm

def hasDefnL (ds : List Declaration) (p : Name × Head) : Bool :=
  ds.any fun | .defnDecl cv _ _ => cv == ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩ | _ => false
def hasThmL (ds : List Declaration) (t : Thm) : Bool :=
  ds.any fun | .thmDecl cv _ => cv == ⟨t.n, [], t.stmt⟩ | _ => false
def natPinL (ds : List Declaration) : Bool := ds.any fun | .indDecl b _ => basisPinHit b == some .natK | _ => false
def eqPinL (ds : List Declaration) : Bool := ds.any fun | .indDecl b _ => basisPinHit b == some .eqK | _ => false
def blockHasL (ds : List Declaration) (former : ConstantVal) (ctors : List ConstantVal) : Bool :=
  ds.any fun
    | .indDecl b nP => basisPinHit b == none && (match blockParts? nP b with
        | some p => (match p.members with
          | [ms] => ms.cvT == former && ctors.all (fun c => ms.ctors.any (·.1 == c)) &&
              (match Expr.stripPis (p.nP + ms.nIdx) former.type with
               | some (_, .sort _) => true | _ => false)
          | _ => false)
        | none => false)
    | _ => false
def blocksOkL (ds : List Declaration) (bs : List ((Name × Head) × List (Name × Head))) : Bool :=
  bs.all fun b => blockHasL ds (IndHeads.cvOf b.1) (b.2.map IndHeads.cvOf)

def preOkFL (ds : List Declaration) : Bool :=
  (NanoDen.defHeads ++ NanoLDen.defHeadsL ++ fragPreDefs).all (hasDefnL ds) &&
  (NanoRDen.opEqT :: bufEqT :: GenTabs.thmsAll).all (hasThmL ds) && natPinL ds && blocksOkL ds fragBlocks &&
  eqPinL ds && eqHeadOk

def GenOkFL (K kf : Nat) (o : List (String × ExprSpec.X × ExprSpec.X)) (ds : List Declaration) : Bool :=
  preOkFL ds && (progHeadsF kf o).all (fun p => hasDefnL ds p && headSc p.2 && p.2.ps.isEmpty) &&
  (allEqs kf o).all (hasThmL ds) &&
  (fragThms kf o).all (fun t => t.ok (fragTab (progHeadsF kf o)) fragEqs K) && progOkB kf o &&
  GenMain.sigFlatB o && kbOkB (fragTab (progHeadsF kf o)) (fragThms kf o)

section
variable (ds : Array Declaration)
theorem hasDefnL_eq : hasDefnL ds.toList = hasDefn ds := funext fun _ => Array.any_toList
theorem hasThmL_eq : hasThmL ds.toList = hasThm ds := funext fun _ => Array.any_toList
theorem natPinL_eq : natPinL ds.toList = natPin ds := Array.any_toList
theorem eqPinL_eq : eqPinL ds.toList = eqPin ds := Array.any_toList
theorem blockHasL_eq : blockHasL ds.toList = Ind.blockHas ds := funext fun _ => funext fun _ => Array.any_toList
theorem blocksOkL_eq : blocksOkL ds.toList = IndHeads.blocksOk ds := by
  funext bs; simp only [blocksOkL, IndHeads.blocksOk, blockHasL_eq]
theorem preOkFL_eq : preOkFL ds.toList = preOkF ds := by
  simp only [preOkFL, preOkF, hasDefnL_eq, hasThmL_eq, natPinL_eq, eqPinL_eq, blocksOkL_eq]

/-- **the kernel route**: `GenOkF` from its list form -/
theorem GenOkFL_eq (K kf : Nat) (o : List (String × ExprSpec.X × ExprSpec.X)) : GenOkFL K kf o ds.toList = GenOkF K kf o ds := by
  simp only [GenOkFL, GenOkF, preOkFL_eq, hasDefnL_eq, hasThmL_eq]
end

end Bridge.Gen.KDec
