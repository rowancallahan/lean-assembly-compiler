/- Bridge.Gen.DefTab: the program-head table gives every def its own head, for every program whose def names are
distinct, dot-free, not reserved (as `emitXs` accepts); `m` (the main) may
coincide with the prelude's `m` entry, which has main's head. -/
import Bridge.Gen.AuxTab
import Bridge.Gen.InferN.Main

namespace Bridge.Gen
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 LU8c)

theorem fragPre_m : fragPre.lookup (nm "m") = some ⟨[], [LU8c], LU8c⟩ := by decide +kernel

theorem defKeys_sub (o : List (String × X × X)) :
    ((o.filterMap (fun e => (sigTy e.2.1).map fun (ps, res) => (trName e.1, (⟨[], ps.map trS, trS res⟩ : Head)))).map
      Prod.fst).Sublist (o.map fun e => trName e.1) := by
  induction o with
  | nil => simp
  | cons e o ih =>
    simp only [List.filterMap_cons, List.map_cons]
    cases hs : sigTy e.2.1 with
    | none => exact ih.cons _
    | some q => simp only [Option.map_some, List.map_cons]; exact ih.cons_cons _


end Bridge.Gen
