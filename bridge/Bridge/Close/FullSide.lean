/- Bridge.Close.FullSide (EXPR-1, FullOk assembly): the decide-level side conditions of the kinds at the full table:
`fragEqs` mention no close name, and the table's `Eq` / `Prod` / `Prod.mk` heads. -/
import Bridge.Close.Common
import Bridge.Close.Gen
import Bridge.Close.Mono

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)

/-- **the `eqs.all (noC …)` conjuncts**: `fragEqs` mention no record name -/
theorem fragEqs_noCN {n : Name} (hn : closeName n = true) : Gen.fragEqs.all (fun p => noC n p.1) = true :=
  List.all_eq_true.2 fun p hp => noC_of_allC' (P := closeName) hn _ (List.all_eq_true.1 fragEqs_close p hp)

theorem pre_prod : (Gen.fragPre ++ deqHeads).lookup (nm "Prod") = some GenIte.prodHead := by decide +kernel
theorem pre_prodMk : (Gen.fragPre ++ deqHeads).lookup (nm2 "Prod" "mk") = some GenIte.prodMkHead := by decide +kernel

theorem closeTab_prod (ph : List (Name × Head)) :
    (closeTab ph (nm "Prod") == some GenIte.prodHead) = true ∧
      (closeTab ph (nm2 "Prod" "mk") == some GenIte.prodMkHead) = true := by
  rw [closeTab_pre ph pre_prod, closeTab_pre ph pre_prodMk]; simp

/-- record names are never `False` / `Eq` -/
theorem closeName_ne {k : Name} (hk : closeName k = true) : (k != falseName) = true ∧ (k != eqName) = true := by
  constructor <;> (simp only [bne_iff_ne, ne_eq]; rintro rfl; revert hk; decide)

end Bridge.Close
