/- Bridge.Close.FullTy (EXPR-1, FullOk assembly): shape types and `deqB` at the full table `closeTab ph`. -/
import Bridge.Close.FullIt
import Bridge.Close.StepB

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm

/-- the `sortTyB` conjuncts of `auxStepB` / `csB` on shape types -/
theorem sortTy_trS (ph : List (Name × Head)) (s : ParSpec.Sh) (K : Nat) (hK : 3 * pc s + 4 ≤ K) :
    sortTyB (closeTab ph) Gen.fragEqs K (trS s) = true := by
  have h := infer_trS s K hK
  have h' : infer (closeTab ph) Gen.fragEqs [] K (trS s) = some (shT s) := by
    refine Bridge.Gen.InferN.infer_tab_local K _ _ h fun n hn => ?_
    have := tab_good ph [] (by simp [recNames]) (goodN_trS s n hn)
    rwa [tabB_nil] at this
  unfold sortTyB; rw [h']; cases s <;> rfl

theorem deqB_full (ph : List (Name × Head)) (K : Nat) (hK : 19 ≤ K) : deqB (closeTab ph) Gen.fragEqs K = true := by
  have := deqB_tab ph [] (by simp [recNames]) K hK
  rwa [tabB_nil] at this

end Bridge.Close
