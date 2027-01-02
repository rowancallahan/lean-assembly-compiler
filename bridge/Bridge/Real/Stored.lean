/- Bridge.Real.Stored: what `env` holds of a stream (`Stores`, Bridge/Sem.lean), in the form that the transfer kit reads.
A declaration's type is stored as the stream has it, so a type `∀ x₁…xₙ, @Eq S a b` comes back unchanged. -/
import Bridge.Transfer

namespace Bridge.Real
open ConLeche ConLeche.SetModel SetTheory

/-- the constant of a definition or theorem of `ds`, with its type read as a telescope -/
theorem stored_teleS {ds : Array Declaration} {env : Env} (hst : Stores ds env) {pd : Declaration} (hmem : pd ∈ ds)
    {cv : ConstantVal} (hcv : Declares pd cv) (Ts : List Expr) (b : Expr) (hty : cv.type = piN Ts b) :
    ∃ c, env.find? cv.name = some c ∧ c.toConstantVal.levelParams = cv.levelParams ∧ c.toConstantVal.type = piN Ts b := by
  obtain ⟨c, hf, e⟩ := hst.find hmem hcv
  exact ⟨c, hf, by rw [e], by rw [e, hty]⟩

end Bridge.Real
