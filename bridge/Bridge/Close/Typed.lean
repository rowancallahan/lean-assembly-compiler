/- Bridge.Close.Typed (CLOSE-B): the extension step for a definition whose closed value the bridge's own engine
types (`HasTy`, sound by `Engine.sound`). No checker run.

This is the generated-declaration kind "aux def" (`k := λ Ts. rhs` with a λ-free `rhs`, typed through
`HasTy.lam`) and any other def that `HasTy` types at its stored type. The extension is δ-faithful: in the new
model, the stored value denotes the new constant's `cval`. -/
import Bridge.Close.Stores
import Bridge.Real.Scope

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

end Bridge.Close
