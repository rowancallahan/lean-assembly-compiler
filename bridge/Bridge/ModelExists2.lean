/- Bridge.ModelExists2: `model_exists'`, the model-existence step of the headline. A root of `BridgeReal`
(bridge/lakefile.toml); called by `GenMain.general_frag` and `Close.close_frag`.

`model_exists'`: `model_exists` plus `cval_params` (`CvalParams`: a model's constant valuation reads only the
constant's own level parameters). It needs no upstream change. The proof follows `MainTheorem.model_exists`
(MainTheorem.lean:96): the model is `Model.ofEnvModelM m` (Model/Denotes.lean:379), whose
`cval := cvalOf m.base2.acval`; `cvalOf acval n ψ = interp V (fun _ => ∅) (acval n ψ)` (Model/Denotes.lean:57). So
`cval_params` is `congrArg` of the core carrier's own `EnvModel.acval_params` (Model/Annot/EnvModel.lean:60).

What it uses from con-leche: `Cached.checkDecls_sound` (an accepted stream has an `EnvModel`) and
`EnvModel.acval_params`. `(Model.ofEnvModelM m).cval` unfolds here (`show`, then `unfold Model.cvalOf`), so no
exposed lemma is needed upstream. The file paths and line numbers above are con-leche's, at the revision pinned
in bridge/lakefile.toml. -/
import ConLeche.MainTheorem
import ConLeche.Verify.Cached.MainC
import ConLeche.Model.Denotes

namespace Bridge.ModelExists2
open ConLeche SetTheory

universe w

/-- a model's constant valuation reads only the constant's own level parameters -/
def CvalParams {V : Type w} [SetTheory V] {env : Env} (M : Model V env) : Prop :=
  ∀ (n : Name) (ci : ConstantInfo), env.find? n = some ci →
    ∀ ψ₁ ψ₂ : Name → Nat, (∀ p ∈ ci.toConstantVal.levelParams, ψ₁ p = ψ₂ p) → M.cval n ψ₁ = M.cval n ψ₂

theorem model_exists' (V : Type w) [SetTheory V]
    (pins : List NatOpPinSet) (ds : Array Declaration) (env : Env)
    (accepted : Cached.checkDecls .verified pins ds = .ok env) :
    ∃ M : Model V env, CvalParams M := by
  obtain ⟨m⟩ := Cached.checkDecls_sound (V := V) rfl accepted
  refine ⟨Model.Model.ofEnvModelM m, fun n ci hf ψ₁ ψ₂ hp => ?_⟩
  show Model.cvalOf m.base2.acval n ψ₁ = Model.cvalOf m.base2.acval n ψ₂
  unfold Model.cvalOf
  rw [m.base2.acval_params n ci hf ψ₁ ψ₂ hp]

end Bridge.ModelExists2
