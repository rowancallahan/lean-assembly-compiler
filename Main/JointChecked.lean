/- JointChecked: **the prelude fact from con-leche's checker**.  `Joint.PreludeOk` asks that the prelude has a model; con-leche's main theorem on parsed
declarations gives one when its checker accepts them (without `--allow-axioms`).  That is a fact one can run: Testing/denotes_real/check_prelude437.sh.
The only file of `Main/` with a statement about the checker. -/
import Joint
import ConLeche.Model.PureChecker

namespace Joint
open ConLeche SetTheory
universe w

/-- a prelude that con-leche accepts, and that has what nano's terms use, is right in every set theory -/
theorem preludeOk_of_accepted (V : Type w) [SetTheory V] {cfg : Cached.Config} (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    {pins : List NatOpPinSet} {pre : Array Declaration} (acc : (Cached.checkDecls cfg pins pre).isOk) (ok : Bridge.Close.preludeOkB pre = true) :
    PreludeOk V pre := ⟨ConLeche.model_exists V cfg hv ha pins pre acc, ok⟩

end Joint
