import Chain
import ConLeche.MainTheorem
import ConLeche.Model.Fold
open ConLeche
run_meta do
  let ds ← loadDs "/home/user/lean-assembly-compiler/Testing/denotes_real/tinyg.ndjson"
  runChain `P60 ds 60 "/tmp/p60.out"
#check @P60.ok
#print axioms P60.ok
universe w
/-- con-leche's own soundness applied to the kernel-proved acceptance: no acceptance hypothesis left -/
theorem P60.model (V : Type w) [SetTheory V] : Nonempty (ConLeche.Model V P60.E60) := by
  obtain ⟨m⟩ := ConLeche.Model.checkDeclsPure_sound_of (V := V) (μ := .verified) rfl P60.ok
  exact ⟨ConLeche.Model.Model.ofEnvModelM m⟩
#print axioms P60.model
