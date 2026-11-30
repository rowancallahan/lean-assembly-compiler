/- Bridge.Gen.General: `General.general` with its table hypotheses (`hsem`, `hthms`, `hpin`) discharged by the
generator's stream check `GenOkC`. Open: `Cases` (DENOTES-3) and `Wf`. -/
import Bridge.General
import Bridge.Gen.Check

namespace Bridge.Gen
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.ModelExists2 Bridge.Real.Engine
open Bridge.Real.NanoDen (encL)

universe w

theorem general_gen (V : Type w) [SetTheory V] (o : List (String × ExprSpec.X × ExprSpec.X))
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    {K : Nat} {ph : List (Name × Head)} {pt : List Thm} (hok : GenOkC K ph pt ds = true)
    {tyB : Expr} {encB : List UInt64 → Expr} {Wf : ExprSpec.X → Prop}
    (hcases : General.Cases tyB encB (genTab ph) NanoLDen.eqs (genThms pt) Wf (ExprSpec.progOf o))
    (hwf : Wf NanoTiny.mainX) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), ExprSpec.Ev (ExprSpec.progOf o) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  have hpin := natPin_gen hok
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have hnat : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  exact General.general V o accepted hpin
    (fun M hP => ⟨tabOk_gen accepted hnat M hok, eqsOk_gen accepted hnat M hP (preOk_gen hok)⟩)
    (thmsOk_gen hok) hcases hwf

end Bridge.Gen
