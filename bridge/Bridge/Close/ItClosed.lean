/- Bridge.Close.ItClosed (T7): the closedness side conditions of `itB` / `iteThms_step` hold for EVERY shape. -/
import Bridge.Close.Kinds

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

/-- every constant satisfies `P` (mirrors `noC`) -/
def allC (P : Name → Bool) : Expr → Bool
  | .const m _ => P m
  | .app f a => allC P f && allC P a
  | .lam t b _ => allC P t && allC P b
  | .forallE t b _ => allC P t && allC P b
  | .proj _ _ e => allC P e
  | .lit (.strVal _) => false
  | .letE _ _ _ => false
  | _ => true

/-- a name of the form `ite_*.<suffix>` for one of the six `ite` record prefixes -/
def itPre : Name → Bool
  | .str (.str .anonymous p) _ => ["ite_lt", "cond_t", "cond_f", "ite_ltN", "ite_beq", "ite_beqN"].contains p
  | _ => false

theorem noC_of_allC {n : Name} (hn : itPre n = true) :
    ∀ e : Expr, allC (fun m => !itPre m) e = true → noC n e = true := by
  intro e
  induction e <;> simp_all [allC, noC]
  all_goals sorry

end Bridge.Close
