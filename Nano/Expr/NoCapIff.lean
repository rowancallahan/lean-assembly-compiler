/- Nano/Expr/NoCapIff: `NoCap` (Nano/Expr/Entry.lean, the run premise of the headline theorems) is equivalent to the
self-contained `NanoMain.NoCap'` (Nano/Main/NoCapCore.lean), with no hypothesis: `pOf` picks the unique program of the
front-end relations (`pOf_eq`, from `lexesD_det` and the parser being a function). -/
import Nano.Expr.Entry
import Nano.Main.Compile
import Nano.Main.NoCapCore

namespace ExprSpec
open NanoMain ParSpec

theorem noCap_iff (t inp : List UInt8) : NoCap t inp ↔ NoCap' t inp := by
  constructor
  · intro h ts p hl hp hn
    exact h p (pOf_eq hl hp hn)
  · intro h p hpo
    unfold pOf at hpo
    split at hpo
    · rename_i hex
      cases hpo
      obtain ⟨ts, hl, hp, hn⟩ := Classical.choose_spec hex
      exact h ts _ hl hp hn
    · cases hpo

end ExprSpec
