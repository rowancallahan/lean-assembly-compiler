/- Bridge.Close.FullIt (EXPR-1, FullOk assembly): the `.it` kind at the full table (GEN-FACTS `itB_tab` at `L = []`). -/
import Bridge.Close.ItTab

namespace Bridge.Close
open ConLeche Bridge Bridge.Real Bridge.Real.Engine

theorem tabB_nil (tab : Tab) : tabB tab [] = tab := by
  funext n; simp [tabB, tabOff, recNames]

theorem itB_full (ph : List (Name × Head)) (s : ParSpec.Sh) (K : Nat) (hK : 19 ≤ K) (hK' : 3 * pc s + 4 ≤ K) :
    itB (closeTab ph) Gen.fragEqs K s = true := by
  have := itB_tab ph [] (by simp [recNames]) s K hK hK'
  rwa [tabB_nil] at this

end Bridge.Close
