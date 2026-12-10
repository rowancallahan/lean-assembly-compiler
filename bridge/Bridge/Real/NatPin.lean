/- Bridge.Real.NatPin: `natPin`, the check that a declaration stream holds con-leche's pinned `Nat` block (split out of
Bridge.Main, so that the general theorems do not import the demo stream Bridge.Real.Data.DsM). -/
import ConLeche.MainTheorem

namespace Bridge
open ConLeche

/-- a stream holding a record con-leche recognises as its pinned `Nat` block -/
def natPin (ds : Array Declaration) : Bool := ds.any fun | .indDecl b _ => basisPinHit b == some .natK | _ => false

theorem natPin_of {ds : Array Declaration} (h : natPin ds = true) :
    ∃ b nP, Declaration.indDecl b nP ∈ ds ∧ basisPinHit b = some .natK := by
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hp with
  | .indDecl b nP, hp => exact ⟨b, nP, hd, by simpa using hp⟩

end Bridge
