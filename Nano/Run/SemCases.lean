/- The semantic case split the machine theorems need (`SemCases`: ok / a stop of the meaning / out of room below a bound, for a work block
and every code-position table).
Machine-independent. -/
import Nano.SelfHost.Bridge.MainConvF
import Nano.SelfHost.Bridge.MainConvX
import Nano.SelfHost.Bridge.MainConv
import Nano.SelfHost.Bridge.SemX
import Nano.Run.NdTop
namespace SimW
open Templates CallProbe C GenRef ParSpec

/-- the semantic case split the machine theorem needs, for input `x`, work block `[wb, wb + wl)` (8-aligned base, the
length of the output block in its topmost word) and every code-position table `T` -/
def SemCases (ov : Nat → Option HandRun) (p : List DefA) (R : List UInt8 → Nat) (x : List UInt8) (wb wl : Nat) : Prop :=
  (∃ y, NanoMain.SemF NanoMain.κC p x = .ok y ∧ ∀ T, ∃ vs H', semAt (pcOf 268435456 (wb + 16) (UInt64.ofNat x.length)
      (NanoMain.inpW x) T ov) p (p.length - 1) [] ((wb + wl) / 8 * 8 - 8) (startH (wb + 16)) = some (vs, H')) ∨
  (∃ xk : NanoMain.EStop, NanoMain.SemF NanoMain.κC p x = .error xk.s ∧ ∀ T, semAtF (pcOf 268435456 (wb + 16) (UInt64.ofNat x.length)
      (NanoMain.inpW x) T ov) p (p.length - 1) [] ((wb + wl) / 8 * 8 - 8) (startH (wb + 16)) = .error xk.f) ∨
  ((∀ T, semAtF (pcOf 268435456 (wb + 16) (UInt64.ofNat x.length) (NanoMain.inpW x) T ov) p (p.length - 1) []
      ((wb + wl) / 8 * 8 - 8) (startH (wb + 16)) = .error .room) ∧ wl < R x)

theorem semAtF_pcT (κ hb : Nat) (c : UInt64) (i : Nat → UInt64) (T T' : Buf) (ov : Nat → Option HandRun) (p : List DefA) (k : Nat) :
    semAtF (pcOf κ hb c i T ov) p k = semAtF (pcOf κ hb c i T' ov) p k :=
  NanoMain.semAtF_T (pcOf κ hb c i T' ov) _ p k

theorem semAt_pcT (κ hb : Nat) (c : UInt64) (i : Nat → UInt64) (T T' : Buf) (ov : Nat → Option HandRun) (p : List DefA) (k : Nat) :
    semAt (pcOf κ hb c i T ov) p k = semAt (pcOf κ hb c i T' ov) p k :=
  NanoMain.semAt_T (pcOf κ hb c i T' ov) _ p k

theorem sem3 (r : Except NanoMain.Stop (List UInt8)) :
    (∃ y, r = .ok y) ∨ (∃ xk : NanoMain.EStop, r = .error xk.s) ∨ r = .error .stuck := by
  rcases r with f | y
  · cases f
    · exact Or.inr (Or.inl ⟨.cap, rfl⟩)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨.big, rfl⟩)
  · exact Or.inl ⟨y, rfl⟩

end SimW
