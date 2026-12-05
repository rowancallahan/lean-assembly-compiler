/- Bridge.Close.Restrict (CLOSE-B): typing in a smaller table. A term typed with table `tab` is typed with any `tab'`
that agrees with `tab` on the names the term mentions (`avoidC L`: no constant in `L`, and `tab'` agrees off `L`).
The Bool checks run once on the program's full table, and each step of the fold reads them in the table of the
constants present so far. -/
import Bridge.Close.PDef

namespace Bridge.Close
open ConLeche Bridge.Real Bridge.Real.Engine

/-- `e` mentions no constant in `L` -/
def avoidC (L : Name → Bool) : Expr → Bool
  | .const n _ => !L n
  | .app f a => avoidC L f && avoidC L a
  | .lam t b _ | .forallE t b _ => avoidC L t && avoidC L b
  | _ => true

theorem avoidC_apps {L : Name → Bool} : ∀ {f : Expr} {as : List Expr}, avoidC L (apps f as) = true →
    avoidC L f = true ∧ ∀ a ∈ as, avoidC L a = true
  | _, [], h => ⟨h, fun _ h => by simp at h⟩
  | f, a :: as, h => by
    obtain ⟨h1, h2⟩ := avoidC_apps (f := .app f a) h
    simp only [avoidC, Bool.and_eq_true] at h1
    exact ⟨h1.1, fun b hb => (List.mem_cons.mp hb).elim (fun e => e ▸ h1.2) (h2 b)⟩

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {L : Name → Bool}

end

/-- the table without the names in `L` -/
def tabOff (tab : Tab) (L : Name → Bool) : Tab := fun n => if L n then none else tab n

theorem tabOff_ag (tab : Tab) (L : Name → Bool) : ∀ n, L n = false → tabOff tab L n = tab n := fun n h => by
  simp [tabOff, h]

end Bridge.Close
