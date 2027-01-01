/- Nano/Expr/NatUse: a program whose text has no `+` and no `*` on `Nat`s computes no `Nat` of 2^64 or more (`noBig_of`), so the theorems ask for `NoBig` only
where `UsesNat` says so. -/
import Nano.Expr.AcceptP
namespace ExprSpec
open NanoMain ParSpec

/-- what `UsesNat` reads is the program of the text -/
theorem usesNat_eq {t : List UInt8} {p : List DefA} (h : pOf t = some p) : UsesNat t = p.any fun d => !nb d.body := by
  have h' := h
  unfold pOf at h'
  split at h'
  · rename_i hx
    obtain ⟨ts, ⟨t0, h0, h1⟩, hp, -⟩ := Classical.choose_spec hx
    cases h'
    unfold UsesNat
    rw [lexN_complete h0, Option.bind_some, h1, Option.bind_some, show refParse ts = _ from hp]
  · cases h'

/-- **without `+` and `*` on `Nat`s there is no number of 2^64 or more** -/
theorem noBig_of {t inp : List UInt8} (h : UsesNat t = true → NoBig t inp) : NoBig t inp := by
  intro p hp hb
  by_cases hu : UsesNat t = true
  · exact h hu p hp hb
  rw [usesNat_eq hp] at hu
  obtain ⟨ts, hq⟩ := pOf_parses hp
  obtain ⟨κ, hb⟩ := hb
  refine sem_no_big (fun d hd => ?_) (genp hq).self κ inp hb
  simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true', Bool.not_eq_false] at hu
  exact hu d hd

end ExprSpec
