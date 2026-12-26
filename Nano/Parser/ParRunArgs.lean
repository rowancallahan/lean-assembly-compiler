/- Nano/Parser/ParRunArgs: Layer 2 → ParSpec, small facts for ARGUMENT LISTS.
`StarN.nil_inv`: a run from the empty stack has zero steps and ends where it starts.
`pArgs_nil`, `pArgs_cons`: one unfolding of `ParSpec.pArgs` on an empty / non-empty parameter list (each argument is a
non-tail `pAtom` whose type must `tyMatch` its parameter).  `ArgsMatch ps vs`: the parameter kinds `ps` are matched by
the argument types of `vs`, position by position. -/
import Nano.Parser.ParRunAtom
namespace ParRun
open ParSpec

theorem StarN.nil_inv {n : Nat} {st : St} {c : List Frame × St} (h : StarN n ([], st) c) : n = 0 ∧ c = ([], st) := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs _ => simp [stepS] at hs

theorem pArgs_nil (f : Nat) (cx : Cx) (ts : List Tok) (nx : Nat) : pArgs (f + 1) cx [] ts nx = some ([], ts, nx) := by
  rw [pArgs]

theorem pArgs_cons (f : Nat) (cx : Cx) (p : Ps) (ps : List Ps) (ts : List Tok) (nx : Nat) :
    pArgs (f + 1) cx (p :: ps) ts nx = (pAtom f cx false ts nx).bind fun (a, ta, r1, nx1) =>
      if tyMatchN p a ta then (pArgs f cx ps r1 nx1).map fun (as, r2, nx2) => ((a, ta) :: as, r2, nx2) else none := by
  rw [pArgs]

/-- parameter kinds matched by the argument types, position by position -/
inductive ArgsMatch : List Ps → List (RN × Ty) → Prop
  | nil : ArgsMatch [] []
  | cons {p ps v vs} : tyMatch p v.2 = true → ArgsMatch ps vs → ArgsMatch (p :: ps) (v :: vs)

end ParRun
