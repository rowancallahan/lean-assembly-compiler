/- Bridge.Real.IndStored: the types of an inductive type and its constructors, read off the stream.  Con-leche's model speaks
of every constant that the stream declares, so a Bool check that a block has these members is enough. -/
import Bridge.Real.Stored

namespace Bridge.Real.Ind
open ConLeche

/-- one block of the stream has all the members `cvs` -/
def blockHas (ds : Array Declaration) (cvs : List ConstantVal) : Bool :=
  ds.any fun | .indDecl b _ => cvs.all (fun cv => b.any (·.toConstantVal == cv)) | _ => false

theorem blockHas_stored {ds : Array Declaration} {env : Env} (hst : Stores ds env) {cvs : List ConstantVal}
    (h : blockHas ds cvs = true) : ∀ cv ∈ cvs, ∃ c, env.find? cv.name = some c ∧ c.toConstantVal = cv := by
  intro cv hcv
  obtain ⟨d, hd, hp⟩ := Array.any_eq_true'.mp h
  match d, hp with
  | .indDecl b _, hp =>
    obtain ⟨c, hc, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp cv hcv)
    obtain rfl : c.toConstantVal = cv := by simpa using e
    exact ⟨c, hst _ hd c hc, rfl⟩

end Bridge.Real.Ind
