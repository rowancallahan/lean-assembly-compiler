/- Bridge.Real.IndHeads: `IndStored` (inductive types and constructors are stored as declared) from a Bool check on the stream. -/
import Bridge.Real.IndStored
import Bridge.Real.NanoDen

namespace Bridge.Real.IndHeads
open ConLeche Bridge.Real Bridge.Real.Engine Bridge.Real.NanoDen

def cvOf (p : Name × Head) : ConstantVal := ⟨p.1, p.2.ps, piV p.2.Ts p.2.B⟩

/-- several blocks, each a type with listed constructors -/
def blocksOk (ds : Array Declaration) (bs : List ((Name × Head) × List (Name × Head))) : Bool :=
  bs.all fun b => Ind.blockHas ds (cvOf b.1 :: b.2.map cvOf)

def blockHeads (bs : List ((Name × Head) × List (Name × Head))) : List (Name × Head) :=
  bs.flatMap fun b => b.1 :: b.2

theorem indStored_blocks {ds : Array Declaration} {env : Env} (hst : Stores ds env) {bs : List ((Name × Head) × List (Name × Head))}
    (h : blocksOk ds bs = true) : IndStored env (blockHeads bs) := by
  intro p hp
  obtain ⟨b, hb, hpb⟩ := List.mem_flatMap.mp hp
  obtain ⟨c, hf, e⟩ := Ind.blockHas_stored hst (List.all_eq_true.mp h b hb) (cvOf p) (by
    rcases List.mem_cons.mp hpb with rfl | hp2
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hp2))
  exact ⟨c, hf, by rw [e]; rfl, by rw [e]; rfl⟩

end Bridge.Real.IndHeads
