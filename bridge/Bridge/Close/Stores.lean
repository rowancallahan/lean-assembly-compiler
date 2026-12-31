/- Bridge.Close.Stores: `Stores` (Bridge/Sem.lean) when the model gets one more constant. -/
import Bridge.Real.Engine2
import Bridge.Close.Extend

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine

/-- pushing a fresh constant `c` keeps every stored record, and stores a record `pd` that declares `c`'s statement -/
theorem stores_ext {ds : Array Declaration} {env : Env} (hst : Stores ds env) {c : ConstantInfo}
    (hfresh : env.find? c.name = none) {pd : Declaration} (hpd : Declares pd c.toConstantVal) : Stores (ds.push pd) (ext env c) := by
  intro pd' hmem d hd
  rcases Array.mem_push.mp hmem with hmem | rfl
  · obtain ⟨c', hf, e⟩ := hst pd' hmem d hd
    exact ⟨c', by rw [find_ext_ne (ne_of_find hfresh hf)]; exact hf, e⟩
  · obtain ⟨d', e, he⟩ := hpd.constants
    obtain rfl : d = d' := by simpa [e] using hd
    exact ⟨c, by rw [find_ext, show c.name = d.name from congrArg ConstantVal.name he.symm]; simp, he.symm⟩

end Bridge.Close
