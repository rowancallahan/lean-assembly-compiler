/- Bridge.Close.Stores (CLOSE-B): `Stores` (Bridge.Real.Stored) along a checker-free extension.

`Cached.checkDecls_consts` is the only lemma through which the head and transfer kit (`headSem_rec`, `etransfer`,
`stored_tele`) reads what `env` holds: every def/thm record of `ds` is stored under its name, with its level
parameters, at its declared type up to binder data (`AnnotOf`). `Stores ds env` is that conclusion as a
predicate. Acceptance implies it (`stores_of_accepted`). An env built without the checker satisfies it by
construction (`stores_ext`). The kit (`headSem_rec`, `etransfer`, `general_frag_M`) now takes `Stores`, so the
same proofs go through with no checker run. -/
import Bridge.Real.Engine2
import Bridge.Close.Extend

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w

/-- **`Stores` along a checker-free extension**: pushing a fresh constant `c` keeps every stored record, and stores
a record `pd` that declares `c`'s own name, level parameters and type (`AnnotOf` holds when the declared type is
let-free, i.e. `zeta` is the identity on it, and `c` stores it with the same `resetMeta`). -/
theorem stores_ext {ds : Array Declaration} {env : Env} (hst : Stores ds env) {c : ConstantInfo}
    (hfresh : env.find? c.name = none) {pd : Declaration}
    (hpd : ∀ cv, Cached.Declaration.Declares pd cv →
      cv.name = c.name ∧ c.toConstantVal.levelParams = cv.levelParams ∧ AnnotOf cv.type c.toConstantVal.type) :
    Stores (ds.push pd) (ext env c) := by
  intro pd' hmem cv hcv
  rcases Array.mem_push.mp hmem with hmem | rfl
  · obtain ⟨c', hf, hlp, han⟩ := hst pd' hmem cv hcv
    refine ⟨c', ?_, hlp, han⟩
    rw [find_ext_ne (ne_of_find hfresh hf)]; exact hf
  · obtain ⟨hn, hlp, han⟩ := hpd cv hcv
    refine ⟨c, ?_, hlp, han⟩
    rw [find_ext, hn]; simp

end Bridge.Close
