/- Bridge.Close.Stores (CLOSE-B): the one STRUCTURAL fact the bridge reads from acceptance, as a premise.

`Cached.checkDecls_consts` is the only lemma through which the head and transfer kit (`headSem_rec`, `etransfer`,
`stored_tele`) reads what `env` holds: every def/thm record of `ds` is stored under its name, with its level
parameters, at its declared type up to binder data (`AnnotOf`). `Stores ds env` is that conclusion as a
predicate. Acceptance implies it (`stores_of_accepted`). An env built without the checker satisfies it by
construction (`stores_ext`). The kit's lemmas are restated over `Stores` (`stored_tele'`, `headSem_rec'`), so the
same proofs go through with no checker run. -/
import Bridge.Real.Engine2
import Bridge.Close.Extend

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w

/-- every def/thm record of `ds` is stored in `env` (the conclusion of `Cached.checkDecls_consts`) -/
def Stores (ds : Array Declaration) (env : Env) : Prop :=
  ∀ pd ∈ ds, ∀ cv, Cached.Declaration.Declares pd cv →
    ∃ c, env.find? cv.name = some c ∧ c.toConstantVal.levelParams = cv.levelParams ∧
      AnnotOf cv.type c.toConstantVal.type

theorem stores_of_accepted (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration}
    {env : Env} (accepted : Cached.checkDecls .verified pins ds = .ok env) : Stores ds env :=
  fun _ hmem _ hcv => Cached.checkDecls_consts V accepted hmem hcv

/-- `stored_tele` over `Stores` -/
theorem stored_tele' {ds : Array Declaration} {env : Env} (hst : Stores ds env)
    {pd : Declaration} (hmem : pd ∈ ds) {cv : ConstantVal} (hcv : Cached.Declaration.Declares pd cv)
    (Ts : List Expr) (ms : List BinderMeta) (b : Expr) (hl : ms.length = Ts.length)
    (hty : cv.type = piN (Ts.zip ms) b) (hT : ∀ T ∈ Ts, BF T) (hb : BF b) :
    ∃ c ms', env.find? cv.name = some c ∧ c.toConstantVal.levelParams = cv.levelParams ∧
      ms'.length = Ts.length ∧ c.toConstantVal.type = piN (Ts.zip ms') b := by
  obtain ⟨c, hf, hlp, han⟩ := hst pd hmem cv hcv
  have hT' : ∀ p ∈ Ts.zip ms, BF p.1 := fun p hp => hT p.1 (List.of_mem_zip hp).1
  unfold AnnotOf at han
  rw [hty, piN_zeta _ hT' hb, piD_rm Ts ms hl hT hb] at han
  obtain ⟨ms', hl', he⟩ := piD_inv Ts hT hb han
  exact ⟨c, ms', hf, hlp, hl', he⟩

/-- `headSem_rec` over `Stores`: a def/thm record with a scoped binder-free telescope is a head -/
theorem headSem_rec' {V : Type w} [SetTheory V] {env : Env} {ds : Array Declaration} (hst : Stores ds env)
    (M : Model V env) {n : Name} {h : Head}
    {pd : Declaration} (hmem : pd ∈ ds) (hcv : Cached.Declaration.Declares pd ⟨n, h.ps, piV h.Ts h.B⟩)
    (hh : headSc h = true) : HeadSem M n h := by
  have hT : ∀ T ∈ h.Ts, BF T := by
    intro T hT
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    exact sc_BF (headSc_T hh i _ (List.getElem?_eq_getElem hi))
  have hB : BF h.B := sc_BF (headSc_B hh)
  obtain ⟨c, ms', hf, hlp, hl', hty⟩ := stored_tele' hst hmem hcv h.Ts (nev h.Ts) h.B (by simp [nev]) rfl hT hB
  refine ⟨fun φ ρ us hus => ?_, fun ψ ρ => ?_, headSc_T hh, headSc_B hh⟩
  · have := Denotes.const (cval := M.cval) (φ := φ) (ρ := ρ) (us := us) hf (by rw [hlp]; exact hus)
    rwa [hlp] at this
  · obtain ⟨P, hP, hm⟩ := const_mem M hf ψ ρ
    rw [hty] at hP
    exact ⟨ms', P, hl', hP, hm⟩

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
