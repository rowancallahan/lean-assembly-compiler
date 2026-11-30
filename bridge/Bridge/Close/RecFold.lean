/- Bridge.Close.RecFold (CLOSE-B): the generic fold over record pairs `k := v` / `n : stmt`, checker-free.

Each pair is added by a step (`aux_stepB`, `cases_step`, `pdef_step`), abstracted here as `hstep`. The fold grows
the stream's `Stores` (`stores_ext`) and the table: before the pair at position `i` the table is the full table
`tabF` without the names of the pairs not yet added (`tabOff`), and after it the new def's head is backed by
`headSem_defn` on the grown `Stores`. It carries δ for every pair. -/
import Bridge.Close.Restrict
import Bridge.Close.Stores

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V]

/-- a record pair: the def `k : T := v` and the theorem `n : stmt` (proof `pf`) -/
structure Rec where
  k : Name
  T : Expr
  v : Expr
  hint : ReducibilityHint
  n : Name
  stmt : Expr
  pf : Expr

def Rec.dC (r : Rec) : ConstantInfo := .defnInfo ⟨r.k, [], r.T⟩ r.v r.hint
def Rec.tC (r : Rec) : ConstantInfo := .thmInfo ⟨r.n, [], r.stmt⟩
def Rec.dD (r : Rec) : Declaration := .defnDecl ⟨r.k, [], r.T⟩ r.v r.hint
def Rec.tD (r : Rec) : Declaration := .thmDecl ⟨r.n, [], r.stmt⟩ r.pf

def extR (env : Env) (r : Rec) : Env := ext (ext env r.dC) r.tC
def extL : Env → List Rec → Env
  | env, [] => env
  | env, r :: rs => extL (extR env r) rs
def recDs : Array Declaration → List Rec → Array Declaration
  | ds, [] => ds
  | ds, r :: rs => recDs ((ds.push r.dD).push r.tD) rs

def recNames (L : List Rec) : List Name := L.flatMap fun r => [r.k, r.n]
/-- the table before the pairs `L` are added -/
def tabB (tabF : Tab) (L : List Rec) : Tab := tabOff tabF fun n => (recNames L).contains n

/-- a let-free term is its own `zeta` -/
def letFree : Expr → Bool
  | .app f a => letFree f && letFree a
  | .lam t b _ | .forallE t b _ => letFree t && letFree b
  | .letE .. => false
  | .proj _ _ e => letFree e
  | _ => true

theorem zeta_of_letFree : ∀ e : Expr, letFree e = true → e.zeta = e
  | .app f a, h => by
    simp only [letFree, Bool.and_eq_true] at h; simp [Expr.zeta, zeta_of_letFree f h.1, zeta_of_letFree a h.2]
  | .lam t b _, h => by
    simp only [letFree, Bool.and_eq_true] at h; simp [Expr.zeta, zeta_of_letFree t h.1, zeta_of_letFree b h.2]
  | .forallE t b _, h => by
    simp only [letFree, Bool.and_eq_true] at h; simp [Expr.zeta, zeta_of_letFree t h.1, zeta_of_letFree b h.2]
  | .proj _ _ e, h => by simp only [letFree] at h; simp [Expr.zeta, zeta_of_letFree e h]
  | .letE .., h => by simp [letFree] at h
  | .bvar _, _ | .fvar _ _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl

theorem annotOf_self {e : Expr} (h : letFree e = true) : AnnotOf e e := by
  simp [AnnotOf, zeta_of_letFree e h]

theorem stores_extR {ds : Array Declaration} {env : Env} (hst : Stores ds env) (r : Rec)
    (hk : env.find? r.k = none) (hn : env.find? r.n = none) (hkn : r.n ≠ r.k)
    (hlT : letFree r.T = true) (hlS : letFree r.stmt = true) :
    Stores ((ds.push r.dD).push r.tD) (extR env r) := by
  have h1 := stores_ext hst (c := r.dC) hk (pd := r.dD) (fun cv hcv => by
    simp only [Rec.dD, Cached.Declaration.Declares] at hcv; subst hcv
    exact ⟨rfl, rfl, annotOf_self hlT⟩)
  refine stores_ext h1 (c := r.tC) (by rw [find_ext_ne hkn]; exact hn) (pd := r.tD) (fun cv hcv => ?_)
  simp only [Rec.tD, Cached.Declaration.Declares] at hcv; subst hcv
  exact ⟨rfl, rfl, annotOf_self hlS⟩

/-- **the fold**. `B` is the step's own invariant (model facts, stored prelude constants); `hstep` adds one pair
at the table of the names already present. -/
theorem rec_fold (tabF : Tab) (B : ∀ {env : Env}, Model V env → Prop) (L0 : List Rec)
    (hstep : ∀ r rs, (r :: rs) <:+ L0 → ∀ {env : Env} (M : Model V env), B M →
      TabOk M (tabB tabF (r :: rs)) → env.find? r.k = none → env.find? r.n = none →
      ∃ M2 : Model V (extR env r), B M2 ∧ TabOk M2 (tabB tabF (r :: rs)) ∧
        (∀ m, m ≠ r.k → m ≠ r.n → M2.cval m = M.cval m) ∧
        (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extR env r) φ ρ e x) ∧
        ∀ φ ρ, Denotes M2.cval (extR env r) φ ρ r.v (M2.cval r.k φ))
    (hhd : ∀ r ∈ L0, (∀ h, tabF r.k = some h → h.ps = [] ∧ piV h.Ts h.B = r.T ∧ headSc h = true) ∧
      tabF r.n = none ∧ letFree r.T = true ∧ letFree r.stmt = true) :
    ∀ L, L <:+ L0 → ∀ {ds : Array Declaration} {env : Env} (M : Model V env), Stores ds env → B M →
      TabOk M (tabB tabF L) → (∀ n ∈ recNames L, env.find? n = none) → (recNames L).Nodup →
      ∃ M' : Model V (extL env L), Stores (recDs ds L) (extL env L) ∧ B M' ∧ TabOk M' (tabB tabF []) ∧
        (∀ m, m ∉ recNames L → M'.cval m = M.cval m) ∧
        (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval (extL env L) φ ρ e x) ∧
        ∀ r ∈ L, ∀ φ ρ, Denotes M'.cval (extL env L) φ ρ r.v (M'.cval r.k φ)
  | [], _, _, _, M, hst, hB, htab, _, _ =>
    ⟨M, hst, hB, htab, fun _ _ => rfl, fun _ _ _ _ h => h, fun _ h => by simp at h⟩
  | r :: rs, hsuf, ds, env, M, hst, hB, htab, hfr, hnd => by
    have hnames : recNames (r :: rs) = r.k :: r.n :: recNames rs := by simp [recNames]
    rw [hnames] at hfr hnd
    obtain ⟨hk_notin, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hn_notin, hnd''⟩ := List.nodup_cons.mp hnd'
    have hkn : r.n ≠ r.k := fun e => hk_notin (e ▸ List.mem_cons_self)
    have hfk := hfr r.k List.mem_cons_self
    have hfn := hfr r.n (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨hhk, hhn, hlT, hlS⟩ := hhd r (hsuf.mem List.mem_cons_self)
    obtain ⟨M2, hB2, htab2, hsame2, htr2, hδ2⟩ := hstep r rs hsuf M hB htab hfk hfn
    have hst2 := stores_extR hst r hfk hfn hkn hlT hlS
    -- the table grows by `r.k`
    have htab2' : TabOk M2 (tabB tabF rs) := by
      intro m hd hm
      simp only [tabB, tabOff] at hm
      split at hm
      · cases hm
      · rename_i hc
        by_cases e1 : m = r.k
        · subst e1
          obtain ⟨hps, hT, hsc⟩ := hhk hd hm
          refine headSem_defn hst2 M2 ⟨r.v, r.hint, ?_⟩ hsc
          rw [hps, hT]; exact Array.mem_push_of_mem _ (Array.mem_push_self)
        · by_cases e2 : m = r.n
          · subst e2; rw [hhn] at hm; cases hm
          · refine htab2 m hd ?_
            simp only [tabB, tabOff, hnames, List.contains_cons, Bool.or_eq_true, beq_iff_eq]
            rw [if_neg (fun h => h.elim (fun h => e1 h) (fun h => h.elim (fun h => e2 h) hc))]
            exact hm
    have hfr' : ∀ m ∈ recNames rs, (extR env r).find? m = none := by
      intro m hm
      have h1 : m ≠ r.n := fun e => hn_notin (e ▸ hm)
      have h2 : m ≠ r.k := fun e => hk_notin (List.mem_cons_of_mem _ (e ▸ hm))
      simp only [extR]
      rw [find_ext_ne (show m ≠ r.tC.name from h1), find_ext_ne (show m ≠ r.dC.name from h2)]
      exact hfr m (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    obtain ⟨M', hst', hB', htab', hsame', htr', hδ'⟩ :=
      rec_fold tabF B L0 hstep hhd rs (List.IsSuffix.trans (List.suffix_cons r rs) hsuf) M2 hst2 hB2 htab2' hfr' hnd''
    refine ⟨M', hst', hB', htab', fun m hm => ?_, fun φ ρ e x hd => htr' φ ρ e x (htr2 φ ρ e x hd),
      fun x hx φ ρ => ?_⟩
    · rw [hnames] at hm
      simp only [List.mem_cons, not_or] at hm
      rw [hsame' m hm.2.2, hsame2 m hm.1 hm.2.1]
    · rcases List.mem_cons.mp hx with rfl | hx
      · have e : M'.cval x.k = M2.cval x.k := hsame' x.k (fun h' => hk_notin (List.mem_cons_of_mem _ h'))
        show Denotes M'.cval _ φ ρ _ (M'.cval x.k φ)
        rw [e]; exact htr' φ ρ _ _ (hδ2 φ ρ)
      · exact hδ' x hx φ ρ

end Bridge.Close
