/- Bridge.Close.RecFold (CLOSE-B): the generic checker-free fold over GROUPS of records.

A record (`Ent`) is a def `k : T := v` or a theorem `n : stmt`. A group is the list of records one step adds:
a program def with `n.eq`, an aux def with its equation, a loop def alone, a loop's `n.zero`/`n.succ`, the `ite`
records of a shape. The fold grows the stream's `Stores` (`stores_ext`) and the table: before group `i` the table
is the full table `tabF` without the names of the groups not yet added (`tabB`), and after it each new def's head is
backed by `headSem_defn` on the grown `Stores`. It carries δ for every def. -/
import Bridge.Close.Restrict
import Bridge.Close.Stores

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V]

/-- a record: a def `k : T := v`, or a theorem `n : stmt` (proof `pf`) -/
inductive Ent where
  | d (k : Name) (T v : Expr) (hint : ReducibilityHint)
  | t (n : Name) (stmt pf : Expr)
  deriving DecidableEq

def Ent.name : Ent → Name
  | .d k _ _ _ => k
  | .t n _ _ => n
def Ent.ty : Ent → Expr
  | .d _ T _ _ => T
  | .t _ s _ => s
def Ent.ci : Ent → ConstantInfo
  | .d k T v hint => .defnInfo ⟨k, [], T⟩ v hint
  | .t n s _ => .thmInfo ⟨n, [], s⟩
def Ent.decl : Ent → Declaration
  | .d k T v hint => .defnDecl ⟨k, [], T⟩ v hint
  | .t n s pf => .thmDecl ⟨n, [], s⟩ pf

theorem Ent.ci_name (e : Ent) : e.ci.name = e.name := by cases e <;> rfl

/-- the defs of a group, as (name, value) -/
def defsOf (g : List Ent) : List (Name × Expr) := g.filterMap fun | .d k _ v _ => some (k, v) | .t .. => none

def extG : Env → List Ent → Env
  | env, [] => env
  | env, e :: es => extG (ext env e.ci) es
def pushG : Array Declaration → List Ent → Array Declaration
  | ds, [] => ds
  | ds, e :: es => pushG (ds.push e.decl) es
def gNames (g : List Ent) : List Name := g.map Ent.name

def extL : Env → List (List Ent) → Env
  | env, [] => env
  | env, g :: gs => extL (extG env g) gs
def recDs : Array Declaration → List (List Ent) → Array Declaration
  | ds, [] => ds
  | ds, g :: gs => recDs (pushG ds g) gs

def recNames (L : List (List Ent)) : List Name := L.flatMap gNames
/-- the table before the groups `L` are added -/
def tabB (tabF : Tab) (L : List (List Ent)) : Tab := tabOff tabF fun n => (recNames L).contains n

/-- a let-free term is its own `zeta` -/
def letFree : Expr → Bool
  | .app f a => letFree f && letFree a
  | .lam t b _ | .forallE t b _ => letFree t && letFree b
  | .letE .. => false
  | .proj _ _ e => letFree e
  | _ => true

/-- a record's head in `tabF` is its own (defs), theorems have none -/
def hdB (tabF : Tab) (e : Ent) : Bool :=
  letFree e.ty && match e with
    | .d k T _ _ => (match tabF k with | some h => h.ps.isEmpty && piV h.Ts h.B == T && headSc h | none => true)
    | .t n _ _ => tabF n == none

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

theorem find_extG_ne {env : Env} : ∀ {g : List Ent} {m : Name}, m ∉ gNames g → (extG env g).find? m = env.find? m
  | [], _, _ => rfl
  | e :: es, m, h => by
    simp only [gNames, List.map_cons, List.mem_cons, not_or] at h
    show (extG (ext env e.ci) es).find? m = _
    rw [find_extG_ne (g := es) h.2, find_ext_ne (by rw [Ent.ci_name]; exact h.1)]

theorem stores_extG : ∀ {g : List Ent} {ds : Array Declaration} {env : Env}, Stores ds env →
    (∀ n ∈ gNames g, env.find? n = none) → (gNames g).Nodup → (∀ e ∈ g, letFree e.ty = true) →
    Stores (pushG ds g) (extG env g)
  | [], _, _, h, _, _, _ => h
  | e :: es, ds, env, hst, hfr, hnd, hl => by
    simp only [gNames, List.map_cons, List.nodup_cons] at hnd
    have hf : env.find? e.ci.name = none := by rw [Ent.ci_name]; exact hfr _ List.mem_cons_self
    have h1 : Stores (ds.push e.decl) (ext env e.ci) := stores_ext hst hf (pd := e.decl) (fun cv hcv => by
      have hle := hl e List.mem_cons_self
      cases e with
      | d k T v hint =>
        simp only [Ent.decl, Cached.Declaration.Declares] at hcv; subst hcv
        exact ⟨rfl, rfl, annotOf_self hle⟩
      | t n s pf =>
        simp only [Ent.decl, Cached.Declaration.Declares] at hcv; subst hcv
        exact ⟨rfl, rfl, annotOf_self hle⟩)
    show Stores (pushG (ds.push e.decl) es) (extG (ext env e.ci) es)
    refine stores_extG (g := es) h1 (fun n hn => ?_) hnd.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    have hne : n ≠ e.ci.name := by rw [Ent.ci_name]; exact fun h => hnd.1 (h ▸ hn)
    rw [find_ext_ne hne]; exact hfr n (List.mem_cons_of_mem _ (by simpa [gNames] using hn))

theorem mem_pushG_ds {x : Declaration} : ∀ {g : List Ent} {ds : Array Declaration}, x ∈ ds → x ∈ pushG ds g
  | [], _, h => h
  | e :: es, ds, h => by
    show x ∈ pushG (ds.push e.decl) es
    exact mem_pushG_ds (g := es) (Array.mem_push_of_mem _ h)

theorem mem_pushG : ∀ {g : List Ent} {ds : Array Declaration} {e : Ent}, e ∈ g → e.decl ∈ pushG ds g
  | [], _, _, h => by simp at h
  | e' :: es, ds, e, h => by
    show e.decl ∈ pushG (ds.push e'.decl) es
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_pushG_ds (g := es) Array.mem_push_self
    · exact mem_pushG (g := es) h

/-- **the fold**. `B` is the steps' own invariant; `hstep` adds one group at the table of the names already
present. It is given the current stream's `Stores` and that the initial stream `ds0` is part of it. -/
theorem rec_fold (tabF : Tab) (B : ∀ {env : Env}, Model V env → Prop) (L0 : List (List Ent)) (ds0 : Array Declaration)
    (hstep : ∀ g gs, (g :: gs) <:+ L0 → ∀ {ds : Array Declaration} {env : Env} (M : Model V env), Stores ds env →
      (∀ x ∈ ds0, x ∈ ds) → B M → TabOk M (tabB tabF (g :: gs)) → (∀ n ∈ gNames g, env.find? n = none) →
      ∃ M2 : Model V (extG env g), B M2 ∧ TabOk M2 (tabB tabF (g :: gs)) ∧
        (∀ m, m ∉ gNames g → M2.cval m = M.cval m) ∧
        (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (extG env g) φ ρ e x) ∧
        ∀ p ∈ defsOf g, ∀ φ ρ, Denotes M2.cval (extG env g) φ ρ p.2 (M2.cval p.1 φ))
    (hhd : ∀ g ∈ L0, ∀ e ∈ g, letFree e.ty = true ∧ match e with
      | .d k T _ _ => ∀ h, tabF k = some h → h.ps = [] ∧ piV h.Ts h.B = T ∧ headSc h = true
      | .t n _ _ => tabF n = none) :
    ∀ L, L <:+ L0 → ∀ {ds : Array Declaration} {env : Env} (M : Model V env), Stores ds env →
      (∀ x ∈ ds0, x ∈ ds) → B M →
      TabOk M (tabB tabF L) → (∀ n ∈ recNames L, env.find? n = none) → (recNames L).Nodup →
      ∃ M' : Model V (extL env L), Stores (recDs ds L) (extL env L) ∧ B M' ∧ TabOk M' (tabB tabF []) ∧
        (∀ m, m ∉ recNames L → M'.cval m = M.cval m) ∧
        (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval (extL env L) φ ρ e x) ∧
        ∀ g ∈ L, ∀ p ∈ defsOf g, ∀ φ ρ, Denotes M'.cval (extL env L) φ ρ p.2 (M'.cval p.1 φ)
  | [], _, _, _, M, hst, _, hB, htab, _, _ =>
    ⟨M, hst, hB, htab, fun _ _ => rfl, fun _ _ _ _ h => h, fun _ h => by simp at h⟩
  | g :: gs, hsuf, ds, env, M, hst, hsub, hB, htab, hfr, hnd => by
    have hnames : recNames (g :: gs) = gNames g ++ recNames gs := by simp [recNames]
    rw [hnames] at hfr hnd
    have hdis : ∀ {a}, a ∈ gNames g → a ∈ recNames gs → False := fun {a} h1 h2 => by
      have := (List.nodup_append.mp hnd).2.2
      first | exact this a h1 a h2 rfl | exact this h1 h2
    have hndg : (gNames g).Nodup := (List.nodup_append.mp hnd).1
    have hndr : (recNames gs).Nodup := (List.nodup_append.mp hnd).2.1
    have hfg : ∀ n ∈ gNames g, env.find? n = none := fun n hn => hfr n (List.mem_append_left _ hn)
    have hgL := hsuf.mem List.mem_cons_self
    obtain ⟨M2, hB2, htab2, hsame2, htr2, hδ2⟩ := hstep g gs hsuf M hst hsub hB htab hfg
    have hst2 := stores_extG hst hfg hndg (fun e he => (hhd g hgL e he).1)
    -- the table grows by the group's defs
    have htab2' : TabOk M2 (tabB tabF gs) := by
      intro m hd hm
      simp only [tabB, tabOff] at hm
      by_cases hc : (recNames gs).contains m = true
      · rw [ite_eq_left hc] at hm; cases hm
      · rw [ite_eq_right hc] at hm
        by_cases hg : m ∈ gNames g
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
          have hh := (hhd g hgL e he).2
          cases e with
          | d k T v hint =>
            obtain ⟨hps, hT, hsc⟩ := hh hd hm
            refine headSem_defn hst2 M2 ⟨v, hint, ?_⟩ hsc
            have := mem_pushG (ds := ds) he
            rw [hps, hT]; exact this
          | t n s pf => simp only [Ent.name] at hm; rw [hh] at hm; cases hm
        · refine htab2 m hd ?_
          simp only [tabB, tabOff, hnames]
          rw [ite_eq_right (by simpa [List.contains_append] using And.intro hg (by simpa using hc))]
          exact hm
    have hfr' : ∀ m ∈ recNames gs, (extG env g).find? m = none := fun m hm => by
      rw [find_extG_ne (fun h => hdis h hm)]
      exact hfr m (List.mem_append_right _ hm)
    obtain ⟨M', hst', hB', htab', hsame', htr', hδ'⟩ :=
      rec_fold tabF B L0 ds0 hstep hhd gs (List.IsSuffix.trans (List.suffix_cons g gs) hsuf) M2 hst2
        (fun x hx => mem_pushG_ds (hsub x hx)) hB2 htab2' hfr' hndr
    refine ⟨M', hst', hB', htab', fun m hm => ?_, fun φ ρ e x hd => htr' φ ρ e x (htr2 φ ρ e x hd),
      fun g' hg' p hp φ ρ => ?_⟩
    · rw [hnames] at hm
      simp only [List.mem_append, not_or] at hm
      rw [hsame' m hm.2, hsame2 m hm.1]
    · rcases List.mem_cons.mp hg' with rfl | hg'
      · have hpn : p.1 ∈ gNames g' := by
          obtain ⟨e, he, hep⟩ := List.mem_filterMap.mp hp
          cases e with
          | d k T v hint =>
            simp only [Option.some.injEq] at hep
            exact List.mem_map.mpr ⟨_, he, by rw [← hep]; rfl⟩
          | t n s pf => simp at hep
        have e : M'.cval p.1 = M2.cval p.1 := hsame' p.1 (fun h => hdis hpn h)
        show Denotes M'.cval _ φ ρ _ (M'.cval p.1 φ)
        rw [e]; exact htr' φ ρ _ _ (hδ2 p hp φ ρ)
      · exact hδ' g' hg' p hp φ ρ

end Bridge.Close
