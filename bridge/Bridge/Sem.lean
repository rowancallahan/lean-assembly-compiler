/- Bridge.Sem: con-leche's current meaning (`IsModel`, `Expr.eval`, ConLeche/IsModel.lean) in the form that the bridge reads.

`Expr.eval` gives every term a set.  The bridge works with a relation: `Denotes cval env φ ρ e X`, "in `env`, `e` denotes `X`".  It
holds only for terms whose constants are all in `env`, used at as many levels as they have, and `Denotes.eval` proves that `X` is then
what `Expr.eval` gives.  So the relation says more than the function, and nothing is assumed about names that nobody declared.

`Model V env`: a value for each constant, as a function of the level assignment, that lies in what the constant's type denotes.
`Model.of`: every model (`IsModel`) of declarations that pass the Bool check `declsOk` is one. -/
import ConLeche.Semantics.IsModelBasis
import ConLeche.Semantics.Eval

namespace Bridge
open ConLeche ConLeche.SetModel SetTheory

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- con-leche's sets of functions and functions (`piV`, `lamV` are telescopes of terms in the bridge) -/
notation "piS" => SetModel.piV
notation "lamS" => SetModel.lamV

/-- the fibres need not be types for a product to be inhabited -/
theorem piS_inhab {A : V} {F B : V → V} (h : ∀ x, x ∈ˢ A → F x ∈ˢ B x) : ∃ y, y ∈ˢ piS A B := ⟨_, lamR_mem (v := propN A B) h⟩
/-- a function that is not the proof point is empty outside its domain -/
theorem app_out {A f x : V} {B : V → V} (hf : f ∈ˢ piS A B) (hn : f ≠ pt) (hx : ¬ x ∈ˢ A) : app f x = empty := by
  rw [← eq_graph_app_of_mem_piSet (mem_piSet_of_mem_piV hf hn)]; exact app_graph_of_not_mem hx
theorem piS_ext {A f g : V} {B : V → V} (hB : ∀ x, x ∈ˢ A → IsTy (B x)) (hf : f ∈ˢ piS A B) (hg : g ∈ˢ piS A B)
    (h : ∀ x, x ∈ˢ A → app f x = app g x) : f = g := by
  rw [← lamV_eta hf hB, ← lamV_eta hg hB]; exact lamV_congr h
/-- a function is the proof point when all its values are -/
theorem eq_pt_of_app {A f : V} {B : V → V} (hB : ∀ x, x ∈ˢ A → IsTy (B x)) (hf : f ∈ˢ piS A B) (h : ∀ x, x ∈ˢ A → app f x = pt) : f = pt := by
  rw [← lamV_eta hf hB]; exact lamV_eq_pt h

/-- `Denotes cval env φ ρ e X`: `e` denotes the set `X`.  No rule for free variables and for literals that are not numbers. -/
inductive Denotes (cval : Name → (LevelParam → Nat) → V) (env : Env) (φ : LevelParam → Nat) : (BVarIdx → V) → Expr → V → Prop
  | bvar {ρ : BVarIdx → V} {i : BVarIdx} : Denotes cval env φ ρ (.bvar i) (ρ i)
  | sort {ρ : BVarIdx → V} {u : Level} : Denotes cval env φ ρ (.sort u) (univ (Level.eval φ u))
  | const {ρ : BVarIdx → V} {n : Name} {us : List Level} {ci : ConstantInfo} (hf : env.find? n = some ci)
      (hlen : us.length = ci.toConstantVal.levelParams.length) :
      Denotes cval env φ ρ (.const n us) (cval n (Level.substFn φ ci.toConstantVal.levelParams us))
  | app {ρ : BVarIdx → V} {f a : Expr} {F X : V} (hf : Denotes cval env φ ρ f F) (ha : Denotes cval env φ ρ a X) :
      Denotes cval env φ ρ (.app f a) (app F X)
  | lam {ρ : BVarIdx → V} {ty body : Expr} {A : V} {F : V → V} (hA : Denotes cval env φ ρ ty A)
      (hF : ∀ x, x ∈ˢ A → Denotes cval env φ (push x ρ) body (F x)) : Denotes cval env φ ρ (.lam ty body) (lamV A F)
  | pi {ρ : BVarIdx → V} {ty body : Expr} {A : V} {B : V → V} (hA : Denotes cval env φ ρ ty A)
      (hB : ∀ x, x ∈ˢ A → Denotes cval env φ (push x ρ) body (B x)) : Denotes cval env φ ρ (.forallE ty body) (piV A B)
  | letE {ρ : BVarIdx → V} {ty a body : Expr} {X Y : V} (ha : Denotes cval env φ ρ a X) (hb : Denotes cval env φ (push X ρ) body Y) :
      Denotes cval env φ ρ (.letE ty a body) Y
  | proj {ρ : BVarIdx → V} {T : Name} {i : Nat} {e : Expr} {P : V} (he : Denotes cval env φ ρ e P) :
      Denotes cval env φ ρ (.proj T i e) (field (i + 1) P)
  | natLit {ρ : BVarIdx → V} {n : Nat} {X : V} (h : Denotes cval env φ ρ (natLitToConstructor n) X) :
      Denotes cval env φ ρ (.lit (.natVal n)) X

/-- a term denotes at most one set -/
theorem Denotes_functional {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {e : Expr} {X Y : V}
    (hX : Denotes cval env φ ρ e X) (hY : Denotes cval env φ ρ e Y) : X = Y := by
  induction hX generalizing Y with
  | bvar | sort => cases hY; rfl
  | const hf _ => cases hY with | const hf' _ => rw [hf] at hf'; cases hf'; rfl
  | app _ _ ihf iha => cases hY with | app hf' ha' => rw [ihf hf', iha ha']
  | lam _ _ ihA ihF => cases hY with | lam hA' hF' => obtain rfl := ihA hA'; exact lamV_congr fun x hx => ihF x hx (hF' x hx)
  | pi _ _ ihA ihB => cases hY with | pi hA' hB' => obtain rfl := ihA hA'; exact piV_congr fun x hx => ihB x hx (hB' x hx)
  | letE _ _ iha ihb => cases hY with | letE ha' hb' => obtain rfl := iha ha'; exact ihb hb'
  | proj _ ih => cases hY with | proj he' => rw [ih he']
  | natLit _ ih => cases hY with | natLit h' => exact ih h'

/-- a model of the constants of `env`, as the bridge reads it -/
structure Model (V : Type w) [SetTheory V] (env : Env) where
  cval : Name → (LevelParam → Nat) → V
  mem : ∀ c ∈ env.consts, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
    ∃ T, Denotes cval env φ ρ c.toConstantVal.type T ∧ cval c.name φ ∈ˢ T
  false_empty : ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (F : V), Denotes cval env φ ρ (.const falseName []) F → F = empty
  eq_equality : ∀ (u : Level) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (E A a b : V), Denotes cval env φ ρ (.const eqName [u]) E →
    A ∈ˢ univ (Level.eval φ u) → a ∈ˢ A → b ∈ˢ A → app (app (app E A) a) b = eqv a b

/-- the value of a constant reads only the constant's own level parameters -/
def CvalParams (M : Model V env) : Prop :=
  ∀ (n : Name) (ci : ConstantInfo), env.find? n = some ci →
    ∀ ψ₁ ψ₂ : Name → Nat, (∀ p ∈ ci.toConstantVal.levelParams, ψ₁ p = ψ₂ p) → M.cval n ψ₁ = M.cval n ψ₂

/-! ## from con-leche's model -/

/-- con-leche's value of `n`, as a function of the assignment of the level parameters that `env` stores for `n` -/
noncomputable def cvalOf (M : Name → List Nat → V) (env : Env) (n : Name) (ψ : LevelParam → Nat) : V :=
  match env.find? n with
  | some ci => M n (ci.toConstantVal.levelParams.map ψ)
  | none => empty

theorem cvalOf_find {M : Name → List Nat → V} {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci) (ψ : LevelParam → Nat) :
    cvalOf M env n ψ = M n (ci.toConstantVal.levelParams.map ψ) := by simp [cvalOf, h]

/-- the level parameters of every constant are distinct -/
def LpNodup (env : Env) : Prop := ∀ c ∈ env.consts, c.toConstantVal.levelParams.Nodup

theorem find_name {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci) : ci.name = n := by
  unfold Env.find? at h; simpa using List.find?_some h
theorem find_mem {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci) : ci ∈ env.consts := by
  unfold Env.find? at h; exact List.mem_of_find?_eq_some h

/-- distinct parameters at the levels `us` have the values of `us` -/
theorem map_substFn (φ : LevelParam → Nat) : ∀ (ps : List LevelParam) (us : List Level), ps.Nodup → us.length = ps.length →
    ps.map (Level.substFn φ ps us) = us.map (Level.eval φ)
  | [], [], _, _ => rfl
  | p :: ps, u :: us, hn, hl => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, Level.substFn, ite_true, List.cons.injEq, true_and]
    refine (List.map_congr_left fun q hq => ?_).trans (map_substFn φ ps us h2 (by simpa using hl))
    simp [show p ≠ q from fun e => h1 (e ▸ hq)]

/-- **the relation is con-leche's reading**, at every valuation of the free variables (a term that denotes has none) -/
theorem Denotes.eval {M : Name → List Nat → V} (hlp : LpNodup env) {φ : LevelParam → Nat} (σ : Nat → V) {ρ : BVarIdx → V} {e : Expr}
    {X : V} (h : Denotes (cvalOf M env) env φ ρ e X) : Expr.eval M φ σ ρ e = X := by
  induction h with
  | bvar | sort => rfl
  | const hf hl => simp only [Expr.eval]; rw [cvalOf_find hf, map_substFn φ _ _ (hlp _ (find_mem hf)) hl]
  | app _ _ ihf iha => simp only [Expr.eval, ihf, iha]
  | lam _ _ ihA ihF => simp only [Expr.eval, ihA]; exact lamV_congr ihF
  | pi _ _ ihA ihB => simp only [Expr.eval, ihA]; exact piV_congr ihB
  | letE _ _ iha ihb => simp only [Expr.eval, iha, ihb]
  | proj _ ih => simp only [Expr.eval, ih]
  | @natLit ρ n X _ ih => rw [← ih]; cases n <;> rfl

/-- `n` is declared with as many level parameters as `us` has -/
def useOk (env : Env) (n : Name) (us : List Level) : Bool :=
  match env.find? n with | some c => us.length == c.toConstantVal.levelParams.length | none => false

/-- a term that the relation covers: its constants are in `env`, at the right number of levels; variables below `k` -/
def termOk (env : Env) : Nat → Expr → Bool
  | k, .bvar i => i < k
  | _, .sort _ => true
  | _, .const n us => useOk env n us
  | k, .app f a => termOk env k f && termOk env k a
  | k, .lam t b | k, .forallE t b => termOk env k t && termOk env (k + 1) b
  | k, .letE t a b => termOk env k t && termOk env k a && termOk env (k + 1) b
  | k, .proj _ _ e => termOk env k e
  | _, .lit (.natVal _) => useOk env natZeroName [] && useOk env natSuccName []
  | _, _ => false

theorem useOk_find {n : Name} {us : List Level} (h : useOk env n us = true) :
    ∃ ci, env.find? n = some ci ∧ us.length = ci.toConstantVal.levelParams.length := by
  unfold useOk at h; split at h
  · rename_i ci hf; exact ⟨ci, hf, by simpa using h⟩
  · cases h

/-- such a term denotes something -/
theorem termOk_den (cval : Name → (LevelParam → Nat) → V) (φ : LevelParam → Nat) : ∀ {e : Expr} {k : Nat} (ρ : BVarIdx → V),
    termOk env k e = true → ∃ X, Denotes cval env φ ρ e X := by
  intro e
  induction e with
  | bvar | sort => exact fun ρ _ => ⟨_, by constructor⟩
  | const n us => exact fun ρ h => let ⟨_, hf, hl⟩ := useOk_find h; ⟨_, .const hf hl⟩
  | app f a hf ha =>
    intro k ρ h; simp only [termOk, Bool.and_eq_true] at h
    obtain ⟨F, dF⟩ := hf ρ h.1; obtain ⟨X, dX⟩ := ha ρ h.2; exact ⟨_, .app dF dX⟩
  | lam t b ht hb =>
    intro k ρ h; simp only [termOk, Bool.and_eq_true] at h
    obtain ⟨A, dA⟩ := ht ρ h.1; exact ⟨_, .lam dA fun x _ => (hb (push x ρ) h.2).choose_spec⟩
  | forallE t b ht hb =>
    intro k ρ h; simp only [termOk, Bool.and_eq_true] at h
    obtain ⟨A, dA⟩ := ht ρ h.1; exact ⟨_, .pi dA fun x _ => (hb (push x ρ) h.2).choose_spec⟩
  | proj T i e he => intro k ρ h; simp only [termOk] at h; obtain ⟨P, dP⟩ := he ρ h; exact ⟨_, .proj dP⟩
  | letE t a b _ ha hb =>
    intro k ρ h; simp only [termOk, Bool.and_eq_true] at h
    obtain ⟨X, dX⟩ := ha ρ h.1.2; obtain ⟨Y, dY⟩ := hb (push X ρ) h.2; exact ⟨_, .letE dX dY⟩
  | fvar => intro k ρ h; simp [termOk] at h
  | lit l =>
    intro k ρ h
    cases l with
    | natVal n =>
      simp only [termOk, Bool.and_eq_true] at h
      obtain ⟨_, hz, lz⟩ := useOk_find h.1; obtain ⟨_, hs, ls⟩ := useOk_find h.2
      induction n with
      | zero => exact ⟨_, .natLit (.const hz lz)⟩
      | succ n ih => obtain ⟨X, dX⟩ := ih; exact ⟨_, .natLit (.app (.const hs ls) dX)⟩
    | _ => simp [termOk] at h

theorem termOk_bounded : ∀ {e : Expr} {k : Nat}, termOk env k e = true → e.looseBVarsBounded k = true := by
  intro e
  induction e with
  | lit l => intro k _; rfl
  | _ => intro k h; simp_all [termOk, Expr.looseBVarsBounded]

/-- **what the bridge asks of a constant of `env`**, a Bool: its type is closed and uses only what `env` declares, its level
parameters are distinct, and its name is declared once -/
def constOk (env : Env) (c : ConstantInfo) : Bool :=
  termOk env 0 c.toConstantVal.type && c.toConstantVal.type.allLevelParamsDefined c.toConstantVal.levelParams &&
    decide c.toConstantVal.levelParams.Nodup && env.find? c.name == some c

/-- `env` stores `n` at `ps` with the type `T` -/
def hasC (env : Env) (n : Name) (ps : List LevelParam) (T : Expr) : Bool := (env.find? n).any (·.toConstantVal == ⟨n, ps, T⟩)
/-- the prelude's `False` and `Eq`, with Lean's names of the level parameters -/
def falseEqOk (env : Env) : Bool :=
  let u : Name := .str .anonymous "u"; let u1 : Name := .str .anonymous "u_1"
  hasC env falseName [] (.sort .zero) && hasC env (falseName.str "rec") [u] (falseRecType (.param u)) && hasC env eqName [u1] (eqType (.param u1)) &&
    hasC env eqReflName [u1] (eqReflType (.param u1)) && hasC env (eqName.str "rec") [u, u1] (eqRecType (.param u) (.param u1))
def envOk (env : Env) : Bool := env.consts.all (constOk env) && falseEqOk env

theorem hasC_of {n : Name} {ps : List LevelParam} {T : Expr} (h : hasC env n ps T = true) :
    ∃ c, env.find? n = some c ∧ c.toConstantVal = ⟨n, ps, T⟩ := by
  obtain ⟨c, hf, hc⟩ := (Option.any_eq_true ..).mp h; exact ⟨c, hf, by simpa using hc⟩
theorem hasC_has {n : Name} {ps : List LevelParam} {T : Expr} (h : hasC env n ps T = true) : HasConstant (· ∈ env.consts) n ps T :=
  let ⟨c, hf, hc⟩ := hasC_of h; ⟨c, find_mem hf, hc⟩

theorem assign_map (φ : LevelParam → Nat) : ∀ (ps : List LevelParam), ∀ p ∈ ps, Level.assign ps (ps.map φ) p = φ p
  | [], p, hp => nomatch hp
  | q :: ps, p, hp => by
    simp only [List.map_cons, Level.assign]; split
    · rename_i h; rw [h]
    · rename_i h; exact assign_map φ ps p ((List.mem_cons.mp hp).resolve_left (Ne.symm h))

theorem constOk_of (h : envOk env = true) {c : ConstantInfo} (hc : c ∈ env.consts) : termOk env 0 c.toConstantVal.type = true ∧
    c.toConstantVal.type.allLevelParamsDefined c.toConstantVal.levelParams = true ∧ c.toConstantVal.levelParams.Nodup ∧
    env.find? c.name = some c := by
  simp only [envOk, Bool.and_eq_true] at h
  simpa [constOk, and_assoc] using List.all_eq_true.mp h.1 c hc
theorem envOk_lp (h : envOk env = true) : LpNodup env := fun _ hc => (constOk_of h hc).2.2.1

/-- **every model of the constants of `env` in con-leche's sense is one in the bridge's sense**, with the same values -/
noncomputable def Model.of {M : Name → List Nat → V} (h : IsModel V M (· ∈ env.consts)) (hok : envOk env = true) : Model V env where
  cval := cvalOf M env
  mem := fun c hc φ ρ => by
    obtain ⟨h1, h2, h3, h4⟩ := constOk_of hok hc
    obtain ⟨T, dT⟩ := termOk_den (cvalOf M env) φ ρ h1
    refine ⟨T, dT, ?_⟩
    have hm := (h c hc (c.toConstantVal.levelParams.map φ) (List.length_map _)).1
    rw [cvalOf_find h4, ← dT.eval (envOk_lp hok) σ₀, Sem.eval_closed (termOk_bounded h1) ρ ρ₀]
    rwa [Sem.eval_congr_φ (assign_map φ _) ρ₀ h2] at hm
  false_empty := fun φ ρ F hF => by
    simp only [envOk, falseEqOk, Bool.and_eq_true, and_assoc] at hok
    have e := h.false_empty ⟨_, hasC_has hok.2.2.1⟩
    cases hF with | const hf hl =>
    obtain ⟨c, hc, ht⟩ := hasC_of hok.2.1
    rw [hf] at hc; cases hc; rw [cvalOf_find hf, ht]; exact e
  eq_equality := fun u φ ρ E A a b hE hA ha hb => by
    have hlp := envOk_lp hok
    simp only [envOk, falseEqOk, Bool.and_eq_true, and_assoc] at hok
    have e := h.eq_eqv ⟨⟨_, hasC_has hok.2.2.2.1⟩, ⟨_, hasC_has hok.2.2.2.2.1⟩, ⟨_, _, by decide, hasC_has hok.2.2.2.2.2⟩⟩ hA ha hb
    rw [← hE.eval hlp σ₀]; exact e

theorem Model.of_params {M : Name → List Nat → V} (h : IsModel V M (· ∈ env.consts)) (hok : envOk env = true) : CvalParams (Model.of h hok) := by
  intro n ci hf ψ₁ ψ₂ hp
  show cvalOf M env n ψ₁ = cvalOf M env n ψ₂
  rw [cvalOf_find hf, cvalOf_find hf, List.map_congr_left hp]

/-- a definition of `env` has the value that its body denotes -/
theorem Model.of_value {M : Name → List Nat → V} (h : IsModel V M (· ∈ env.consts)) (hok : envOk env = true) {cv : ConstantVal} {e : Expr}
    {hint : ReducibilityHint} (hc : .defnInfo cv e hint ∈ env.consts) (he : termOk env 0 e = true)
    (hl : e.allLevelParamsDefined cv.levelParams = true) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Denotes (Model.of h hok).cval env φ ρ e ((Model.of h hok).cval cv.name φ) := by
  obtain ⟨T, dT⟩ := termOk_den (cvalOf M env) φ ρ he
  have hm := (h _ hc (cv.levelParams.map φ) (List.length_map _)).2
  have e2 : cvalOf M env (ConstantInfo.defnInfo cv e hint).name φ = T := by
    rw [cvalOf_find (constOk_of hok hc).2.2.2, ← dT.eval (envOk_lp hok) σ₀, Sem.eval_closed (termOk_bounded he) ρ ρ₀,
      ← Sem.eval_congr_φ (assign_map φ _) ρ₀ hl]; exact hm
  show Denotes (cvalOf M env) env φ ρ e (cvalOf M env cv.name φ)
  rw [show cvalOf M env cv.name φ = T from e2]; exact dT

/-! ## the stream -/

/-- the constants of a stream as an `Env` -/
def envOf (ds : Array Declaration) : Env := ⟨constantsOf ds.toList, []⟩
/-- the constants of `ds` are found in `env`, with the level parameters and the type that `ds` declares -/
def Stores (ds : Array Declaration) (env : Env) : Prop :=
  ∀ pd ∈ ds, ∀ c ∈ pd.constants, ∃ c', env.find? c.name = some c' ∧ c'.toConstantVal = c.toConstantVal

theorem stores_envOf {ds : Array Declaration} (h : envOk (envOf ds) = true) : Stores ds (envOf ds) := fun pd hd _ hc =>
  ⟨_, (constOk_of h (List.mem_flatMap.mpr ⟨pd, Array.mem_toList_iff.mpr hd, hc⟩)).2.2.2, rfl⟩

/-- `pd` is a definition or a theorem with the statement `cv` -/
def Declares (pd : Declaration) (cv : ConstantVal) : Prop :=
  match pd with | .defnDecl cv' _ _ | .thmDecl cv' _ => cv' = cv | _ => False

theorem Declares.constants {pd : Declaration} {cv : ConstantVal} (h : Declares pd cv) : ∃ c, pd.constants = [c] ∧ c.toConstantVal = cv := by
  cases pd <;> simp only [Declares] at h <;> subst h
  · simp only [Declaration.constants]; split <;> exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem Stores.find {ds : Array Declaration} (h : Stores ds env) {pd : Declaration} (hd : pd ∈ ds) {cv : ConstantVal}
    (hcv : Declares pd cv) : ∃ c, env.find? cv.name = some c ∧ c.toConstantVal = cv := by
  obtain ⟨c, hc, rfl⟩ := hcv.constants
  exact h pd hd c (by simp [hc])

end Bridge
