/- Bridge.Close.Extend (CLOSE-B): extending a con-leche `Model` by one fresh constant, with no checker run.

`Model` (ConLeche/Denotes.lean) has four fields: `cval`, `mem`, `false_empty` and `eq_equality`. Adding a fresh
constant `c`, which is not a projection table, keeps every old `Denotes` derivation, so the old fields carry over.
The new obligation is only `mem` at `c`: some `X φ` in what `c`'s type denotes. This works for definitions
(`X` = the value's denotation, giving a δ-faithful model) and for theorems (`X` = the proof point of a true
statement). `cval c = X` is returned, so a caller can carry δ-faithfulness. -/
import ConLeche.Denotes
import Bridge.ModelExists2

namespace Bridge.Close
open ConLeche SetTheory Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V]

/-- `env` with `c` pushed in front (as con-leche's fold stores it) -/
def ext (env : Env) (c : ConstantInfo) : Env := ⟨c :: env.consts⟩

/-- the updated valuation -/
noncomputable def upd (cval : Name → (LevelParam → Nat) → V) (n₀ : Name) (X : (LevelParam → Nat) → V) :
    Name → (LevelParam → Nat) → V :=
  fun n => if n == n₀ then X else cval n

theorem find_ext (env : Env) (c : ConstantInfo) (n : Name) :
    (ext env c).find? n = if c.name == n then some c else env.find? n := by
  simp only [ext, Env.find?, List.find?_cons]
  split <;> simp_all

/-- a fresh constant does not change the lookup of any other name -/
theorem find_ext_ne {env : Env} {c : ConstantInfo} {n : Name} (h : n ≠ c.name) :
    (ext env c).find? n = env.find? n := by
  rw [find_ext]
  have : (c.name == n) = false := by simpa [beq_iff_eq] using Ne.symm h
  simp [this]

theorem ne_of_find {env : Env} {c : ConstantInfo} (hfresh : env.find? c.name = none) {n : Name}
    {ci : ConstantInfo} (hf : env.find? n = some ci) : n ≠ c.name := by
  rintro rfl; rw [hfresh] at hf; cases hf

/-- a non-table constant does not change any projection lookup -/
theorem findProj_ext {env : Env} {c : ConstantInfo} (hfresh : env.find? c.name = none)
    (hnp : ∀ tbl, c ≠ .projInfo tbl) (T : Name) (i : Nat) :
    (ext env c).findProj? T i = env.findProj? T i := by
  unfold Env.findProj?
  by_cases hn : projTableName T = c.name
  · have h1 : (ext env c).find? (projTableName T) = some c := by rw [find_ext]; simp [hn]
    rw [h1, hn, hfresh]
    cases c with
    | projInfo tbl => exact absurd rfl (hnp tbl)
    | _ => rfl
  · rw [find_ext_ne hn]

/-- **every old denotation survives** the extension, at the updated valuation -/
theorem den_ext {cval : Name → (LevelParam → Nat) → V} {env : Env} {c : ConstantInfo}
    (hfresh : env.find? c.name = none) (hnp : ∀ tbl, c ≠ .projInfo tbl) (X : (LevelParam → Nat) → V)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {e : Expr} {v : V}
    (h : Denotes cval env φ ρ e v) : Denotes (upd cval c.name X) (ext env c) φ ρ e v := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci hf hlen =>
    have hne := ne_of_find hfresh hf
    have hv : upd cval c.name X n = cval n := by
      have : (n == c.name) = false := by simpa [beq_iff_eq] using hne
      simp [upd, this]
    rw [← hv]
    exact .const (by rw [find_ext_ne hne]; exact hf) hlen
  | app _ _ ihf iha => exact .app ihf iha
  | lam _ _ hP ihA ihF => exact .lam ihA ihF hP
  | pi _ _ hP ihA ihB => exact .pi ihA ihB hP
  | proj_table ht _ ih => exact .proj_table (by rw [findProj_ext hfresh hnp]; exact ht) ih
  | proj_fst ht _ ih => exact .proj_fst (by rw [findProj_ext hfresh hnp]; exact ht) ih
  | proj_snd ht _ ih => exact .proj_snd (by rw [findProj_ext hfresh hnp]; exact ht) ih
  | natLit _ ih => exact .natLit ih
  | strLit _ ih => exact .strLit ih

/-- a constant other than `c`, read in the extension, is read as before -/
theorem den_const_back {cval : Name → (LevelParam → Nat) → V} {env : Env} {c : ConstantInfo}
    (X : (LevelParam → Nat) → V) {φ : LevelParam → Nat} {ρ : BVarIdx → V} {n : Name} {us : List Level} {v : V}
    (hne : n ≠ c.name) (h : Denotes (upd cval c.name X) (ext env c) φ ρ (.const n us) v) :
    Denotes cval env φ ρ (.const n us) v := by
  cases h with
  | const hf hlen =>
    have : (n == c.name) = false := by simpa [beq_iff_eq] using hne
    simp only [upd, this, Bool.false_eq_true, ite_false]
    exact .const (by rw [← find_ext_ne hne]; exact hf) hlen

/-- **the extension lemma**: a model of `env`, a fresh non-table constant `c` that is neither `False` nor `Eq`,
and a member `X φ` of what `c`'s type denotes give a model of `c :: env` with `cval c = X` and every other
constant's value unchanged -/
noncomputable def Model.extend {env : Env} (M : Model V env) (c : ConstantInfo)
    (hfresh : env.find? c.name = none) (hnp : ∀ tbl, c ≠ .projInfo tbl)
    (hF : c.name ≠ falseName) (hE : c.name ≠ eqName) (X : (LevelParam → Nat) → V)
    (hX : ∀ φ ρ, ∃ T, Denotes (upd M.cval c.name X) (ext env c) φ ρ c.toConstantVal.type T ∧ X φ ∈ˢ T) :
    Model V (ext env c) where
  cval := upd M.cval c.name X
  mem := by
    intro c' hc φ ρ
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨T, hT, hm⟩ := hX φ ρ
      refine ⟨T, hT, ?_⟩
      simpa [upd] using hm
    · obtain ⟨T, hT, hm⟩ := M.mem c' hc φ ρ
      refine ⟨T, den_ext hfresh hnp X hT, ?_⟩
      have hne : c'.name ≠ c.name := by
        intro h
        have h0 := hfresh
        rw [Env.find?, List.find?_eq_none] at h0
        exact h0 c' hc (by simp [h])
      have : (c'.name == c.name) = false := by simpa [beq_iff_eq] using hne
      simpa [upd, this] using hm
  false_empty := fun φ ρ F h => M.false_empty φ ρ F (den_const_back X hF.symm h)
  eq_equality := fun u φ ρ E A a b h => M.eq_equality u φ ρ E A a b (den_const_back X hE.symm h)

end Bridge.Close

namespace Bridge.Close
open ConLeche SetTheory Bridge.ModelExists2
variable {V : Type w} [SetTheory V]

theorem Model.extend_cval {env : Env} (M : Model V env) (c : ConstantInfo) hfresh hnp hF hE X hX :
    (Model.extend M c hfresh hnp hF hE X hX).cval = upd M.cval c.name X := rfl

/-- `CvalParams` survives when the new value reads only `c`'s own level parameters -/
theorem Model.extend_params {env : Env} (M : Model V env) (hP : CvalParams M) (c : ConstantInfo) hfresh hnp hF hE
    (X : (LevelParam → Nat) → V) hX
    (hXp : ∀ ψ₁ ψ₂ : Name → Nat, (∀ p ∈ c.toConstantVal.levelParams, ψ₁ p = ψ₂ p) → X ψ₁ = X ψ₂) :
    CvalParams (Model.extend M c hfresh hnp hF hE X hX) := by
  intro n ci hf ψ₁ ψ₂ hp
  simp only [Model.extend_cval, upd]
  by_cases hn : n = c.name
  · subst hn
    have : ci = c := by rw [find_ext] at hf; simpa using hf.symm
    subst this; simp [hXp ψ₁ ψ₂ hp]
  · have hb : (n == c.name) = false := by simpa [beq_iff_eq] using hn
    rw [find_ext_ne hn] at hf
    simp only [hb, Bool.false_eq_true, ite_false]
    exact hP n ci hf ψ₁ ψ₂ hp

/-- **δ-faithful definition step**: if, in the old model, the value `v` denotes `X φ` and the type denotes some
`T ∋ X φ`, then the extension stores `c` with `cval c = X`, and the value still denotes `cval c` in the new model.
So a definition added this way means its stored value. -/
theorem Model.extend_defn {env : Env} (M : Model V env) (c : ConstantInfo)
    (hfresh : env.find? c.name = none) (hnp : ∀ tbl, c ≠ .projInfo tbl)
    (hF : c.name ≠ falseName) (hE : c.name ≠ eqName) (X : (LevelParam → Nat) → V) (v : Expr)
    (hv : ∀ φ ρ, Denotes M.cval env φ ρ v (X φ))
    (hT : ∀ φ ρ, ∃ T, Denotes M.cval env φ ρ c.toConstantVal.type T ∧ X φ ∈ˢ T) :
    ∃ M' : Model V (ext env c), M'.cval c.name = X ∧ (∀ n, n ≠ c.name → M'.cval n = M.cval n) ∧
      ∀ φ ρ, Denotes M'.cval (ext env c) φ ρ v (M'.cval c.name φ) := by
  have hX : ∀ φ ρ, ∃ T, Denotes (upd M.cval c.name X) (ext env c) φ ρ c.toConstantVal.type T ∧ X φ ∈ˢ T :=
    fun φ ρ => (hT φ ρ).elim fun T h => ⟨T, den_ext hfresh hnp X h.1, h.2⟩
  refine ⟨Model.extend M c hfresh hnp hF hE X hX, by simp [Model.extend_cval, upd], fun n hn => ?_,
    fun φ ρ => ?_⟩
  · have hb : (n == c.name) = false := by simpa [beq_iff_eq] using hn
    simp [Model.extend_cval, upd, hb]
  · have e : (Model.extend M c hfresh hnp hF hE X hX).cval c.name = X := by simp [Model.extend_cval, upd]
    rw [e]; exact den_ext hfresh hnp X (hv φ ρ)

end Bridge.Close
