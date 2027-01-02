/- Bridge.Transfer: the n-binder transfer kit (DENOTES_SPIKE.md §2, §7 row 1).

Everything is about an ARBITRARY `Model V env` (Bridge/Sem.lean).  The one source of facts is
`Model.mem`: every stored constant is a member of what its type denotes.  So the TYPE of a stored theorem
denotes an inhabited set; peeling binders keeps it inhabited (`Inhab.pi`), and an inhabited
`@Eq.{u} S a b` forces `⟦a⟧ = ⟦b⟧` (`Inhab.eq`).  The denotations of `S`, `a`, `b` come out of the type's
own denotation (inversion), so the caller never has to build them; only the three membership facts that
`eq_equality` asks for remain (`Real/Engine.lean`'s `sound` produces those).

-/
import Bridge.Sem

namespace Bridge
open ConLeche ConLeche.SetModel SetTheory

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- A stored constant at level arguments `us` denotes `cval n` at the induced assignment. -/
theorem Denotes_const' {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {n : Name} {ci : ConstantInfo} {us : List Level} {ps : List LevelParam}
    (h : env.find? n = some ci) (hps : ci.toConstantVal.levelParams = ps) (hlen : us.length = ps.length) :
    Denotes cval env φ ρ (.const n us) (cval n (Level.substFn φ ps us)) := by
  subst hps; exact .const h hlen

/-! ## inversions -/

theorem app_inv {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {f a : Expr} {R : V} (h : Denotes cval env φ ρ (.app f a) R) :
    ∃ F X, Denotes cval env φ ρ f F ∧ Denotes cval env φ ρ a X ∧ R = app F X := by
  cases h with
  | app hf ha => exact ⟨_, _, hf, ha, rfl⟩

theorem lam_inv {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {T b : Expr} {L : V} (h : Denotes cval env φ ρ (.lam T b) L) :
    ∃ A F, Denotes cval env φ ρ T A ∧ (∀ x, x ∈ˢ A → Denotes cval env φ (push x ρ) b (F x)) ∧
      L = lamV A F := by
  cases h with
  | lam hA hF => exact ⟨_, _, hA, hF, rfl⟩

theorem pi_inv {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {T b : Expr} {P : V} (h : Denotes cval env φ ρ (.forallE T b) P) :
    ∃ A B, Denotes cval env φ ρ T A ∧ (∀ x, x ∈ˢ A → Denotes cval env φ (push x ρ) b (B x)) ∧
      P = piV A B := by
  cases h with
  | pi hA hB => exact ⟨_, _, hA, hB, rfl⟩

/-! ## beta -/

/-- **Beta.**  If the redex `(λ T. b) v` denotes `R`, and `⟦v⟧ ∈ ⟦T⟧`, then `b` denotes
`R` at `push ⟦v⟧ ρ`.  -/
theorem beta {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {T b v : Expr} {A X R : V}
    (hR : Denotes cval env φ ρ (.app (.lam T b) v) R) (hA : Denotes cval env φ ρ T A)
    (hv : Denotes cval env φ ρ v X) (hX : X ∈ˢ A) : Denotes cval env φ (push X ρ) b R := by
  obtain ⟨L, X', hL, hv', rfl⟩ := app_inv hR
  obtain rfl := Denotes_functional hv hv'
  obtain ⟨A', F, hA', hF, rfl⟩ := lam_inv hL
  obtain rfl := Denotes_functional hA hA'
  rw [app_lamV hX]; exact hF X hX

/-! ## typing steps (set level) -/

/-- **Application typing.**  `F` in what a `∀ T. B` denotes, `X ∈ ⟦T⟧`: `app F X` is in what `B` denotes
at `push X ρ`. -/
theorem mem_app {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {T B : Expr} {P F A X : V}
    (hP : Denotes cval env φ ρ (.forallE T B) P) (hF : F ∈ˢ P) (hA : Denotes cval env φ ρ T A)
    (hX : X ∈ˢ A) : ∃ Bx, Denotes cval env φ (push X ρ) B Bx ∧ app F X ∈ˢ Bx := by
  obtain ⟨A', Bf, hA', hB, rfl⟩ := pi_inv hP
  obtain rfl := Denotes_functional hA hA'
  exact ⟨Bf X, hB X hX, app_mem_piV hF hX⟩

/-- A stored constant used at levels `us` is a member of what its stored type denotes at the induced
level assignment. -/
theorem const_mem (M : Model V env) {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ T, Denotes M.cval env φ ρ ci.toConstantVal.type T ∧ M.cval n φ ∈ˢ T := by
  obtain ⟨T, hT, hm⟩ := M.mem ci (find_mem h) φ ρ
  have hn : ci.name = n := find_name h
  exact ⟨T, hT, by rw [← hn]; exact hm⟩

/-! ## transfer, n binders -/

/-- The type `e` denotes an inhabited set at `φ, ρ`. -/
def Inhab (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (e : Expr) : Prop :=
  ∃ P, Denotes M.cval env φ ρ e P ∧ ∃ y, y ∈ˢ P

/-- The type of every stored constant is inhabited (at every `φ`, `ρ`). -/
theorem inhab_const (M : Model V env) {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) : Inhab M φ ρ ci.toConstantVal.type := by
  obtain ⟨T, hT, hm⟩ := const_mem M h φ ρ
  exact ⟨T, hT, _, hm⟩

/-- Peel one binder: inhabited `∀ T. B` ⇒ `B` inhabited at `push x ρ` for every `x ∈ ⟦T⟧`. -/
theorem Inhab.pi {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {T B : Expr}
    {A x : V} (h : Inhab M φ ρ (.forallE T B)) (hA : Denotes M.cval env φ ρ T A) (hx : x ∈ˢ A) :
    Inhab M φ (push x ρ) B := by
  obtain ⟨P, hP, y, hy⟩ := h
  obtain ⟨Bx, hB, hm⟩ := mem_app hP hy hA hx
  exact ⟨Bx, hB, _, hm⟩

/-- The stored spelling of `@Eq.{u} S a b`. -/
def eqE (u : Level) (S a b : Expr) : Expr := .app (.app (.app (.const eqName [u]) S) a) b

/-- **Inhabited equation.**  `S`, `a`, `b` denote (read off the type's own denotation), and given the three
membership facts `eq_equality` asks for, the two sides denote the same set. -/
theorem Inhab.eq {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {u : Level} {S a b : Expr}
    (h : Inhab M φ ρ (eqE u S a b)) :
    ∃ Sv av bv, Denotes M.cval env φ ρ S Sv ∧ Denotes M.cval env φ ρ a av ∧ Denotes M.cval env φ ρ b bv ∧
      (Sv ∈ˢ univ (Level.eval φ u) → av ∈ˢ Sv → bv ∈ˢ Sv → av = bv) := by
  obtain ⟨P, hP, y, hy⟩ := h
  obtain ⟨F2, bv, h3, hb, rfl⟩ := app_inv hP
  obtain ⟨F1, av, h2, ha, rfl⟩ := app_inv h3
  obtain ⟨E, Sv, hE, hS, rfl⟩ := app_inv h2
  refine ⟨Sv, av, bv, hS, ha, hb, fun hSu hav hbv => ?_⟩
  rw [M.eq_equality u φ ρ _ _ _ _ hE hSu hav hbv] at hy
  exact eq_of_mem_eqv hy

/-- Same, with given denotations for the two sides (the usual call shape). -/
theorem Inhab.eq' {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {u : Level} {S a b : Expr}
    {Sv av bv : V} (h : Inhab M φ ρ (eqE u S a b)) (hS : Denotes M.cval env φ ρ S Sv)
    (ha : Denotes M.cval env φ ρ a av) (hb : Denotes M.cval env φ ρ b bv)
    (hSu : Sv ∈ˢ univ (Level.eval φ u)) (hav : av ∈ˢ Sv) (hbv : bv ∈ˢ Sv) : av = bv := by
  obtain ⟨Sv', av', bv', hS', ha', hb', k⟩ := h.eq
  obtain rfl := Denotes_functional hS hS'
  obtain rfl := Denotes_functional ha ha'
  obtain rfl := Denotes_functional hb hb'
  exact k hSu hav hbv

/-- A telescope of binders `∀ (x₁ : T₁) … (xₙ : Tₙ), b` (types may mention earlier binders). -/
def piN : List Expr → Expr → Expr
  | [], b => b
  | T :: Ts, b => .forallE T (piN Ts b)

/-- `Tele M φ ρ Ts ρ'`: `ρ'` extends `ρ` by one member of each binder type, in order (dependent). -/
inductive Tele (M : Model V env) (φ : LevelParam → Nat) :
    (BVarIdx → V) → List Expr → (BVarIdx → V) → Prop
  | nil {ρ} : Tele M φ ρ [] ρ
  | cons {ρ ρ' T Ts A x} : Denotes M.cval env φ ρ T A → x ∈ˢ A → Tele M φ (push x ρ) Ts ρ' →
      Tele M φ ρ (T :: Ts) ρ'

theorem Inhab.piN {M : Model V env} {φ : LevelParam → Nat} :
    ∀ {ρ ρ' : BVarIdx → V} {Ts : List Expr} {b : Expr},
      Inhab M φ ρ (Bridge.piN Ts b) → Tele M φ ρ Ts ρ' → Inhab M φ ρ' b
  | _, _, [], _, h, .nil => h
  | _, _, _ :: _, _, h, .cons hA hx ht => Inhab.piN (Inhab.pi h hA hx) ht

/-- **Transfer, n binders.**  A stored theorem `thm : ∀ (x₁ : T₁) … (xₙ : Tₙ), @Eq.{u} S a b` (closed, so
any `ρ` will do as the start): at every telescope instance `ρ'`, `⟦a⟧ρ' = ⟦b⟧ρ'`, given the membership
facts.  Usage: `transferN M hfind hty φ ρ ht hS ha hb hSu hav hbv`. -/
theorem transferN (M : Model V env) {n : Name} {ci : ConstantInfo} (h : env.find? n = some ci)
    {Ts : List Expr} {u : Level} {S a b : Expr}
    (hty : ci.toConstantVal.type = piN Ts (eqE u S a b))
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {ρ' : BVarIdx → V} (ht : Tele M φ ρ Ts ρ')
    {Sv av bv : V} (hS : Denotes M.cval env φ ρ' S Sv)
    (ha : Denotes M.cval env φ ρ' a av) (hb : Denotes M.cval env φ ρ' b bv)
    (hSu : Sv ∈ˢ univ (Level.eval φ u)) (hav : av ∈ˢ Sv) (hbv : bv ∈ˢ Sv) : av = bv := by
  have h0 := inhab_const M h φ ρ
  rw [hty] at h0
  exact (h0.piN ht).eq' hS ha hb hSu hav hbv

/-- Telescope of one binder (most common shapes, to avoid writing `Tele.cons … .nil`). -/
theorem tele1 {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {T : Expr}
    {A x : V} (hA : Denotes M.cval env φ ρ T A) (hx : x ∈ˢ A) : Tele M φ ρ [T] (push x ρ) :=
  .cons hA hx .nil

end Bridge
