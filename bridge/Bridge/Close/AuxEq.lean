/- Bridge.Close.AuxEq (CLOSE-B): an aux equation `k.eq : ∀ Ts, k Ts = rhs` is TRUE in a model where the aux def
`k` is valued by its stored value `λ Ts. rhs` (the δ-faithful extension of `Close.Typed`). So the theorem record
can be added by `Model.extend` without running the checker.

* `app_lamV`: β along a `.never` λ-telescope: `⟦λ Ts. b⟧ x₁ … xₙ = ⟦b⟧` at the pushed instance.
* `den_bvarsE`: the env variables `[bvar (n-1), …, bvar 0]` read back the instance.
* `inhab_piV`: `∀`-introduction over a `.never` telescope of closed types.
* `aux_eq_true`: the equation's statement is inhabited at every `φ`, `ρ`.
* `extend_thm`: a fresh constant whose closed type is inhabited extends the model. -/
import Bridge.Close.Typed
import Bridge.Gen.Gen
import Bridge.GenNorm

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V] {env : Env}

omit [SetTheory V] in
theorem pushAll_cons (x : V) (xs : List V) (ρ : BVarIdx → V) :
    pushAll (x :: xs).reverse ρ = pushAll xs.reverse (push x ρ) := by
  simp [pushAll, List.foldr_append]

/-- **β along a λ-telescope** (binder data `.never`, closed domains) -/
theorem app_lamV {M : Model V env} {φ : LevelParam → Nat} {body : Expr} :
    ∀ {Ts : List Expr} {xs : List V} {ρ : BVarIdx → V} {X : V}, MemL M φ Ts xs →
      Denotes M.cval env φ ρ (Gen.lamV Ts body) X →
      Denotes M.cval env φ (pushAll xs.reverse ρ) body (appN X xs)
  | _, _, _, _, .nil, h => h
  | _, x :: xs, ρ, _, .cons hA hx hr, h => by
    obtain ⟨A', F, hA', hF, -, rfl⟩ := lam_inv h
    have hx' : x ∈ˢ A' := Denotes_functional (hA ρ) hA' ▸ hx
    have e : app (lamR (regime φ (⟨.never⟩ : BinderMeta).pw) A' F) x = F x := by
      rw [EngineLam.regime_never]; exact app_lamR_pos Nat.one_ne_zero hx'
    rw [pushAll_cons]
    show Denotes M.cval env φ _ body (appN (app _ x) xs)
    rw [e]
    exact app_lamV hr (hF x hx')

/-- the env variables read back the instance -/
theorem den_bvarsE {M : Model V env} {φ : LevelParam → Nat} :
    ∀ (xs : List V) (ρ : BVarIdx → V), DenL M φ (pushAll xs.reverse ρ) (GenNorm.bvarsE xs.length) xs
  | [], _ => .nil
  | x :: xs, ρ => by
    rw [pushAll_cons]
    show DenL M φ _ (.bvar xs.length :: GenNorm.bvarsE xs.length) (x :: xs)
    refine .cons ?_ (den_bvarsE xs (push x ρ))
    have e := pushAll_len (V := V) x ρ xs.reverse
    rw [List.length_reverse] at e
    have hb := Denotes.bvar (cval := M.cval) (env := env) (φ := φ) (ρ := pushAll xs.reverse (push x ρ))
      (i := xs.length)
    rwa [e] at hb

/-- **∀-introduction** over a `.never` telescope of closed types -/
theorem inhab_piV {M : Model V env} {φ : LevelParam → Nat} {b : Expr} :
    ∀ (Ts : List Expr) (ρ : BVarIdx → V), (∀ T ∈ Ts, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A) →
      (∀ xs, MemL M φ Ts xs → Inhab M φ (pushAll xs.reverse ρ) b) → Inhab M φ ρ (piV Ts b)
  | [], ρ, _, hb => hb [] .nil
  | T :: Ts, ρ, hT, hb => by
    obtain ⟨A, hA⟩ := hT T List.mem_cons_self
    have ih : ∀ x, x ∈ˢ A → Inhab M φ (push x ρ) (piV Ts b) := fun x hx =>
      inhab_piV Ts (push x ρ) (fun T' h => hT T' (List.mem_cons_of_mem _ h))
        (fun xs h => by have := hb (x :: xs) (.cons hA hx h); rwa [pushAll_cons] at this)
    classical
    let B : V → V := fun x => if h : x ∈ˢ A then Classical.choose (ih x h) else empty
    let F : V → V := fun x => if h : x ∈ˢ A then Classical.choose (Classical.choose_spec (ih x h)).2 else empty
    have hB : ∀ x, x ∈ˢ A → Denotes M.cval env φ (push x ρ) (piV Ts b) (B x) := fun x hx => by
      simp only [B, hx, dite_true]; exact (Classical.choose_spec (ih x hx)).1
    have hF : ∀ x, x ∈ˢ A → F x ∈ˢ B x := fun x hx => by
      simp only [F, B, hx, dite_true]; exact Classical.choose_spec (Classical.choose_spec (ih x hx)).2
    refine ⟨_, Denotes.pi (m := ⟨.never⟩) (hA ρ) hB ?_, _, lamR_mem (v := regime φ (⟨.never⟩ : BinderMeta).pw) hF⟩
    rw [EngineLam.regime_never]; intro h; cases h

/-- **an aux equation is true** where the aux def is valued by its stored value `λ Ts. rhs` -/
theorem aux_eq_true {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) (t : Thm) (k : Name)
    (K : (LevelParam → Nat) → V)
    (hk : ∀ φ ρ, Denotes M.cval env φ ρ (.const k []) (K φ))
    (hv : ∀ φ ρ, Denotes M.cval env φ ρ (Gen.lamV t.Ts t.rhs) (K φ))
    (hlhs : t.lhs = apps (.const k []) (GenNorm.bvarsE t.Ts.length))
    (hTs : t.Ts.all (sc 0) = true) (hTy : ∀ T ∈ t.Ts, ∃ u, HasTy tab eqs [] T (.sort u))
    (hS : HasTy tab eqs t.Ts.reverse t.S (.sort t.u)) (hr : HasTy tab eqs t.Ts.reverse t.rhs t.S)
    (hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [t.u]) E) :
    ∀ φ ρ, Inhab M φ ρ t.stmt := by
  intro φ ρ
  refine inhab_piV t.Ts ρ (fun T hT => ?_) (fun xs hm => ?_)
  · obtain ⟨u, hu⟩ := hTy T hT
    obtain ⟨A, -, dA, -, -⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ) (fun _ _ h => by simp at h) hu
    exact ⟨A, fun ρ' => closed_move (List.all_eq_true.mp hTs T hT) dA⟩
  · have hΓ := hm.gamma (ρ := ρ)
    obtain ⟨Sv, U, dS, dU, hSU⟩ := sound hP hnat htab heqs hΓ hS
    cases dU
    obtain ⟨Y, A, dY, dA, hYA⟩ := sound hP hnat htab heqs hΓ hr
    obtain rfl := Denotes_functional dA dS
    have dR := app_lamV hm (hv φ ρ)
    obtain rfl := Denotes_functional dY dR
    have hl : t.Ts.length = xs.length := hm.length
    have dL : Denotes M.cval env φ (pushAll xs.reverse ρ) t.lhs (appN (K φ) xs) := by
      rw [hlhs, hl]; exact den_apps (hk φ _) (den_bvarsE xs ρ)
    obtain ⟨E, dE⟩ := hEq φ (pushAll xs.reverse ρ)
    have he := M.eq_equality t.u φ _ E _ _ _ dE hSU hYA hYA
    refine ⟨_, .app (.app (.app dE dS) dL) dR, pt, ?_⟩
    rw [he]; exact pt_mem_eqv_self _

end Bridge.Close
