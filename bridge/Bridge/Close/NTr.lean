/- Bridge.Close.NTr (CLOSE-B): **the normalizer is sound for the ORIGINAL terms**, in a model where the aux defs
are valued by their stored values (δ): `Denotes (N Γ e) Y → Denotes (tr e) Y`.

This gives (d) and (e) for a program def at once:
* the original value denotes, with the membership coming from the N-form's typing (Thm.ok); and
* `n.eq : n ps = N body` is true.
No ι is used. A `let` node goes through its aux def's δ, `app_lamV` and β (the original is a redex). The other
nodes are congruence.

`nok` is the extra Bool check per node: annotation agreement, the N-subterm typings `app_lamV` needs, and scoping.
`ADel` is the δ of the reachable aux defs. -/
import Bridge.Close.DefThm

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-! ## the env as a value list -/

/-- `[ρ (n-1), …, ρ 0]` -/
def envList (ρ : BVarIdx → V) : Nat → List V
  | 0 => []
  | n + 1 => ρ n :: envList ρ n

theorem envList_length (ρ : BVarIdx → V) : ∀ n, (envList ρ n).length = n
  | 0 => rfl
  | n + 1 => by simp [envList, envList_length ρ n]

theorem pushAll_envList (ρ : BVarIdx → V) : ∀ (n : Nat) (ρ' : BVarIdx → V) (i : Nat), i < n →
    pushAll (envList ρ n).reverse ρ' i = ρ i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, ρ', i, h => by
    simp only [envList]
    rw [pushAll_cons]
    rcases Nat.lt_or_ge i n with hi | hi
    · exact pushAll_envList ρ n _ i hi
    · have : i = n := by omega
      subst this
      have e := pushAll_len (V := V) (ρ i) ρ' (envList ρ i).reverse
      rwa [List.length_reverse, envList_length] at e

theorem den_envList {M : Model V env} {φ : LevelParam → Nat} (ρ : BVarIdx → V) :
    ∀ n, DenL M φ ρ (bvarsE n) (envList ρ n)
  | 0 => .nil
  | n + 1 => .cons .bvar (den_envList ρ n)

theorem envList_succ (ρ : BVarIdx → V) : ∀ n, envList ρ (n + 1) = envList (fun i => ρ (i + 1)) n ++ [ρ 0]
  | 0 => rfl
  | n + 1 => by
    show ρ (n + 1) :: envList ρ (n + 1) = (ρ (n + 1) :: envList (fun i => ρ (i + 1)) n) ++ [ρ 0]
    rw [envList_succ ρ n]; rfl

theorem closed_trS {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {s : Sh} {A : V}
    (h : Denotes M.cval env φ ρ (trS s) A) : ∀ ρ', Denotes M.cval env φ ρ' (trS s) A :=
  fun _ => closed_move (GenIte.sc_trS s) h

theorem memL_env {M : Model V env} {φ : LevelParam → Nat} :
    ∀ {Γ : List Sh} {ρ : BVarIdx → V}, GammaOk M φ ρ (Γ.map trS) → MemL M φ (Γ.map trS).reverse (envList ρ Γ.length)
  | [], _, _ => .nil
  | s :: Γ, ρ, h => by
    simp only [List.map_cons, List.reverse_cons, List.length_cons]
    rw [envList_succ]
    have h' : GammaOk M φ (fun i => ρ (i + 1)) (Γ.map trS) := fun i T hi => by
      obtain ⟨A, dA, hm⟩ := h (i + 1) T (by simpa using hi)
      exact ⟨A, closed_move (by
        have := List.mem_of_getElem? hi
        simp only [List.mem_map] at this
        obtain ⟨s', -, rfl⟩ := this; exact GenIte.sc_trS s') dA, hm⟩
    obtain ⟨A, dA, hm⟩ := h 0 (trS s) (by simp)
    exact MemL.append (memL_env h') (.cons (closed_trS dA) hm .nil)

theorem gamma_cons {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {Γ : List Sh} {s : Sh} {x A : V}
    (h : GammaOk M φ ρ (Γ.map trS)) (dA : ∀ ρ', Denotes M.cval env φ ρ' (trS s) A) (hx : x ∈ˢ A) :
    GammaOk M φ (push x ρ) ((s :: Γ).map trS) := by
  intro i T hi
  cases i with
  | zero => simp at hi; subst hi; exact ⟨A, dA _, hx⟩
  | succ i =>
    simp at hi
    obtain ⟨A', dA', hm⟩ := h i T (by simpa using hi)
    refine ⟨A', closed_move ?_ dA', hm⟩
    have := List.mem_of_getElem? (show (Γ.map trS)[i]? = some T by simpa using hi)
    simp only [List.mem_map] at this
    obtain ⟨s', -, rfl⟩ := this; exact GenIte.sc_trS s'

/-! ## the extra per-node check and the aux δ -/

section
variable (sig : String → Option (List Sh × Sh)) (kf K : Nat) (tab : Tab) (eqs : List (Expr × Expr))

/-- the per-node check (casesOn and ite nodes: not yet covered) -/
def nok : List Sh → X → Bool
  | _, .bv _ | _, .c _ _ | _, .nat _ | _, .lam _ _ | _, .pi _ _ => true
  | Γ, .lt _ t v b => match xsh sig kf Γ v with
    | some sv => match xsh sig kf (sv :: Γ) b with
      | some sb => decide (t = shTy sv) && nok Γ v && nok (sv :: Γ) b &&
          tyOk tab eqs (Γ.map trS) K (N Γ v) (trS sv) &&
          tyOk tab eqs ((sv :: Γ).map trS) K (N (sv :: Γ) b) (trS sb) &&
          EngineLam.wfk (Γ.length + 1) (N (sv :: Γ) b)
      | none => false
    | none => false
  | _, .app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) _) (.lam _ (.lam _ _)) => false
  | _, .app (.app (.app (.app (.app (.c "ite" _) _) _) _) _) _ => false
  | Γ, .app f a => nok Γ f && nok Γ a
end

/-- the δ of the aux defs reachable in `e` -/
def ADel (M : Model V env) (sig : String → Option (List Sh × Sh)) (kf : Nat) : List Sh → X → Prop
  | Γ, e@(.lt _ _ v b) => match xsh sig kf Γ v with
    | some sv => (∀ φ ρ, Denotes M.cval env φ ρ (.const (kname Γ e) []) (M.cval (kname Γ e) φ)) ∧
        (∀ φ ρ, Denotes M.cval env φ ρ (Gen.lamV ((sv :: Γ).map trS).reverse (N (sv :: Γ) b)) (M.cval (kname Γ e) φ)) ∧
        ADel M sig kf Γ v ∧ ADel M sig kf (sv :: Γ) b
    | none => True
  | _, .app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) _) (.lam _ (.lam _ _)) => True
  | _, .app (.app (.app (.app (.app (.c "ite" _) _) _) _) _) _ => True
  | Γ, .app f a => ADel M sig kf Γ f ∧ ADel M sig kf Γ a
  | _, _ => True


/-- the casesOn / ite node patterns of `N` -/
def isCasesP : X → Bool
  | .app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) _) (.lam _ (.lam _ _)) => true
  | _ => false
def isIteP : X → Bool
  | .app (.app (.app (.app (.app (.c "ite" _) _) _) _) _) _ => true
  | _ => false

/-! (app-node equation lemmas below) -/

/-! ## the theorem -/

theorem ntr {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (sig : String → Option (List Sh × Sh)) (kf K : Nat) (φ : LevelParam → Nat) :
    ∀ (e : X) (Γ : List Sh) (ρ : BVarIdx → V), nok sig kf K tab eqs Γ e = true → ADel M sig kf Γ e →
      GammaOk M φ ρ (Γ.map trS) → ∀ Y, Denotes M.cval env φ ρ (N Γ e) Y → Denotes M.cval env φ ρ (tr e) Y
  | .bv _, _, _, _, _, _, _, h => h
  | .c _ _, _, _, _, _, _, _, h => h
  | .nat _, _, _, _, _, _, _, h => h
  | .lam _ _, _, _, _, _, _, _, h => h
  | .pi _ _, _, _, _, _, _, _, h => h
  | e@(.lt bb t v b), Γ, ρ, hok, hdel, hΓ, Y, hN => by
    simp only [nok] at hok
    simp only [ADel] at hdel
    split at hok
    · rename_i sv hsv
      rw [hsv] at hdel
      split at hok
      · rename_i sb hsb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨ht, hokv⟩, hokb⟩, htv⟩, htb⟩, hwb⟩ := hok
        obtain ⟨hk1, hk2, hdv, hdb⟩ := hdel
        subst ht
        -- the N-form: the aux call on the env and the let value
        simp only [N] at hN
        obtain ⟨F, zs, dF, dzs, rfl⟩ := apps_inv hN
        obtain ⟨xs1, xs2, rfl, d1, d2⟩ := Bridge.GenCases.DenL.split dzs
        cases d2 with
        | cons dXv dnil =>
          cases dnil
          rename_i Xv
          obtain rfl := DenL.functional d1 (den_envList (M := M) (φ := φ) ρ Γ.length)
          obtain rfl := Denotes_functional dF (hk1 φ ρ)
          obtain ⟨Xv', TV, dXv', dTV, hXv⟩ := sound hP hnat htab heqs hΓ (tyOk_sound htv)
          obtain rfl := Denotes_functional dXv' dXv
          have hmem : MemL M φ ((sv :: Γ).map trS).reverse (envList ρ Γ.length ++ [Xv']) := by
            simp only [List.map_cons, List.reverse_cons]
            exact MemL.append (memL_env hΓ) (.cons (closed_trS dTV) hXv .nil)
          have dB := app_lamV hmem (hk2 φ ρ)
          rw [pushAll_app1] at dB
          have dB' : Denotes M.cval env φ (push Xv' ρ) (N (sv :: Γ) b) (appN (M.cval (kname Γ (.lt bb (shTy sv) v b)) φ) (envList ρ Γ.length ++ [Xv'])) :=
            EngineLam.den_move (ρ := push Xv' (pushAll (envList ρ Γ.length).reverse ρ)) (ρ' := push Xv' ρ) hwb
              (fun i hi => by
                cases i with
                | zero => rfl
                | succ i =>
                  show pushAll (envList ρ Γ.length).reverse ρ i = ρ i
                  exact pushAll_envList ρ Γ.length ρ i (by simpa using hi)) dB
          have hΓv := gamma_cons hΓ (closed_trS dTV) hXv
          have tB := ntr hP hnat htab heqs sig kf K φ b (sv :: Γ) (push Xv' ρ) hokb hdb hΓv _ dB'
          have tV := ntr hP hnat htab heqs sig kf K φ v Γ ρ hokv hdv hΓ _ dXv'
          -- the original redex
          have hex : ∀ x, x ∈ˢ TV → ∃ Z, Denotes M.cval env φ (push x ρ) (tr b) Z := fun x hx => by
            obtain ⟨Z, -, dZ, -, -⟩ := sound hP hnat htab heqs (gamma_cons hΓ (closed_trS dTV) hx) (tyOk_sound htb)
            exact ⟨Z, ntr hP hnat htab heqs sig kf K φ b (sv :: Γ) (push x ρ) hokb hdb
              (gamma_cons hΓ (closed_trS dTV) hx) _ dZ⟩
          classical
          let G : V → V := fun x => if h : x ∈ˢ TV then Classical.choose (hex x h) else empty
          have hG : ∀ x (h : x ∈ˢ TV), Denotes M.cval env φ (push x ρ) (tr b) (G x) := fun x h => by
            simp only [G, h, dite_true]; exact Classical.choose_spec (hex x h)
          have hr : regime φ (⟨.never⟩ : BinderMeta).pw = 1 := EngineLam.regime_never φ
          have dL : Denotes M.cval env φ ρ (.lam (trS sv) (tr b) ⟨.never⟩) (lamR 1 TV G) := by
            have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := ρ) (m := ⟨.never⟩) (F := G)
              dTV hG (fun h0 => by rw [hr] at h0; cases h0)
            rwa [hr] at this
          have e1 : app (lamR 1 TV G) Xv' = G Xv' := app_lamR_pos Nat.one_ne_zero hXv
          have e2 : G Xv' = appN (M.cval (kname Γ (.lt bb (shTy sv) v b)) φ) (envList ρ Γ.length ++ [Xv']) :=
            Denotes_functional (hG Xv' hXv) tB
          show Denotes M.cval env φ ρ (.app (.lam (tr (shTy sv)) (tr b) ⟨.never⟩) (tr v)) _
          rw [← e2, ← e1]
          exact .app dL tV
      · simp at hok
    · simp at hok
  | .app f a, Γ, ρ, hok, hdel, hΓ, Y, hN => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [nok.eq_9 _ _ _ _ _ _ _ _ hc hi] at hok
        rw [ADel.eq_4 _ _ _ _ _ _ hc hi] at hdel
        rw [N.eq_9 _ _ _ hc hi] at hN
        simp only [Bool.and_eq_true] at hok
        cases hN with
        | app hF hA =>
          exact .app (ntr hP hnat htab heqs sig kf K φ f Γ ρ hok.1 hdel.1 hΓ _ hF)
            (ntr hP hnat htab heqs sig kf K φ a Γ ρ hok.2 hdel.2 hΓ _ hA)
      · simp only [Classical.not_forall, Classical.not_imp] at hi
        obtain ⟨ls, T, c, d, t, hf, -⟩ := hi; subst hf
        simp [nok] at hok
    · simp only [Classical.not_forall, Classical.not_imp] at hc
      obtain ⟨ls, A, B, a1, v, t, t1, b, hf, ha, -⟩ := hc; subst hf ha
      simp [nok] at hok

end Bridge.Close
