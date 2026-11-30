/- Bridge.Close.NTr (CLOSE-B): **the normalizer is sound for the ORIGINAL terms**, in a model where the aux defs
are valued by their stored values (δ): `Denotes (N d i Γ e) Y → Denotes (tr e) Y` (`d i`: def name and preorder
index, the position names of GenNorm).

This gives (d) and (e) for a program def at once:
* the original value denotes, with the membership coming from the N-form's typing (Thm.ok); and
* `n.eq : n ps = N body` is true.
No ι is used. A `let` node goes through its aux def's δ, `app_lamV` and β (the original is a redex). The other
nodes are congruence.

`nok` is the extra Bool check per node: annotation agreement, the N-subterm typings `app_lamV` needs, and scoping.
`ADel` is the δ of the reachable aux defs. -/
import Bridge.Close.Ite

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

/-- the aux defs reachable in `e` at def `d`, index `i`, each with its stored value (`Gen.auxValue` form).
An `ite`'s decision term contributes none, as in `GenNorm.auxEqs` -/
def auxRecs (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) : Nat → List Sh → X → List (Name × Expr)
  | i, Γ, .lt _ t v b => match xsh sig kf Γ v with
    | some sv => (kname d i, Gen.lamV ((sv :: Γ).map trS).reverse (N d (i + 1 + size t + size v) (sv :: Γ) b)) ::
        (auxRecs sig kf d (i + 1 + size t) Γ v ++ auxRecs sig kf d (i + 1 + size t + size v) (sv :: Γ) b)
    | none => []
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => (kname d i, Gen.lamV ((Γ.map trS).reverse ++ [PTe (trS l) (trS r)])
            (caseBody (trS l) (trS r) (trS sb) (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body))) ::
          (auxRecs sig kf d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v ++
            auxRecs sig kf d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body)
      | none => []
    | _ => []
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    (kbname d i true, Gen.lamV (Γ.map trS).reverse (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t)) ::
    (kbname d i false, Gen.lamV (Γ.map trS).reverse
      (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f)) ::
    (auxRecs sig kf d (i + 4 + size (.app (.c "ite" ls) T)) Γ c ++
      auxRecs sig kf d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t ++
      auxRecs sig kf d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f)
  | i, Γ, .app f a => auxRecs sig kf d (i + 1) Γ f ++ auxRecs sig kf d (i + 1 + size f) Γ a
  | _, _, _ => []

/-! ## dropping a leading unused `let` (`X.dropHead`, the emitter's `<` instance operands) -/

theorem uses_inst0 : ∀ (e : X) (m k : Nat), m ≤ k → e.uses (k + 1) = false → e.uses m = false →
    (X.inst (.bv 0) m e).uses k = false
  | .bv i, m, k, hmk, h1, h2 => by
    simp only [X.uses, decide_eq_false_iff_not] at h1 h2
    simp only [X.inst, h2, if_false]
    by_cases hi : i < m <;> simp [hi, X.uses] <;> omega
  | .app f a, m, k, hmk, h1, h2 => by
    simp only [X.uses, Bool.or_eq_false_iff] at h1 h2
    simp only [X.inst, X.uses, Bool.or_eq_false_iff]
    exact ⟨uses_inst0 f m k hmk h1.1 h2.1, uses_inst0 a m k hmk h1.2 h2.2⟩
  | .lam t b, m, k, hmk, h1, h2 => by
    simp only [X.uses, Bool.or_eq_false_iff] at h1 h2
    simp only [X.inst, X.uses, Bool.or_eq_false_iff]
    exact ⟨uses_inst0 t m k hmk h1.1 h2.1, uses_inst0 b (m + 1) (k + 1) (by omega) h1.2 h2.2⟩
  | .pi t b, m, k, hmk, h1, h2 => by
    simp only [X.uses, Bool.or_eq_false_iff] at h1 h2
    simp only [X.inst, X.uses, Bool.or_eq_false_iff]
    exact ⟨uses_inst0 t m k hmk h1.1 h2.1, uses_inst0 b (m + 1) (k + 1) (by omega) h1.2 h2.2⟩
  | .lt nd t v b, m, k, hmk, h1, h2 => by
    simp only [X.uses, Bool.or_eq_false_iff] at h1 h2
    simp only [X.inst, X.uses, Bool.or_eq_false_iff]
    exact ⟨⟨uses_inst0 t m k hmk h1.1.1 h2.1.1, uses_inst0 v m k hmk h1.1.2 h2.1.2⟩,
      uses_inst0 b (m + 1) (k + 1) (by omega) h1.2 h2.2⟩
  | .c _ _, _, _, _, _, _ => rfl
  | .nat _, _, _, _, _, _ => rfl

theorem uses_dropHead : ∀ (e : X) (k : Nat), e.uses k = false → e.dropHead.uses k = false
  | .lt nd t v b, k, h => by
    by_cases hu : b.uses 0 = true
    · simp only [X.dropHead, hu, if_true]; exact h
    · simp only [X.dropHead, hu]
      simp only [X.uses, Bool.or_eq_false_iff] at h
      exact uses_inst0 b.dropHead 0 k (Nat.zero_le _) (uses_dropHead b (k + 1) h.2)
        (uses_dropHead b 0 (by simpa using hu))
  | .bv _, _, h => h
  | .c _ _, _, h => h
  | .app _ _, _, h => h
  | .lam _ _, _, h => h
  | .pi _ _, _, h => h
  | .nat _, _, h => h

/-- a term that does not use bvar `k` denotes the same with that variable removed -/
theorem den_drop {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} :
    ∀ (e : X) (k : Nat) (ρ ρ' : BVarIdx → V) (Y : V), e.uses k = false →
      (∀ j, j < k → ρ' j = ρ j) → (∀ j, k ≤ j → ρ' j = ρ (j + 1)) →
      Denotes cval env φ ρ (tr e) Y → Denotes cval env φ ρ' (tr (X.inst (.bv 0) k e)) Y
  | .bv i, k, ρ, ρ', Y, hu, h1, h2, h => by
    simp only [X.uses, decide_eq_false_iff_not] at hu
    have h : Denotes cval env φ ρ (.bvar i) Y := h
    cases h
    simp only [X.inst, hu, if_false]
    by_cases hi : i < k
    · simp only [hi, if_true, tr]; rw [← h1 i hi]; exact .bvar
    · have hk : k ≤ i - 1 := by omega
      have e1 : i - 1 + 1 = i := by omega
      have e : ρ' (i - 1) = ρ i := by rw [h2 (i - 1) hk, e1]
      simp only [hi, if_false, tr]; rw [← e]; exact .bvar
  | .c n ls, k, ρ, ρ', Y, _, _, _, h =>
    EngineLam.den_move (k := 0) (e := tr (.c n ls)) rfl (fun _ h => absurd h (Nat.not_lt_zero _)) h
  | .nat n, k, ρ, ρ', Y, _, _, _, h =>
    EngineLam.den_move (k := 0) (e := tr (.nat n)) rfl (fun _ h => absurd h (Nat.not_lt_zero _)) h
  | .app f a, k, ρ, ρ', Y, hu, h1, h2, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at hu
    have h : Denotes cval env φ ρ (.app (tr f) (tr a)) Y := h
    cases h with
    | app hf ha => exact .app (den_drop f k ρ ρ' _ hu.1 h1 h2 hf) (den_drop a k ρ ρ' _ hu.2 h1 h2 ha)
  | .lam t b, k, ρ, ρ', Y, hu, h1, h2, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at hu
    have h : Denotes cval env φ ρ (.lam (tr t) (tr b) ⟨.never⟩) Y := h
    cases h with
    | lam hA hF hP =>
      refine .lam (den_drop t k ρ ρ' _ hu.1 h1 h2 hA)
        (fun x hx => den_drop b (k + 1) (push x ρ) (push x ρ') _ hu.2 ?_ ?_ (hF x hx)) hP
      · intro j hj; cases j with
        | zero => rfl
        | succ j => exact h1 j (by omega)
      · intro j hj; cases j with
        | zero => omega
        | succ j => exact h2 j (by omega)
  | .pi t b, k, ρ, ρ', Y, hu, h1, h2, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at hu
    have h : Denotes cval env φ ρ (.forallE (tr t) (tr b) ⟨.never⟩) Y := h
    cases h with
    | pi hA hB hP =>
      refine .pi (den_drop t k ρ ρ' _ hu.1 h1 h2 hA)
        (fun x hx => den_drop b (k + 1) (push x ρ) (push x ρ') _ hu.2 ?_ ?_ (hB x hx)) hP
      · intro j hj; cases j with
        | zero => rfl
        | succ j => exact h1 j (by omega)
      · intro j hj; cases j with
        | zero => omega
        | succ j => exact h2 j (by omega)
  | .lt nd t v b, k, ρ, ρ', Y, hu, h1, h2, h => by
    simp only [X.uses, Bool.or_eq_false_iff] at hu
    have h : Denotes cval env φ ρ (.app (.lam (tr t) (tr b) ⟨.never⟩) (tr v)) Y := h
    cases h with
    | app hL hv =>
      cases hL with
      | lam hA hF hP =>
        refine .app (.lam (den_drop t k ρ ρ' _ hu.1.1 h1 h2 hA)
          (fun x hx => den_drop b (k + 1) (push x ρ) (push x ρ') _ hu.2 ?_ ?_ (hF x hx)) hP)
          (den_drop v k ρ ρ' _ hu.1.2 h1 h2 hv)
        · intro j hj; cases j with
          | zero => rfl
          | succ j => exact h1 j (by omega)
        · intro j hj; cases j with
          | zero => omega
          | succ j => exact h2 j (by omega)

/-- the two operands of an `ite` condition, with their preorder indices (the condition at `i`): `n T I a b` (`<`) or
`n Bo (m T I a b) tt` (`==`). `N` rebuilds the instance on their N-forms (`decOf`) -/
def opPos (i : Nat) : X → List (Nat × X)
  | .app (.app (.app (.app (.c n ls) T) I) a) b =>
    if n ≠ "Prod.casesOn" ∧ n ≠ "ite" then
      [(i + 1 + 1 + size (.app (.app (.c n ls) T) I), a), (i + 1 + size (.app (.app (.app (.c n ls) T) I) a), b)]
    else []
  | .app (.app (.app (.c n ls) Bo) (.app (.app (.app (.app (.c m vs) T) I) a) b)) tt =>
    if (n ≠ "Prod.casesOn" ∧ n ≠ "ite") ∧ (m ≠ "Prod.casesOn" ∧ m ≠ "ite") then
      [(i + 1 + 1 + size (.app (.c n ls) Bo) + 1 + 1 + size (.app (.app (.c m vs) T) I), a),
       (i + 1 + 1 + size (.app (.c n ls) Bo) + 1 + size (.app (.app (.app (.c m vs) T) I) a), b)]
    else []
  | _ => []

theorem opPos_cases (i : Nat) : ∀ c : X, opPos i c = [] ∨
    (∃ n ls T I a b, (n ≠ "Prod.casesOn" ∧ n ≠ "ite") ∧ c = .app (.app (.app (.app (.c n ls) T) I) a) b ∧
      opPos i c = [(i + 1 + 1 + size (.app (.app (.c n ls) T) I), a),
        (i + 1 + size (.app (.app (.app (.c n ls) T) I) a), b)]) ∨
    (∃ n ls Bo m vs T I a b tt, (n ≠ "Prod.casesOn" ∧ n ≠ "ite") ∧ (m ≠ "Prod.casesOn" ∧ m ≠ "ite") ∧
      c = .app (.app (.app (.c n ls) Bo) (.app (.app (.app (.app (.c m vs) T) I) a) b)) tt ∧
      opPos i c = [(i + 1 + 1 + size (.app (.c n ls) Bo) + 1 + 1 + size (.app (.app (.c m vs) T) I), a),
        (i + 1 + 1 + size (.app (.c n ls) Bo) + 1 + size (.app (.app (.app (.c m vs) T) I) a), b)]) := by
  intro c
  unfold opPos
  split
  · rename_i n ls T I a b
    by_cases h : n ≠ "Prod.casesOn" ∧ n ≠ "ite"
    · exact .inr (.inl ⟨n, ls, T, I, a, b, h, rfl, by simp [h]⟩)
    · exact .inl (by simp [h])
  · rename_i n ls Bo m vs T I a b tt
    by_cases h : (n ≠ "Prod.casesOn" ∧ n ≠ "ite") ∧ (m ≠ "Prod.casesOn" ∧ m ≠ "ite")
    · exact .inr (.inr ⟨n, ls, Bo, m, vs, T, I, a, b, tt, h.1, h.2, rfl, by simp [h]⟩)
    · exact .inl (by simp [h])
  · exact .inl rfl

section
variable (sig : String → Option (List Sh × Sh)) (kf K : Nat) (tab : Tab) (eqs : List (Expr × Expr))

/-- the per-node check, at def `d` and preorder index `i` (positions as in `N`) -/
def nok (d : Name) : Nat → List Sh → X → Bool
  | _, _, .bv _ | _, _, .c _ _ | _, _, .nat _ | _, _, .lam _ _ | _, _, .pi _ _ => true
  | i, Γ, .lt _ t v b => match xsh sig kf Γ v with
    | some sv => match xsh sig kf (sv :: Γ) b with
      | some sb => decide (t = shTy sv) && nok d (i + 1 + size t) Γ v && nok d (i + 1 + size t + size v) (sv :: Γ) b &&
          tyOk tab eqs (Γ.map trS) K (N d (i + 1 + size t) Γ v) (trS sv) &&
          tyOk tab eqs ((sv :: Γ).map trS) K (N d (i + 1 + size t + size v) (sv :: Γ) b) (trS sb) &&
          EngineLam.wfk (Γ.length + 1) (N d (i + 1 + size t + size v) (sv :: Γ) b)
      | none => false
    | none => false
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    match xsh sig kf Γ v with
    | some (.p l r) => match xsh sig kf (r :: l :: Γ) body with
      | some sb => decide (ls = [1, 0, 0] ∧ A = shTy l ∧ B = shTy r ∧ T1 = shTy l ∧ T2 = shTy r ∧
            Mo = .lam (shTy (.p l r)) (shTy sb)) &&
          nok d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v &&
          nok d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body &&
          tyOk tab eqs (Γ.map trS) K (N d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v)
            (trS (.p l r)) &&
          tyOk tab eqs ((r :: l :: Γ).map trS) K (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body) (trS sb) &&
          EngineLam.wfk (Γ.length + 2) (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body) &&
          lf (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body) &&
          tyOk tab eqs [] K (trS sb) (.sort (.succ .zero))
      | none => false
    | _ => false
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    -- the decision term `dd`: no aux defs of its own (`auxEqs` stores none); the instance `N` builds is `tr dd`
    -- up to the condition's operands
    decX tab eqs (Γ.map trS) K
        ((opPos (i + 4 + size (.app (.c "ite" ls) T)) c).flatMap fun p =>
          [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)])
        (N d (i + 4 + size (.app (.c "ite" ls) T)) Γ c)
        (N d (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd) (tr dd) &&
      nok d (i + 4 + size (.app (.c "ite" ls) T)) Γ c &&
      nok d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t &&
      nok d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f &&
      EngineLam.wfk Γ.length (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t) &&
      EngineLam.wfk Γ.length (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f)
  | i, Γ, .app f a => nok d (i + 1) Γ f && nok d (i + 1 + size f) Γ a
end

/-- δ for a list of aux defs -/
def Del (M : Model V env) (L : List (Name × Expr)) : Prop :=
  ∀ p ∈ L, (∀ φ ρ, Denotes M.cval env φ ρ (.const p.1 []) (M.cval p.1 φ)) ∧
    (∀ φ ρ, Denotes M.cval env φ ρ p.2 (M.cval p.1 φ))

theorem Del_cons {M : Model V env} {x : Name × Expr} {L : List (Name × Expr)} :
    Del M (x :: L) ↔ ((∀ φ ρ, Denotes M.cval env φ ρ (.const x.1 []) (M.cval x.1 φ)) ∧
      (∀ φ ρ, Denotes M.cval env φ ρ x.2 (M.cval x.1 φ))) ∧ Del M L := by
  simp [Del]

theorem Del_append {M : Model V env} {L1 L2 : List (Name × Expr)} : Del M (L1 ++ L2) ↔ Del M L1 ∧ Del M L2 := by
  simp only [Del, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- the δ of the aux defs reachable in `e` -/
def ADel (M : Model V env) (sig : String → Option (List Sh × Sh)) (kf : Nat) (d : Name) (i : Nat) (Γ : List Sh)
    (e : X) : Prop :=
  Del M (auxRecs sig kf d i Γ e)

/-- `nok` / `auxRecs` on an application whose head is not special: the two children's -/
theorem nok_app {sig : String → Option (List Sh × Sh)} {kf K : Nat} {tab : Tab} {eqs : List (Expr × Expr)} {d : Name}
    {i : Nat} {Γ : List Sh} {g a : X} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (hg : (ExprSpec.spine g).1 = .c n ls) :
    nok sig kf K tab eqs d i Γ (.app g a) =
      (nok sig kf K tab eqs d (i + 1) Γ g && nok sig kf K tab eqs d (i + 1 + size g) Γ a) := by
  refine nok.eq_9 sig kf K tab eqs d i Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

theorem auxRecs_app {sig : String → Option (List Sh × Sh)} {kf : Nat} {d : Name}
    {i : Nat} {Γ : List Sh} {g a : X} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn" ∧ n ≠ "ite")
    (hg : (ExprSpec.spine g).1 = .c n ls) :
    auxRecs sig kf d i Γ (.app g a) = auxRecs sig kf d (i + 1) Γ g ++ auxRecs sig kf d (i + 1 + size g) Γ a := by
  refine auxRecs.eq_4 sig kf d i Γ g a (fun ls' A B M v t t1 b hf _ => ?_) (fun ls' T c dd t hf => ?_)
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.1 hg.1.symm
  · subst hf; simp [ExprSpec.spine] at hg; exact hn.2 hg.1.symm

/-- the casesOn / ite node patterns of `N` -/
def isCasesP : X → Bool
  | .app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) _) (.lam _ (.lam _ _)) => true
  | _ => false
def isIteP : X → Bool
  | .app (.app (.app (.app (.app (.c "ite" _) _) _) _) _) _ => true
  | _ => false

/-! (app-node equation lemmas below) -/

/-! ## the theorem -/

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem ntr2 {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    {ds : Array Declaration} (acc : Stores ds env) (hthms : DeqOk ds tab eqs)
    (hprH : HeadSem M (nm "Prod") GenIte.prodHead) {cC : ConstantInfo}
    (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hlpC : cC.toConstantVal.levelParams = pcN)
    (sig : String → Option (List Sh × Sh)) (kf K : Nat) (φ : LevelParam → Nat) (d : Name) :
    ∀ (e : X) (i : Nat) (Γ : List Sh) (ρ : BVarIdx → V), nok sig kf K tab eqs d i Γ e = true → ADel M sig kf d i Γ e →
      GammaOk M φ ρ (Γ.map trS) → ∀ Y, Denotes M.cval env φ ρ (N d i Γ e) Y →
        Denotes M.cval env φ ρ (tr e) Y ∧ Denotes M.cval env φ ρ (tr e.dropHead) Y
  | .bv _, _, _, _, _, _, _, _, h => ⟨h, h⟩
  | .c _ _, _, _, _, _, _, _, _, h => ⟨h, h⟩
  | .nat _, _, _, _, _, _, _, _, h => ⟨h, h⟩
  | .lam _ _, _, _, _, _, _, _, _, h => ⟨h, h⟩
  | .pi _ _, _, _, _, _, _, _, _, h => ⟨h, h⟩
  | .lt bb t v b, i, Γ, ρ, hok, hdel, hΓ, Y, hN => by
    simp only [nok] at hok
    simp only [ADel, auxRecs] at hdel
    split at hok
    · rename_i sv hsv
      rw [hsv] at hdel
      simp only [Del_cons, Del_append] at hdel
      split at hok
      · rename_i sb hsb
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨ht, hokv⟩, hokb⟩, htv⟩, htb⟩, hwb⟩ := hok
        obtain ⟨⟨hk1, hk2⟩, hdv, hdb⟩ := hdel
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
          have dB' : Denotes M.cval env φ (push Xv' ρ) (N d _ (sv :: Γ) b) (appN (M.cval (kname d i) φ) (envList ρ Γ.length ++ [Xv'])) :=
            EngineLam.den_move (ρ := push Xv' (pushAll (envList ρ Γ.length).reverse ρ)) (ρ' := push Xv' ρ) hwb
              (fun i hi => by
                cases i with
                | zero => rfl
                | succ i =>
                  show pushAll (envList ρ Γ.length).reverse ρ i = ρ i
                  exact pushAll_envList ρ Γ.length ρ i (by simpa using hi)) dB
          have hΓv := gamma_cons hΓ (closed_trS dTV) hXv
          have tB12 := ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b _ (sv :: Γ) (push Xv' ρ) hokb hdb hΓv _ dB'
          have tB := tB12.1
          have tB2 := tB12.2
          have tV := (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d v _ Γ ρ hokv hdv hΓ _ dXv').1
          -- the original redex
          have hex : ∀ x, x ∈ˢ TV → ∃ Z, Denotes M.cval env φ (push x ρ) (tr b) Z := fun x hx => by
            obtain ⟨Z, -, dZ, -, -⟩ := sound hP hnat htab heqs (gamma_cons hΓ (closed_trS dTV) hx) (tyOk_sound htb)
            exact ⟨Z, (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b _ (sv :: Γ) (push x ρ) hokb hdb
              (gamma_cons hΓ (closed_trS dTV) hx) _ dZ).1⟩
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
          have e2 : G Xv' = appN (M.cval (kname d i) φ) (envList ρ Γ.length ++ [Xv']) :=
            Denotes_functional (hG Xv' hXv) tB
          have first : Denotes M.cval env φ ρ (.app (.lam (tr (shTy sv)) (tr b) ⟨.never⟩) (tr v))
              (appN (M.cval (kname d i) φ) (envList ρ Γ.length ++ [Xv'])) := by
            rw [← e2, ← e1]; exact .app dL tV
          refine ⟨first, ?_⟩
          show Denotes M.cval env φ ρ (tr (X.dropHead (.lt bb (shTy sv) v b))) _
          by_cases hu : b.uses 0 = true
          · rw [show X.dropHead (.lt bb (shTy sv) v b) = .lt bb (shTy sv) v b by simp [X.dropHead, hu]]
            exact first
          · rw [show X.dropHead (.lt bb (shTy sv) v b) = X.inst (.bv 0) 0 b.dropHead by simp [X.dropHead, hu]]
            exact den_drop b.dropHead 0 (push Xv' ρ) ρ _ (uses_dropHead b 0 (by simpa using hu))
              (fun j hj => absurd hj (Nat.not_lt_zero _)) (fun j _ => rfl) tB2
      · simp at hok
    · simp at hok
  | .app f a, i, Γ, ρ, hok, hdel, hΓ, Y, hN => by
    by_cases hc : ∀ (ls : List Nat) (A B a1 v t t1 b : X),
        f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) a1) v → a = .lam t (.lam t1 b) → False
    · by_cases hi : ∀ (ls : List Nat) (T c d t : X), f = .app (.app (.app (.app (.c "ite" ls) T) c) d) t → False
      · rw [nok.eq_9 _ _ _ _ _ _ _ _ _ _ hc hi] at hok
        simp only [ADel] at hdel ⊢
        rw [auxRecs.eq_4 _ _ _ _ _ _ _ hc hi, Del_append] at hdel
        rw [N.eq_9 _ _ _ _ _ hc hi] at hN
        simp only [Bool.and_eq_true] at hok
        cases hN with
        | app hF hA =>
          refine (fun r => ⟨r, r⟩) ?_
          exact .app ((ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d f _ Γ ρ hok.1 hdel.1 hΓ _ hF).1)
            ((ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d a _ Γ ρ hok.2 hdel.2 hΓ _ hA).1)
      · simp only [Classical.not_forall] at hi
        obtain ⟨ls, T, c, dx, t, hf, -⟩ := hi; subst hf
        rw [nok.eq_8] at hok
        simp only [ADel] at hdel
        rw [auxRecs.eq_3] at hdel
        simp only [Del_cons, Del_append] at hdel
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨⟨⟨⟨⟨hdec, hokc⟩, hokt⟩, hokf⟩, hwt⟩, hwf⟩ := hok
        obtain ⟨⟨ht1, ht2⟩, ⟨hf1, hf2⟩, ⟨hdc, hdt⟩, hdf⟩ := hdel
        -- the condition's operands: `ntr` on them (subterms of `c`)
        have hL : ∀ p ∈ (opPos (i + 4 + size (.app (.c "ite" ls) T)) c).flatMap (fun p =>
              [(N d p.1 Γ p.2, tr p.2), (N d p.1 Γ p.2, tr p.2.dropHead)]),
            ∀ Z, Denotes M.cval env φ ρ p.1 Z → Denotes M.cval env φ ρ p.2 Z := by
          rcases opPos_cases (i + 4 + size (.app (.c "ite" ls) T)) c with h | ⟨n, ls', T', I', a', b', hn, rfl, h⟩ |
            ⟨n, ls', Bo, m, vs, T', I', a', b', tt, hn, hm, rfl, h⟩
          · rw [h]; intro p hp; cases hp
          · rw [h]
            rw [nok_app hn (g := .app (.app (.app (.c n ls') T') I') a') rfl,
              nok_app hn (g := .app (.app (.c n ls') T') I') rfl] at hokc
            rw [auxRecs_app hn (g := .app (.app (.app (.c n ls') T') I') a') rfl,
              auxRecs_app hn (g := .app (.app (.c n ls') T') I') rfl, Del_append, Del_append] at hdc
            simp only [Bool.and_eq_true] at hokc
            intro p hp
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d a' _ Γ ρ hokc.1.2 hdc.1.2 hΓ Z hZ).1
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d a' _ Γ ρ hokc.1.2 hdc.1.2 hΓ Z hZ).2
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b' _ Γ ρ hokc.2 hdc.2 hΓ Z hZ).1
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b' _ Γ ρ hokc.2 hdc.2 hΓ Z hZ).2
          · rw [h]
            rw [nok_app hn (g := .app (.app (.c n ls') Bo) (.app (.app (.app (.app (.c m vs) T') I') a') b')) rfl,
              nok_app hn (g := .app (.c n ls') Bo) rfl,
              nok_app hm (g := .app (.app (.app (.c m vs) T') I') a') rfl,
              nok_app hm (g := .app (.app (.c m vs) T') I') rfl] at hokc
            rw [auxRecs_app hn (g := .app (.app (.c n ls') Bo) (.app (.app (.app (.app (.c m vs) T') I') a') b')) rfl,
              auxRecs_app hn (g := .app (.c n ls') Bo) rfl,
              auxRecs_app hm (g := .app (.app (.app (.c m vs) T') I') a') rfl,
              auxRecs_app hm (g := .app (.app (.c m vs) T') I') rfl, Del_append, Del_append, Del_append,
              Del_append] at hdc
            simp only [Bool.and_eq_true] at hokc
            intro p hp
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
              List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d a' _ Γ ρ hokc.1.2.1.2 hdc.1.2.1.2 hΓ Z hZ).1
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d a' _ Γ ρ hokc.1.2.1.2 hdc.1.2.1.2 hΓ Z hZ).2
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b' _ Γ ρ hokc.1.2.2 hdc.1.2.2 hΓ Z hZ).1
            · exact fun Z hZ => (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b' _ Γ ρ hokc.1.2.2 hdc.1.2.2 hΓ Z hZ).2
        rw [N.eq_8] at hN
        obtain ⟨H, zs, dH, dzs, rfl⟩ := apps_inv hN
        -- the branches through their aux defs
        have kb : ∀ (k : Name) (j : Nat) (u : X), EngineLam.wfk Γ.length (N d j Γ u) = true →
            (∀ φ ρ, Denotes M.cval env φ ρ (.const k []) (M.cval k φ)) →
            (∀ φ ρ, Denotes M.cval env φ ρ (Gen.lamV (Γ.map trS).reverse (N d j Γ u)) (M.cval k φ)) →
            ∀ Z, Denotes M.cval env φ ρ (Engine.apps (.const k []) (bvarsE Γ.length)) Z →
              Denotes M.cval env φ ρ (N d j Γ u) Z := by
          intro k j u hwu hk1 hk2 Z hZ
          obtain ⟨G, ws, dG, dws, rfl⟩ := apps_inv hZ
          obtain rfl := DenL.functional dws (den_envList (M := M) (φ := φ) ρ Γ.length)
          obtain rfl := Denotes_functional dG (hk1 φ ρ)
          have dB := app_lamV (memL_env hΓ) (hk2 φ ρ)
          have dB' := EngineLam.den_move (ρ := pushAll (envList ρ Γ.length).reverse ρ) (ρ' := ρ) hwu
            (fun i hi => pushAll_envList ρ Γ.length ρ i hi) dB
          exact dB'
        cases dzs with
        | cons dT d1 => cases d1 with
          | cons dc d2 => cases d2 with
            | cons dd d3 => cases d3 with
              | cons dt d4 => cases d4 with
                | cons df d5 =>
                  cases d5
                  have tc := (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d c _ Γ ρ hokc hdc hΓ _ dc).1
                  have td := decX_tr acc hP hnat htab heqs hthms hΓ hL hdec dd
                  have tt := (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d t _ Γ ρ hokt hdt hΓ _ (kb _ _ t hwt ht1 ht2 _ dt)).1
                  have tf := (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d a _ Γ ρ hokf hdf hΓ _ (kb _ _ a hwf hf1 hf2 _ df)).1
                  refine (fun r => ⟨r, r⟩) ?_
                  show Denotes M.cval env φ ρ (.app (.app (.app (.app (.app (tr (.c "ite" ls)) (tr T)) (tr c)) (tr dx)) (tr t)) (tr a)) _
                  exact .app (.app (.app (.app (.app dH dT) tc) td) tt) tf
    · simp only [Classical.not_forall, Classical.not_imp] at hc
      obtain ⟨ls, A, B, Mo, v, T1, T2, b, hf, ha, -⟩ := hc; subst hf ha
      rw [nok.eq_7] at hok
      simp only [ADel] at hdel
      rw [auxRecs.eq_2] at hdel
      obtain ⟨q, hq⟩ : ∃ q, q = casesBodyPos i ls A B Mo v T1 T2 := ⟨_, rfl⟩
      rw [← hq] at hok hdel
      split at hok
      · rename_i l r hv
        simp only [hv] at hdel
        split at hok
        · rename_i sb hb
          simp only [hb, Del_cons, Del_append] at hdel
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨hls, hA, hB, hT1, hT2, hMo⟩, hokv⟩, hokb⟩, htv⟩, htb⟩, hwb⟩, hlfb⟩, hSb⟩ := hok
          obtain ⟨⟨hk1, hk2⟩, hdv, hdb⟩ := hdel
          subst hls hA hB hT1 hT2 hMo
          rw [N.eq_7] at hN
          obtain ⟨F, zs, dF, dzs, rfl⟩ := apps_inv hN
          obtain ⟨xs1, xs2, rfl, d1, d2⟩ := Bridge.GenCases.DenL.split dzs
          cases d2 with
          | cons dXv dnil =>
            cases dnil
            rename_i Xv
            obtain rfl := DenL.functional d1 (den_envList (M := M) (φ := φ) ρ Γ.length)
            obtain rfl := Denotes_functional dF (hk1 φ ρ)
            obtain ⟨Xv', PV, dXv', dPV, hXv⟩ := sound hP hnat htab heqs hΓ (tyOk_sound htv)
            obtain rfl := Denotes_functional dXv' dXv
            -- the pair type's components
            have ePV : trS (.p l r) = PTe (trS l) (trS r) := rfl
            rw [ePV] at dPV
            obtain ⟨PrX, BV, dPrA, dBV, rfl⟩ : ∃ PrX BV, Denotes M.cval env φ ρ (.app (.const (nm "Prod") zz) (trS l)) PrX ∧
                Denotes M.cval env φ ρ (trS r) BV ∧ PV = app PrX BV := by
              cases dPV with | app h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
            obtain ⟨PrV', AV, dPr', dAV, rfl⟩ : ∃ P' AV, Denotes M.cval env φ ρ (.const (nm "Prod") zz) P' ∧
                Denotes M.cval env φ ρ (trS l) AV ∧ PrX = app P' AV := by
              cases dPrA with | app h1 h2 => exact ⟨_, _, h1, h2, rfl⟩
            obtain rfl := Denotes_functional dPr' (dPr hprH φ ρ)
            have dPT : ∀ ρ', Denotes M.cval env φ ρ' (PTe (trS l) (trS r)) (PAB M φ AV BV) := fun ρ' =>
              .app (.app (dPr hprH φ ρ') (closed_trS dAV ρ')) (closed_trS dBV ρ')
            -- the aux def at the pair value
            have hmem : MemL M φ ((Γ.map trS).reverse ++ [PTe (trS l) (trS r)]) (envList ρ Γ.length ++ [Xv']) :=
              MemL.append (memL_env hΓ) (.cons dPT hXv .nil)
            have dK := app_lamV hmem (hk2 φ ρ)
            rw [pushAll_app1] at dK
            -- the body at every point of A × B
            have hΓ2 : ∀ x, x ∈ˢ AV → ∀ y, y ∈ˢ BV → GammaOk M φ (push y (push x ρ)) ((r :: l :: Γ).map trS) :=
              fun x hx y hy => gamma_cons (gamma_cons hΓ (closed_trS dAV) hx) (closed_trS dBV) hy
            have hex : ∀ x, x ∈ˢ AV → ∀ y, y ∈ˢ BV → ∃ Z SZ, Denotes M.cval env φ (push y (push x ρ)) (N d q (r :: l :: Γ) b) Z ∧
                Denotes M.cval env φ (push y (push x ρ)) (trS sb) SZ ∧ Z ∈ˢ SZ :=
              fun x hx y hy => sound hP hnat htab heqs (hΓ2 x hx y hy) (tyOk_sound htb)
            obtain ⟨SV, dSV⟩ : ∃ SV, ∀ ρ', Denotes M.cval env φ ρ' (trS sb) SV := by
              obtain ⟨SV, -, d, -, -⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ)
                (fun _ _ h => by simp at h) (tyOk_sound hSb)
              exact ⟨SV, closed_trS d⟩
            classical
            let R : V → V → V := fun x y => if h : x ∈ˢ AV ∧ y ∈ˢ BV then Classical.choose (hex x h.1 y h.2) else empty
            have hR : ∀ x (hx : x ∈ˢ AV) y (hy : y ∈ˢ BV), Denotes M.cval env φ (push y (push x ρ)) (N d q (r :: l :: Γ) b) (R x y) :=
              fun x hx y hy => by
                simp only [R, hx, hy, and_self, dite_true]; exact (Classical.choose_spec (hex x hx y hy)).choose_spec.1
            have hR0 : ∀ x (hx : x ∈ˢ AV) y (hy : y ∈ˢ BV),
                Denotes M.cval env φ (push y (push x (pushAll (envList ρ Γ.length).reverse ρ))) (N d q (r :: l :: Γ) b) (R x y) :=
              fun x hx y hy => EngineLam.den_move (ρ := push y (push x ρ)) hwb (fun i hi => by
                match i with
                | 0 => rfl
                | 1 => rfl
                | k + 2 => exact (pushAll_envList ρ Γ.length ρ k (by simpa using hi)).symm) (hR x hx y hy)
            have dCB := caseBody_den hprH hfC hlpC φ (pushAll (envList ρ Γ.length).reverse ρ) (p := Xv')
              (fun ρ' => closed_trS dAV ρ') (fun ρ' => closed_trS dBV ρ') dSV hlfb R hR0
            rw [Denotes_functional dK dCB]
            -- the original term denotes the same
            have hr : regime φ (⟨.never⟩ : BinderMeta).pw = 1 := EngineLam.regime_never φ
            have dC : Denotes M.cval env φ ρ (.const (nm2 "Prod" "casesOn") pcL) (CsV M φ) := by
              have := Denotes.const (cval := M.cval) (φ := φ) (ρ := ρ) (us := pcL) hfC (by rw [hlpC]; rfl)
              rwa [hlpC] at this
            have dMo : Denotes M.cval env φ ρ (.lam (trS (.p l r)) (trS sb) ⟨.never⟩) (lamR 1 (PAB M φ AV BV) (fun _ => SV)) := by
              have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := ρ) (m := ⟨.never⟩) (F := fun _ => SV)
                (dPT ρ) (fun x _ => dSV _) (fun h0 => by rw [hr] at h0; cases h0)
              rwa [hr] at this
            have dFo : Denotes M.cval env φ ρ (.lam (trS l) (.lam (trS r) (tr b) ⟨.never⟩) ⟨.never⟩)
                (lamR 1 AV (fun x => lamR 1 BV (fun y => R x y))) := by
              have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := ρ) (m := ⟨.never⟩)
                (F := fun x => lamR 1 BV (fun y => R x y)) dAV (fun x hx => by
                  have := Denotes.lam (cval := M.cval) (env := env) (φ := φ) (ρ := push x ρ) (m := ⟨.never⟩)
                    (F := fun y => R x y) (closed_trS dBV _) (fun y hy =>
                      (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d b _ (r :: l :: Γ) (push y (push x ρ)) hokb hdb
                        (hΓ2 x hx y hy) _ (hR x hx y hy)).1) (fun h0 => by rw [hr] at h0; cases h0)
                  rwa [hr] at this) (fun h0 => by rw [hr] at h0; cases h0)
              rwa [hr] at this
            have dv := (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d v _ Γ ρ hokv hdv hΓ _ dXv').1
            refine (fun r => ⟨r, r⟩) ?_
            exact .app (.app (.app (.app (.app dC dAV) dBV) dMo) dv) dFo
        · simp at hok
      · simp at hok

/-- **the normalizer is sound for the original terms** -/
theorem ntr {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    {ds : Array Declaration} (acc : Stores ds env) (hthms : DeqOk ds tab eqs)
    (hprH : HeadSem M (nm "Prod") GenIte.prodHead) {cC : ConstantInfo}
    (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hlpC : cC.toConstantVal.levelParams = pcN)
    (sig : String → Option (List Sh × Sh)) (kf K : Nat) (φ : LevelParam → Nat) (d : Name)
    (e : X) (i : Nat) (Γ : List Sh) (ρ : BVarIdx → V) (hok : nok sig kf K tab eqs d i Γ e = true)
    (hdel : ADel M sig kf d i Γ e) (hΓ : GammaOk M φ ρ (Γ.map trS)) (Y : V)
    (h : Denotes M.cval env φ ρ (N d i Γ e) Y) : Denotes M.cval env φ ρ (tr e) Y :=
  (ntr2 hP hnat htab heqs acc hthms hprH hfC hlpC sig kf K φ d e i Γ ρ hok hdel hΓ Y h).1

end Bridge.Close
