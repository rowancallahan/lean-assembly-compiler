import Bridge.Gen.PreThmsOk
import Bridge.GenNames

namespace Bridge.Gen.InferN
open ConLeche Bridge Bridge.Real Bridge.Real.Engine Bridge.Gen

/-- the constant names occurring in an engine `Expr` -/
def consts : Expr → List Name
  | .const n _ => [n]
  | .app f a => consts f ++ consts a
  | .lam t b _ => consts t ++ consts b
  | .forallE t b _ => consts t ++ consts b
  | .letE t v b => consts t ++ consts v ++ consts b
  | .proj _ _ e => consts e
  | .fvar _ t => consts t
  | _ => []

theorem spine_consts : ∀ (e : Expr) (n : Name),
    (n ∈ consts (Engine.spine e).1 ∨ ∃ a ∈ (Engine.spine e).2, n ∈ consts a) → n ∈ consts e
  | .app f a, n, h => by
    simp only [Engine.spine, List.mem_append, List.mem_singleton] at h
    simp only [consts, List.mem_append]
    rcases h with h | ⟨b, hb | hb, hn⟩
    · exact .inl (spine_consts f n (.inl h))
    · exact .inl (spine_consts f n (.inr ⟨b, hb, hn⟩))
    · subst hb; exact .inr hn
  | .bvar _, n, h | .sort _, n, h | .const _ _, n, h | .lit _, n, h
  | .lam _ _ _, n, h | .forallE _ _ _, n, h | .letE _ _ _, n, h | .proj _ _ _, n, h | .fvar _ _, n, h => by
    simpa [Engine.spine] using h

section
variable {tab tab' : Tab} {eqs : List (Expr × Expr)} {Γ : List Expr}

mutual
theorem infer_tab_local :
    ∀ (k : Nat) (e T : Expr), infer tab eqs Γ k e = some T → (∀ n ∈ consts e, tab' n = tab n) →
      infer tab' eqs Γ k e = some T
  | 0, _, _, h, _ => by simp [infer] at h
  | k + 1, e, T, h, hl => by
    unfold infer at h ⊢
    split at h
    · exact h
    · exact h
    · exact h
    · rename_i hb hs hl'
      split at h
      · rename_i n us as hsp
        split at h
        · rename_i hd htn
          split at h
          · rename_i hc
            have hn : tab' n = tab n := hl n (spine_consts e n (.inl (by rw [hsp]; simp [consts])))
            rw [hn, htn]; dsimp only
            have has : ∀ a ∈ as, ∀ m ∈ consts a, tab' m = tab m := fun a ha m hm =>
              hl m (spine_consts e m (.inr ⟨a, by rw [hsp]; exact ha, hm⟩))
            have hc' : us.length = hd.ps.length ∧ chkArgs tab' eqs Γ k hd.ps us hd.Ts as [] = true :=
              And.intro hc.1 (chkArgs_tab_local k _ _ _ _ _ hc.2 has)
            simp only [hc']; exact h
          · cases h
        · cases h
      · cases h
theorem chkArgs_tab_local :
    ∀ (k : Nat) (ps : List Name) (us : List Level) (Ts as done : List Expr),
    chkArgs tab eqs Γ k ps us Ts as done = true → (∀ a ∈ as, ∀ n ∈ consts a, tab' n = tab n) →
      chkArgs tab' eqs Γ k ps us Ts as done = true
  | 0, _, _, _, _, _, h, _ => by simp [chkArgs] at h
  | _ + 1, _, _, [], [], _, _, _ => by simp [chkArgs]
  | k + 1, ps, us, T :: Ts, a :: as, done, h, hl => by
    simp only [chkArgs, Bool.and_eq_true] at h ⊢
    refine ⟨?_, chkArgs_tab_local k ps us Ts as (a :: done) h.2 (fun b hb => hl b (List.mem_cons_of_mem _ hb))⟩
    have h1 := h.1
    split at h1
    · rename_i Ta hTa
      rw [infer_tab_local k a Ta hTa (hl a (List.mem_cons_self ..))]; exact h1
    · cases h1
  | _ + 1, _, _, [], _ :: _, _, h, _ | _ + 1, _, _, _ :: _, [], _, h, _ => by simp [chkArgs] at h
end

theorem inf_tab_local {e T : Expr} (h : Inf tab eqs Γ e T) (hl : ∀ n ∈ consts e, tab' n = tab n) :
    Inf tab' eqs Γ e T := by
  obtain ⟨K0, hK⟩ := h
  exact ⟨K0, fun K hK' => infer_tab_local K e T (hK K hK') hl⟩

theorem tyOk_tab_local {k : Nat} {e S : Expr} (h : tyOk tab eqs Γ k e S = true)
    (hl : ∀ n ∈ consts e, tab' n = tab n) : tyOk tab' eqs Γ k e S = true := by
  unfold tyOk at h ⊢
  split at h
  · rename_i T hT; rw [infer_tab_local k _ _ hT hl]; exact h
  · cases h

theorem thmOk_tab_local {t : Thm} {k : Nat} (h : t.ok tab eqs k = true)
    (hl : ∀ n ∈ consts t.S ++ consts t.lhs ++ consts t.rhs, tab' n = tab n) : t.ok tab' eqs k = true := by
  simp only [Thm.ok, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  refine ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, tyOk_tab_local e ?_⟩, tyOk_tab_local f ?_⟩, tyOk_tab_local g ?_⟩
  · intro n hn; exact hl n (by simp [hn])
  · intro n hn; exact hl n (by simp [hn])
  · intro n hn; exact hl n (by simp [hn])

end

/-! ## the constants of a normal form -/
section norm
open ExprSpec ParSpec Bridge.GenNorm
open Bridge.Real.NanoDen (nm2)

/-- the `.c` constants (name, levels) of an `X` term -/
def cOf : X → List (String × List Nat)
  | .c n ls => [(n, ls)]
  | .app f a => cOf f ++ cOf a
  | .lam t b => cOf t ++ cOf b
  | .pi t b => cOf t ++ cOf b
  | .lt _ t v b => cOf t ++ cOf v ++ cOf b
  | _ => []

/-- the constants `decOf` can introduce -/
def decOfNames : List Name := [nm2 "deq" "u64", nm2 "deq" "nat"]

theorem consts_tr : ∀ (x : X) (n : Name), n ∈ consts (tr x) → ∃ m ls, (m, ls) ∈ cOf x ∧ n = trName m
  | .bv _, n, h => by simp [tr, consts] at h
  | .nat _, n, h => by simp [tr, consts] at h
  | .c m ls, n, h => by simp [tr, consts] at h; exact ⟨m, ls, by simp [cOf], h⟩
  | .app f a, n, h => by
    simp only [tr, consts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr f n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr a n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
  | .lam f a, n, h => by
    simp only [tr, consts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr f n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr a n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
  | .pi f a, n, h => by
    simp only [tr, consts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr f n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr a n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
  | .lt _ t v b, n, h => by
    simp only [tr, consts, List.mem_append] at h
    rcases h with (h | h) | h
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr t n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr b n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr v n h; exact ⟨m, ls, by simp [cOf, h1], h2⟩

theorem consts_apps : ∀ (l : List Expr) (f : Expr), consts (Engine.apps f l) = consts f ++ l.flatMap consts
  | [], f => by simp [Engine.apps]
  | b :: l, f => by
    show consts (Engine.apps (.app f b) l) = _
    rw [consts_apps l]; simp [consts, List.append_assoc]

theorem consts_bvarsE : ∀ n, (bvarsE n).flatMap consts = []
  | 0 => rfl
  | n + 1 => by simp [bvarsE, consts, consts_bvarsE n]

theorem consts_decOf (nc nd : Expr) :
    ∀ n ∈ consts (decOf nc nd), n ∈ consts nc ∨ n ∈ consts nd ∨ n ∈ decOfNames := by
  intro n hn
  unfold decOf at hn
  split at hn
  · simp only [consts, List.mem_append] at hn ⊢
    rcases hn with (h | h) | h <;> simp [h]
  · rename_i T
    simp only [consts, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
    rcases hn with (h | h) | h
    · right; right; unfold decOfNames; simp only [List.mem_cons, List.not_mem_nil, or_false]
      split at h
      · simp [h]
      · simp [h]
    · simp [h]
    · simp [h]
  · exact .inr (.inl hn)

/-- the disjunction of `consts_N` -/
def PN (d : Name) (i : Nat) (x : X) (n : Name) : Prop :=
  (∃ m ls, (m, ls) ∈ cOf x ∧ n = trName m) ∨ n = trName "ite" ∨ (∃ j, i ≤ j ∧ j < i + size x ∧ IsAt d j n) ∨
    n ∈ decOfNames

theorem PN.lift {d : Name} {i i' : Nat} {x y : X} {n : Name} (h : PN d i' y n) (h1 : i ≤ i')
    (h2 : i' + size y ≤ i + size x) (h3 : ∀ p, p ∈ cOf y → p ∈ cOf x) : PN d i x n := by
  rcases h with ⟨m, ls, hm, rfl⟩ | h | ⟨j, hj1, hj2, hj3⟩ | h
  · exact .inl ⟨m, ls, h3 _ hm, rfl⟩
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨j, by omega, by omega, hj3⟩))
  · exact .inr (.inr (.inr h))

theorem N_app (d : Name) (i : Nat) (Γ : List Sh) (f a : X) :
    N d i Γ (.app f a) = .app (N d (i + 1) Γ f) (N d (i + 1 + size f) Γ a) ∨
    (∃ ls A B Mo v t1 t2 b, f = .app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v ∧ a = .lam t1 (.lam t2 b)) ∨
    (∃ ls T c dd t, f = .app (.app (.app (.app (.c "ite" ls) T) c) dd) t) := by
  rw [N.eq_def]
  split
  all_goals first
    | (exfalso; contradiction)
    | (right; left; rename_i heq; injection heq with h1 h2; exact ⟨_, _, _, _, _, _, _, _, h1, h2⟩)
    | (right; right; rename_i heq; injection heq with h1 h2; exact ⟨_, _, _, _, _, h1⟩)
    | (left; rename_i heq; injection heq with h1 h2; subst h1 h2; rfl)

theorem consts_N_aux (d : Name) : ∀ (m : Nat) (i : Nat) (Γ : List Sh) (x : X), size x < m → ∀ n ∈ consts (N d i Γ x),
    (∃ m ls, (m, ls) ∈ cOf x ∧ n = trName m) ∨ n = trName "ite" ∨ (∃ j, i ≤ j ∧ j < i + size x ∧ IsAt d j n) ∨
      n ∈ decOfNames := by
  intro m
  induction m with
  | zero => intro i Γ x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ m ih =>
  intro i Γ x hx n h
  match x with
  | .bv _ => simp [N, consts] at h
  | .nat _ => simp [N, consts] at h
  | .c m ls => simp [N, consts] at h; exact .inl ⟨m, ls, by simp [cOf], h⟩
  | .lam t b =>
    simp only [N, consts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr t n h; exact .inl ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr b n h; exact .inl ⟨m, ls, by simp [cOf, h1], h2⟩
  | .pi t b =>
    simp only [N, consts, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr t n h; exact .inl ⟨m, ls, by simp [cOf, h1], h2⟩
    · obtain ⟨m, ls, h1, h2⟩ := consts_tr b n h; exact .inl ⟨m, ls, by simp [cOf, h1], h2⟩
  | .lt nd t v b =>
    simp only [N, consts_apps, consts, List.mem_append, List.flatMap_append, consts_bvarsE,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton, List.not_mem_nil, false_or] at h
    rcases h with h | h
    · exact .inr (.inr (.inl ⟨i, Nat.le_refl _, by simp only [size]; omega, .inl h⟩))
    · have := ih (i + 1 + size t) Γ v (by simp only [size] at hx; omega) n h
      refine PN.lift this (by omega) (by simp only [size]; omega) ?_
      intro p hp; simp [cOf, hp]
  | .app f a =>
    rcases N_app d i Γ f a with hx' | ⟨ls, A, B, Mo, v, t1, t2, b, rfl, rfl⟩ | ⟨ls, T, c, dd, t, rfl⟩
    · rw [hx'] at h
      simp only [consts, List.mem_append] at h
      rcases h with h | h
      · exact PN.lift (ih _ Γ f (by simp only [size] at hx; omega) n h) (by omega) (by simp only [size]; omega)
          (by intro p hp; simp [cOf, hp])
      · exact PN.lift (ih _ Γ a (by simp only [size] at hx; omega) n h) (by omega) (by simp only [size]; omega)
          (by intro p hp; simp [cOf, hp])
    · simp only [N, consts_apps, consts, List.mem_append, List.flatMap_append, consts_bvarsE,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton, List.not_mem_nil, false_or] at h
      rcases h with h | h
      · exact .inr (.inr (.inl ⟨i, Nat.le_refl _, by simp only [size]; omega, .inl h⟩))
      · refine PN.lift (ih _ Γ v (by simp only [size] at hx; omega) n h) (by omega) (by simp only [size]; omega) ?_
        intro p hp; simp [cOf, hp]
    · simp only [N, consts_apps, consts, List.mem_append, consts_bvarsE,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_singleton] at h
      have hc : ∀ p, p ∈ cOf c → p ∈ cOf ((((((X.c "ite" ls).app T).app c).app dd).app t).app a) := by
        intro p hp; simp [cOf, hp]
      have hd : ∀ p, p ∈ cOf dd → p ∈ cOf ((((((X.c "ite" ls).app T).app c).app dd).app t).app a) := by
        intro p hp; simp [cOf, hp]
      rcases h with h | h | h | h | h | h
      · exact .inr (.inl h)
      · obtain ⟨m, ls', h1, h2⟩ := consts_tr T n h; exact .inl ⟨m, ls', by simp [cOf, h1], h2⟩
      · exact PN.lift (ih _ Γ c (by simp only [size] at hx; omega) n h) (by omega) (by simp only [size]; omega) hc
      · rcases consts_decOf _ _ n h with h | h | h
        · exact PN.lift (ih _ Γ c (by simp only [size] at hx; omega) n h) (by omega) (by simp only [size]; omega) hc
        · exact PN.lift (ih _ Γ dd (by simp only [size] at hx; omega) n h) (by omega) (by simp only [size]; omega) hd
        · exact .inr (.inr (.inr h))
      · exact .inr (.inr (.inl ⟨i, Nat.le_refl _, by simp only [size]; omega, .inr (.inl h)⟩))
      · exact .inr (.inr (.inl ⟨i, Nat.le_refl _, by simp only [size]; omega, .inr (.inr h)⟩))

theorem consts_N (d : Name) (i : Nat) (Γ : List Sh) (x : X) : ∀ n ∈ consts (N d i Γ x),
    (∃ m ls, (m, ls) ∈ cOf x ∧ n = trName m) ∨ n = trName "ite" ∨ (∃ j, i ≤ j ∧ j < i + size x ∧ IsAt d j n) ∨
      n ∈ decOfNames :=
  consts_N_aux d (size x + 1) i Γ x (Nat.lt_succ_self _)

end norm

end Bridge.Gen.InferN
