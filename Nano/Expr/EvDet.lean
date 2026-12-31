/- Nano/Expr/EvDet: `Ev` is deterministic (entry point step 1, EXPR.md §9), for programs whose def names are not
fragment names (`reserved`: names with a dot, `ite`, the prims), which `emitXs` checks. -/
import Nano.Expr.Correct
namespace ExprSpec

theorem spine_apps : ∀ (as : List X) (f : X), spine (apps f as) = ((spine f).1, (spine f).2 ++ as)
  | [], f => by simp [apps]
  | a :: as, f => by
    rw [show apps f (a :: as) = apps (.app f a) as from rfl, spine_apps as]
    simp [spine]

@[simp] theorem spine_c (n : String) (ls : List Nat) : spine (.c n ls) = (.c n ls, []) := rfl
@[simp] theorem spine_capps (n : String) (ls : List Nat) (as : List X) : spine (apps (.c n ls) as) = (.c n ls, as) := by
  simp [spine_apps]



theorem prim_name {n : String} {vs : List V} {r : V} (h : prim n vs = some r) : n ∈ primNames := by
  unfold prim at h; split at h <;> simp_all [primNames]

theorem binV_name {n : String} {x y z : UInt64} (h : binV n x y = some z) : n ∈ binNames := by
  unfold binV at h; split at h <;> simp_all [binNames]

theorem binNV_name {n : String} {x y z : Nat} (h : binNV n x y = some z) : n ∈ binNames := by
  unfold binNV at h; split at h <;> simp_all [binNames]

/-- the def names of `P` are not fragment names -/
def NamesOK (P : Prog) : Prop := ∀ n b, P.lookup n = some b → n ∉ fragNames

theorem not_def {P : Prog} (hP : NamesOK P) {n : String} {b : X} (hl : P.lookup n = some b) (hn : n ∈ fragNames) :
    False := hP n b hl hn

@[simp] theorem spine_bv (i : Nat) : spine (.bv i) = (.bv i, []) := rfl
@[simp] theorem spine_lt (nd : Bool) (t v b : X) : spine (.lt nd t v b) = (.lt nd t v b, []) := rfl
@[simp] theorem spine_nil (ls : List Nat) (T : X) : spine (.app (.c "List.nil" ls) T) = (.c "List.nil" ls, [T]) := rfl

theorem primNames_frag {n : String} (h : n ∈ primNames) : n ∈ fragNames := by
  simp only [fragNames, List.mem_append]; exact Or.inr h
theorem binNames_frag {n : String} (h : n ∈ binNames) : n ∈ fragNames := by
  simp only [fragNames, List.mem_append]; exact Or.inl (Or.inr h)
theorem bin_prim {n : String} (h1 : n ∈ binNames) (h2 : n ∈ primNames) : False := by
  simp only [binNames, primNames, List.mem_cons, List.mem_nil_iff, or_false] at h1 h2
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h2

theorem capps_eq {n n' : String} {ls ls' : List Nat} {as as' : List X}
    (e : apps (.c n ls) as = apps (.c n' ls') as') : n = n' ∧ ls = ls' ∧ as = as' := by
  have h := congrArg spine e; simp at h; exact ⟨h.1.1, h.1.2, h.2⟩

/-- spine-congruence of the two terms: closes constructor / name / arity mismatches -/
macro "spk" : tactic => `(tactic| (have h := congrArg spine ‹_ = _›; simp at h; done))
/-- a fragment rule against `prim` / `call`: the name is a fragment constant -/
macro "pc" : tactic => `(tactic| first
  | (have hn := (capps_eq ‹apps _ _ = apps _ _›).1; subst hn
     exact absurd (prim_name (by assumption)) (by simp [primNames]))
  | (have hn := (capps_eq ‹apps _ _ = apps _ _›).1; subst hn
     exact (not_def (by assumption) (by assumption) (by simp [fragNames, binNames, primNames])).elim))

mutual
theorem Ev_det {P : Prog} (hP : NamesOK P) : ∀ {env x y v v'}, Ev P env x v → Ev P env y v' → x = y → v = v'
  | _, _, _, _, _, .bv h1, h2, e => by
    cases h2 <;> (try spk)
    · cases e; rename_i h2; rw [h1] at h2; cases h2; rfl
  | _, _, _, _, _, .lt ha hb, h2, e => by
    cases h2 <;> (try spk)
    · cases e; rename_i ha' hb'; cases Ev_det hP ha ha' rfl; exact Ev_det hP hb hb' rfl
  | _, _, _, _, _, .litU, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    · obtain ⟨-, -, e⟩ := capps_eq e; cases e; rfl

  | _, _, _, _, _, .litN, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    · obtain ⟨-, -, e⟩ := capps_eq e; cases e; rfl
  | _, _, _, _, _, .bin hz ha hb, h2, e => by
    cases h2 <;> (try spk)
    all_goals first
      | (have hn := (capps_eq e).1; subst hn; exact (bin_prim (binV_name hz) (prim_name (by assumption))).elim)
      | (have hn := (capps_eq e).1; subst hn; exact (not_def hP (by assumption) (binNames_frag (binV_name hz))).elim)
      | (rename_i hz' ha' hb'
         obtain ⟨hn, -, e2⟩ := capps_eq e; subst hn; simp only [List.cons.injEq, and_true] at e2
         obtain ⟨-, -, -, -, rfl, rfl⟩ := e2
         cases Ev_det hP ha ha' rfl <;> cases Ev_det hP hb hb' rfl <;> rw [hz] at hz' <;> cases hz' <;> rfl)
  | _, _, _, _, _, .binN hz ha hb, h2, e => by
    cases h2 <;> (try spk)
    all_goals first
      | (have hn := (capps_eq e).1; subst hn; exact (bin_prim (binNV_name hz) (prim_name (by assumption))).elim)
      | (have hn := (capps_eq e).1; subst hn; exact (not_def hP (by assumption) (binNames_frag (binNV_name hz))).elim)
      | (rename_i hz' ha' hb'
         obtain ⟨hn, -, e2⟩ := capps_eq e; subst hn; simp only [List.cons.injEq, and_true] at e2
         obtain ⟨-, -, -, -, rfl, rfl⟩ := e2
         cases Ev_det hP ha ha' rfl <;> cases Ev_det hP hb hb' rfl <;> rw [hz] at hz' <;> cases hz' <;> rfl)
  | _, _, _, _, _, .iteT hc ht, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    all_goals first
      | (rename_i hc' ht'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
         obtain ⟨-, rfl, -, rfl, -⟩ := e2
         exact Ev_det hP ht ht' rfl)
      | (rename_i hc' ht'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
         obtain ⟨-, rfl, -, -, -⟩ := e2
         cases EvB_det hP hc hc' rfl)
  | _, _, _, _, _, .iteF hc ht, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    all_goals first
      | (rename_i hc' ht'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
         obtain ⟨-, rfl, -, -, rfl⟩ := e2
         exact Ev_det hP ht ht' rfl)
      | (rename_i hc' ht'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
         obtain ⟨-, rfl, -, -, -⟩ := e2
         cases EvB_det hP hc hc' rfl)
  | _, _, _, _, _, .mk ha hb, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    rename_i ha' hb'
    obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
    obtain ⟨-, -, rfl, rfl⟩ := e2
    rw [Ev_det hP ha ha' rfl, Ev_det hP hb hb' rfl]
  | _, _, _, _, _, .cases hv hb, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    rename_i hv' hb'
    obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
    obtain ⟨-, -, -, rfl, -, -, rfl⟩ := e2
    have h := Ev_det hP hv hv' rfl; simp only [V.p.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact Ev_det hP hb hb' rfl
  | _, _, _, _, _, .natZ hd hz, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    all_goals first
      | (rename_i hd' hz'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
         obtain ⟨-, rfl, rfl, -⟩ := e2
         exact Ev_det hP hz hz' rfl)
      | (rename_i hd' hz'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
         obtain ⟨-, rfl, -, -⟩ := e2
         cases Ev_det hP hd hd' rfl)
  | _, _, _, _, _, .natS hd hs, h2, e => by
    cases h2 <;> (try spk) <;> (try pc)
    all_goals first
      | (rename_i hd' hs'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
         obtain ⟨-, rfl, -, -, rfl⟩ := e2
         have h := Ev_det hP hd hd' rfl; simp only [V.n.injEq, Nat.add_right_cancel_iff] at h; subst h
         exact Ev_det hP hs hs' rfl)
      | (rename_i hd' hz'
         obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true, X.lam.injEq] at e2
         obtain ⟨-, rfl, -, -⟩ := e2
         cases Ev_det hP hd hd' rfl)
  | _, _, _, _, _, .nil, h2, e => by
    cases h2 <;> (try spk)
    all_goals first
      | rfl
      | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
         exact absurd (prim_name (by assumption)) (by simp [primNames]))
      | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
         exact (not_def hP (by assumption) (by simp [fragNames, binNames, primNames])).elim)
  | _, _, _, _, _, .prim hs hp, h2, e => by
    cases h2 <;> (try spk)
    all_goals first
      | (rename_i hs' hp'
         obtain ⟨hn, -, rfl⟩ := capps_eq e; subst hn
         cases EvL_det hP hs hs' rfl; rw [hp] at hp'; cases hp'; rfl)
      | (have hn := (capps_eq e).1; subst hn
         exact (not_def hP (by assumption) (primNames_frag (prim_name hp))).elim)
      | (have hn := (capps_eq e).1; subst hn
         exact (bin_prim (by first | exact binV_name (by assumption) | exact binNV_name (by assumption)) (prim_name hp)).elim)
      | (have hn := (capps_eq e).1; subst hn; exact absurd (prim_name hp) (by simp [primNames]))
      | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
         exact absurd (prim_name hp) (by simp [primNames]))
  | _, _, _, _, _, .call hs hl hst hb, h2, e => by
    cases h2 <;> (try spk)
    case call hl' hst' hs' hb' =>
      obtain ⟨hn, -, rfl⟩ := capps_eq e; subst hn
      cases EvL_det hP hs hs' rfl; rw [hl] at hl'; cases hl'; rw [hst] at hst'; cases hst'
      exact Ev_det hP hb hb' rfl
    all_goals first
      | (have hn := (capps_eq e).1; subst hn
         exact (not_def hP hl (primNames_frag (prim_name (by assumption)))).elim)
      | (have hn := (capps_eq e).1; subst hn
         exact (not_def hP hl (binNames_frag (by first | exact binV_name (by assumption) | exact binNV_name (by assumption)))).elim)
      | (have hn := (capps_eq e).1; subst hn
         exact (not_def hP hl (by simp [fragNames, binNames, primNames])).elim)
      | (have h := congrArg spine e; simp at h; obtain ⟨⟨hn, -⟩, -⟩ := h; subst hn
         exact (not_def hP hl (by simp [fragNames, binNames, primNames])).elim)
theorem EvB_det {P : Prog} (hP : NamesOK P) : ∀ {env x y v v'}, EvB P env x v → EvB P env y v' → x = y → v = v'
  | _, _, _, _, _, .eq ha hb, h2, e => by
    cases h2 <;> (try spk)
    all_goals
      rename_i ha' hb'
      obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
      obtain ⟨-, e3, -⟩ := e2
      obtain ⟨-, -, e4⟩ := capps_eq e3; simp only [List.cons.injEq, and_true] at e4
      obtain ⟨-, -, rfl, rfl⟩ := e4
    · cases Ev_det hP ha ha' rfl; cases Ev_det hP hb hb' rfl; rfl
    · cases Ev_det hP ha ha' rfl
  | _, _, _, _, _, .lt ha hb, h2, e => by
    cases h2 <;> (try spk)
    all_goals
      rename_i ha' hb'
      obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
      obtain ⟨-, -, rfl, rfl⟩ := e2
    · cases Ev_det hP ha ha' rfl; cases Ev_det hP hb hb' rfl; rfl
    · cases Ev_det hP ha ha' rfl
  | _, _, _, _, _, .eqN ha hb, h2, e => by
    cases h2 <;> (try spk)
    all_goals
      rename_i ha' hb'
      obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
      obtain ⟨-, e3, -⟩ := e2
      obtain ⟨-, -, e4⟩ := capps_eq e3; simp only [List.cons.injEq, and_true] at e4
      obtain ⟨-, -, rfl, rfl⟩ := e4
    · cases Ev_det hP ha ha' rfl
    · cases Ev_det hP ha ha' rfl; cases Ev_det hP hb hb' rfl; rfl
  | _, _, _, _, _, .ltN ha hb, h2, e => by
    cases h2 <;> (try spk)
    all_goals
      rename_i ha' hb'
      obtain ⟨-, -, e2⟩ := capps_eq e; simp only [List.cons.injEq, and_true] at e2
      obtain ⟨-, -, rfl, rfl⟩ := e2
    · cases Ev_det hP ha ha' rfl
    · cases Ev_det hP ha ha' rfl; cases Ev_det hP hb hb' rfl; rfl
theorem EvL_det {P : Prog} (hP : NamesOK P) : ∀ {env xs ys vs vs'}, EvL P env xs vs → EvL P env ys vs' → xs = ys → vs = vs'
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .cons ha has, .cons hb hbs, e => by
    cases e; rw [Ev_det hP ha hb rfl, EvL_det hP has hbs rfl]
  | _, _, _, _, _, .nil, .cons _ _, e => by cases e
  | _, _, _, _, _, .cons _ _, .nil, e => by cases e
end

end ExprSpec
