import ConLeche.Semantics.IsModelBasis
/-! TRIAL for the plan: the three basic steps of nano's bridge on con-leche's current meaning -/
namespace NewBridge
open ConLeche SetTheory ConLeche.SetModel
universe w
variable {V : Type w} [SetTheory V] {M : Name → List Nat → V} {φ : LevelParam → Nat} {σ : Nat → V}

/-- the constant `n` does not occur (a literal reads some names of the prelude, so none may be `n`) -/
def avoids (n : Name) : Expr → Bool
  | .const m _ => m != n
  | .app f a => avoids n f && avoids n a
  | .lam t b | .forallE t b => avoids n t && avoids n b
  | .letE t v b => avoids n t && avoids n v && avoids n b
  | .proj _ _ e => avoids n e
  | .lit (.natVal _) => natZeroName != n && natSuccName != n
  | .lit _ => false
  | .bvar _ | .fvar .. | .sort _ => true
noncomputable def upd (M : Name → List Nat → V) (n : Name) (X : List Nat → V) : Name → List Nat → V := fun m => if m = n then X else M m
theorem upd_ne {n m : Name} {X : List Nat → V} (h : m ≠ n) : upd M n X m = M m := ite_eq_right h

theorem eval_upd {n : Name} {X : List Nat → V} : ∀ {e : Expr} (ρ : BVarIdx → V), avoids n e = true →
    Expr.eval (upd M n X) φ σ ρ e = Expr.eval M φ σ ρ e := by
  intro e
  induction e with
  | bvar | fvar | sort => intros; rfl
  | const m us => intro ρ h; simp [avoids] at h; simp [Expr.eval, upd_ne h]
  | lit l =>
    intro ρ h
    cases l with
    | natVal k => simp [avoids] at h; simp only [Expr.eval]; induction k <;> simp_all [natLitVal, upd_ne]
    | _ => simp [avoids] at h
  | app f a hf ha => intro ρ h; simp [avoids] at h; simp [Expr.eval, hf ρ h.1, ha ρ h.2]
  | lam t b ht hb | forallE t b ht hb => intro ρ h; simp [avoids] at h; simp only [Expr.eval, ht ρ h.1]; congr 1; funext x; exact hb _ h.2
  | letE t v b _ hv hb => intro ρ h; simp [avoids] at h; simp only [Expr.eval, hv ρ h.1.2]; exact hb _ h.2
  | proj s i e h => intro ρ h'; simp only [Expr.eval, h ρ h']

/-- `c`'s own terms do not mention `n`, and `c` is not `n`: a Bool, to be computed on the prelude -/
def constAvoids (n : Name) (c : ConstantInfo) : Bool := c.name != n && avoids n c.toConstantVal.type && match c with
  | .defnInfo _ e _ => avoids n e
  | .recInfo cv mI rP _ rules => (List.range rules.length).all fun i => match rules[i]? with
    | some rl => match iotaEqOf cv mI rP i rl with
      | some q => q.binders.all (avoids n) && avoids n q.lhs && avoids n q.rhs
      | none => true
    | none => true
  | _ => true

theorem binders_upd {n : Name} {X : List Nat → V} : ∀ {ds : List Expr} {ρ : BVarIdx → V} {P Q : (BVarIdx → V) → Prop},
    ds.all (avoids n) = true → (∀ ρ, P ρ → Q ρ) → ForallBinders V M φ ds ρ P → ForallBinders V (upd M n X) φ ds ρ Q
  | [], _, _, _, _, h, hp => h _ hp
  | d :: ds, ρ, _, _, ha, h, hp => fun x hx => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [eval_upd ρ ha.1] at hx; exact binders_upd ha.2 h (hp x hx)

/-- **an old constant keeps its clause** when a constant that it does not mention gets a value -/
theorem modelOf_upd {n : Name} {X : List Nat → V} {c : ConstantInfo} (hc : constAvoids n c = true) (h : ModelOf M c) : ModelOf (upd M n X) c := by
  intro vals hl
  have h := h vals hl
  unfold constAvoids at hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
  obtain ⟨⟨hn, ht⟩, hr⟩ := hc
  refine ⟨by rw [upd_ne hn, eval_upd _ ht]; exact h.1, ?_⟩
  cases c with
  | defnInfo cv e hint => simp only at hr h ⊢; rw [upd_ne hn, eval_upd _ hr]; exact h.2
  | recInfo cv mI rP k rules =>
    simp only at hr h ⊢
    intro i rl hi q hq
    have hlt : i < rules.length := (List.getElem?_eq_some_iff.mp hi).1
    have := List.all_eq_true.mp hr i (List.mem_range.mpr hlt)
    rw [hi] at this; simp only [hq, Bool.and_eq_true] at this
    exact binders_upd this.1.1 (fun ρ e => by rw [eval_upd _ this.1.2, eval_upd _ this.2]; exact e) (h.2 i rl hi q hq)
  | _ => trivial

/-- **Adding a definition**: the program's def `n : T := e` gets the set that `e` denotes; the only obligation is that this set is a member of `T`'s -/
theorem IsModel.addDef {C : ConstantInfo → Prop} (h : IsModel V M C) {n : Name} {T e : Expr} {hint : ReducibilityHint}
    (hC : ∀ c, C c → constAvoids n c = true) (hT : avoids n T = true) (he : avoids n e = true)
    (hm : Expr.eval M (Level.assign [] []) σ₀ ρ₀ e ∈ˢ Expr.eval M (Level.assign [] []) σ₀ ρ₀ T) :
    ∃ M' : Name → List Nat → V, (∀ m, m ≠ n → M' m = M m) ∧ IsModel V M' (fun c => c = .defnInfo ⟨n, [], T⟩ e hint ∨ C c) := by
  refine ⟨upd M n fun _ => Expr.eval M (Level.assign [] []) σ₀ ρ₀ e, fun m hm => upd_ne hm, ?_⟩
  rintro c (rfl | hc)
  · intro vals hl
    obtain rfl : vals = [] := List.length_eq_zero_iff.mp hl
    simp only [ConstantInfo.name, ConstantInfo.toConstantVal, eval_upd _ hT, eval_upd _ he]
    exact ⟨by simpa [upd] using hm, by simp [upd]⟩
  · exact modelOf_upd (hC c hc) (h c hc)

/-- a prelude theorem `n : ∀ x : T, @Eq.{1} S a b` in ANY model: the two sides denote the same set -/
theorem transfer {C : ConstantInfo → Prop} (h : IsModel V M C) (hE : DeclaresEq C) {n : Name} {T S a b : Expr} {x : V}
    (hc : HasConstant C n [] (.forallE T (eqApp (.succ .zero) S a b))) (hx : x ∈ˢ Expr.eval M (Level.assign [] []) σ₀ ρ₀ T)
    (hS : Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) S ∈ˢ (univ 1 : V))
    (ha : Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) a ∈ˢ Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) S)
    (hb : Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) b ∈ˢ Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) S) :
    Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) a = Expr.eval M (Level.assign [] []) σ₀ (push x ρ₀) b := by
  have hm := h.mem_of_hasRecord hc [] rfl
  have := app_mem_piV (B := fun x => Expr.eval M _ σ₀ (push x ρ₀) (eqApp (.succ .zero) S a b)) hm hx
  simp only [eqApp, Expr.eval, List.map_cons, List.map_nil, Level.eval] at this
  rw [h.eq_eqv hE hS ha hb] at this; exact eq_of_mem_eqv this

/-- β: nano's `let` as a redex is the body at the value -/
theorem beta {T b e : Expr} {ρ : BVarIdx → V} (h : Expr.eval M φ σ ρ e ∈ˢ Expr.eval M φ σ ρ T) :
    Expr.eval M φ σ ρ (.app (.lam T b) e) = Expr.eval M φ σ (push (Expr.eval M φ σ ρ e) ρ) b := app_lamV h
end NewBridge
#print axioms NewBridge.IsModel.addDef
#print axioms NewBridge.transfer
