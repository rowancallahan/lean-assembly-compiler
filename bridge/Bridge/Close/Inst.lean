/- Bridge.Close.Inst (CLOSE-B): using a stored theorem whose binder domains are function types.

con-leche stores a theorem's statement with its own binder data (`AnnotOf`: equal up to `resetMeta`). Our values
for a function-typed binder are graphs (`lamR 1`), so they lie in the domain only if that domain's binders are
in regime 1. The regime is read off con-leche's own `Denotes.pi` rule: a `∀` whose body has two different members
at one domain point is not a proposition (`regime_of_two`).

* `rm_piD_inv`: a term whose `resetMeta` is a `.never` telescope is a telescope with the same shape.
* `regime_of_two`, `graph_ne`: the regime tools.
* `den_rm1`: a domain with every binder in regime 1 denotes what its `resetMeta` does (`den_reset`). -/
import Bridge.Close.PreludeX
import Bridge.Real.EngineLam

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2

universe w
variable {V : Type w} [SetTheory V]

/-- pointwise `resetMeta` agreement of two lists -/
inductive RmL : List Expr → List Expr → Prop
  | nil : RmL [] []
  | cons {T' T : Expr} {Ts' Ts : List Expr} : T'.resetMeta = T → RmL Ts' Ts → RmL (T' :: Ts') (T :: Ts)

/-- **`resetMeta` inversion along a telescope** -/
theorem rm_piD_inv : ∀ (Ts : List Expr) {b e : Expr}, e.resetMeta = Bridge.Real.piD Ts b →
    ∃ (Ts' : List Expr) (ms : List BinderMeta) (b' : Expr), RmL Ts' Ts ∧
      ms.length = Ts.length ∧ b'.resetMeta = b ∧ e = piN (Ts'.zip ms) b'
  | [], b, e, h => ⟨[], [], e, .nil, rfl, h, rfl⟩
  | T :: Ts, b, e, h => by
    cases e <;> simp only [Expr.resetMeta, Bridge.Real.piD, reduceCtorEq] at h
    case forallE T' B' m' =>
      obtain ⟨h1, h2, -⟩ := Expr.forallE.inj h
      obtain ⟨Ts', ms, b', hF, hl, hb, rfl⟩ := rm_piD_inv Ts h2
      exact ⟨T' :: Ts', m' :: ms, b', .cons h1 hF, by simp [hl], hb, rfl⟩

/-- **a `∀` with two different members of its body at one domain point is not a proposition** -/
theorem regime_of_two {cval : Name → (LevelParam → Nat) → V} {env : Env} {φ : LevelParam → Nat}
    {ρ : BVarIdx → V} {t b : Expr} {m : BinderMeta} {P A x Bx y₁ y₂ : V}
    (h : Denotes cval env φ ρ (.forallE t b m) P) (hA : Denotes cval env φ ρ t A) (hx : x ∈ˢ A)
    (hB : Denotes cval env φ (push x ρ) b Bx) (h₁ : y₁ ∈ˢ Bx) (h₂ : y₂ ∈ˢ Bx) (hne : y₁ ≠ y₂) :
    regime φ m.pw ≠ 0 := by
  obtain ⟨A', B, hA', hB', hP, -⟩ := Bridge.pi_inv h
  obtain rfl := Denotes_functional hA hA'
  intro h0
  have hu := hP h0 x hx
  rw [Denotes_functional hB (hB' x hx)] at h₁ h₂
  exact hne (subsingleton_of_mem_univZero (by rw [← univ_zero]; exact hu) h₁ h₂)

/-- two graphs that differ at a domain point differ -/
theorem graph_ne {A a : V} {F G : V → V} (ha : a ∈ˢ A) (h : F a ≠ G a) : lamR 1 A F ≠ lamR 1 A G := by
  intro e
  apply h
  rw [← app_lamR_pos (F := F) Nat.one_ne_zero ha, e, app_lamR_pos Nat.one_ne_zero ha]

theorem empty_ne_unit : (empty : V) ≠ unitSet := fun h => unitSet_ne_empty h.symm

/-- `regime` is `0` or `1` -/
theorem regime_one {φ : LevelParam → Nat} {pw : PropWhen} (h : regime φ pw ≠ 0) : regime φ pw = 1 := by
  unfold regime at h ⊢; split <;> simp_all

end Bridge.Close
