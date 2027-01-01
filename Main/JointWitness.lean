/- **The main theorem is not empty, and its words refuse wrong answers** (planted wrong versions, as theorems).  Nothing here is a condition of another theorem.
* `wrong_out_refused`: a byte list other than the output is NOT what `m input` means, in any model.  So `MainIs` is not true of everything.
* `wrong_prelude_refused`: a prelude in which one name has two different values has no `PreludeOk`.  So that condition refuses a prelude that contradicts itself.
* `value_once`: `Expr.eval` has a value for every term, also for one without a meaning (as a rule the empty set).  No set is the value of two outputs,
  so `MainIs` cannot hold of several outputs through such a value.
* `same_out`: two models may differ, the output is the same in both. -/
import Joint

namespace Joint
open ConLeche SetTheory Bridge ExprSpec NanoMain ParSpec
open Bridge.Real.NanoDen (encL nm)
universe w

theorem wrong_out_refused (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) {model : Name → List Nat → V} (hM : IsModel V model (Consts pre o))
    {input out wrong : List UInt8} (hlen : out.length < 2 ^ 64) (h : MainIs model input out) (hne : wrong ≠ out) : ¬ MainIs model input wrong :=
  fun h' => hne (out_unique V hemit hpre hM hlen h h').symm

/-- a set, for example the one that `Expr.eval` gives to terms without a meaning, is the value of at most one output -/
theorem value_once (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) {model : Name → List Nat → V} (hM : IsModel V model (Consts pre o)) (value : V)
    {out1 out2 : List UInt8} (hlen : out1.length < 2 ^ 64) (h1 : Expr.eval model (Level.assign [] []) σ₀ ρ₀ (encL out1) = value)
    (h2 : Expr.eval model (Level.assign [] []) σ₀ ρ₀ (encL out2) = value) : out1 = out2 :=
  (Close.every_model V hemit hpre.ok hM _ _ _).2 out1 out2 hlen (h1.trans h2.symm)

/-- what the machine writes is the meaning in every model, so it is the same for all of them -/
theorem same_out (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) {input out1 out2 : List UInt8} (hlen : out1.length < 2 ^ 64)
    (h1 : ∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out1)
    (h2 : ∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out2) : out1 = out2 :=
  let ⟨_, hM⟩ := model_exists V hemit hpre
  out_unique V hemit hpre hM hlen (h1 _ hM) (h2 _ hM)

/-- a name `n` with the value `[0]` and the value `[1]`, as byte lists of Lean -/
theorem wrong_prelude_refused (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {cv : ConstantVal} {k : ReducibilityHint} (hl : cv.levelParams = [])
    (h0 : .defnInfo cv (encL [0]) k ∈ constantsOf pre.toList) (h1 : .defnInfo cv (encL [1]) k ∈ constantsOf pre.toList) : ¬ PreludeOk V pre := by
  intro hpre
  obtain ⟨model, hM⟩ := model_exists V hemit hpre
  have all : ∀ b : UInt8, .defnInfo cv (encL [b]) k ∈ constantsOf pre.toList →
      model cv.name [] = Expr.eval model (Level.assign [] []) σ₀ ρ₀ (encL [b]) := fun b h => by
    have := hM (.defnInfo cv (encL [b]) k) (by
      show _ ∈ constantsOf (pre.toList ++ Close.progDecls o)
      unfold constantsOf at h ⊢; rw [List.flatMap_append]; exact List.mem_append_left _ h)
    have := (this [] (by show _ = cv.levelParams.length; rw [hl]; rfl)).2
    dsimp only [ConstantInfo.toConstantVal, ConstantInfo.name] at this
    rwa [hl] at this
  have := (Close.every_model V hemit hpre.ok hM (Level.assign [] []) σ₀ ρ₀).2 [0] [1] (by decide) ((all 0 h0).symm.trans (all 1 h1))
  exact absurd this (by decide)

end Joint
