/- Bridge.Close.DeqHead (CLOSE-B): the head of `instDecidableEqBool` at its UNFOLDED type.

The prelude stores `instDecidableEqBool : DecidableEq.{1} Bool`. `DeqOk`'s typings apply it to two arguments, so
they need the head `⟨[], [Bool, Bool], Decidable (#1 = #0)⟩`. The Model has no δ; the stored theorem
`deceq_bool : DecidableEq Bool = ∀ a b : Bool, Decidable (a = b)` of `Close.preludeX` supplies the unfolding:
`Model.eq_equality` on it makes the two types denote the same set, and `Model.mem` puts the instance in it.

`ideq_headSem`: the head, from the two stored records and the heads of `DecidableEq`, `Decidable`, `Bool`, `Eq`.
It also takes `natLitSupported env` (the engine's `sound` asks for it). -/
import Bridge.Close.PreludeX
import Bridge.Real.EngineLam

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.NanoLDen (boolTy)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- `Eq.{1} Bool #1 #0` -/
def eqBoolT : Expr := eqT L1 boolTy (.bvar 1) (.bvar 0)
/-- `Decidable : Prop → Type` -/
def decHead : Head := ⟨[], [.sort .zero], .sort L1⟩
/-- `instDecidableEqBool : ∀ a b : Bool, Decidable (a = b)` -/
def ideqHead : Head := ⟨[], [boolTy, boolTy], decT eqBoolT⟩
/-- `DecidableEq.{u} : Sort u → Sort (max 1 u)`, as stored -/
def deceqHead : Head := ⟨[nm "u"], [.sort (.param (nm "u"))], .sort (.max L1 (.param (nm "u")))⟩
def boolHead : Head := ⟨[], [], .sort L1⟩

theorem deceqR_eq : deceqR = piV [boolTy, boolTy] (decT eqBoolT) := rfl

/-- the four heads the typings below read -/
def dqTab : Tab := fun n =>
  if n = nm "DecidableEq" then some deceqHead else if n = nm "Decidable" then some decHead
  else if n = nm "Bool" then some boolHead else if n = nm "Eq" then some Gen.eqHead else none

theorem dq_bool {Γ : List Expr} : HasTy dqTab [] Γ boolTy (.sort L1) :=
  HasTy.head (n := nm "Bool") (us := []) (as := []) (h := boolHead) (by decide +kernel) rfl .nil

/-- `DecidableEq.{1} Bool : Sort (max 1 1)` -/
theorem dq_L : HasTy dqTab [] [] deceqL (.sort (.max L1 L1)) :=
  HasTy.head (n := nm "DecidableEq") (us := [L1]) (as := [boolTy]) (h := deceqHead) (by decide +kernel) rfl
    (.cons dq_bool .nil)

/-- `a b : Bool ⊢ Decidable (a = b) : Type` -/
theorem dq_body : HasTy dqTab [] [boolTy, boolTy] (decT eqBoolT) (.sort L1) :=
  HasTy.head (n := nm "Decidable") (us := []) (as := [eqBoolT]) (h := decHead) (by decide +kernel) rfl
    (.cons (HasTy.head (n := nm "Eq") (us := [L1]) (as := [boolTy, .bvar 1, .bvar 0]) (h := Gen.eqHead)
      (by decide +kernel) rfl (.cons dq_bool (.cons (.bvar rfl) (.cons (.bvar rfl) .nil)))) .nil)

/-- **`instDecidableEqBool` at the head `∀ a b : Bool, Decidable (a = b)`** -/
theorem ideq_headSem {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true)
    (hI : ∃ c, env.find? (nm "instDecidableEqBool") = some c ∧ c.toConstantVal.levelParams = [] ∧
      c.toConstantVal.type = .app (.const (nm "DecidableEq") [L1]) boolTy)
    (hT : ∃ c, env.find? (nm "deceq_bool") = some c ∧ c.toConstantVal.levelParams = [] ∧
      c.toConstantVal.type = deceqStmt)
    (hDE : HeadSem M (nm "DecidableEq") deceqHead) (hD : HeadSem M (nm "Decidable") decHead)
    (hB : HeadSem M (nm "Bool") boolHead) (hE : HeadSem M (nm "Eq") Gen.eqHead) :
    HeadSem M (nm "instDecidableEqBool") ideqHead := by
  obtain ⟨cI, fI, lI, tI⟩ := hI
  obtain ⟨cT, fT, -, tT⟩ := hT
  have htab : TabOk M dqTab := by
    intro n h hn
    unfold dqTab at hn
    split at hn
    · subst_vars; cases hn; exact hDE
    split at hn
    · subst_vars; cases hn; exact hD
    split at hn
    · subst_vars; cases hn; exact hB
    split at hn
    · subst_vars; cases hn; exact hE
    · cases hn
  have heqs : EqsOk M [] := fun _ h => by simp at h
  refine ⟨fun φ ρ us hus => Denotes_const' fI lI hus, fun ψ ρ => ?_, fun i T hi => ?_, rfl⟩
  · -- the theorem's type and its three parts
    obtain ⟨T, dT, mT⟩ := M.mem cT (find_mem fT) ψ ρ
    rw [tT] at dT
    obtain ⟨F2, R, d2, dR, rfl⟩ := app_inv dT
    obtain ⟨F1, L, d1, dL, rfl⟩ := app_inv d2
    obtain ⟨E, S, dE, dS, rfl⟩ := app_inv d1
    cases dS
    -- both sides are small types
    obtain ⟨L', U, dL', dU, hLU⟩ := sound hP hnat htab heqs (Γ := []) (φ := ψ) (ρ := ρ)
      (fun _ _ h => by simp at h) dq_L
    cases dU
    obtain rfl := Denotes_functional dL' dL
    have hL1 : L' ∈ˢ (univ 1 : V) := by simpa [Level.eval, L1] using hLU
    have dBool : ∀ ρ' : BVarIdx → V, Denotes M.cval env ψ ρ' boolTy (M.cval (nm "Bool") (Level.substFn ψ [] [])) :=
      fun ρ' => hB.den ψ ρ' [] rfl
    have hBool : M.cval (nm "Bool") (Level.substFn ψ [] []) ∈ˢ (univ 1 : V) := by
      obtain ⟨X, U, dX, dU, hXU⟩ := sound hP hnat htab heqs (Γ := []) (φ := ψ) (ρ := ρ)
        (fun _ _ h => by simp at h) (dq_bool (Γ := []))
      cases dU
      rw [Denotes_functional dX (dBool ρ)] at hXU
      simpa [Level.eval, L1] using hXU
    have hR : R ∈ˢ (univ 1 : V) := by
      rw [show deceqR = piV [boolTy, boolTy] (decT eqBoolT) from rfl] at dR
      obtain ⟨A, B1, dA, dB1, rfl⟩ := pi_inv dR
      obtain rfl := Denotes_functional dA (dBool ρ)
      refine SetModel.piV_mem_univ (u := 1) (v := 1) hBool fun x hx => ?_
      obtain ⟨A2, B2, dA2, dB2, e2⟩ := pi_inv (dB1 x hx)
      obtain rfl := Denotes_functional dA2 (dBool _)
      rw [e2]
      refine SetModel.piV_mem_univ (u := 1) (v := 1) hBool fun y hy => ?_
      have hΓ : GammaOk M ψ (push y (push x ρ)) [boolTy, boolTy] := by
        intro i T hi
        match i, hi with
        | 0, hi => cases hi; exact ⟨_, dBool _, hy⟩
        | 1, hi => cases hi; exact ⟨_, dBool _, hx⟩
      obtain ⟨X, U, dX, dU, hXU⟩ := sound hP hnat htab heqs hΓ dq_body
      cases dU
      rw [Denotes_functional (dB2 y hy) dX]
      simpa [Level.eval, L1] using hXU
    -- the equation holds in the model
    have he := M.eq_equality (.succ L1) ψ ρ E (univ (Level.eval ψ L1)) L' R dE (univ_mem_univ (V := V) 1) hL1 hR
    rw [he] at mT
    obtain rfl := eq_of_mem_eqv mT
    -- and the instance is a member of its stored type
    obtain ⟨T2, dT2, mT2⟩ := M.mem cI (find_mem fI) ψ ρ
    rw [tI] at dT2
    obtain rfl := Denotes_functional dT2 dL
    rw [find_name fI] at mT2
    exact ⟨_, dR, mT2⟩
  · match i, hi with
    | 0, hi => cases hi; rfl
    | 1, hi => cases hi; rfl

end Bridge.Close
