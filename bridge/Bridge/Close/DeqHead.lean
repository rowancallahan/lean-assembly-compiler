/- Bridge.Close.DeqHead (CLOSE-B): the head of `instDecidableEqBool` at its UNFOLDED type.

The prelude stores `instDecidableEqBool : DecidableEq.{1} Bool`. `DeqOk`'s typings apply it to two arguments, so
they need the head `⟨[], [Bool, Bool], Decidable (#1 = #0)⟩`. The Model has no δ; the stored theorem
`deceq_bool : DecidableEq Bool = ∀ a b : Bool, Decidable (a = b)` of `Close.preludeX` supplies the unfolding:
`Model.eq_equality` on it makes the two types denote the same set, and `Model.mem` puts the instance in it.

`ideq_headSem`: the head, from the two stored records and the heads of `DecidableEq`, `Decidable`, `Bool`, `Eq`.
It also takes `natLitSupported env` (the engine's `sound` asks for it).

Checked by #eval on tinyg.ndjson ++ `Close.preludeX` (2026-11-30, NOT a proof): `DecidableEq` is a defn stored at
`deceqHead` (`hasDefn pre (DecidableEq, deceqHead) = true`); `instDecidableEqBool` is a defn with no level
parameters whose type's `zeta.resetMeta` is `deceqL` (`hasDefn pre (instDecidableEqBool, ⟨[], [], deceqL⟩) = true`);
`deceq_bool`'s is `deceqStmt`; AccPreludeX accepts 2836 (was 2835).

This module is not yet a root in lakefile.toml (`BridgeReal`): add `Bridge.Close.DeqHead` there. -/
import Bridge.Close.Inst

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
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

theorem deceqR_eq : deceqR = Bridge.Real.piD [boolTy, boolTy] (decT eqBoolT) := rfl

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

theorem regime01 (φ : LevelParam → Nat) (pw : PropWhen) : regime φ pw = 0 ∨ regime φ pw = 1 := by
  unfold regime; split <;> simp

/-- a `∀` over a small domain with small bodies is small, in either regime -/
theorem piR_univ1 {r : Nat} {A : V} {B : V → V} (hr : r = 0 ∨ r = 1) (hA : A ∈ˢ (univ 1 : V))
    (hB : ∀ x, x ∈ˢ A → B x ∈ˢ (univ 1 : V)) (h0 : r = 0 → ∀ x, x ∈ˢ A → B x ∈ˢ (univ 0 : V)) :
    piR r A B ∈ˢ (univ 1 : V) := by
  rcases hr with rfl | rfl
  · exact univ_mono (Nat.zero_le 1) _ (by simpa using Semantics.piR_mem_univ (u := 1) (v := 0) hA (h0 rfl))
  · simpa using Semantics.piR_mem_univ (u := 1) (v := 1) hA hB

/-- `resetMeta` inversion at an equation whose type and left side are binder-free -/
theorem rm_eq3 {e c S a b : Expr} (hc : BF c) (hS : BF S) (ha : BF a)
    (h : e.resetMeta = .app (.app (.app c S) a) b) :
    ∃ b', e = .app (.app (.app c S) a) b' ∧ b'.resetMeta = b := by
  cases e <;> simp only [Expr.resetMeta, reduceCtorEq] at h
  case app f b' =>
    obtain ⟨h1, h2⟩ := Expr.app.inj h
    exact ⟨b', by rw [BF.inv (e := .app (.app c S) a) ⟨⟨hc, hS⟩, ha⟩ h1], h2⟩

/-- **`instDecidableEqBool` at the head `∀ a b : Bool, Decidable (a = b)`** -/
theorem ideq_headSem {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true)
    (hI : ∃ c, env.find? (nm "instDecidableEqBool") = some c ∧ c.toConstantVal.levelParams = [] ∧
      c.toConstantVal.type.resetMeta = .app (.const (nm "DecidableEq") [L1]) boolTy)
    (hT : ∃ c, env.find? (nm "deceq_bool") = some c ∧ c.toConstantVal.levelParams = [] ∧
      c.toConstantVal.type.resetMeta = deceqStmt)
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
  have eI : cI.toConstantVal.type = deceqL := BF.inv (e := deceqL) ⟨trivial, trivial⟩ tI
  obtain ⟨r', eT, hr'⟩ := rm_eq3 (c := .const (nm "Eq") [.succ L1]) (S := T1) (a := deceqL) trivial trivial
    ⟨trivial, trivial⟩ tT
  obtain ⟨ms, hms, er⟩ := Bridge.Real.piD_inv [boolTy, boolTy] (b := decT eqBoolT)
    (fun T hT => by simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hT; subst hT; trivial)
    ⟨trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩⟩ (deceqR_eq ▸ hr')
  refine ⟨fun φ ρ us hus => Denotes_const' fI lI hus, fun ψ ρ => ?_, fun i T hi => ?_, rfl⟩
  · -- the theorem's type and its three parts
    obtain ⟨T, dT, mT⟩ := M.mem cT (find?_mem fT) ψ ρ
    rw [eT] at dT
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
    obtain ⟨m1, m2, rfl⟩ : ∃ m1 m2, ms = [m1, m2] := by
      match ms, hms with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    subst er
    have hR : R ∈ˢ (univ 1 : V) := by
      obtain ⟨A, B1, dA, dB1, h01, rfl⟩ := pi_inv dR
      obtain rfl := Denotes_functional dA (dBool ρ)
      refine piR_univ1 (regime01 ψ m1.pw) hBool (fun x hx => ?_) h01
      obtain ⟨A2, B2, dA2, dB2, h02, e2⟩ := pi_inv (dB1 x hx)
      obtain rfl := Denotes_functional dA2 (dBool _)
      rw [e2]
      refine piR_univ1 (regime01 ψ m2.pw) hBool (fun y hy => ?_) h02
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
    obtain ⟨T2, dT2, mT2⟩ := M.mem cI (find?_mem fI) ψ ρ
    rw [eI] at dT2
    obtain rfl := Denotes_functional dT2 dL
    rw [find?_name fI] at mT2
    exact ⟨[m1, m2], _, rfl, dR, mT2⟩
  · match i, hi with
    | 0, hi => cases hi; rfl
    | 1, hi => cases hi; rfl

end Bridge.Close
