/- Bridge.Close.Sep (PROGCK-ALT-A): in a model of an env storing `bool_sep : (false = true) → False`
(`Close.preludeX`), `false` and `true` denote different sets, and so (through the stored equations) do distinct
byte lists' encodings (`encL_sep`). Testing/notes/SEPARATION.md. -/
import Bridge.Close.DeqHead
import Bridge.GenTabs
import Bridge.GenLenN
import Bridge.GenIte

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.NanoLDen (boolTy boolC)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-! ## two closed terms denote the same set; plugging into a binder-free context -/

/-- `e₁` and `e₂` denote one and the same set -/
def SameDen (M : Model V env) (φ : LevelParam → Nat) (ρ : BVarIdx → V) (e₁ e₂ : Expr) : Prop :=
  ∃ Z, Denotes M.cval env φ ρ e₁ Z ∧ Denotes M.cval env φ ρ e₂ Z

theorem SameDen.symm {M : Model V env} {φ ρ} {a b : Expr} (h : SameDen M φ ρ a b) : SameDen M φ ρ b a :=
  let ⟨Z, d1, d2⟩ := h; ⟨Z, d2, d1⟩

theorem SameDen.trans {M : Model V env} {φ ρ} {a b c : Expr} (h1 : SameDen M φ ρ a b) (h2 : SameDen M φ ρ b c) :
    SameDen M φ ρ a c := by
  obtain ⟨Z, d1, d2⟩ := h1
  obtain ⟨Z', d2', d3⟩ := h2
  obtain rfl := Denotes_functional d2 d2'
  exact ⟨Z, d1, d3⟩

/-- replace the hole `.bvar 0` by `e`, along application spines only -/
def plug (e : Expr) : Expr → Expr
  | .bvar 0 => e
  | .app f a => .app (plug e f) (plug e a)
  | t => t

/-- **congruence**: a plugged term's denotation depends only on what the plugged term denotes -/
theorem plug_den {M : Model V env} {φ ρ} {e₁ e₂ : Expr} {X : V} (d₁ : Denotes M.cval env φ ρ e₁ X)
    (d₂ : Denotes M.cval env φ ρ e₂ X) : ∀ (C : Expr) {Z : V}, Denotes M.cval env φ ρ (plug e₁ C) Z →
      Denotes M.cval env φ ρ (plug e₂ C) Z
  | .bvar 0, Z, h => by simp only [plug] at h ⊢; obtain rfl := Denotes_functional h d₁; exact d₂
  | .app f a, Z, h => by
    simp only [plug] at h ⊢
    obtain ⟨F, A, dF, dA, rfl⟩ := app_inv h
    exact .app (plug_den d₁ d₂ f dF) (plug_den d₁ d₂ a dA)
  | .bvar (_ + 1), _, h | .sort _, _, h | .const _ _, _, h | .lam _ _ _, _, h | .forallE _ _ _, _, h
  | .letE _ _ _, _, h | .fvar _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => by simpa [plug] using h

theorem SameDen.plug {M : Model V env} {φ ρ} {e₁ e₂ : Expr} (h : SameDen M φ ρ e₁ e₂) (C : Expr)
    (hC : ∃ Z, Denotes M.cval env φ ρ (plug e₁ C) Z) : SameDen M φ ρ (plug e₁ C) (plug e₂ C) := by
  obtain ⟨X, d₁, d₂⟩ := h
  obtain ⟨Z, dZ⟩ := hC
  exact ⟨Z, dZ, plug_den d₁ d₂ C dZ⟩

section
variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
  (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
include hP hnat htab heqs

/-- **`false` and `true` denote different sets** in a model storing `bool_sep` -/
theorem bool_ne (hbool : HasTy tab eqs [] boolTy (.sort L1))
    (hf : HasTy tab eqs [] (boolC false) boolTy) (ht : HasTy tab eqs [] (boolC true) boolTy)
    {c : ConstantInfo} (fc : env.find? (nm "bool_sep") = some c) (tc : c.toConstantVal.type.resetMeta = boolSepStmt)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {X Y : V}
    (dX : Denotes M.cval env φ ρ (boolC false) X) (dY : Denotes M.cval env φ ρ (boolC true) Y) : X ≠ Y := by
  intro hXY
  have hΓ : GammaOk M φ ρ [] := fun _ _ h => by simp at h
  obtain ⟨Bo, U, dBo, dU, hBoU⟩ := sound hP hnat htab heqs hΓ hbool
  cases dU
  obtain ⟨X', Bo', dX', dBo', hX⟩ := sound hP hnat htab heqs hΓ hf
  obtain ⟨Y', Bo'', dY', dBo'', hY⟩ := sound hP hnat htab heqs hΓ ht
  obtain rfl := Denotes_functional dBo' dBo
  obtain rfl := Denotes_functional dBo'' dBo
  obtain rfl := Denotes_functional dX' dX
  obtain rfl := Denotes_functional dY' dY
  -- the stored statement is `∀ _ : false = true, False`
  obtain ⟨ms, hms, ec⟩ := Bridge.Real.piD_inv [eqT L1 boolTy (boolC false) (boolC true)] (b := falseC)
    (fun T hT => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hT; subst hT
      simp [BF, eqT, Engine.apps, boolTy, boolC]) trivial tc
  obtain ⟨m, rfl⟩ : ∃ m, ms = [m] := by
    match ms, hms with
    | [a], _ => exact ⟨a, rfl⟩
  obtain ⟨T, dT, mT⟩ := M.mem c (find?_mem fc) φ ρ
  rw [ec] at dT
  obtain ⟨A, B, dA, dB, h0, rfl⟩ := pi_inv dT
  -- the domain is `eqv X Y`, inhabited since `X = Y`
  obtain ⟨F2, R, d2, dR, rfl⟩ := app_inv dA
  obtain ⟨F1, L, d1, dL, rfl⟩ := app_inv d2
  obtain ⟨E, S, dE, dS, rfl⟩ := app_inv d1
  obtain rfl := Denotes_functional dS dBo
  obtain rfl := Denotes_functional dL dX
  obtain rfl := Denotes_functional dR dY
  have hBo1 : S ∈ˢ univ (Level.eval φ L1) := hBoU
  have hpt : (pt : V) ∈ˢ app (app (app E S) L) R := by
    rw [M.eq_equality L1 φ ρ E S L R dE hBo1 hX hY, hXY]; exact pt_mem_eqv_self R
  -- the codomain is `⟦False⟧ = ∅`
  have hB : ∀ x, x ∈ˢ app (app (app E S) L) R → B x = empty := fun x hx =>
    M.false_empty φ _ _ (by simpa [piN, falseC, falseName, nm] using dB x hx)
  have hm := app_mem_piR mT hpt (fun hr x hx => univ_zero (V := V) ▸ h0 hr x hx)
  rw [hB _ hpt] at hm
  exact not_mem_empty _ hm

end

/-! ## separation from the stored equations -/
section sep
open Bridge.Real.NanoLDen (litC u64ofC big)
open Bridge.Real.NanoDen (encL u64C)
open Bridge.Real.Tiny (natC)
open Bridge.GenNorm (iteTC eqBC beqUC deqUC natBeqC iteThms trS)
variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {ds : Array Declaration}
  (acc : Stores ds env) {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  {thms : List Thm} (hthms : ThmsOk ds tab eqs thms)
  (htabG : ∀ n hd, GenTabs.tabG n = some hd → tab n = some hd) (hGall : ∀ t ∈ GenTabs.thmsAll, t ∈ thms)
  (heqsE : ∀ p ∈ NanoLDen.eqs, p ∈ eqs) (hBuf : tab (nm "Buf") = some ⟨[], [], .sort AddOne.L1⟩)
  (hmS : ∀ t ∈ iteThms .nt, t ∈ thms)
  {c : ConstantInfo} (fc : env.find? (nm "bool_sep") = some c) (tc : c.toConstantVal.type.resetMeta = boolSepStmt)
  (φ : LevelParam → Nat) (ρ : BVarIdx → V)
include hP hnat acc htab heqs hthms htabG hGall heqsE hBuf hmS fc tc

omit htabG hGall heqsE hBuf hmS fc tc in
theorem conv_same {a b T : Expr} (k : Conv tab eqs thms [] a b T) : SameDen M φ ρ a b := by
  obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms (φ := φ) (ρ := ρ)
    (fun _ _ h => by simp at h) k
  exact ⟨X, d1, d2⟩

omit hGall hmS in
theorem bool_ne' {X Y : V} (dX : Denotes M.cval env φ ρ (boolC false) X)
    (dY : Denotes M.cval env φ ρ (boolC true) Y) : X ≠ Y :=
  bool_ne hP hnat htab heqs
    (TabMono.hasTy_mono2 (GenTabs.htabE_of htabG) heqsE (HasTy.head (n := nm "Bool") (us := []) (as := [])
      (h := boolHead) (by decide +kernel) rfl .nil))
    (TabMono.hasTy_mono2 (GenTabs.htabE_of htabG) heqsE (NanoLDen.hty_bool false))
    (TabMono.hasTy_mono2 (GenTabs.htabE_of htabG) heqsE (NanoLDen.hty_bool true)) fc tc φ ρ dX dY

/-- **distinct `Nat` literals denote distinct sets** -/
theorem lit_sep {m n : Nat} (h : SameDen M φ ρ (litC m) (litC n)) : m = n := by
  have htabE := GenTabs.htabE_of htabG
  have hG := GenTabs.hGI_of hGall
  have htabI := GenTabs.htabI_of htabG
  have c1 := conv_same hP hnat acc htab heqs hthms φ ρ (GenIte.conv_natBeq htabE heqsE hBuf hG htabI m n)
  have c2 := conv_same hP hnat acc htab heqs hthms φ ρ (GenIte.conv_natBeq htabE heqsE hBuf hG htabI n n)
  have hp := h.plug (natBeqC (.bvar 0) (litC n)) (by obtain ⟨Z, d, -⟩ := c1; exact ⟨Z, d⟩)
  have e : SameDen M φ ρ (boolC (m == n)) (boolC (n == n)) := c1.symm.trans (hp.trans c2)
  cases Nat.decEq m n with
  | isTrue hmn => exact hmn
  | isFalse hmn =>
    exfalso
    have e2 : (m == n) = false := beq_eq_false_iff_ne.mpr hmn
    rw [e2, beq_self_eq_true] at e
    obtain ⟨Z, d1, d2⟩ := e
    exact bool_ne' hP hnat acc htab heqs hthms htabG heqsE hBuf fc tc φ ρ d1 d2 rfl

end sep

end Bridge.Close
