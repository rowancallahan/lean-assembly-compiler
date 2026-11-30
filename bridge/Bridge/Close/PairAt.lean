/- Bridge.Close.PairAt (CLOSE-B): pairs at level `0`, in a model with the `Prod`/`Prod.mk` heads: `MK x y ∈ PAB`,
and `Prod.casesOn` typed and computed at a constant motive (`pc_typed_at`, `pc_iota_at`). The stored
universe-polymorphic forms are aligned with the level-`0` terms through `CvalParams` (`const_agree`). -/
import Bridge.Close.Lift
import Bridge.GenIte

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

def uvN : List Name := [nm "u", nm "v"]
def zz : List Level := [.zero, .zero]
noncomputable def PrV (M : Model V env) (φ : LevelParam → Nat) : V := M.cval (nm "Prod") (Level.substFn φ uvN zz)
noncomputable def MkV (M : Model V env) (φ : LevelParam → Nat) : V := M.cval (nm2 "Prod" "mk") (Level.substFn φ uvN zz)
noncomputable def PAB (M : Model V env) (φ : LevelParam → Nat) (A B : V) : V := app (app (PrV M φ) A) B
noncomputable def MK (M : Model V env) (φ : LevelParam → Nat) (A B x y : V) : V :=
  app (app (app (app (MkV M φ) A) B) x) y
/-- `Prod.casesOn.{1,0,0}`'s value at `φ` -/
def pcN : List Name := [nm "u_1", nm "u", nm "v"]
def pcL : List Level := [L1, .zero, .zero]
noncomputable def CsV (M : Model V env) (φ : LevelParam → Nat) : V :=
  M.cval (nm2 "Prod" "casesOn") (Level.substFn φ pcN pcL)

theorem dPr {M : Model V env} (hprH : HeadSem M (nm "Prod") GenIte.prodHead) (φ : LevelParam → Nat)
    (ρ : BVarIdx → V) : Denotes M.cval env φ ρ (.const (nm "Prod") zz) (PrV M φ) := hprH.den φ ρ zz rfl
theorem dMk {M : Model V env} (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead) (φ : LevelParam → Nat)
    (ρ : BVarIdx → V) : Denotes M.cval env φ ρ (.const (nm2 "Prod" "mk") zz) (MkV M φ) := hmkH.den φ ρ zz rfl

theorem dbv {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} (ρ : BVarIdx → V) (i : Nat) :
    Denotes cval env φ ρ (.bvar i) (ρ i) := .bvar

theorem mk_mem {M : Model V env} (hP : CvalParams M) (hprH : HeadSem M (nm "Prod") GenIte.prodHead)
    (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead) (φ : LevelParam → Nat) {A B x y : V} (hA : A ∈ˢ univ 1) (hB : B ∈ˢ univ 1) (hx : x ∈ˢ A) (hy : y ∈ˢ B) :
    MK M φ A B x y ∈ˢ PAB M φ A B := by
  let ψ := Level.substFn φ uvN zz
  have hu : ψ (nm "u") = 0 := by simp [ψ, Level.substFn, uvN, zz, Level.eval]
  have hv : ψ (nm "v") = 0 := by simp [ψ, Level.substFn, uvN, zz, Level.eval, nm]
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨ms, P, hl, hPd, hm⟩ := hmkH.mem ψ ρ
  have ds : ∀ (ρ' : BVarIdx → V) (l : Name), ψ l = 0 →
      Denotes M.cval env ψ ρ' (.sort (.succ (.param l))) (univ 1) := fun ρ' l hl => by
    have := Denotes.sort (cval := M.cval) (env := env) (φ := ψ) (ρ := ρ') (u := .succ (.param l))
    simpa [Level.eval, hl] using this
  have d1 : Denotes M.cval env ψ (push B (push A ρ)) (.bvar 1) A := dbv _ 1
  have d2 : Denotes M.cval env ψ (push x (push B (push A ρ))) (.bvar 1) B := dbv _ 1
  have ht : TeleX M ψ ρ GenIte.prodMkHead.Ts [A, B, x, y] (push y (push x (push B (push A ρ)))) :=
    .cons (ds ρ _ hu) hA (.cons (ds _ _ hv) hB (.cons d1 hx (.cons d2 hy .nil)))
  obtain ⟨Bv, hBv, hmem⟩ := spine_mem hl hPd hm ht
  simp only [GenIte.prodMkHead, Engine.apps] at hBv
  cases hBv with
  | app hf ha =>
    cases hf with
    | app hc hb =>
      have e := const_agree hP hc (dPr hprH φ ρ) (by simp [Level.eval, hu, hv, zz])
      cases ha; cases hb
      rw [e] at hmem
      simp only [appN, push] at hmem; exact hmem

theorem psi_c (φ : LevelParam → Nat) :
    Level.substFn φ pcN pcL (nm "u_1") = 1 ∧ Level.substFn φ pcN pcL (nm "u") = 0 ∧
      Level.substFn φ pcN pcL (nm "v") = 0 := by
  simp [Level.substFn, pcN, pcL, Level.eval, L1, nm]

theorem dPrAt {M : Model V env} (hP : CvalParams M) (hprH : HeadSem M (nm "Prod") GenIte.prodHead)
    (φ ψ : LevelParam → Nat) (hu : ψ (nm "u") = 0) (hv : ψ (nm "v") = 0) (ρ : BVarIdx → V) :
    Denotes M.cval env ψ ρ (.const (nm "Prod") [pu, pv]) (PrV M φ) := by
  have h := hprH.den ψ ρ [pu, pv] rfl
  rwa [const_agree hP h (dPr hprH φ ρ) (by simp [Level.eval, pu, pv, hu, hv, zz])] at h

theorem dMkAt {M : Model V env} (hP : CvalParams M) (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead)
    (φ ψ : LevelParam → Nat) (hu : ψ (nm "u") = 0) (hv : ψ (nm "v") = 0) (ρ : BVarIdx → V) :
    Denotes M.cval env ψ ρ (.const (nm2 "Prod" "mk") [pu, pv]) (MkV M φ) := by
  have h := hmkH.den ψ ρ [pu, pv] rfl
  rwa [const_agree hP h (dMk hmkH φ ρ) (by simp [Level.eval, pu, pv, hu, hv, zz])] at h

/-- **`Prod.casesOn` typed at a constant motive** -/
theorem pc_typed_at {M : Model V env} (hP : CvalParams M) (hprH : HeadSem M (nm "Prod") GenIte.prodHead)
    (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead) {cC : ConstantInfo}
    (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hrmC : cC.toConstantVal.type.resetMeta = pcasesTyD)
    (φ : LevelParam → Nat) {A B S F p a0 b0 : V} (hA : A ∈ˢ univ 1) (hB : B ∈ˢ univ 1) (hS : S ∈ˢ univ 1)
    (ha0 : a0 ∈ˢ A) (hb0 : b0 ∈ˢ B) (hp : p ∈ˢ PAB M φ A B)
    (hF : F ∈ˢ piR 1 A (fun _ => piR 1 B (fun _ => S))) :
    app (app (app (app (app (CsV M φ) A) B) (lamR 1 (PAB M φ A B) (fun _ => S))) p) F ∈ˢ S := by
  obtain ⟨h1, hu, hv⟩ := psi_c φ
  let ρ : BVarIdx → V := fun _ => empty
  have hmk : ∀ {x y}, x ∈ˢ A → y ∈ˢ B → MK M φ A B x y ∈ˢ PAB M φ A B := fun hx hy => mk_mem hP hprH hmkH φ hA hB hx hy
  have hMot : ∀ x, x ∈ˢ PAB M φ A B → app (lamR 1 (PAB M φ A B) (fun _ => S)) x = S :=
    fun x hx => app_lamR_pos Nat.one_ne_zero hx
  have := pcases_typed M hfC hrmC (Level.substFn φ pcN pcL) h1 ρ (MK M φ A B)
    (A := A) (B := B) (PAB := PAB M φ A B) (Mv := lamR 1 (PAB M φ A B) (fun _ => S)) (p := p) (F := F)
    (a := a0) (b := b0)
    (by rw [hu]; exact hA) (by rw [hv]; exact hB)
    (.app (.app (dPrAt hP hprH φ _ hu hv _) .bvar) .bvar)
    (fun W => .app (.app (dPrAt hP hprH φ _ hu hv _) .bvar) .bvar)
    (fun W q x hx y hy => .app (.app (.app (.app (dMkAt hP hmkH φ _ hu hv _) .bvar) .bvar) .bvar) .bvar)
    (fun x hx y hy => hmk hx hy) ha0 hb0 hp (lamR_mem (fun _ _ => hS))
    (by rw [piR_congr fun x hx => piR_congr fun y hy => hMot _ (hmk hx hy)]; exact hF)
  rwa [hMot p hp] at this

/-- **`Prod.casesOn` computes at a constructor**, constant motive -/
theorem pc_iota_at {M : Model V env} (hP : CvalParams M) (hprH : HeadSem M (nm "Prod") GenIte.prodHead)
    (hmkH : HeadSem M (nm2 "Prod" "mk") GenIte.prodMkHead) {cC cM : ConstantInfo}
    (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hrmC : cC.toConstantVal.type.resetMeta = pcasesTyD)
    (hlpC : cC.toConstantVal.levelParams = pcN)
    (hfM : env.find? (nm "pcases_mk") = some cM) (hrmM : cM.toConstantVal.type.resetMeta = pcasesMkStmt)
    {E : V} (hE : ∀ φ ρ, Denotes M.cval env φ ρ (.const (nm "Eq") [L1]) E)
    (φ : LevelParam → Nat) {A B S F a b : V} (hA : A ∈ˢ univ 1) (hB : B ∈ˢ univ 1) (hS : S ∈ˢ univ 1)
    (ha : a ∈ˢ A) (hb : b ∈ˢ B) (hF : F ∈ˢ piR 1 A (fun _ => piR 1 B (fun _ => S))) :
    app (app (app (app (app (CsV M φ) A) B) (lamR 1 (PAB M φ A B) (fun _ => S))) (MK M φ A B a b)) F =
      app (app F a) b := by
  let ρ : BVarIdx → V := fun _ => empty
  have hmk : ∀ {x y}, x ∈ˢ A → y ∈ˢ B → MK M φ A B x y ∈ˢ PAB M φ A B := fun hx hy => mk_mem hP hprH hmkH φ hA hB hx hy
  have hMot : ∀ x, x ∈ˢ PAB M φ A B → app (lamR 1 (PAB M φ A B) (fun _ => S)) x = S :=
    fun x hx => app_lamR_pos Nat.one_ne_zero hx
  have hty := pc_typed_at hP hprH hmkH hfC hrmC φ hA hB hS ha hb (hmk ha hb) hF
  have hF' : F ∈ˢ piR 1 A (fun x => piR 1 B (fun y => app (lamR 1 (PAB M φ A B) (fun _ => S)) (MK M φ A B x y))) := by
    rw [piR_congr fun x hx => piR_congr fun y hy => hMot _ (hmk hx hy)]; exact hF
  have dMkφ : ∀ (ρ' : BVarIdx → V), Denotes M.cval env φ ρ' (.const (nm2 "Prod" "mk") zz) (MkV M φ) :=
    fun ρ' => dMk hmkH φ ρ'
  exact pcases_iota M hfM hrmM φ ρ (MK M φ A B) (PAB := PAB M φ A B) hA hB
    (.app (.app (dPr hprH φ _) .bvar) .bvar)
    (fun W x hx y hy => .app (.app (.app (.app (dMkφ _) .bvar) .bvar) .bvar) .bvar)
    (fun x hx y hy => hmk hx hy) ha hb (lamR_mem (fun _ _ => hS)) hF'
    (.app (.app (.app (.app (dMkφ _) .bvar) .bvar) .bvar) .bvar)
    (fun ρ' => by
      have := Denotes.const (cval := M.cval) (φ := φ) (ρ := ρ') (us := pcL) hfC (by rw [hlpC]; rfl)
      rwa [hlpC] at this)
    (hE φ) (by rw [hMot _ (hmk ha hb)]; exact hty)

end Bridge.Close
