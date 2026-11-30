/- Bridge.Close.Ite (CLOSE-B-ITE): the two `ite` pieces of the checker-free route.

1. **`==` instances** (`dec_tr`). `N` replaces the emitted `instDecidableEqBool (a == b) true` by the stored
   `deq.u64 a b` / `deq.nat a b`. `Decidable` is data, so the two terms must denote the SAME value: this is the
   stored `deq_u64_eq` / `deq_nat_eq` of `Close.preludeX`, read through `etransfer` (`deqThms`, `DeqOk`). `decOk` is the
   per-node Bool check for `ntr`'s ite case: either `decOf` is the identity (the `<` instances), or the node is a
   `==` node whose operands the engine types.
2. **the per-shape `ite` records** (`iteThm_true`, `iteThms_step`). The six records of `GenNorm.iteThms s` are
   instances of the prelude's `*_gen` theorems at `α := trS s`. Each is TRUE in a model of the prelude: walk the
   stored generic statement (`const_mem`, `mem_app`) and substitute the type (`den_substD`). The `ite_beq*` records
   carry `deq.*` where the generic carries `instDecidableEqBool`, so they also use (1). `thm_step` /
   `thms_step` add theorem records to a model with no checker run. -/
import Bridge.Close.DefThm
import Bridge.GenIte
import Bridge.Real.TySubst

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm
open Bridge.Real.NanoDen (nm nm2 u64C ofNatNatC)
open Bridge.Real.Tiny (natC)
open Bridge.Real.NanoLDen (ltC decC bleC natModC litC big u64ofC boolC boolTy)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-- a fixed stream stays stored along a checker-free extension -/
theorem stores_keep {ds : Array Declaration} (hst : Stores ds env) {c : ConstantInfo}
    (hfresh : env.find? c.name = none) : Stores ds (ext env c) := by
  intro pd hmem cv hcv
  obtain ⟨c', hf, hlp, han⟩ := hst pd hmem cv hcv
  exact ⟨c', by rw [find_ext_ne (ne_of_find hfresh hf)]; exact hf, hlp, han⟩

/-! ## 1. the `==` instance -/

/-- `Close.preludeX`'s `deq_u64_eq` / `deq_nat_eq` as engine equations -/
def deqUT : Thm := ⟨nm "deq_u64_eq", [u64C, u64C], L1, decT (eqBC (beqUC (.bvar 1) (.bvar 0))),
  deqUC (.bvar 1) (.bvar 0), instDEqBoolT (beqUC (.bvar 1) (.bvar 0))⟩
def deqNT : Thm := ⟨nm "deq_nat_eq", [natC, natC], L1, decT (eqBC (beqNatC (.bvar 1) (.bvar 0))),
  deqNC (.bvar 1) (.bvar 0), instDEqBoolT (beqNatC (.bvar 1) (.bvar 0))⟩
def deqThms : List Thm := [deqUT, deqNT]

theorem deqUT_stmt : deqUT.stmt = deqStmt u64C beqUC deqUC := rfl
theorem deqNT_stmt : deqNT.stmt = deqStmt natC beqNatC deqNC := rfl

/-- a `==` node: the condition is `Eq _ (BEq.beq T _ na nb) _`, the emitted instance is `instDecidableEqBool` on
that same `BEq.beq` term, and the engine types the operands -/
def deqOk (tab : Tab) (eqs : List (Expr × Expr)) (Γ : List Expr) (K : Nat) (nc nd : Expr) : Bool :=
  match nc with
  | .app (.app (.app (.const _ _) _) (.app (.app (.app (.app (.const _ _) T) _) na) nb)) _ =>
    if T = .const (nm "Nat") [] then
      decide (nd = instDEqBoolT (beqNatC na nb)) && tyOk tab eqs Γ K na natC && tyOk tab eqs Γ K nb natC
    else decide (nd = instDEqBoolT (beqUC na nb)) && tyOk tab eqs Γ K na u64C && tyOk tab eqs Γ K nb u64C
  | _ => false

/-- the instance check of an `ite` node -/
def decOk (tab : Tab) (eqs : List (Expr × Expr)) (Γ : List Expr) (K : Nat) (nc nd : Expr) : Bool :=
  decide (decOf nc nd = nd) || deqOk tab eqs Γ K nc nd

/-- the two `deq` records are stored and the engine types their sides. `Thm.ok` does not apply: the equations'
type `Decidable (a == b = true)` depends on the binders -/
def DeqOk (ds : Array Declaration) (tab : Tab) (eqs : List (Expr × Expr)) : Prop :=
  ∀ t ∈ deqThms, (∃ v, Declaration.thmDecl ⟨t.n, [], t.stmt⟩ v ∈ ds) ∧
    HasTy tab eqs t.Ts.reverse t.S (.sort t.u) ∧ HasTy tab eqs t.Ts.reverse t.lhs t.S ∧
    HasTy tab eqs t.Ts.reverse t.rhs t.S

theorem deqThms_sc : ∀ t ∈ deqThms, t.Ts.all (sc 0) = true ∧ sc t.Ts.length t.S = true ∧
    sc t.Ts.length t.lhs = true ∧ sc t.Ts.length t.rhs = true := by
  intro t ht
  simp only [deqThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {ds : Array Declaration} (acc : Stores ds env) {M : Model V env} (hP : CvalParams M)
  (hnat : natLitSupported env = true) {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)}
  (heqs : EqsOk M eqs) (hthms : DeqOk ds tab eqs)
  {Γ : List Expr} {φ : LevelParam → Nat} {ρ : BVarIdx → V} (hΓ : GammaOk M φ ρ Γ)
include acc hP hnat htab heqs hthms hΓ

/-- an instance of a `deq` equation at typed arguments: both sides denote the same value (`etransfer`) -/
theorem deq_conv {t : Thm} (ht : t ∈ deqThms) {na nb : Expr} (hargs : ArgsC tab eqs Γ t.Ts [na, nb]) :
    ∃ X, Denotes M.cval env φ ρ (substB [nb, na] t.lhs) X ∧ Denotes M.cval env φ ρ (substB [nb, na] t.rhs) X := by
  obtain ⟨hrec, tS, tl, tr⟩ := hthms t ht
  obtain ⟨hTs, hS, hl, hr⟩ := deqThms_sc t ht
  obtain ⟨xs, hd, hmL⟩ := argsC_sound acc hP hnat htab heqs (thms := []) (fun _ h => by simp at h) hΓ hargs
    (List.all_eq_true.mp hTs)
  have hΓ' := hmL.gamma (ρ := ρ)
  obtain ⟨X, A, dX, dA, hm⟩ := sound hP hnat htab heqs hΓ' tl
  obtain ⟨Y, B, dY, dB, -⟩ := sound hP hnat htab heqs hΓ' tr
  have hXY := etransfer acc hP hnat htab heqs hrec hTs (by simp [hS, hl, hr]) tS tl tr φ ρ hmL dX dY
  subst hXY
  have hlen : [na, nb].reverse.length = t.Ts.length := by
    rw [List.length_reverse, hd.length, ← hmL.length]
  have e1 := (inst_den hP (ps := []) (us := []) (ρ0 := ρ) hd.reverse t.lhs (by rw [hlen]; exact hl)).mp dX
  have e2 := (inst_den hP (ps := []) (us := []) (ρ0 := ρ) hd.reverse t.rhs (by rw [hlen]; exact hr)).mp dY
  rw [inst_nil hl] at e1; rw [inst_nil hr] at e2
  exact ⟨X, e1, e2⟩

/-- **`deq.u64 a b` and `instDecidableEqBool (a == b) true` denote the same value** -/
theorem deqU_iff {na nb : Expr} (ha : HasTy tab eqs Γ na u64C) (hb : HasTy tab eqs Γ nb u64C) (Z : V) :
    Denotes M.cval env φ ρ (deqUC na nb) Z ↔ Denotes M.cval env φ ρ (instDEqBoolT (beqUC na nb)) Z := by
  obtain ⟨X, d1, d2⟩ := deq_conv acc hP hnat htab heqs hthms hΓ (t := deqUT) (by simp [deqThms])
    (.cons ha (.cons hb .nil))
  have d1' : Denotes M.cval env φ ρ (deqUC na nb) X := d1
  have d2' : Denotes M.cval env φ ρ (instDEqBoolT (beqUC na nb)) X := d2
  exact ⟨fun h => Denotes_functional d1' h ▸ d2', fun h => Denotes_functional d2' h ▸ d1'⟩

theorem deqN_iff {na nb : Expr} (ha : HasTy tab eqs Γ na natC) (hb : HasTy tab eqs Γ nb natC) (Z : V) :
    Denotes M.cval env φ ρ (deqNC na nb) Z ↔ Denotes M.cval env φ ρ (instDEqBoolT (beqNatC na nb)) Z := by
  obtain ⟨X, d1, d2⟩ := deq_conv acc hP hnat htab heqs hthms hΓ (t := deqNT) (by simp [deqThms])
    (.cons ha (.cons hb .nil))
  have d1' : Denotes M.cval env φ ρ (deqNC na nb) X := d1
  have d2' : Denotes M.cval env φ ρ (instDEqBoolT (beqNatC na nb)) X := d2
  exact ⟨fun h => Denotes_functional d1' h ▸ d2', fun h => Denotes_functional d2' h ▸ d1'⟩

/-- **the instance `N` builds denotes what the emitted instance's N-form denotes** (`ntr`'s ite case) -/
theorem dec_tr {K : Nat} {nc nd : Expr} (h : decOk tab eqs Γ K nc nd = true) {Z : V}
    (hd : Denotes M.cval env φ ρ (decOf nc nd) Z) : Denotes M.cval env φ ρ nd Z := by
  simp only [decOk, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · rwa [h] at hd
  · unfold deqOk at h
    split at h
    · rename_i n us Bo m vs T I na nb tt
      split at h
      · rename_i hT
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        have e : decOf (.app (.app (.app (.const n us) Bo) (.app (.app (.app (.app (.const m vs) T) I) na) nb)) tt)
            (instDEqBoolT (beqNatC na nb)) = deqNC na nb := by
          simp [decOf, deqNC, Engine.apps, hT]
        rw [e] at hd
        exact (deqN_iff acc hP hnat htab heqs hthms hΓ (tyOk_sound h1) (tyOk_sound h2) Z).mp hd
      · rename_i hT
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h1⟩, h2⟩ := h
        have e : decOf (.app (.app (.app (.const n us) Bo) (.app (.app (.app (.app (.const m vs) T) I) na) nb)) tt)
            (instDEqBoolT (beqUC na nb)) = deqUC na nb := by
          simp [decOf, deqUC, Engine.apps, hT]
        rw [e] at hd
        exact (deqU_iff acc hP hnat htab heqs hthms hΓ (tyOk_sound h1) (tyOk_sound h2) Z).mp hd
    · simp at h
end

/-! ### the decision term without its own aux defs

`GenNorm.auxEqs` stores no aux equation for an `ite`'s decision term `dd` (`N` keeps only its head, `decOf`). So
`ntr` cannot go through `N dd`. Instead the instance `N` builds is matched against `tr dd` directly, up to the
condition's operands (`L`: their N-forms paired with their `tr`), which `ntr` covers as subterms of the condition. -/

/-- congruence up to the pairs `L` -/
def cong (L : List (Expr × Expr)) : Expr → Expr → Bool
  | .app f a, e' => L.any (fun p => decide (p = (.app f a, e'))) || decide (Expr.app f a = e') ||
      (match e' with | .app f' a' => cong L f f' && cong L a a' | _ => false)
  | e, e' => L.any (fun p => decide (p = (e, e'))) || decide (e = e')

omit [SetTheory V] in
theorem cong_fwd {cval : Name → (LevelParam → Nat) → V} [SetTheory V] {φ : LevelParam → Nat} {ρ : BVarIdx → V}
    {L : List (Expr × Expr)}
    (hL : ∀ p ∈ L, ∀ Z, Denotes cval env φ ρ p.1 Z → Denotes cval env φ ρ p.2 Z) (e : Expr) :
    ∀ (e' : Expr), cong L e e' = true → ∀ Z, Denotes cval env φ ρ e Z → Denotes cval env φ ρ e' Z := by
  induction e with
  | app f a ihf iha =>
    intro e' h Z hZ
    unfold cong at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with (⟨p, hp, e⟩ | e) | h
    · subst e; exact hL _ hp Z hZ
    · subst e; exact hZ
    · cases e' with
      | app f' a' =>
        simp only [Bool.and_eq_true] at h
        cases hZ with | app hF hA => exact .app (ihf _ h.1 _ hF) (iha _ h.2 _ hA)
      | _ => simp at h
  | _ =>
    intro e' h Z hZ
    unfold cong at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h
    rcases h with ⟨p, hp, e⟩ | e
    · subst e; exact hL _ hp Z hZ
    · subst e; exact hZ

/-- the instance check of an `ite` node against the ORIGINAL decision term `td = tr dd`: the instance `N` builds
(`decOf nc nd`), or for `==` the emitted `instDecidableEqBool (a == b) true` on the condition's N-operands, is `td`
up to `L` -/
def decX (tab : Tab) (eqs : List (Expr × Expr)) (Γ : List Expr) (K : Nat) (L : List (Expr × Expr))
    (nc nd td : Expr) : Bool :=
  cong L (decOf nc nd) td ||
  match nc with
  | .app (.app (.app (.const _ _) _) (.app (.app (.app (.app (.const _ _) T) _) na) nb)) _ =>
    if T = .const (nm "Nat") [] then
      cong L (instDEqBoolT (beqNatC na nb)) td && tyOk tab eqs Γ K na natC && tyOk tab eqs Γ K nb natC
    else cong L (instDEqBoolT (beqUC na nb)) td && tyOk tab eqs Γ K na u64C && tyOk tab eqs Γ K nb u64C
  | _ => false

section
variable {ds : Array Declaration} (acc : Stores ds env) {M : Model V env} (hP : CvalParams M)
  (hnat : natLitSupported env = true) {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)}
  (heqs : EqsOk M eqs) (hthms : DeqOk ds tab eqs)
  {Γ : List Expr} {φ : LevelParam → Nat} {ρ : BVarIdx → V} (hΓ : GammaOk M φ ρ Γ)
include acc hP hnat htab heqs hthms hΓ

/-- **the instance `N` builds denotes what the original decision term denotes** (`ntr`'s ite case) -/
theorem decX_tr {K : Nat} {L : List (Expr × Expr)} {nc nd td : Expr}
    (hL : ∀ p ∈ L, ∀ Z, Denotes M.cval env φ ρ p.1 Z → Denotes M.cval env φ ρ p.2 Z)
    (h : decX tab eqs Γ K L nc nd td = true) {Z : V}
    (hd : Denotes M.cval env φ ρ (decOf nc nd) Z) : Denotes M.cval env φ ρ td Z := by
  simp only [decX, Bool.or_eq_true] at h
  rcases h with h | h
  · exact cong_fwd hL _ _ h Z hd
  · split at h
    · rename_i n us Bo m vs T I na nb tt
      split at h
      · rename_i hT
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hc, h1⟩, h2⟩ := h
        have e : decOf (.app (.app (.app (.const n us) Bo) (.app (.app (.app (.app (.const m vs) T) I) na) nb)) tt)
            nd = deqNC na nb := by
          simp [decOf, deqNC, Engine.apps, hT]
        rw [e] at hd
        exact cong_fwd hL _ _ hc Z
          ((deqN_iff acc hP hnat htab heqs hthms hΓ (tyOk_sound h1) (tyOk_sound h2) Z).mp hd)
      · rename_i hT
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨hc, h1⟩, h2⟩ := h
        have e : decOf (.app (.app (.app (.const n us) Bo) (.app (.app (.app (.app (.const m vs) T) I) na) nb)) tt)
            nd = deqUC na nb := by
          simp [decOf, deqUC, Engine.apps, hT]
        rw [e] at hd
        exact cong_fwd hL _ _ hc Z
          ((deqU_iff acc hP hnat htab heqs hthms hΓ (tyOk_sound h1) (tyOk_sound h2) Z).mp hd)
    · simp at h
end

/-! ## 2. theorem records, checker-free -/

/-- **theorem step**: a fresh theorem record whose statement is true extends the model, keeping the engine's
hypotheses (the theorem half of `defthm_step`) -/
theorem thm_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) (n : Name) (stmt : Expr)
    (hfn : env.find? n = none) (hnF : n ≠ falseName) (hnE : n ≠ eqName)
    (hwS : EngineLam.wfk 0 stmt = true) (heS : ecl stmt = true)
    (hnoC : ∀ p ∈ eqs, noC n p.1 = true) (hi : ∀ φ ρ, Inhab M φ ρ stmt) :
    ∃ M2 : Model V (ext env (.thmInfo ⟨n, [], stmt⟩)),
      CvalParams M2 ∧ natLitSupported (ext env (.thmInfo ⟨n, [], stmt⟩)) = true ∧ TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ≠ n → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (ext env (.thmInfo ⟨n, [], stmt⟩)) φ ρ e x) := by
  let cT : ConstantInfo := .thmInfo ⟨n, [], stmt⟩
  have hnT : cT.name = n := rfl
  have hnpT : ∀ tbl, cT ≠ .projInfo tbl := fun _ h => nomatch h
  let ρ0 : BVarIdx → V := fun _ => empty
  let φ0 : LevelParam → Nat := fun _ => 0
  obtain ⟨P0, dP0, y, hy⟩ := hi φ0 ρ0
  have mv1 : ∀ φ ρ, Denotes M.cval env φ ρ stmt P0 := fun φ ρ =>
    den_phi hP (EngineLam.den_move hwS (fun i hi => absurd hi (Nat.not_lt_zero i)) dP0) heS
  have hXt : ∀ φ ρ, ∃ P, Denotes (upd M.cval cT.name (fun _ => y)) (ext env cT) φ ρ cT.toConstantVal.type P ∧
      y ∈ˢ P := fun φ ρ => ⟨P0, den_ext hfn hnpT _ (mv1 φ ρ), hy⟩
  let M2 := Model.extend M cT hfn hnpT hnF hnE (fun _ => y) hXt
  refine ⟨M2, Model.extend_params M hP cT hfn hnpT hnF hnE _ hXt (fun _ _ _ => rfl),
    natLit_ext (c := cT) hfn hnat, tabOk_ext M cT hfn hnpT hnF hnE _ hXt htab,
    eqsOk_ext M cT hfn hnpT hnF hnE _ hXt hnat heqs hnoC, fun m h1 => ?_, fun φ ρ e x h => den_ext hfn hnpT _ h⟩
  have b1 : (m == n) = false := by simpa [beq_iff_eq] using h1
  show upd M.cval cT.name (fun _ => y) m = M.cval m
  rw [hnT]; simp [upd, b1]

/-- the env after the theorem records `L` (name, statement) -/
def extThms (env : Env) : List (Name × Expr) → Env
  | [] => env
  | p :: r => extThms (ext env (.thmInfo ⟨p.1, [], p.2⟩)) r

/-- **`thm_step` folded**: true statements under fresh, distinct names -/
theorem thms_step {tab : Tab} {eqs : List (Expr × Expr)} :
    ∀ (L : List (Name × Expr)) {env : Env} {M : Model V env}, CvalParams M →
      natLitSupported env = true → TabOk M tab → EqsOk M eqs →
      (∀ p ∈ L, env.find? p.1 = none) → (L.map (·.1)).Nodup →
      (∀ p ∈ L, p.1 ≠ falseName ∧ p.1 ≠ eqName ∧ EngineLam.wfk 0 p.2 = true ∧ ecl p.2 = true ∧
        ∀ q ∈ eqs, noC p.1 q.1 = true) →
      (∀ p ∈ L, ∀ φ ρ, Inhab M φ ρ p.2) →
      ∃ M' : Model V (extThms env L), CvalParams M' ∧ natLitSupported (extThms env L) = true ∧
        TabOk M' tab ∧ EqsOk M' eqs ∧
        (∀ n, n ∉ L.map (·.1) → M'.cval n = M.cval n) ∧
        (∀ φ ρ e v, Denotes M.cval env φ ρ e v → Denotes M'.cval (extThms env L) φ ρ e v)
  | [], env, M, hP, hnat, htab, heqs, _, _, _, _ =>
    ⟨M, hP, hnat, htab, heqs, fun _ _ => rfl, fun _ _ _ _ h => h⟩
  | p :: r, env, M, hP, hnat, htab, heqs, hfr, hnd, hsc, hi => by
    obtain ⟨hp_notin, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hF, hE, hw, he, hno⟩ := hsc p List.mem_cons_self
    obtain ⟨M2, hP2, hnat2, htab2, heqs2, hsame2, htr2⟩ :=
      thm_step hP hnat htab heqs p.1 p.2 (hfr p List.mem_cons_self) hF hE hw he hno (hi p List.mem_cons_self)
    have hfr' : ∀ q ∈ r, (ext env (.thmInfo ⟨p.1, [], p.2⟩)).find? q.1 = none := by
      intro q hq
      have h1 : q.1 ≠ p.1 := fun e => hp_notin (List.mem_map.mpr ⟨q, hq, e⟩)
      rw [find_ext_ne (show q.1 ≠ (ConstantInfo.thmInfo ⟨p.1, [], p.2⟩).name from h1)]
      exact hfr q (List.mem_cons_of_mem _ hq)
    obtain ⟨M', hP', hnat', htab', heqs', hsame', htr'⟩ :=
      thms_step r hP2 hnat2 htab2 heqs2 hfr' hnd' (fun q hq => hsc q (List.mem_cons_of_mem _ hq))
        (fun q hq φ ρ => by
          obtain ⟨P, dP, y⟩ := hi q (List.mem_cons_of_mem _ hq) φ ρ
          exact ⟨P, htr2 φ ρ _ _ dP, y⟩)
    refine ⟨M', hP', hnat', htab', heqs', fun n hn => ?_, fun φ ρ e v hd => htr' φ ρ e v (htr2 φ ρ e v hd)⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    rw [hsame' n hn.2, hsame2 n hn.1]

/-! ## 3. the prelude's `*_gen` statements and their instances -/

/-- `∀ (α : Type) (a b : Nat) (t e : α), l = r` -/
def gen4Stmt (l r : Expr) : Expr := piD [T1, natC, natC, .bvar 2, .bvar 3] (eqT L1 (.bvar 4) l r)
/-- `∀ (α : Type) (t e : α), l = r` -/
def gen2Stmt (l r : Expr) : Expr := piD [T1, .bvar 0, .bvar 1] (eqT L1 (.bvar 2) l r)

/-! the sides of the `ite` equations, at a result type `S` -/
def iteLtL (S : Expr) : Expr :=
  iteTC S (ltC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (decC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (.bvar 1) (.bvar 0)
def iteLtR (S : Expr) : Expr :=
  condTC S (bleC (natModC (.bvar 2) (ofNatNatC (litC big))) (natModC (.bvar 3) (ofNatNatC (litC big)))) (.bvar 0) (.bvar 1)
def iteLtNL (S : Expr) : Expr := iteTC S (ltNC (.bvar 3) (.bvar 2)) (decNC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)
def iteLtNR (S : Expr) : Expr := condTC S (bleC (.bvar 2) (.bvar 3)) (.bvar 0) (.bvar 1)
/-- `d`: the instance (`instDecidableEqBool …` in the generic, `deq.u64 …` in the stored instance) -/
def iteBeqL (S d : Expr) : Expr :=
  iteTC S (eqBC (beqUC (u64ofC (.bvar 3)) (u64ofC (.bvar 2)))) d (.bvar 1) (.bvar 0)
def iteBeqR (S : Expr) : Expr :=
  condTC S (natBeqC (natModC (.bvar 3) (ofNatNatC (litC big))) (natModC (.bvar 2) (ofNatNatC (litC big)))) (.bvar 1) (.bvar 0)
def iteBeqNL (S d : Expr) : Expr := iteTC S (eqBC (beqNatC (.bvar 3) (.bvar 2))) d (.bvar 1) (.bvar 0)
def iteBeqNR (S : Expr) : Expr := condTC S (natBeqC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)
def condL (S : Expr) (b : Bool) : Expr := condTC S (boolC b) (.bvar 1) (.bvar 0)

/-- the statements of the prelude's generic theorems (`Testing/denotes_real/TinyG.lean`), binder data reset -/
def iteLtGen : Expr := gen4Stmt (iteLtL (.bvar 4)) (iteLtR (.bvar 4))
def iteLtNGen : Expr := gen4Stmt (iteLtNL (.bvar 4)) (iteLtNR (.bvar 4))
def iteBeqGen : Expr :=
  gen4Stmt (iteBeqL (.bvar 4) (instDEqBoolT (beqUC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))))) (iteBeqR (.bvar 4))
def iteBeqNGen : Expr := gen4Stmt (iteBeqNL (.bvar 4) (instDEqBoolT (beqNatC (.bvar 3) (.bvar 2)))) (iteBeqNR (.bvar 4))
def condTGen : Expr := gen2Stmt (condL (.bvar 2) true) (.bvar 1)
def condFGen : Expr := gen2Stmt (condL (.bvar 2) false) (.bvar 0)

/-- the six generic theorems are stored (prelude records; kept by `find_ext_ne` along extensions) -/
structure GenStored (env : Env) : Prop where
  lt : ∃ c, env.find? (nm "ite_lt_gen") = some c ∧ c.toConstantVal.type.resetMeta = iteLtGen
  ltN : ∃ c, env.find? (nm "ite_ltN_gen") = some c ∧ c.toConstantVal.type.resetMeta = iteLtNGen
  beq : ∃ c, env.find? (nm "ite_beq_gen") = some c ∧ c.toConstantVal.type.resetMeta = iteBeqGen
  beqN : ∃ c, env.find? (nm "ite_beqN_gen") = some c ∧ c.toConstantVal.type.resetMeta = iteBeqNGen
  ct : ∃ c, env.find? (nm "cond_t_gen") = some c ∧ c.toConstantVal.type.resetMeta = condTGen
  cf : ∃ c, env.find? (nm "cond_f_gen") = some c ∧ c.toConstantVal.type.resetMeta = condFGen

theorem dT1 {M : Model V env} (φ : LevelParam → Nat) (ρ : BVarIdx → V) : Denotes M.cval env φ ρ T1 (univ 1) := by
  have := Denotes.sort (cval := M.cval) (env := env) (φ := φ) (ρ := ρ) (u := L1)
  simpa [Level.eval, L1, T1] using this

/-- **a 4-binder generic at `α := S`**: the instance's body is inhabited at every point of the binders -/
theorem gen4_at (M : Model V env) {g : Name} {c : ConstantInfo} (hf : env.find? g = some c) {l r : Expr}
    (hrm : c.toConstantVal.type.resetMeta = gen4Stmt l r) (hl : sc 5 l = true) (hr : sc 5 r = true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {S : Expr} {SV : V} (hS : ∀ ρ', Denotes M.cval env φ ρ' S SV)
    (hSU : SV ∈ˢ univ 1) : ∀ {xs : List V}, MemL M φ [natC, natC, S, S] xs →
      Inhab M φ (pushAll xs.reverse ρ) (EngineLam.substD [S] 4 (eqT L1 (.bvar 4) l r))
  | _, .cons (x := a) hN1 ha (.cons (x := b) hN2 hb (.cons (x := t) hS3 ht (.cons (x := e) hS4 he .nil))) => by
    obtain ⟨T, dT, hm⟩ := const_mem M hf φ ρ
    obtain ⟨t1, r1, m1, e1, h1, hr1⟩ := rm_fa hrm
    obtain ⟨t2, r2, m2, e2, h2, hr2⟩ := rm_fa hr1
    obtain ⟨t3, r3, m3, e3, h3, hr3⟩ := rm_fa hr2
    obtain ⟨t4, r4, m4, e4, h4, hr4⟩ := rm_fa hr3
    obtain ⟨t5, r5, m5, e5, h5, hr5⟩ := rm_fa hr4
    obtain rfl := (bf_sort _).inv h1
    obtain rfl := (show BF natC from trivial).inv h2
    obtain rfl := (show BF natC from trivial).inv h3
    obtain rfl := (show BF (.bvar 2) from trivial).inv h4
    obtain rfl := (show BF (.bvar 3) from trivial).inv h5
    have hB : BF (eqT L1 (.bvar 4) l r) := ⟨⟨⟨trivial, trivial⟩, sc_BF hl⟩, sc_BF hr⟩
    obtain rfl := hB.inv hr5
    rw [e1] at dT
    subst e2 e3 e4 e5
    rw [Denotes_functional (hS3 ρ) (hS ρ)] at ht
    rw [Denotes_functional (hS4 ρ) (hS ρ)] at he
    obtain ⟨Q1, d1, q1⟩ := mem_app dT hm (dT1 φ ρ) hSU
    obtain ⟨Q2, d2, q2⟩ := mem_app d1 q1 (hN1 _) ha
    obtain ⟨Q3, d3, q3⟩ := mem_app d2 q2 (hN2 _) hb
    obtain ⟨Q4, d4, q4⟩ := mem_app d3 q3 .bvar (by simpa [push] using ht)
    obtain ⟨Q5, d5, q5⟩ := mem_app d4 q4 .bvar (by simpa [push] using he)
    refine ⟨Q5, ?_, _, q5⟩
    refine EngineLam.den_substD (as := [S]) (d := 4) (ρ := push e (push t (push b (push a (push SV ρ))))) ?_ ?_ ?_ d5
    · simp [eqT, Engine.apps, EngineLam.wfk, TySubst.sc_wfk hl, TySubst.sc_wfk hr]
    · intro i hi
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · intro j x hj ρ''
      cases j with
      | zero => simp at hj; subst hj; exact hS ρ''
      | succ j => simp at hj

/-- **a 2-binder generic at `α := S`** -/
theorem gen2_at (M : Model V env) {g : Name} {c : ConstantInfo} (hf : env.find? g = some c) {l r : Expr}
    (hrm : c.toConstantVal.type.resetMeta = gen2Stmt l r) (hl : sc 3 l = true) (hr : sc 3 r = true)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) {S : Expr} {SV : V} (hS : ∀ ρ', Denotes M.cval env φ ρ' S SV)
    (hSU : SV ∈ˢ univ 1) : ∀ {xs : List V}, MemL M φ [S, S] xs →
      Inhab M φ (pushAll xs.reverse ρ) (EngineLam.substD [S] 2 (eqT L1 (.bvar 2) l r))
  | _, .cons (x := t) hS3 ht (.cons (x := e) hS4 he .nil) => by
    obtain ⟨T, dT, hm⟩ := const_mem M hf φ ρ
    obtain ⟨t1, r1, m1, e1, h1, hr1⟩ := rm_fa hrm
    obtain ⟨t2, r2, m2, e2, h2, hr2⟩ := rm_fa hr1
    obtain ⟨t3, r3, m3, e3, h3, hr3⟩ := rm_fa hr2
    obtain rfl := (bf_sort _).inv h1
    obtain rfl := (show BF (.bvar 0) from trivial).inv h2
    obtain rfl := (show BF (.bvar 1) from trivial).inv h3
    have hB : BF (eqT L1 (.bvar 2) l r) := ⟨⟨⟨trivial, trivial⟩, sc_BF hl⟩, sc_BF hr⟩
    obtain rfl := hB.inv hr3
    rw [e1] at dT
    subst e2 e3
    rw [Denotes_functional (hS3 ρ) (hS ρ)] at ht
    rw [Denotes_functional (hS4 ρ) (hS ρ)] at he
    obtain ⟨Q1, d1, q1⟩ := mem_app dT hm (dT1 φ ρ) hSU
    obtain ⟨Q2, d2, q2⟩ := mem_app d1 q1 .bvar (by simpa [push] using ht)
    obtain ⟨Q3, d3, q3⟩ := mem_app d2 q2 .bvar (by simpa [push] using he)
    refine ⟨Q3, ?_, _, q3⟩
    refine EngineLam.den_substD (as := [S]) (d := 2) (ρ := push e (push t (push SV ρ))) ?_ ?_ ?_ d3
    · simp [eqT, Engine.apps, EngineLam.wfk, TySubst.sc_wfk hl, TySubst.sc_wfk hr]
    · intro i hi
      match i, hi with
      | 0, _ => rfl
      | 1, _ => rfl
    · intro j x hj ρ''
      cases j with
      | zero => simp at hj; subst hj; exact hS ρ''
      | succ j => simp at hj

/-- replacing the instance of an inhabited `ite` equation by one with the same value -/
theorem inhab_dec {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {u : Level} {S c d d' t e r : Expr}
    (h : Inhab M φ ρ (eqE u S (iteTC S c d t e) r))
    (hd : ∀ Z, Denotes M.cval env φ ρ d Z → Denotes M.cval env φ ρ d' Z) :
    Inhab M φ ρ (eqE u S (iteTC S c d' t e) r) := by
  obtain ⟨P, dP, y, hy⟩ := h
  obtain ⟨F1, R, dF1, dR, rfl⟩ := app_inv dP
  obtain ⟨F2, L, dF2, dL, rfl⟩ := app_inv dF1
  obtain ⟨G1, E, dG1, dE, rfl⟩ := app_inv (f := .app (.app (.app (.app (.const (nm "ite") [AddOne.L1]) S) c) d) t) dL
  obtain ⟨G2, Tv, dG2, dTv, rfl⟩ := app_inv dG1
  obtain ⟨G3, D, dG3, dD, rfl⟩ := app_inv dG2
  exact ⟨_, .app (.app dF2 (.app (.app (.app dG3 (hd _ dD)) dTv) dE)) dR, y, hy⟩

section
variable {ds : Array Declaration} (acc : Stores ds env) {M : Model V env} (hP : CvalParams M)
  (hnat : natLitSupported env = true) {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)}
  (heqs : EqsOk M eqs) (hthms : DeqOk ds tab eqs)
  (htabU : tab (nm2 "UInt64" "ofNat") = some ⟨[], [natC], u64C⟩) (G : GenStored env)
  {s : Sh} (hSty : HasTy tab eqs [] (trS s) (.sort L1))
include acc hP hnat htab heqs hthms htabU G hSty

/-- **every record of `iteThms s` is true** in a model of the prelude -/
theorem iteThm_true {t : Thm} (ht : t ∈ iteThms s) : ∀ φ ρ, Inhab M φ ρ t.stmt := by
  intro φ ρ
  obtain ⟨SV, U, dS0, dU, hSU0⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := ρ)
    (fun _ _ h => by simp at h) hSty
  cases dU
  have hS : ∀ ρ', Denotes M.cval env φ ρ' (trS s) SV := fun ρ' => closed_move (GenIte.sc_trS s) dS0
  have hSU : SV ∈ˢ univ 1 := by simpa [Level.eval, L1] using hSU0
  have hN : ∀ ρ', Denotes M.cval env φ ρ' natC (M.cval natName φ) := fun ρ' => Tiny.nat_den M hnat φ ρ'
  have hc4 : ∀ T ∈ [natC, natC, trS s, trS s], ∃ A, ∀ ρ', Denotes M.cval env φ ρ' T A := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨_, hN⟩
    · exact ⟨_, hN⟩
    · exact ⟨_, hS⟩
    · exact ⟨_, hS⟩
  have hc2 : ∀ T ∈ [trS s, trS s], ∃ A, ∀ ρ', Denotes M.cval env φ ρ' T A := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact ⟨_, hS⟩
    · exact ⟨_, hS⟩
  simp only [iteThms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨c, hf, hrm⟩ := G.lt
    exact inhab_piV [natC, natC, trS s, trS s] ρ hc4 fun xs hm => gen4_at M hf hrm rfl rfl φ ρ hS hSU hm
  · obtain ⟨c, hf, hrm⟩ := G.ct
    exact inhab_piV [trS s, trS s] ρ hc2 fun xs hm => gen2_at M hf hrm rfl rfl φ ρ hS hSU hm
  · obtain ⟨c, hf, hrm⟩ := G.cf
    exact inhab_piV [trS s, trS s] ρ hc2 fun xs hm => gen2_at M hf hrm rfl rfl φ ρ hS hSU hm
  · obtain ⟨c, hf, hrm⟩ := G.ltN
    exact inhab_piV [natC, natC, trS s, trS s] ρ hc4 fun xs hm => gen4_at M hf hrm rfl rfl φ ρ hS hSU hm
  · obtain ⟨c, hf, hrm⟩ := G.beq
    refine inhab_piV [natC, natC, trS s, trS s] ρ hc4 fun xs hm => ?_
    have hΓ : GammaOk M φ (pushAll xs.reverse ρ) [trS s, trS s, natC, natC] := hm.gamma
    have hu : ∀ i, [trS s, trS s, natC, natC][i]? = some natC →
        HasTy tab eqs [trS s, trS s, natC, natC] (u64ofC (.bvar i)) u64C := fun i hi =>
      HasTy.head (n := nm2 "UInt64" "ofNat") (us := []) (h := ⟨[], [natC], u64C⟩) (as := [.bvar i]) htabU rfl
        (.cons (.bvar hi) .nil)
    exact inhab_dec (gen4_at M hf hrm rfl rfl φ ρ hS hSU hm)
      (fun Z hZ => (deqU_iff acc hP hnat htab heqs hthms hΓ (hu 3 rfl) (hu 2 rfl) Z).mpr hZ)
  · obtain ⟨c, hf, hrm⟩ := G.beqN
    refine inhab_piV [natC, natC, trS s, trS s] ρ hc4 fun xs hm => ?_
    have hΓ : GammaOk M φ (pushAll xs.reverse ρ) [trS s, trS s, natC, natC] := hm.gamma
    exact inhab_dec (gen4_at M hf hrm rfl rfl φ ρ hS hSU hm)
      (fun Z hZ => (deqN_iff acc hP hnat htab heqs hthms hΓ (.bvar (i := 3) rfl) (.bvar (i := 2) rfl) Z).mpr hZ)

/-- the six theorem records of `iteThms s` -/
def iteRecs (s : Sh) : List (Name × Expr) := (iteThms s).map fun t => (t.n, t.stmt)

/-- **the `ite` records step**: the six records at shape `s` extend a model of the prelude, checker-free -/
theorem iteThms_step (hfr : ∀ p ∈ iteRecs s, env.find? p.1 = none) (hnd : ((iteRecs s).map (·.1)).Nodup)
    (hsc : ∀ p ∈ iteRecs s, p.1 ≠ falseName ∧ p.1 ≠ eqName ∧ EngineLam.wfk 0 p.2 = true ∧ ecl p.2 = true ∧
      ∀ q ∈ eqs, noC p.1 q.1 = true) :
    ∃ M' : Model V (extThms env (iteRecs s)), CvalParams M' ∧ natLitSupported (extThms env (iteRecs s)) = true ∧
      TabOk M' tab ∧ EqsOk M' eqs ∧
      (∀ n, n ∉ (iteRecs s).map (·.1) → M'.cval n = M.cval n) ∧
      (∀ φ ρ e v, Denotes M.cval env φ ρ e v → Denotes M'.cval (extThms env (iteRecs s)) φ ρ e v) :=
  thms_step (iteRecs s) hP hnat htab heqs hfr hnd hsc fun p hp => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact iteThm_true acc hP hnat htab heqs hthms htabU G hSty ht
end

end Bridge.Close
