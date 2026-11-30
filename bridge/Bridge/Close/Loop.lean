/- Bridge.Close.Loop (CLOSE-B-LOOPS): **fuel-loop program defs**, checker-free.

A fuel loop is stored as its `Nat.rec` translation (`Gen.genDef`):
`n := λ fuel ps. Nat.rec (λ _. Π ps, R) (λ ps. z') (λ k ih ps. s') fuel ps`, with the equations `n.zero`, `n.succ`.
The aux defs of the succ body `s` call `n` (every `ite` branch is one), so a loop is TWO steps:
the def, then (after the aux defs of `z` and `s`) the two equations.

* `nrec_typed`, `nrec_iota_zero`, `nrec_iota_succ`: typing and ι of `Nat.rec` at the set level, from the stored type
  of `Nat.rec` and the stored `nrec_zero` / `nrec_succ` (`Close.preludeX`), known up to binder data. The regimes of
  the function-typed binder domains come from `regime_of_two`.
* `eta_lamV`: η along a λ-telescope (`lamR_eta`).
* `loop_val_typed`, `loop_eqs_den`: the loop value over abstract minor bodies (typing; β, ι and η).
* `den_remap`: `Gen.remap` (the renaming of the translation, self-calls `n k` ↦ `ih`) on denotations.
* `zero_body`, `succ_body`: the minors' bodies from the N-forms (`sound`, `ntr`, `den_move`, `den_remap`).
* **`loop_def_step`**: the loop def with its ORIGINAL value extends the model, δ-faithfully.
* **`loop_eqs_true`, `loop_eqs_step`**: `n.zero` and `n.succ` are true, and extend the model.
* `LoopCk.mono`: the checks survive the model extensions between the two steps.
* `succTyped_of_temp`, `val_step`, `den_restrict`: the one semantic hypothesis, `SuccTyped`, reduced to a temp
  model; `LoopTemp.succTyped_fold` builds that model with CLOSE-B's record fold.

Hypotheses beyond `pdef_step`'s:
* `z` and `s` do not mention the fuel variable (`hwz`, `hws`). The translation's minors read the OUTER fuel, so
  otherwise the stored value does not satisfy the equations at all.
* `SuccTyped`: the succ minor's body is typed at every `ih`. `ntr` cannot give it before `n` exists;
  `LoopTemp.succTyped_fold` derives it.
The step's value / type / statements are `loopValX` / `piV …` / `stmtZ`, `stmtS`; that these are the generator's
(`tr (genDef …).1.val`, `defEqs`' statements) is a Bool `==` per program (`LoopDemo.loopCkB`), not a theorem. -/
import Bridge.Close.PDef

namespace Bridge.Close
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open Bridge.Real.NanoDen (nm nm2)
open Bridge.Real.Tiny (natC succC)

universe w
variable {V : Type w} [SetTheory V] {env : Env}

/-! ## `Nat.rec` at the set level -/

def nrecKB : Expr := .app (.bvar 3) (.app succC (.bvar 1))
/-- the succ minor's type, in the context (motive, zero) -/
def nrecTk : Expr := pi natC (pi (.app (.bvar 2) (.bvar 0)) nrecKB)
/-- `Nat.rec.{u} : ∀ (motive : Nat → Sort u) (zero : motive Nat.zero) (succ : ∀ n, motive n → motive n.succ) (t : Nat),
  motive t`, the pinned type with its binder data reset -/
def nrecTyD (ru : Name) : Expr :=
  pi (pi natC (.sort (.param ru))) (pi (.app (.bvar 0) zeroT) (pi nrecTk (pi natC (.app (.bvar 3) (.bvar 0)))))

/-- the denotations of `Nat`, `Nat.zero`, `Nat.succ` -/
structure NatSem (M : Model V env) (φ : LevelParam → Nat) (NV Z0 SU : V) : Prop where
  dN : ∀ ρ, Denotes M.cval env φ ρ natC NV
  dZ : ∀ ρ, Denotes M.cval env φ ρ zeroT Z0
  dS : ∀ ρ, Denotes M.cval env φ ρ succC SU
  hZ : Z0 ∈ˢ NV
  hS : ∀ k, k ∈ˢ NV → app SU k ∈ˢ NV

/-- **the three minor binders of a `Nat.rec`-shaped telescope, walked at our values**. The telescope is known up to
binder data; the motive's sort denotes `univ 1`. -/
theorem nrec_walk {M : Model V env} {φ : LevelParam → Nat} {ρ : BVarIdx → V} {NV Z0 SU : V}
    (hN : NatSem M φ NV Z0 SU) {sM bd : Expr} {m1 m2 m3 m11 m31 m32 : BinderMeta} {T C Mv z s : V}
    (dT : Denotes M.cval env φ ρ (.forallE (.forallE natC sM m11) (.forallE (.app (.bvar 0) zeroT)
      (.forallE (.forallE natC (.forallE (.app (.bvar 2) (.bvar 0)) nrecKB m32) m31) bd m3) m2) m1) T)
    (hC : C ∈ˢ T) (hsM : ∀ ρ', Denotes M.cval env φ ρ' sM (univ 1))
    (hMv : Mv ∈ˢ piR 1 NV (fun _ => univ 1)) (hz : z ∈ˢ app Mv Z0)
    (hs : s ∈ˢ piR 1 NV (fun k => piR 1 (app Mv k) (fun _ => app Mv (app SU k)))) :
    ∃ Q, Denotes M.cval env φ (push s (push z (push Mv ρ))) bd Q ∧ app (app (app C Mv) z) s ∈ˢ Q := by
  have hZm := hN.hZ
  -- the motive's domain is in regime 1
  obtain ⟨Am, Bm, dAm, hBm, -, rfl⟩ := Bridge.pi_inv dT
  obtain ⟨NV', Bs, dN', hBs, -, eAm⟩ := Bridge.pi_inv dAm
  obtain rfl := Denotes_functional (hN.dN ρ) dN'
  have hs1 : ∀ x, x ∈ˢ NV → Bs x = univ 1 := fun x hx => Denotes_functional (hBs x hx) (hsM _)
  have hr11 : regime φ m11.pw ≠ 0 :=
    regime_of_two dAm dN' hZm (hBs Z0 hZm) (by rw [hs1 Z0 hZm]; exact empty_mem_univ 1)
      (by rw [hs1 Z0 hZm]; exact unitSet_mem_univ 1) empty_ne_unit
  have eAm' : Am = piR 1 NV (fun _ => univ 1) := by
    rw [eAm, regime_one hr11]; exact piR_congr (fun x hx => hs1 x hx)
  have hMv' : Mv ∈ˢ Am := eAm' ▸ hMv
  -- the succ binder's domain is in regime 1: a witness motive with values in `univ 0`
  let Mw : V := lamR 1 NV (fun _ => univ 0)
  have hMw : Mw ∈ˢ Am := eAm' ▸ lamR_mem (fun _ _ => univ_mem_univ 0)
  have hMwa : ∀ x, x ∈ˢ NV → app Mw x = univ 0 := fun x hx => app_lamR_pos Nat.one_ne_zero hx
  obtain ⟨Az, Bz, dAz, hBz, -, -⟩ := Bridge.pi_inv (hBm Mw hMw)
  have eAz : Az = univ 0 := by
    have := Denotes_functional dAz (.app .bvar (hN.dZ _)); simpa [push, hMwa Z0 hZm] using this
  subst eAz
  obtain ⟨Ak, -, dAk, -, -, -⟩ := Bridge.pi_inv (hBz empty (empty_mem_univ 0))
  obtain ⟨A1, B1, dA1, hB1, -, eAk⟩ := Bridge.pi_inv dAk
  obtain rfl := Denotes_functional (hN.dN _) dA1
  obtain ⟨A2, B2, dA2, hB2, -, eB1⟩ := Bridge.pi_inv (hB1 Z0 hZm)
  have eA2 : A2 = univ 0 := by
    have := Denotes_functional dA2 (.app .bvar .bvar); simpa [push, hMwa Z0 hZm] using this
  subst eA2
  have hB2w : ∀ y, y ∈ˢ (univ 0 : V) → B2 y = univ 0 := fun y hy => by
    have := Denotes_functional (hB2 y hy) (.app .bvar (.app (hN.dS _) .bvar))
    simpa [push, hMwa _ (hN.hS Z0 hZm)] using this
  have he0 : (empty : V) ∈ˢ univ 0 := empty_mem_univ 0
  have hr32 : regime φ m32.pw ≠ 0 :=
    regime_of_two (hB1 Z0 hZm) dA2 he0 (hB2 empty he0) (by rw [hB2w _ he0]; exact empty_mem_univ 0)
      (by rw [hB2w _ he0]; exact unitSet_mem_univ 0) empty_ne_unit
  have eB1' : B1 Z0 = piR 1 (univ 0) (fun _ => univ 0) := by
    rw [eB1, regime_one hr32]; exact piR_congr hB2w
  have hr31 : regime φ m31.pw ≠ 0 :=
    regime_of_two dAk dA1 hZm (hB1 Z0 hZm) (y₁ := lamR 1 (univ 0) (fun _ => empty))
      (y₂ := lamR 1 (univ 0) (fun _ => unitSet))
      (by rw [eB1']; exact lamR_mem (fun _ _ => empty_mem_univ 0))
      (by rw [eB1']; exact lamR_mem (fun _ _ => unitSet_mem_univ 0))
      (graph_ne he0 empty_ne_unit)
  -- the walk at our values
  obtain ⟨Q1, d1, m1'⟩ := mem_app dT hC dAm hMv'
  obtain ⟨Q2, d2, m2'⟩ := mem_app d1 m1' (.app .bvar (hN.dZ _)) (by simpa [push] using hz)
  obtain ⟨Ak', -, dAk', -, -, -⟩ := Bridge.pi_inv d2
  obtain ⟨A1', B1', dA1', hB1', -, eAk'⟩ := Bridge.pi_inv dAk'
  obtain rfl := Denotes_functional (hN.dN _) dA1'
  have eB1'' : ∀ x, x ∈ˢ NV → B1' x = piR 1 (app Mv x) (fun _ => app Mv (app SU x)) := by
    intro x hx
    obtain ⟨A2', B2', dA2', hB2', -, eB⟩ := Bridge.pi_inv (hB1' x hx)
    have eA2' : A2' = app Mv x := by have := Denotes_functional dA2' (.app .bvar .bvar); simpa [push] using this
    subst eA2'
    rw [eB, regime_one hr32]
    exact piR_congr fun y hy => by
      have := Denotes_functional (hB2' y hy) (.app .bvar (.app (hN.dS _) .bvar)); simpa [push] using this
  have hs' : s ∈ˢ Ak' := by rw [eAk', regime_one hr31, piR_congr eB1'']; exact hs
  obtain ⟨Q3, d3, m3'⟩ := mem_app d2 m2' dAk' hs'
  exact ⟨Q3, d3, m3'⟩

theorem bf_nrecKB : BF nrecKB := ⟨trivial, trivial, trivial⟩

/-- the inversion of a stored telescope with the `Nat.rec` minor binders -/
theorem nrec_rm {e sM bd : Expr}
    (h : e.resetMeta = pi (pi natC sM) (pi (.app (.bvar 0) zeroT) (pi nrecTk bd))) (hsM : BF sM) :
    ∃ (m1 m2 m3 m11 m31 m32 : BinderMeta) (bd' : Expr), bd'.resetMeta = bd ∧
      e = .forallE (.forallE natC sM m11) (.forallE (.app (.bvar 0) zeroT)
        (.forallE (.forallE natC (.forallE (.app (.bvar 2) (.bvar 0)) nrecKB m32) m31) bd' m3) m2) m1 := by
  obtain ⟨tm, r1, m1, e1, htm, hr1⟩ := rm_fa h
  obtain ⟨tz, r2, m2, e2, htz, hr2⟩ := rm_fa hr1
  obtain ⟨ts, r3, m3, e3, hts, hr3⟩ := rm_fa hr2
  obtain ⟨tmd, tms, m11, e11, htmd, htms⟩ := rm_fa htm
  obtain ⟨k1, kr, m31, e31, hk1, hkr⟩ := rm_fa hts
  obtain ⟨k2, kb, m32, e32, hk2, hkb⟩ := rm_fa hkr
  obtain rfl := (show BF natC from trivial).inv htmd
  obtain rfl := hsM.inv htms
  obtain rfl := (show BF (.app (.bvar 0) zeroT) from ⟨trivial, trivial⟩).inv htz
  obtain rfl := (show BF natC from trivial).inv hk1
  obtain rfl := (show BF (.app (.bvar 2) (.bvar 0)) from ⟨trivial, trivial⟩).inv hk2
  obtain rfl := bf_nrecKB.inv hkb
  subst e1 e2 e3 e11 e31 e32
  exact ⟨m1, m2, m3, m11, m31, m32, r3, hr3, rfl⟩

/-- **`Nat.rec` is typed** (set level), from its stored type -/
theorem nrec_typed (M : Model V env) {c : ConstantInfo} {rn ru : Name} (hf : env.find? rn = some c)
    (hrm : c.toConstantVal.type.resetMeta = nrecTyD ru) (ψ : LevelParam → Nat) (hu : ψ ru = 1)
    {NV Z0 SU : V} (hN : NatSem M ψ NV Z0 SU) {Mv z s t : V}
    (hMv : Mv ∈ˢ piR 1 NV (fun _ => univ 1)) (hz : z ∈ˢ app Mv Z0)
    (hs : s ∈ˢ piR 1 NV (fun k => piR 1 (app Mv k) (fun _ => app Mv (app SU k)))) (ht : t ∈ˢ NV) :
    app (app (app (app (M.cval rn ψ) Mv) z) s) t ∈ˢ app Mv t := by
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨T, dT, hm⟩ := const_mem M hf ψ ρ
  obtain ⟨m1, m2, m3, m11, m31, m32, bd', hbd, e⟩ := nrec_rm hrm trivial
  obtain ⟨tt, b4, m4, e4, htt, hb4⟩ := rm_fa hbd
  obtain rfl := (show BF natC from trivial).inv htt
  obtain rfl := (show BF (.app (.bvar 3) (.bvar 0)) from ⟨trivial, trivial⟩).inv hb4
  subst e4
  rw [e] at dT
  obtain ⟨Q3, d3, m3'⟩ := nrec_walk hN dT hm (fun ρ' => by
    have := Denotes.sort (cval := M.cval) (env := env) (φ := ψ) (ρ := ρ') (u := .param ru)
    simpa [Level.eval, hu] using this) hMv hz hs
  obtain ⟨Q4, d4, m4'⟩ := mem_app d3 m3' (hN.dN _) ht
  have eQ4 : Q4 = app Mv t := by have := Denotes_functional d4 (.app .bvar .bvar); simpa [push] using this
  rw [← eQ4]; exact m4'

theorem dT1 {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} (ρ : BVarIdx → V) :
    Denotes cval env φ ρ T1 (univ 1) := by
  have := Denotes.sort (cval := cval) (env := env) (φ := φ) (ρ := ρ) (u := L1); simpa [Level.eval, L1, T1] using this

/-- **ι for `Nat.rec` at `Nat.zero`** from the stored `nrec_zero` (set level) -/
theorem nrec_iota_zero (M : Model V env) {c : ConstantInfo} {zn : Name} (hf : env.find? zn = some c)
    (hrm : c.toConstantVal.type.resetMeta = nrecZeroStmt) (φ : LevelParam → Nat)
    {NV Z0 SU : V} (hN : NatSem M φ NV Z0 SU) {Mv z s Rc E : V}
    (hMv : Mv ∈ˢ piR 1 NV (fun _ => univ 1)) (hz : z ∈ˢ app Mv Z0)
    (hs : s ∈ˢ piR 1 NV (fun k => piR 1 (app Mv k) (fun _ => app Mv (app SU k))))
    (hRc : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm2 "Nat" "rec") [L1]) Rc)
    (hE : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm "Eq") [L1]) E)
    (hlhs : app (app (app (app Rc Mv) z) s) Z0 ∈ˢ app Mv Z0) :
    app (app (app (app Rc Mv) z) s) Z0 = z := by
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨T, dT, hm⟩ := const_mem M hf φ ρ
  have hbdBF : BF (eqT L1 (.app (.bvar 2) zeroT) (nrecT (.bvar 2) (.bvar 1) (.bvar 0) zeroT) (.bvar 1)) := by
    simp [eqT, nrecT, zeroT, Engine.apps, BF]
  obtain ⟨m1, m2, m3, m11, m31, m32, bd', hbd, e⟩ := nrec_rm (sM := T1) (bd := eqT L1 (.app (.bvar 2) zeroT)
    (nrecT (.bvar 2) (.bvar 1) (.bvar 0) zeroT) (.bvar 1)) hrm trivial
  obtain rfl := hbdBF.inv hbd
  rw [e] at dT
  obtain ⟨Q3, d3, m3'⟩ := nrec_walk hN dT hm dT1 hMv hz hs
  have hSu : app Mv Z0 ∈ˢ univ (Level.eval φ L1) := by
    have := app_mem_piR hMv hN.hZ (fun h => absurd h Nat.one_ne_zero); simpa [Level.eval, L1] using this
  have deq : Denotes M.cval env φ (push s (push z (push Mv ρ))) (eqT L1 (.app (.bvar 2) zeroT)
      (nrecT (.bvar 2) (.bvar 1) (.bvar 0) zeroT) (.bvar 1)) _ :=
    .app (.app (.app (hE _) (.app .bvar (hN.dZ _))) (.app (.app (.app (.app (hRc _) .bvar) .bvar) .bvar) (hN.dZ _)))
      .bvar
  rw [Denotes_functional d3 deq] at m3'
  simp only [push] at m3'
  rw [M.eq_equality L1 φ ρ E _ _ _ (hE ρ) hSu hlhs hz] at m3'
  exact eq_of_mem_eqv m3'

/-- **ι for `Nat.rec` at `Nat.succ k`** from the stored `nrec_succ` (set level) -/
theorem nrec_iota_succ (M : Model V env) {c : ConstantInfo} {sn : Name} (hf : env.find? sn = some c)
    (hrm : c.toConstantVal.type.resetMeta = nrecSuccStmt) (φ : LevelParam → Nat)
    {NV Z0 SU : V} (hN : NatSem M φ NV Z0 SU) {Mv z s k Rc E : V}
    (hMv : Mv ∈ˢ piR 1 NV (fun _ => univ 1)) (hz : z ∈ˢ app Mv Z0)
    (hs : s ∈ˢ piR 1 NV (fun k => piR 1 (app Mv k) (fun _ => app Mv (app SU k)))) (hk : k ∈ˢ NV)
    (hRc : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm2 "Nat" "rec") [L1]) Rc)
    (hE : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm "Eq") [L1]) E)
    (hty : ∀ t, t ∈ˢ NV → app (app (app (app Rc Mv) z) s) t ∈ˢ app Mv t) :
    app (app (app (app Rc Mv) z) s) (app SU k) = app (app s k) (app (app (app (app Rc Mv) z) s) k) := by
  let ρ : BVarIdx → V := fun _ => empty
  obtain ⟨T, dT, hm⟩ := const_mem M hf φ ρ
  have hbdBF : BF (eqT L1 (.app (.bvar 3) (succT (.bvar 0))) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (succT (.bvar 0)))
      (.app (.app (.bvar 1) (.bvar 0)) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))) := by
    simp [eqT, nrecT, succT, succC, Engine.apps, BF]
  obtain ⟨m1, m2, m3, m11, m31, m32, bd', hbd, e⟩ := nrec_rm (sM := T1) (bd := pi natC (eqT L1
    (.app (.bvar 3) (succT (.bvar 0))) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (succT (.bvar 0)))
    (.app (.app (.bvar 1) (.bvar 0)) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))) hrm trivial
  obtain ⟨tt, b4, m4, e4, htt, hb4⟩ := rm_fa hbd
  obtain rfl := (show BF natC from trivial).inv htt
  obtain rfl := hbdBF.inv hb4
  subst e4
  rw [e] at dT
  obtain ⟨Q3, d3, m3'⟩ := nrec_walk hN dT hm dT1 hMv hz hs
  obtain ⟨Q4, d4, m4'⟩ := mem_app d3 m3' (hN.dN _) hk
  have hsk := hN.hS k hk
  have hSu : app Mv (app SU k) ∈ˢ univ (Level.eval φ L1) := by
    have := app_mem_piR hMv hsk (fun h => absurd h Nat.one_ne_zero); simpa [Level.eval, L1] using this
  have drec : ∀ {a : Expr} {x : V}, Denotes M.cval env φ (push k (push s (push z (push Mv ρ)))) a x →
      Denotes M.cval env φ (push k (push s (push z (push Mv ρ)))) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) a)
        (app (app (app (app Rc Mv) z) s) x) := fun da => .app (.app (.app (.app (hRc _) .bvar) .bvar) .bvar) da
  have deq : Denotes M.cval env φ (push k (push s (push z (push Mv ρ)))) (eqT L1 (.app (.bvar 3) (succT (.bvar 0)))
      (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (succT (.bvar 0)))
      (.app (.app (.bvar 1) (.bvar 0)) (nrecT (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)))) _ :=
    .app (.app (.app (hE _) (.app .bvar (.app (hN.dS _) .bvar))) (drec (.app (hN.dS _) .bvar)))
      (.app (.app .bvar .bvar) (drec .bvar))
  have h1 : app s k ∈ˢ piR 1 (app Mv k) (fun _ => app Mv (app SU k)) :=
    app_mem_piR hs hk (fun h => absurd h Nat.one_ne_zero)
  have hrhs : app (app s k) (app (app (app (app Rc Mv) z) s) k) ∈ˢ app Mv (app SU k) :=
    app_mem_piR h1 (hty k hk) (fun h => absurd h Nat.one_ne_zero)
  rw [Denotes_functional d4 deq] at m4'
  simp only [push] at m4'
  rw [M.eq_equality L1 φ ρ E _ _ _ (hE ρ) hSu (hty _ hsk) hrhs] at m4'
  exact eq_of_mem_eqv m4'


/-! ## telescopes: closed `∀`, application, η -/

theorem piV_den {M : Model V env} {φ : LevelParam → Nat} {S : Expr} {SV : V}
    (hS : ∀ ρ, Denotes M.cval env φ ρ S SV) :
    ∀ (Ts : List Expr), (∀ T ∈ Ts, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A) →
      ∃ P, ∀ ρ, Denotes M.cval env φ ρ (piV Ts S) P
  | [], _ => ⟨SV, hS⟩
  | T :: Ts, hT => by
    obtain ⟨A, hA⟩ := hT T List.mem_cons_self
    obtain ⟨P', hP'⟩ := piV_den hS Ts (fun T' h => hT T' (List.mem_cons_of_mem _ h))
    refine ⟨_, fun ρ => Denotes.pi (m := ⟨.never⟩) (hA ρ) (B := fun _ => P') (fun x _ => hP' _) ?_⟩
    rw [EngineLam.regime_never]; intro h; cases h

theorem appN_mem {M : Model V env} {φ : LevelParam → Nat} {S : Expr} {SV : V}
    (hS : ∀ ρ, Denotes M.cval env φ ρ S SV) {Ts : List Expr} {xs : List V} (hm : MemL M φ Ts xs) :
    ∀ {ρ : BVarIdx → V} {P G : V}, Denotes M.cval env φ ρ (piV Ts S) P → G ∈ˢ P → appN G xs ∈ˢ SV := by
  induction hm with
  | nil => intro ρ P G hP hG; rw [Denotes_functional hP (hS ρ)] at hG; exact hG
  | cons hA hx hr ih =>
    intro ρ P G hP hG
    obtain ⟨Bx, dB, hm'⟩ := mem_app hP hG (hA ρ) hx
    exact ih dB hm'

theorem den_bvar_len {M : Model V env} {φ : LevelParam → Nat} (x : V) (ρ : BVarIdx → V) (xs : List V) :
    Denotes M.cval env φ (pushAll xs.reverse (push x ρ)) (.bvar xs.length) x := by
  have e := pushAll_len (V := V) x ρ xs.reverse
  rw [List.length_reverse] at e
  have hb := Denotes.bvar (cval := M.cval) (env := env) (φ := φ) (ρ := pushAll xs.reverse (push x ρ)) (i := xs.length)
  rwa [e] at hb

/-- **η along a λ-telescope**: `λ Ts. g Ts` denotes what `g` does, when that lies in `∀ Ts, S` -/
theorem eta_lamV {M : Model V env} {φ : LevelParam → Nat} {S : Expr} :
    ∀ (Ts : List Expr) (ρ : BVarIdx → V) (g : Expr) (G P X : V),
      (∀ T ∈ Ts, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A) →
      Denotes M.cval env φ ρ (piV Ts S) P → G ∈ˢ P →
      (∀ xs, MemL M φ Ts xs → Denotes M.cval env φ (pushAll xs.reverse ρ) g G) →
      Denotes M.cval env φ ρ (Gen.lamV Ts (apps g (GenNorm.bvarsE Ts.length))) X → X = G
  | [], ρ, g, G, P, X, _, _, _, hg, hX => Denotes_functional hX (hg [] .nil)
  | T :: Ts, ρ, g, G, P, X, hT, hP, hG, hg, hX => by
    obtain ⟨A, hA⟩ := hT T List.mem_cons_self
    obtain ⟨A', F, dA', hF, -, rfl⟩ := Bridge.lam_inv hX
    obtain rfl := Denotes_functional (hA ρ) dA'
    obtain ⟨A'', B, dA'', hB, h0, rfl⟩ := Bridge.pi_inv hP
    obtain rfl := Denotes_functional (hA ρ) dA''
    have hFx : ∀ x, x ∈ˢ A → F x = app G x := fun x hx => by
      refine eta_lamV Ts (push x ρ) (.app g (.bvar Ts.length)) (app G x) (B x) (F x)
        (fun T' h => hT T' (List.mem_cons_of_mem _ h)) (hB x hx) ?_ (fun xs hm => ?_) (hF x hx)
      · exact app_mem_piR hG hx (fun hr y hy => by rw [← univ_zero]; exact h0 hr y hy)
      · have h1 := hg (x :: xs) (.cons hA hx hm)
        rw [pushAll_cons] at h1
        refine .app h1 ?_
        rw [hm.length]; exact den_bvar_len x ρ xs
    rw [lamR_congr hFx]
    exact lamR_eta hG

/-! ## the loop value over abstract minor bodies -/

/-- `Nat.rec.{1} (λ _. ∀ Rs, R) (λ Rs. zb) (λ k ih Rs. sb)` -/
def loopHead (Rs : List Expr) (R zb sb : Expr) : Expr :=
  .app (.app (.app (.const (nm2 "Nat" "rec") [L1]) (lam natC (piV Rs R))) (Gen.lamV Rs zb))
    (Gen.lamV (natC :: piV Rs R :: Rs) sb)
/-- `λ fuel Rs. Nat.rec … fuel Rs`: the stored value of a fuel loop -/
def loopVal (Rs : List Expr) (R zb sb : Expr) : Expr :=
  Gen.lamV (natC :: Rs) (apps (.app (loopHead Rs R zb sb) (.bvar Rs.length)) (GenNorm.bvarsE Rs.length))

/-- the hypotheses on a loop's pieces, in a model -/
structure LoopHyp (M : Model V env) (φ : LevelParam → Nat) (NV Z0 SU : V) (ru : Name) (cR : ConstantInfo)
    (Rs : List Expr)
    (R zb sb : Expr) (RV P : V) : Prop where
  hN : ∀ ψ, NatSem M ψ NV Z0 SU
  hfR : env.find? (nm2 "Nat" "rec") = some cR
  hrmR : cR.toConstantVal.type.resetMeta = nrecTyD ru
  hlpR : cR.toConstantVal.levelParams = [ru]
  hRs : ∀ T ∈ Rs, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A
  hR : ∀ ρ, Denotes M.cval env φ ρ R RV
  hPi : ∀ ρ, Denotes M.cval env φ ρ (piV Rs R) P
  hPU : P ∈ˢ univ 1
  hwZ : EngineLam.wfk 0 (Gen.lamV Rs zb) = true
  hwS : EngineLam.wfk 0 (Gen.lamV (natC :: piV Rs R :: Rs) sb) = true
  hz : ∀ ρ xs, MemL M φ Rs xs → ∃ Y, Denotes M.cval env φ (pushAll xs.reverse ρ) zb Y ∧ Y ∈ˢ RV
  hs : ∀ ρ k ih xs, k ∈ˢ NV → ih ∈ˢ P → MemL M φ Rs xs →
    ∃ Y, Denotes M.cval env φ (pushAll xs.reverse (push ih (push k ρ))) sb Y ∧ Y ∈ˢ RV

/-- the three fixed arguments of the loop's `Nat.rec`, and its typing at every fuel -/
theorem loop_head {M : Model V env} {φ : LevelParam → Nat} {NV Z0 SU : V} {ru : Name} {cR : ConstantInfo} {Rs : List Expr}
    {R zb sb : Expr} {RV P : V} (h : LoopHyp M φ NV Z0 SU ru cR Rs R zb sb RV P) :
    ∃ Rc zv sv : V, (∀ ρ, Denotes M.cval env φ ρ (.const (nm2 "Nat" "rec") [L1]) Rc) ∧
      lamR 1 NV (fun _ => P) ∈ˢ piR 1 NV (fun _ => univ 1) ∧
      zv ∈ˢ app (lamR 1 NV (fun _ => P)) Z0 ∧
      sv ∈ˢ piR 1 NV (fun k => piR 1 (app (lamR 1 NV (fun _ => P)) k)
        (fun _ => app (lamR 1 NV (fun _ => P)) (app SU k))) ∧
      (∀ ρ, Denotes M.cval env φ ρ (Gen.lamV Rs zb) zv) ∧
      (∀ ρ, Denotes M.cval env φ ρ (Gen.lamV (natC :: piV Rs R :: Rs) sb) sv) ∧
      (∀ ρ, Denotes M.cval env φ ρ (loopHead Rs R zb sb) (app (app (app Rc (lamR 1 NV (fun _ => P))) zv) sv)) ∧
      ∀ t, t ∈ˢ NV → app (app (app (app Rc (lamR 1 NV (fun _ => P))) zv) sv) t ∈ˢ P := by
  have hN := h.hN φ
  let ρ0 : BVarIdx → V := fun _ => empty
  have hMva : ∀ x, x ∈ˢ NV → app (lamR 1 NV (fun _ => P)) x = P := fun x hx => app_lamR_pos Nat.one_ne_zero hx
  have hmv : ∀ {e : Expr} {Y : V}, EngineLam.wfk 0 e = true → Denotes M.cval env φ ρ0 e Y →
      ∀ ρ, Denotes M.cval env φ ρ e Y := fun hw hd ρ =>
    EngineLam.den_move hw (fun i hi => absurd hi (Nat.not_lt_zero i)) hd
  -- zero minor
  obtain ⟨zv, Pz, dz, dPz, hzm⟩ := lamV_mem h.hR Rs ρ0 h.hRs (fun xs hm => h.hz ρ0 xs hm)
  rw [Denotes_functional dPz (h.hPi ρ0)] at hzm
  -- succ minor
  have hTs' : ∀ T ∈ natC :: piV Rs R :: Rs, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A := by
    intro T hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact ⟨NV, hN.dN⟩
    · rcases List.mem_cons.mp hT with rfl | hT
      · exact ⟨P, h.hPi⟩
      · exact h.hRs T hT
  obtain ⟨sv, Ps, ds, dPs, hsm⟩ := lamV_mem h.hR (natC :: piV Rs R :: Rs) ρ0 hTs' (fun ys hm => by
    cases hm with
    | cons hA hk hm' =>
      cases hm' with
      | cons hA2 hih hr =>
        rw [pushAll_cons, pushAll_cons]
        rw [Denotes_functional (hA ρ0) (hN.dN ρ0)] at hk
        rw [Denotes_functional (hA2 ρ0) (h.hPi ρ0)] at hih
        exact h.hs ρ0 _ _ _ hk hih hr)
  have ePs : Ps = piR 1 NV (fun _ => piR 1 P (fun _ => P)) := by
    obtain ⟨A1, B1, dA1, hB1, -, rfl⟩ := Bridge.pi_inv dPs
    obtain rfl := Denotes_functional (hN.dN _) dA1
    rw [EngineLam.regime_never]
    refine piR_congr fun k hk => ?_
    obtain ⟨A2, B2, dA2, hB2, -, eB⟩ := Bridge.pi_inv (hB1 k hk)
    obtain rfl := Denotes_functional (h.hPi _) dA2
    rw [eB, EngineLam.regime_never]
    exact piR_congr fun x hx => Denotes_functional (hB2 x hx) (h.hPi _)
  rw [ePs] at hsm
  have dMv : ∀ ρ, Denotes M.cval env φ ρ (lam natC (piV Rs R)) (lamR 1 NV (fun _ => P)) := fun ρ => by
    have := Denotes.lam (m := ⟨.never⟩) (hN.dN ρ) (F := fun _ => P) (fun x _ => h.hPi (push x ρ))
      (by rw [EngineLam.regime_never]; intro h0; cases h0)
    rwa [EngineLam.regime_never] at this
  have dRc : ∀ ρ, Denotes M.cval env φ ρ (.const (nm2 "Nat" "rec") [L1])
      (M.cval (nm2 "Nat" "rec") (Level.substFn φ [ru] [L1])) := fun ρ => by
    have := Denotes.const (cval := M.cval) (φ := φ) (ρ := ρ) (us := [L1]) h.hfR (by rw [h.hlpR]; rfl)
    rwa [h.hlpR] at this
  have hMvm : lamR 1 NV (fun _ => P) ∈ˢ piR 1 NV (fun _ => univ 1) := lamR_mem (fun _ _ => h.hPU)
  have hzm' : zv ∈ˢ app (lamR 1 NV (fun _ => P)) Z0 := by rw [hMva Z0 hN.hZ]; exact hzm
  have hsm' : sv ∈ˢ piR 1 NV (fun k => piR 1 (app (lamR 1 NV (fun _ => P)) k)
      (fun _ => app (lamR 1 NV (fun _ => P)) (app SU k))) := by
    rw [piR_congr (B' := fun _ => piR 1 P (fun _ => P)) fun k hk => by rw [hMva k hk, hMva _ (hN.hS k hk)]]
    exact hsm
  refine ⟨_, zv, sv, dRc, hMvm, hzm', hsm', hmv h.hwZ dz, hmv h.hwS ds,
    fun ρ => .app (.app (.app (dRc ρ) (dMv ρ)) (hmv h.hwZ dz ρ)) (hmv h.hwS ds ρ), fun t ht => ?_⟩
  have := nrec_typed M h.hfR h.hrmR (Level.substFn φ [ru] [L1]) (by simp [Level.substFn, Level.eval, L1])
    (h.hN _) hMvm hzm' hsm' ht
  rwa [hMva t ht] at this

/-- the loop's body at a fuel and arguments -/
theorem loop_body {M : Model V env} {φ : LevelParam → Nat} {Rs : List Expr} {R zb sb : Expr}
    {H3 : V} (hH : ∀ ρ, Denotes M.cval env φ ρ (loopHead Rs R zb sb) H3) {ρ : BVarIdx → V} {f : V} {xs : List V}
    (hl : Rs.length = xs.length) :
    Denotes M.cval env φ (pushAll xs.reverse (push f ρ))
      (apps (.app (loopHead Rs R zb sb) (.bvar Rs.length)) (GenNorm.bvarsE Rs.length)) (appN (app H3 f) xs) := by
  rw [hl]
  exact den_apps (.app (hH _) (den_bvar_len f ρ xs)) (den_bvarsE xs (push f ρ))

/-- **(d) the loop's stored value is typed** -/
theorem loop_val_typed {M : Model V env} {φ : LevelParam → Nat} {NV Z0 SU : V} {ru : Name} {cR : ConstantInfo} {Rs : List Expr}
    {R zb sb : Expr} {RV P : V} (h : LoopHyp M φ NV Z0 SU ru cR Rs R zb sb RV P) (ρ : BVarIdx → V) :
    ∃ X Pt, Denotes M.cval env φ ρ (loopVal Rs R zb sb) X ∧ Denotes M.cval env φ ρ (piV (natC :: Rs) R) Pt ∧
      X ∈ˢ Pt := by
  obtain ⟨Rc, zv, sv, -, -, -, -, -, -, hH, hty⟩ := loop_head h
  refine lamV_mem h.hR (natC :: Rs) ρ (fun T hT => ?_) (fun ys hm => ?_)
  · rcases List.mem_cons.mp hT with rfl | hT
    · exact ⟨NV, (h.hN φ).dN⟩
    · exact h.hRs T hT
  · cases hm with
    | cons hA hf hr =>
      rw [Denotes_functional (hA ρ) ((h.hN φ).dN ρ)] at hf
      rw [pushAll_cons]
      exact ⟨_, loop_body hH hr.length, appN_mem h.hR hr (h.hPi ρ) (hty _ hf)⟩

/-- **the loop's value computes**: at `Nat.zero` it is the zero minor's body; at `Nat.succ k` the succ minor's body
with the recursive value `F k` (η) in the `ih` slot -/
theorem loop_eqs_den {M : Model V env} {φ : LevelParam → Nat} {NV Z0 SU : V} {ru : Name} {cR : ConstantInfo} {Rs : List Expr}
    {R zb sb : Expr} {RV P : V} (h : LoopHyp M φ NV Z0 SU ru cR Rs R zb sb RV P)
    {cZ cS : ConstantInfo} {zn sn : Name} (hfZ : env.find? zn = some cZ)
    (hrmZ : cZ.toConstantVal.type.resetMeta = nrecZeroStmt) (hfS : env.find? sn = some cS)
    (hrmS : cS.toConstantVal.type.resetMeta = nrecSuccStmt) {E : V}
    (hE : ∀ ρ', Denotes M.cval env φ ρ' (.const (nm "Eq") [L1]) E)
    {F : V} (hF : ∀ ρ, Denotes M.cval env φ ρ (loopVal Rs R zb sb) F) :
    (∀ ρ xs, MemL M φ Rs xs → Denotes M.cval env φ (pushAll xs.reverse ρ) zb (appN (app F Z0) xs)) ∧
    (∀ ρ k xs, k ∈ˢ NV → MemL M φ Rs xs → app F k ∈ˢ P ∧
      Denotes M.cval env φ (pushAll xs.reverse (push (app F k) (push k ρ))) sb (appN (app F (app SU k)) xs)) := by
  obtain ⟨Rc, zv, sv, dRc, hMvm, hzm, hsm, dz, ds, hH, hty⟩ := loop_head h
  have hN := h.hN φ
  have hMva : ∀ x, x ∈ˢ NV → app (lamR 1 NV (fun _ => P)) x = P := fun x hx => app_lamR_pos Nat.one_ne_zero hx
  have hty' : ∀ t, t ∈ˢ NV → app (app (app (app Rc (lamR 1 NV (fun _ => P))) zv) sv) t ∈ˢ
      app (lamR 1 NV (fun _ => P)) t := fun t ht => by rw [hMva t ht]; exact hty t ht
  let ρ0 : BVarIdx → V := fun _ => empty
  -- β and η for `F`
  have hβ : ∀ f xs, f ∈ˢ NV → MemL M φ Rs xs →
      appN (app F f) xs = appN (app (app (app (app Rc (lamR 1 NV (fun _ => P))) zv) sv) f) xs := by
    intro f xs hf hm
    have d1 := app_lamV (MemL.cons hN.dN hf hm) (hF ρ0)
    rw [pushAll_cons] at d1
    exact Denotes_functional d1 (loop_body hH hm.length)
  have hη : ∀ f, f ∈ˢ NV → app F f = app (app (app (app Rc (lamR 1 NV (fun _ => P))) zv) sv) f := by
    intro f hf
    obtain ⟨A', Ff, dA', hFf, -, rfl⟩ := Bridge.lam_inv (hF ρ0)
    obtain rfl := Denotes_functional (hN.dN ρ0) dA'
    rw [EngineLam.regime_never, app_lamR_pos Nat.one_ne_zero hf]
    exact eta_lamV Rs (push f ρ0) (.app (loopHead Rs R zb sb) (.bvar Rs.length)) _ P _ h.hRs (h.hPi _) (hty f hf)
      (fun xs hm => by rw [hm.length]; exact .app (hH _) (den_bvar_len f ρ0 xs)) (hFf f hf)
  refine ⟨fun ρ xs hm => ?_, fun ρ k xs hk hm => ?_⟩
  · rw [hβ Z0 xs hN.hZ hm, nrec_iota_zero M hfZ hrmZ φ hN hMvm hzm hsm dRc hE (hty' Z0 hN.hZ)]
    exact app_lamV hm (dz ρ)
  · have hGk := hty k hk
    refine ⟨by rw [hη k hk]; exact hGk, ?_⟩
    rw [hβ _ xs (hN.hS k hk) hm, nrec_iota_succ M hfS hrmS φ hN hMvm hzm hsm hk dRc hE hty', hη k hk]
    have d := app_lamV (MemL.cons hN.dN hk (MemL.cons h.hPi hGk hm)) (ds ρ)
    rwa [pushAll_cons, pushAll_cons] at d


/-! ## `Gen.remap`: the renaming of the `Nat.rec` translation, on denotations -/

section remap
open ExprSpec Bridge.Gen
variable {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat}

/-- `ρ` (the source context, at depth `d`) and `ρ'` (the target) agree along the renaming `g`; a self-call
`n (bv k)` is the target's `ih` -/
def RRel (cval : Name → (LevelParam → Nat) → V) (env : Env) (φ : LevelParam → Nat)
    (self : Option (String × Nat × Nat)) (g : Nat → Nat) (d : Nat) (ρ ρ' : BVarIdx → V) : Prop :=
  (∀ i, i < d → ρ i = ρ' i) ∧ (∀ j, ρ (j + d) = ρ' (g j + d)) ∧
  ∀ n k ih, self = some (n, k, ih) → ∀ ρ'' Y, Denotes cval env φ ρ'' (.const (trName n) []) Y →
    app Y (ρ (k + d)) = ρ' (ih + d)

theorem RRel.push {self : Option (String × Nat × Nat)} {g : Nat → Nat} {d : Nat} {ρ ρ' : BVarIdx → V}
    (h : RRel cval env φ self g d ρ ρ') (x : V) : RRel cval env φ self g (d + 1) (push x ρ) (push x ρ') := by
  refine ⟨fun i hi => ?_, fun j => h.2.1 j, fun n k ih hs ρ'' Y hY => h.2.2 n k ih hs ρ'' Y hY⟩
  cases i with
  | zero => rfl
  | succ i => exact h.1 i (Nat.lt_of_succ_lt_succ hi)

theorem isSelf_inv {self : Option (String × Nat × Nat)} {d : Nat} {a b : X} (h : isSelf self d a b = true) :
    ∃ n k ih, self = some (n, k, ih) ∧ a = .c n [] ∧ b = .bv (k + d) := by
  unfold isSelf at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl⟩
  · cases h

/-- **`remap` on denotations** -/
theorem den_remap (self : Option (String × Nat × Nat)) (f : Nat → X) (g : Nat → Nat) (hf : ∀ j, f j = .bv (g j)) :
    ∀ (e : X) (d : Nat) (ρ ρ' : BVarIdx → V) (Y : V), RRel cval env φ self g d ρ ρ' →
      Denotes cval env φ ρ (tr e) Y → Denotes cval env φ ρ' (tr (remap self f d e)) Y
  | .bv i, d, ρ, ρ', Y, hr, h => by
    have h' : Denotes cval env φ ρ (.bvar i) Y := h
    cases h'
    by_cases hi : i < d
    · simp only [remap, hi, ite_true, tr]; rw [hr.1 i hi]; exact .bvar
    · have e := hr.2.1 (i - d)
      rw [Nat.sub_add_cancel (Nat.le_of_not_lt hi)] at e
      simp only [remap, hi, ite_false, hf, X.lift, Nat.not_lt_zero, tr]
      rw [e]; exact .bvar
  | .c n ls, d, ρ, ρ', Y, hr, h => by
    have h' : Denotes cval env φ ρ (.const (trName n) (ls.map trLevel)) Y := h
    simp only [remap, tr]
    cases h' with | const hf hl => exact .const hf hl
  | .nat k, d, ρ, ρ', Y, hr, h => by
    simp only [remap, tr]; exact lit_move k h
  | .app a b, d, ρ, ρ', Y, hr, h => by
    by_cases hs : isSelf self d a b = true
    · obtain ⟨n, k, ih, rfl, rfl, rfl⟩ := isSelf_inv hs
      have h' : Denotes cval env φ ρ (.app (.const (trName n) []) (.bvar (k + d))) Y := h
      obtain ⟨Fv, Xv, hF, hX, rfl⟩ := app_inv h'
      cases hX
      simp only [remap, hs, ite_true, Option.map, Option.getD, tr]
      rw [hr.2.2 n k ih rfl ρ Fv hF]; exact .bvar
    · have h' : Denotes cval env φ ρ (.app (tr a) (tr b)) Y := h
      obtain ⟨Fv, Xv, hF, hX, rfl⟩ := app_inv h'
      simp only [remap, hs]
      exact .app (den_remap self f g hf a d ρ ρ' _ hr hF) (den_remap self f g hf b d ρ ρ' _ hr hX)
  | .lam t b, d, ρ, ρ', Y, hr, h => by
    have h' : Denotes cval env φ ρ (.lam (tr t) (tr b) ⟨.never⟩) Y := h
    obtain ⟨A, F, hA, hF, hP, rfl⟩ := Bridge.lam_inv h'
    simp only [remap, tr]
    exact .lam (den_remap self f g hf t d ρ ρ' _ hr hA)
      (fun x hx => den_remap self f g hf b (d + 1) _ _ _ (hr.push x) (hF x hx)) hP
  | .pi t b, d, ρ, ρ', Y, hr, h => by
    have h' : Denotes cval env φ ρ (.forallE (tr t) (tr b) ⟨.never⟩) Y := h
    obtain ⟨A, B, hA, hB, hP, rfl⟩ := Bridge.pi_inv h'
    simp only [remap, tr]
    exact .pi (den_remap self f g hf t d ρ ρ' _ hr hA)
      (fun x hx => den_remap self f g hf b (d + 1) _ _ _ (hr.push x) (hB x hx)) hP
  | .lt nd t v b, d, ρ, ρ', Y, hr, h => by
    have h' : Denotes cval env φ ρ (.app (.lam (tr t) (tr b) ⟨.never⟩) (tr v)) Y := h
    obtain ⟨Fv, Xv, hL, hX, rfl⟩ := app_inv h'
    obtain ⟨A, F, hA, hF, hP, rfl⟩ := Bridge.lam_inv hL
    simp only [remap, tr]
    exact .app (.lam (den_remap self f g hf t d ρ ρ' _ hr hA)
      (fun x hx => den_remap self f g hf b (d + 1) _ _ _ (hr.push x) (hF x hx)) hP)
      (den_remap self f g hf v d ρ ρ' _ hr hX)

end remap


/-! ## helpers for the steps -/

omit [SetTheory V] in
theorem pushAll_lt : ∀ (ys : List V) (ρ ρ' : BVarIdx → V) (i : Nat), i < ys.length →
    pushAll ys ρ i = pushAll ys ρ' i
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _, _, 0, _ => rfl
  | _ :: ys, ρ, ρ', i + 1, h => pushAll_lt ys ρ ρ' i (Nat.lt_of_succ_lt_succ h)

omit [SetTheory V] in
theorem pushAll_ge : ∀ (ys : List V) (ρ : BVarIdx → V) (i : Nat), pushAll ys ρ (ys.length + i) = ρ i
  | [], ρ, i => by simp [pushAll]
  | y :: ys, ρ, i => by
    rw [show (y :: ys).length + i = (ys.length + i) + 1 by simp only [List.length_cons]; omega]
    exact pushAll_ge ys ρ i

/-- substitution, forwards: the substituted term denotes what the term does where the variables read the
substituends' values -/
theorem den_substB_fwd {cval : Name → (LevelParam → Nat) → V} {φ : LevelParam → Nat} {as : List Expr}
    {ρ ρs : BVarIdx → V} :
    ∀ {k : Nat} {e : Expr} {Y : V}, sc k e = true →
      (∀ j, j < k → Denotes cval env φ ρ (as.getD j (.bvar 0)) (ρs j)) →
      Denotes cval env φ ρs e Y → Denotes cval env φ ρ (substB as e) Y
  | _, .bvar j, _, h, ha, d => by
    cases d; simp only [sc, decide_eq_true_eq] at h; exact ha j h
  | _, .app f a, _, h, ha, d => by
    simp only [sc, Bool.and_eq_true] at h
    obtain ⟨F, X, hF, hX, rfl⟩ := app_inv d
    exact .app (den_substB_fwd h.1 ha hF) (den_substB_fwd h.2 ha hX)
  | _, .sort _, _, _, _, d => by cases d; exact .sort
  | _, .const _ _, _, _, _, d => by cases d with | const hf hl => exact .const hf hl
  | _, .lit (.natVal n), _, _, _, d => lit_move n d
  | _, .lit (.strVal _), _, h, _, _ | _, .fvar _ _, _, h, _, _ | _, .lam _ _ _, _, h, _, _
  | _, .forallE _ _ _, _, h, _, _ | _, .letE _ _ _, _, h, _, _ | _, .proj _ _ _, _, h, _, _ => by simp [sc] at h

/-- the denotations of `Nat`, `Nat.zero`, `Nat.succ`, the same at every level assignment -/
theorem natSem {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) :
    ∃ NV Z0 SU : V, ∀ φ, NatSem M φ NV Z0 SU := by
  obtain ⟨h1, h2, h3⟩ := headSem_nat M hnat
  let φ0 : LevelParam → Nat := fun _ => 0
  let ρ0 : BVarIdx → V := fun _ => empty
  have d1 : ∀ φ ρ, Denotes M.cval env φ ρ natC (M.cval natName φ0) := fun φ ρ => by
    have a := h1.den φ ρ [] rfl
    rw [const_agree0 hP a (h1.den φ0 ρ0 [] rfl)] at a
    exact a
  have d2 : ∀ φ ρ, Denotes M.cval env φ ρ zeroT (M.cval natZeroName φ0) := fun φ ρ => by
    have a := h2.den φ ρ [] rfl
    rw [const_agree0 hP a (h2.den φ0 ρ0 [] rfl)] at a
    exact a
  have d3 : ∀ φ ρ, Denotes M.cval env φ ρ succC (M.cval natSuccName φ0) := fun φ ρ => by
    have a := h3.den φ ρ [] rfl
    rw [const_agree0 hP a (h3.den φ0 ρ0 [] rfl)] at a
    exact a
  refine ⟨_, _, _, fun φ => ⟨d1 φ, d2 φ, d3 φ, ?_, fun k hk => ?_⟩⟩
  · obtain ⟨ms, P, hl, dP, hm⟩ := h2.mem φ0 ρ0
    match ms, hl, dP with
    | [], _, dP => rw [Denotes_functional dP (d1 φ0 ρ0)] at hm; exact hm
  · obtain ⟨ms, P, hl, dP, hm⟩ := h3.mem φ0 ρ0
    match ms, hl, dP with
    | [m], _, dP =>
      obtain ⟨Bx, dB, hmk⟩ := mem_app dP hm (d1 φ0 ρ0) hk
      rw [Denotes_functional dB (d1 φ0 _)] at hmk; exact hmk

theorem piV_den1 {M : Model V env} {φ : LevelParam → Nat} {S : Expr} {SV : V}
    (hS : ∀ ρ, Denotes M.cval env φ ρ S SV) (hSU : SV ∈ˢ univ 1) :
    ∀ (Ts : List Expr), (∀ T ∈ Ts, ∃ A, (∀ ρ, Denotes M.cval env φ ρ T A) ∧ A ∈ˢ univ 1) →
      ∃ P, (∀ ρ, Denotes M.cval env φ ρ (piV Ts S) P) ∧ P ∈ˢ univ 1
  | [], _ => ⟨SV, hS, hSU⟩
  | T :: Ts, hT => by
    obtain ⟨A, hA, hAU⟩ := hT T List.mem_cons_self
    obtain ⟨P', hP', hPU'⟩ := piV_den1 hS hSU Ts (fun T' h => hT T' (List.mem_cons_of_mem _ h))
    refine ⟨piR 1 A (fun _ => P'), fun ρ => ?_, ?_⟩
    · have := Denotes.pi (m := ⟨.never⟩) (hA ρ) (B := fun _ => P') (fun x _ => hP' _)
        (by rw [EngineLam.regime_never]; intro h; cases h)
      rwa [EngineLam.regime_never] at this
    · have := ConLeche.Semantics.piR_mem_univ (u := 1) (v := 1) hAU (B := fun _ => P') (fun _ _ => hPU')
      simpa using this

theorem closed_ty1 {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) {K : Nat} (φ : LevelParam → Nat)
    {T : Expr} (hsc : sc 0 T = true) (hT : tyOk tab eqs [] K T (.sort L1) = true) :
    ∃ A, (∀ ρ, Denotes M.cval env φ ρ T A) ∧ A ∈ˢ univ 1 := by
  obtain ⟨A, U, dA, dU, hAU⟩ := sound hP hnat htab heqs (Γ := []) (φ := φ) (ρ := fun _ => empty)
    (fun _ _ h => by simp at h) (tyOk_sound hT)
  cases dU
  exact ⟨A, fun ρ => closed_move hsc dA, by simpa [Level.eval, L1] using hAU⟩


/-! ## the generic def step and theorem step (the two halves of `defthm_step`) -/

theorem def_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (k : Name) (T v : Expr) (hint : ReducibilityHint)
    (hfk : env.find? k = none) (hkF : k ≠ falseName) (hkE : k ≠ eqName)
    (hw : EngineLam.wfk 0 v = true) (hwT : EngineLam.wfk 0 T = true)
    (he : ecl v = true) (heT : ecl T = true) (hnoC : ∀ p ∈ eqs, noC k p.1 = true)
    (hty : ∃ X P, Denotes M.cval env (fun _ => 0) (fun _ => empty) v X ∧
      Denotes M.cval env (fun _ => 0) (fun _ => empty) T P ∧ X ∈ˢ P) :
    ∃ M1 : Model V (ext env (.defnInfo ⟨k, [], T⟩ v hint)), CvalParams M1 ∧
      natLitSupported (ext env (.defnInfo ⟨k, [], T⟩ v hint)) = true ∧ TabOk M1 tab ∧ EqsOk M1 eqs ∧
      (∀ m, m ≠ k → M1.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ e x) ∧
      (∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ (.const k []) (M1.cval k φ)) ∧
      ∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ v (M1.cval k φ) := by
  let cK : ConstantInfo := .defnInfo ⟨k, [], T⟩ v hint
  have hnK : cK.name = k := rfl
  have hnpK : ∀ tbl, cK ≠ .projInfo tbl := fun _ h => nomatch h
  let ρ0 : BVarIdx → V := fun _ => empty
  let φ0 : LevelParam → Nat := fun _ => 0
  obtain ⟨X, A, dX, dA, hXA⟩ := hty
  have mv : ∀ {e : Expr} {Y : V}, EngineLam.wfk 0 e = true → ecl e = true →
      Denotes M.cval env φ0 ρ0 e Y → ∀ φ ρ, Denotes M.cval env φ ρ e Y := fun hw he h φ ρ =>
    den_phi hP (EngineLam.den_move hw (fun i hi => absurd hi (Nat.not_lt_zero i)) h) he
  have hXk : ∀ φ ρ, ∃ P, Denotes (upd M.cval cK.name (fun _ => X)) (ext env cK) φ ρ cK.toConstantVal.type P ∧
      X ∈ˢ P := fun φ ρ => ⟨A, den_ext hfk hnpK _ (mv hwT heT dA φ ρ), hXA⟩
  let M1 := Model.extend M cK hfk hnpK hkF hkE (fun _ => X) hXk
  have hP1 : CvalParams M1 := Model.extend_params M hP cK hfk hnpK hkF hkE _ hXk (fun _ _ _ => rfl)
  have hnat1 := natLit_ext (c := cK) hfk hnat
  have htab1 : TabOk M1 tab := tabOk_ext M cK hfk hnpK hkF hkE _ hXk htab
  have heqs1 : EqsOk M1 eqs := eqsOk_ext M cK hfk hnpK hkF hkE _ hXk hnat heqs hnoC
  have hk1v : ∀ ψ, M1.cval k ψ = X := fun ψ => by
    show upd M.cval cK.name (fun _ => X) k ψ = X
    rw [hnK]; simp [upd]
  have hk1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ (.const k []) (M1.cval k φ) := by
    intro φ ρ
    have := Denotes.const (cval := M1.cval) (φ := φ) (ρ := ρ) (us := [])
      (show (ext env cK).find? k = some cK by rw [find_ext, hnK]; simp) rfl
    rw [hk1v] at this; rw [hk1v]; exact this
  have hv1 : ∀ φ ρ, Denotes M1.cval (ext env cK) φ ρ v (M1.cval k φ) := fun φ ρ => by
    rw [hk1v]; exact den_ext hfk hnpK _ (mv hw he dX φ ρ)
  exact ⟨M1, hP1, hnat1, htab1, heqs1, fun m hm => by
    have hb : (m == k) = false := by simpa [beq_iff_eq] using hm
    show upd M.cval cK.name (fun _ => X) m = M.cval m
    rw [hnK]; simp [upd, hb], fun φ ρ e x h => den_ext hfk hnpK _ h, hk1, hv1⟩

theorem thm_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) (n : Name) (stmt : Expr)
    (hfn : env.find? n = none) (hnF : n ≠ falseName) (hnE : n ≠ eqName)
    (hwS : EngineLam.wfk 0 stmt = true) (heS : ecl stmt = true) (hnoC : ∀ p ∈ eqs, noC n p.1 = true)
    (hi : Inhab M (fun _ => 0) (fun _ => empty) stmt) :
    ∃ M2 : Model V (ext env (.thmInfo ⟨n, [], stmt⟩)), CvalParams M2 ∧
      natLitSupported (ext env (.thmInfo ⟨n, [], stmt⟩)) = true ∧ TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ≠ n → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval (ext env (.thmInfo ⟨n, [], stmt⟩)) φ ρ e x) := by
  let cT : ConstantInfo := .thmInfo ⟨n, [], stmt⟩
  have hnT : cT.name = n := rfl
  have hnpT : ∀ tbl, cT ≠ .projInfo tbl := fun _ h => nomatch h
  obtain ⟨P0, dP0, y, hy⟩ := hi
  have mv1 : ∀ φ ρ, Denotes M.cval env φ ρ stmt P0 := fun φ ρ =>
    den_phi hP (EngineLam.den_move hwS (fun i hi => absurd hi (Nat.not_lt_zero i)) dP0) heS
  have hXt : ∀ φ ρ, ∃ P, Denotes (upd M.cval cT.name (fun _ => y)) (ext env cT) φ ρ
      cT.toConstantVal.type P ∧ y ∈ˢ P := fun φ ρ => ⟨P0, den_ext hfn hnpT _ (mv1 φ ρ), hy⟩
  let M2 := Model.extend M cT hfn hnpT hnF hnE (fun _ => y) hXt
  exact ⟨M2, Model.extend_params M hP cT hfn hnpT hnF hnE _ hXt (fun _ _ _ => rfl),
    natLit_ext (c := cT) hfn hnat, tabOk_ext M cT hfn hnpT hnF hnE _ hXt htab,
    eqsOk_ext M cT hfn hnpT hnF hnE _ hXt hnat heqs hnoC, fun m hm => by
      have hb : (m == n) = false := by simpa [beq_iff_eq] using hm
      show upd M.cval cT.name (fun _ => y) m = M.cval m
      rw [hnT]; simp [upd, hb], fun φ ρ e x h => den_ext hfn hnpT _ h⟩


/-! ## the loop's minor bodies, from the N-forms -/

section loop
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen

/-- the zero minor's body, as `genDef` builds it -/
def zRemap (p : Nat) (z : X) : X := remap none (fun i => .bv (if i < p then i else i + p)) 0 z
/-- the succ minor's body, as `genDef` builds it (self-calls `n k` ↦ `ih`) -/
def sRemap (nS : String) (p : Nat) (s : X) : X :=
  remap (some (nS, 0, p)) (fun i => .bv (if i = 0 then p + 1 else if i ≤ p then i - 1 else i + p + 1)) 0 s
/-- the stored value of the loop def `nS` (`tr` of `genDef`'s value) -/
def loopValX (nS : String) (rest : List Sh) (res : Sh) (z s : X) : Expr :=
  loopVal (rest.map trS) (trS res) (tr (zRemap rest.length z)) (tr (sRemap nS rest.length s))

/-- the succ minor's body is typed at EVERY `ih` (the N-form of `s` mentions `n` and aux defs that call `n`, so
this cannot come from `ntr` before `n` exists) -/
def SuccTyped (M : Model V env) (nS : String) (rest : List Sh) (res : Sh) (s : X) : Prop :=
  ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (NV P RV k ih : V) (xs : List V),
    (∀ ρ', Denotes M.cval env φ ρ' natC NV) →
    (∀ ρ', Denotes M.cval env φ ρ' (piV (rest.map trS) (trS res)) P) →
    (∀ ρ', Denotes M.cval env φ ρ' (trS res) RV) → k ∈ˢ NV → ih ∈ˢ P → MemL M φ (rest.map trS) xs →
    ∃ Y, Denotes M.cval env φ (pushAll xs.reverse (push ih (push k ρ))) (tr (sRemap nS rest.length s)) Y ∧ Y ∈ˢ RV

variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
  (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (htabPr : tab (nm "Prod") = some GenIte.prodHead) {cC : ConstantInfo}
  (hfC : env.find? (nm2 "Prod" "casesOn") = some cC) (hlpC : cC.toConstantVal.levelParams = pcN)
  (sig : String → Option (List Sh × Sh)) (kf K : Nat) (rest : List Sh) (res : Sh)
include hP hnat htab heqs htabPr hfC hlpC

/-- the zero body: the N-form's value (fuel `f`) is the zero minor's body's value -/
theorem zero_body (z : X) (hokz : nok sig kf K tab eqs (Sh.nt :: rest).reverse z = true)
    (hdelz : ADel M sig kf (Sh.nt :: rest).reverse z)
    (htyz : tyOk tab eqs ((Sh.nt :: rest).reverse.map trS) K (N (Sh.nt :: rest).reverse z) (trS res) = true)
    (hwz : EngineLam.wfk rest.length (tr z) = true)
    {φ : LevelParam → Nat} {NV Z0 SU RV : V} (hN : NatSem M φ NV Z0 SU)
    (hR : ∀ ρ, Denotes M.cval env φ ρ (trS res) RV) (ρ : BVarIdx → V) (f : V) (hf : f ∈ˢ NV) (xs : List V)
    (hm : MemL M φ (rest.map trS) xs) :
    ∃ Y, Denotes M.cval env φ (pushAll xs.reverse (push f ρ)) (N (Sh.nt :: rest).reverse z) Y ∧ Y ∈ˢ RV ∧
      ∀ ρ', Denotes M.cval env φ (pushAll xs.reverse ρ') (tr (zRemap rest.length z)) Y := by
  have hm' : MemL M φ ((Sh.nt :: rest).map trS) (f :: xs) := .cons hN.dN hf hm
  have hΓ := hm'.gamma (ρ := ρ)
  rw [← List.map_reverse] at hΓ
  obtain ⟨Y, SV, dY, dSV, hY⟩ := sound hP hnat htab heqs hΓ (tyOk_sound htyz)
  rw [Denotes_functional dSV (hR _)] at hY
  have dtr := ntr hP hnat htab heqs (htab _ _ htabPr) hfC hlpC sig kf K φ z _ _ hokz hdelz hΓ _ dY
  rw [pushAll_cons] at dY dtr
  refine ⟨Y, dY, hY, fun ρ' => ?_⟩
  have hl : rest.length = xs.length := by simpa using hm.length
  have dmv : Denotes M.cval env φ
      (fun i => pushAll xs.reverse ρ' (if i < rest.length then i else i + rest.length)) (tr z) Y :=
    EngineLam.den_move hwz (fun i hi => by
      simp only [hi, ite_true]; exact pushAll_lt _ _ _ i (by simpa [hl] using hi)) dtr
  exact den_remap none _ (fun i => if i < rest.length then i else i + rest.length) (fun _ => rfl) z 0 _ _ Y
    ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun j => rfl, fun n k ih h => by cases h⟩ dmv

/-- the succ body: the N-form's value at (`k`, args, fuel `succ k`) is the succ minor's body's value where `ih` is
`F k`, `F` the loop def's value -/
theorem succ_body (nS : String) (s : X)
    (hoks : nok sig kf K tab eqs (.nt :: (Sh.nt :: rest).reverse) s = true)
    (hdels : ADel M sig kf (.nt :: (Sh.nt :: rest).reverse) s)
    (htys : tyOk tab eqs ((.nt :: (Sh.nt :: rest).reverse).map trS) K (N (.nt :: (Sh.nt :: rest).reverse) s)
      (trS res) = true)
    (hws : EngineLam.wfk (rest.length + 1) (tr s) = true)
    {φ : LevelParam → Nat} {NV Z0 SU RV : V} (hN : NatSem M φ NV Z0 SU)
    (hR : ∀ ρ, Denotes M.cval env φ ρ (trS res) RV) (F : V)
    (hF : ∀ ρ Yc, Denotes M.cval env φ ρ (.const (trName nS) []) Yc → Yc = F)
    (ρ : BVarIdx → V) (k : V) (hk : k ∈ˢ NV) (xs : List V) (hm : MemL M φ (rest.map trS) xs) :
    ∃ Y, Denotes M.cval env φ (push k (pushAll xs.reverse (push (app SU k) ρ)))
        (N (.nt :: (Sh.nt :: rest).reverse) s) Y ∧ Y ∈ˢ RV ∧
      ∀ ρ', Denotes M.cval env φ (pushAll xs.reverse (push (app F k) (push k ρ')))
        (tr (sRemap nS rest.length s)) Y := by
  have hm' : MemL M φ ((Sh.nt :: rest).map trS) (app SU k :: xs) := .cons hN.dN (hN.hS k hk) hm
  have hΓ0 := hm'.gamma (ρ := ρ)
  rw [← List.map_reverse] at hΓ0
  have hΓ := gamma_cons (s := .nt) hΓ0 hN.dN hk
  obtain ⟨Y, SV, dY, dSV, hY⟩ := sound hP hnat htab heqs hΓ (tyOk_sound htys)
  rw [Denotes_functional dSV (hR _)] at hY
  have dtr := ntr hP hnat htab heqs (htab _ _ htabPr) hfC hlpC sig kf K φ s _ _ hoks hdels hΓ _ dY
  rw [pushAll_cons] at dY dtr
  refine ⟨Y, dY, hY, fun ρ' => ?_⟩
  have hl : rest.length = xs.length := by simpa using hm.length
  have hlr : xs.reverse.length = rest.length := by simp [hl]
  have eK : pushAll xs.reverse (push (app F k) (push k ρ')) (rest.length + 1) = k := by
    rw [← hlr, pushAll_ge]; rfl
  have eG : pushAll xs.reverse (push (app F k) (push k ρ')) rest.length = app F k := by
    rw [← hlr]; exact pushAll_len _ _ _
  have dmv : Denotes M.cval env φ (fun i => pushAll xs.reverse (push (app F k) (push k ρ'))
      (if i = 0 then rest.length + 1 else if i ≤ rest.length then i - 1 else i + rest.length + 1)) (tr s) Y :=
    EngineLam.den_move hws (fun i hi => by
      cases i with
      | zero => simp only [ite_true]; rw [eK]; rfl
      | succ i =>
        have h1 : i + 1 ≤ rest.length := by omega
        simp only [Nat.add_one_ne_zero, ite_false, h1, ite_true, Nat.add_sub_cancel]
        exact pushAll_lt _ _ _ i (by rw [hlr]; omega)) dtr
  refine den_remap (some (nS, 0, rest.length)) _
    (fun i => if i = 0 then rest.length + 1 else if i ≤ rest.length then i - 1 else i + rest.length + 1)
    (fun _ => rfl) s 0 _ _ Y ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun j => rfl, fun n k' ih h ρ'' Yc hYc => ?_⟩ dmv
  cases h
  rw [hF ρ'' Yc hYc]
  show app F (pushAll xs.reverse (push (app F k) (push k ρ')) (rest.length + 1)) = _
  rw [eK]; exact eG.symm

end loop


/-! ## the two steps -/

section steps
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen

/-- the checks on a loop def `nS : nt → rest → res`, zero body `z`, succ body `s` -/
structure LoopCk (M : Model V env) (tab : Tab) (eqs : List (Expr × Expr))
    (sig : String → Option (List Sh × Sh)) (kf K : Nat) (nS : String) (rest : List Sh) (res : Sh) (z s : X)
    (ru : Name) (cR cC : ConstantInfo) : Prop where
  htabPr : tab (nm "Prod") = some GenIte.prodHead
  hfC : env.find? (nm2 "Prod" "casesOn") = some cC
  hlpC : cC.toConstantVal.levelParams = pcN
  hfR : env.find? (nm2 "Nat" "rec") = some cR
  hrmR : cR.toConstantVal.type.resetMeta = nrecTyD ru
  hlpR : cR.toConstantVal.levelParams = [ru]
  hT : ∀ sh ∈ rest, tyOk tab eqs [] K (trS sh) (.sort L1) = true
  hres : tyOk tab eqs [] K (trS res) (.sort L1) = true
  hokz : nok sig kf K tab eqs (Sh.nt :: rest).reverse z = true
  hdelz : ADel M sig kf (Sh.nt :: rest).reverse z
  htyz : tyOk tab eqs ((Sh.nt :: rest).reverse.map trS) K (N (Sh.nt :: rest).reverse z) (trS res) = true
  /-- `z` does not mention the fuel -/
  hwz : EngineLam.wfk rest.length (tr z) = true
  hwZ : EngineLam.wfk 0 (Gen.lamV (rest.map trS) (tr (zRemap rest.length z))) = true
  hwS : EngineLam.wfk 0 (Gen.lamV (natC :: piV (rest.map trS) (trS res) :: rest.map trS)
    (tr (sRemap nS rest.length s))) = true
  hS : SuccTyped M nS rest res s

variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
  (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  {sig : String → Option (List Sh × Sh)} {kf K : Nat} {nS : String} {rest : List Sh} {res : Sh} {z s : X}
  {ru : Name} {cR cC : ConstantInfo}
include hP hnat htab heqs

theorem loopHyp_of (c : LoopCk M tab eqs sig kf K nS rest res z s ru cR cC) {NV Z0 SU : V}
    (hN : ∀ ψ, NatSem M ψ NV Z0 SU) (φ : LevelParam → Nat) :
    ∃ RV P, LoopHyp M φ NV Z0 SU ru cR (rest.map trS) (trS res) (tr (zRemap rest.length z))
      (tr (sRemap nS rest.length s)) RV P ∧ RV ∈ˢ univ 1 := by
  obtain ⟨RV, hR, hRU⟩ := closed_ty1 hP hnat htab heqs φ (GenIte.sc_trS res) c.hres
  have hRs1 : ∀ T ∈ rest.map trS, ∃ A, (∀ ρ, Denotes M.cval env φ ρ T A) ∧ A ∈ˢ univ 1 := fun T hT => by
    obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hT
    exact closed_ty1 hP hnat htab heqs φ (GenIte.sc_trS sh) (c.hT sh hsh)
  obtain ⟨P, hPi, hPU⟩ := piV_den1 hR hRU _ hRs1
  refine ⟨RV, P, ⟨hN, c.hfR, c.hrmR, c.hlpR, fun T hT => (hRs1 T hT).imp fun A h => h.1, hR, hPi, hPU, c.hwZ,
    c.hwS, fun ρ xs hm => ?_, fun ρ k ih xs hk hih hm => c.hS φ ρ NV P RV k ih xs (hN φ).dN hPi hR hk hih hm⟩, hRU⟩
  obtain ⟨Y, -, hY, d⟩ := zero_body hP hnat htab heqs c.htabPr c.hfC c.hlpC sig kf K rest res z c.hokz c.hdelz
    c.htyz c.hwz (hN φ) hR ρ Z0 (hN φ).hZ xs hm
  exact ⟨Y, d ρ, hY⟩

/-- **the loop def step**: the fuel loop `nS`, with its ORIGINAL value (the `Nat.rec` translation), extends the model
δ-faithfully -/
theorem loop_def_step (c : LoopCk M tab eqs sig kf K nS rest res z s ru cR cC) (hint : ReducibilityHint)
    (hfn : env.find? (trName nS) = none) (hnF : trName nS ≠ falseName) (hnE : trName nS ≠ eqName)
    (hw : EngineLam.wfk 0 (loopValX nS rest res z s) = true)
    (hwT : EngineLam.wfk 0 (piV ((Sh.nt :: rest).map trS) (trS res)) = true)
    (he : ecl (loopValX nS rest res z s) = true) (heT : ecl (piV ((Sh.nt :: rest).map trS) (trS res)) = true)
    (hnoC : ∀ p ∈ eqs, noC (trName nS) p.1 = true) :
    let v := loopValX nS rest res z s
    let T := piV ((Sh.nt :: rest).map trS) (trS res)
    ∃ M1 : Model V (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)), CvalParams M1 ∧
      natLitSupported (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) = true ∧ TabOk M1 tab ∧ EqsOk M1 eqs ∧
      (∀ m, m ≠ trName nS → M1.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x →
        Denotes M1.cval (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) φ ρ e x) ∧
      (∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) φ ρ (.const (trName nS) [])
        (M1.cval (trName nS) φ)) ∧
      ∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨trName nS, [], T⟩ v hint)) φ ρ v (M1.cval (trName nS) φ) := by
  intro v T
  obtain ⟨NV, Z0, SU, hN⟩ := natSem hP hnat
  obtain ⟨RV, P, h, -⟩ := loopHyp_of hP hnat htab heqs c hN (fun _ => 0)
  exact def_step hP hnat htab heqs (trName nS) T v hint hfn hnF hnE hw hwT he heT hnoC (loop_val_typed h _)

end steps


/-! ## the loop equations -/

theorem getD_snoc (p j : Nat) (a : Expr) :
    ((List.range p).map Expr.bvar ++ [a]).getD j (.bvar 0) =
      if j < p then .bvar j else if j = p then a else .bvar 0 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h1 : j < p
  · rw [List.getElem?_append_left (by simpa using h1)]; simp [h1]
  · by_cases h2 : j = p
    · subst h2; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [h1, h2]

section eqs
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen

/-- `n.zero`'s statement (`GenNorm.defEqs`) -/
def stmtZ (nS : String) (rest : List Sh) (res : Sh) (z : X) : Expr :=
  piV (rest.map trS) (eqE L1 (trS res) (apps (.const (trName nS) []) (.lit (.natVal 0) :: bvarsE rest.length))
    (substB ((List.range rest.length).map .bvar ++ [.lit (.natVal 0)]) (N (Sh.nt :: rest).reverse z)))
/-- `n.succ`'s statement (`GenNorm.defEqs`) -/
def stmtS (nS : String) (rest : List Sh) (res : Sh) (s : X) : Expr :=
  piV ((Sh.nt :: rest).map trS) (eqE L1 (trS res)
    (apps (.const (trName nS) []) (.app succC (.bvar rest.length) :: bvarsE rest.length))
    (substB (loopSub (Sh.nt :: rest).length) (N (.nt :: (Sh.nt :: rest).reverse) s)))

/-- what the equations step needs beyond `LoopCk`, in a model that holds the loop def -/
structure LoopEq (M : Model V env) (tab : Tab) (eqs : List (Expr × Expr))
    (sig : String → Option (List Sh × Sh)) (kf K : Nat) (nS : String) (rest : List Sh) (res : Sh) (z s : X)
    (cn cZ cS : ConstantInfo) : Prop where
  hfn : env.find? (trName nS) = some cn
  hlpn : cn.toConstantVal.levelParams = []
  /-- δ: the loop def is valued by its stored value -/
  hδ : ∀ φ ρ, Denotes M.cval env φ ρ (loopValX nS rest res z s) (M.cval (trName nS) φ)
  hfZ : env.find? (nm "nrec_zero") = some cZ
  hrmZ : cZ.toConstantVal.type.resetMeta = nrecZeroStmt
  hfS : env.find? (nm "nrec_succ") = some cS
  hrmS : cS.toConstantVal.type.resetMeta = nrecSuccStmt
  hEq : ∀ φ ρ, ∃ E, Denotes M.cval env φ ρ (.const eqName [L1]) E
  hoks : nok sig kf K tab eqs (.nt :: (Sh.nt :: rest).reverse) s = true
  hdels : ADel M sig kf (.nt :: (Sh.nt :: rest).reverse) s
  htys : tyOk tab eqs ((.nt :: (Sh.nt :: rest).reverse).map trS) K (N (.nt :: (Sh.nt :: rest).reverse) s)
    (trS res) = true
  /-- `s` does not mention the fuel -/
  hws : EngineLam.wfk (rest.length + 1) (tr s) = true
  hscz : sc (rest.length + 1) (N (Sh.nt :: rest).reverse z) = true
  hscs : sc (rest.length + 2) (N (.nt :: (Sh.nt :: rest).reverse) s) = true

variable {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
  (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  {sig : String → Option (List Sh × Sh)} {kf K : Nat} {nS : String} {rest : List Sh} {res : Sh} {z s : X}
  {ru : Name} {cR cC cn cZ cS : ConstantInfo}
include hP hnat htab heqs

/-- **(e) `n.zero` and `n.succ` are true** where the loop def is valued by its stored value -/
theorem loop_eqs_true (c : LoopCk M tab eqs sig kf K nS rest res z s ru cR cC)
    (q : LoopEq M tab eqs sig kf K nS rest res z s cn cZ cS) (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    Inhab M φ ρ (stmtZ nS rest res z) ∧ Inhab M φ ρ (stmtS nS rest res s) := by
  obtain ⟨NV, Z0, SU, hN⟩ := natSem hP hnat
  obtain ⟨RV, P, h, hRU⟩ := loopHyp_of hP hnat htab heqs c hN φ
  have hNφ := hN φ
  obtain ⟨E, dE0⟩ := q.hEq φ ρ
  have dE : ∀ ρ', Denotes M.cval env φ ρ' (.const eqName [L1]) E := const_rho dE0
  have hkn : ∀ ρ', Denotes M.cval env φ ρ' (.const (trName nS) []) (M.cval (trName nS) φ) := fun ρ' => by
    have := Denotes.const (cval := M.cval) (φ := φ) (ρ := ρ') (us := []) q.hfn (by rw [q.hlpn]; rfl)
    rw [q.hlpn] at this; exact this
  have hFu : ∀ ρ' Yc, Denotes M.cval env φ ρ' (.const (trName nS) []) Yc → Yc = M.cval (trName nS) φ :=
    fun ρ' Yc hY => Denotes_functional hY (hkn ρ')
  obtain ⟨hZd, hSd⟩ := loop_eqs_den h q.hfZ q.hrmZ q.hfS q.hrmS dE (q.hδ φ)
  have hSU : RV ∈ˢ univ (Level.eval φ L1) := by simpa [Level.eval, L1] using hRU
  have hcl : ∀ T ∈ rest.map trS, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A := h.hRs
  constructor
  · refine inhab_piV (rest.map trS) ρ hcl (fun xs hm => ?_)
    obtain ⟨Y, dN, hY, dZ'⟩ := zero_body hP hnat htab heqs c.htabPr c.hfC c.hlpC sig kf K rest res z c.hokz
      c.hdelz c.htyz c.hwz hNφ h.hR ρ Z0 hNφ.hZ xs hm
    have eY : Y = appN (app (M.cval (trName nS) φ) Z0) xs := Denotes_functional (dZ' ρ) (hZd ρ xs hm)
    have hl : rest.length = xs.length := by simpa using hm.length
    have hlr : xs.reverse.length = rest.length := by simp [hl]
    have dL : Denotes M.cval env φ (pushAll xs.reverse ρ)
        (apps (.const (trName nS) []) (.lit (.natVal 0) :: bvarsE rest.length)) Y := by
      have d0 : Denotes M.cval env φ (pushAll xs.reverse ρ)
          (apps (.const (trName nS) []) (.lit (.natVal 0) :: bvarsE xs.length))
          (appN (M.cval (trName nS) φ) (Z0 :: xs)) :=
        den_apps (hkn _) (.cons (.natLit (hNφ.dZ _)) (den_bvarsE xs ρ))
      rw [eY, hl]; exact d0
    have dR : Denotes M.cval env φ (pushAll xs.reverse ρ)
        (substB ((List.range rest.length).map .bvar ++ [.lit (.natVal 0)]) (N (Sh.nt :: rest).reverse z)) Y := by
      refine den_substB_fwd q.hscz (fun j hj => ?_) dN
      rw [getD_snoc]
      by_cases h1 : j < rest.length
      · simp only [h1, ite_true]
        rw [pushAll_lt _ (push Z0 ρ) ρ j (by rw [hlr]; exact h1)]; exact .bvar
      · have h2 : j = rest.length := by omega
        subst h2
        simp only [Nat.lt_irrefl, ite_false, ite_true]
        have e : pushAll xs.reverse (push Z0 ρ) rest.length = Z0 := by rw [← hlr]; exact pushAll_len _ _ _
        rw [e]; exact .natLit (hNφ.dZ _)
    have he' := M.eq_equality L1 φ _ E _ _ _ (dE (pushAll xs.reverse ρ)) hSU hY hY
    refine ⟨_, .app (.app (.app (dE _) (h.hR _)) dL) dR, pt, ?_⟩
    rw [he']; exact pt_mem_eqv_self _
  · show Inhab M φ ρ (piV (natC :: rest.map trS) _)
    refine inhab_piV (natC :: rest.map trS) ρ (fun T hT => ?_) (fun ys hm => ?_)
    · rcases List.mem_cons.mp hT with rfl | hT
      · exact ⟨NV, hNφ.dN⟩
      · exact hcl T hT
    cases hm with
    | cons hA hk hr =>
      rename_i A k xs
      rw [Denotes_functional (hA ρ) (hNφ.dN ρ)] at hk
      rw [pushAll_cons]
      obtain ⟨Y, dN, hY, dS'⟩ := succ_body hP hnat htab heqs c.htabPr c.hfC c.hlpC sig kf K rest res nS s q.hoks
        q.hdels q.htys q.hws hNφ h.hR _ hFu ρ k hk xs hr
      obtain ⟨-, dSd⟩ := hSd ρ k xs hk hr
      have eY : Y = appN (app (M.cval (trName nS) φ) (app SU k)) xs := Denotes_functional (dS' ρ) dSd
      have hl : rest.length = xs.length := by simpa using hr.length
      have hlr : xs.reverse.length = rest.length := by simp [hl]
      have dk : Denotes M.cval env φ (pushAll xs.reverse (push k ρ)) (.bvar rest.length) k := by
        rw [hl]; exact den_bvar_len k ρ xs
      have dL : Denotes M.cval env φ (pushAll xs.reverse (push k ρ))
          (apps (.const (trName nS) []) (.app succC (.bvar rest.length) :: bvarsE rest.length)) Y := by
        rw [eY]
        have := den_apps (hkn (pushAll xs.reverse (push k ρ))) (.cons (.app (hNφ.dS _) dk) (den_bvarsE xs (push k ρ)))
        rwa [← hl] at this
      have dR : Denotes M.cval env φ (pushAll xs.reverse (push k ρ))
          (substB (loopSub (Sh.nt :: rest).length) (N (.nt :: (Sh.nt :: rest).reverse) s)) Y := by
        refine den_substB_fwd q.hscs (fun j hj => ?_) dN
        simp only [loopSub, List.length_cons, Nat.add_sub_cancel]
        cases j with
        | zero => exact dk
        | succ i =>
          show Denotes M.cval env φ _ (((List.range rest.length).map Expr.bvar ++ [_]).getD i (.bvar 0))
            (pushAll xs.reverse (push (app SU k) ρ) i)
          rw [getD_snoc]
          by_cases h1 : i < rest.length
          · simp only [h1, ite_true]
            rw [pushAll_lt _ (push (app SU k) ρ) (push k ρ) i (by rw [hlr]; exact h1)]; exact .bvar
          · have h2 : i = rest.length := by omega
            subst h2
            simp only [Nat.lt_irrefl, ite_false, ite_true]
            have e : pushAll xs.reverse (push (app SU k) ρ) rest.length = app SU k := by
              rw [← hlr]; exact pushAll_len _ _ _
            rw [e]; exact .app (hNφ.dS _) dk
      have he' := M.eq_equality L1 φ _ E _ _ _ (dE (pushAll xs.reverse (push k ρ))) hSU hY hY
      refine ⟨_, .app (.app (.app (dE _) (h.hR _)) dL) dR, pt, ?_⟩
      rw [he']; exact pt_mem_eqv_self _

/-- **the loop equations step**: `n.zero` and `n.succ` extend a model in which the loop def is δ-valued and the aux
defs of both bodies are present -/
theorem loop_eqs_step (c : LoopCk M tab eqs sig kf K nS rest res z s ru cR cC)
    (q : LoopEq M tab eqs sig kf K nS rest res z s cn cZ cS) (zn sn : Name)
    (hfz : env.find? zn = none) (hfs : env.find? sn = none) (hzs : sn ≠ zn)
    (hzF : zn ≠ falseName) (hzE : zn ≠ eqName) (hsF : sn ≠ falseName) (hsE : sn ≠ eqName)
    (hwZ : EngineLam.wfk 0 (stmtZ nS rest res z) = true) (hwS : EngineLam.wfk 0 (stmtS nS rest res s) = true)
    (heZ : ecl (stmtZ nS rest res z) = true) (heS : ecl (stmtS nS rest res s) = true)
    (hnoC : ∀ p ∈ eqs, noC zn p.1 = true ∧ noC sn p.1 = true) :
    let env2 := ext (ext env (.thmInfo ⟨zn, [], stmtZ nS rest res z⟩)) (.thmInfo ⟨sn, [], stmtS nS rest res s⟩)
    ∃ M2 : Model V env2, CvalParams M2 ∧ natLitSupported env2 = true ∧ TabOk M2 tab ∧ EqsOk M2 eqs ∧
      (∀ m, m ≠ zn → m ≠ sn → M2.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M2.cval env2 φ ρ e x) := by
  intro env2
  obtain ⟨hiZ, hiS⟩ := loop_eqs_true hP hnat htab heqs c q (fun _ => 0) (fun _ => empty)
  obtain ⟨M1, hP1, hnat1, htab1, heqs1, hcv1, htr1⟩ := thm_step hP hnat htab heqs zn _ hfz hzF hzE hwZ heZ
    (fun p hp => (hnoC p hp).1) hiZ
  have hfs1 : (ext env (.thmInfo ⟨zn, [], stmtZ nS rest res z⟩)).find? sn = none := by
    rw [find_ext_ne (c := .thmInfo ⟨zn, [], stmtZ nS rest res z⟩) hzs]; exact hfs
  have hiS1 : Inhab M1 (fun _ => 0) (fun _ => empty) (stmtS nS rest res s) := by
    obtain ⟨P, dP, y, hy⟩ := hiS
    exact ⟨P, htr1 _ _ _ _ dP, y, hy⟩
  obtain ⟨M2, hP2, hnat2, htab2, heqs2, hcv2, htr2⟩ := thm_step hP1 hnat1 htab1 heqs1 sn _ hfs1 hsF hsE hwS heS
    (fun p hp => (hnoC p hp).2) hiS1
  exact ⟨M2, hP2, hnat2, htab2, heqs2, fun m h1 h2 => by rw [hcv2 m h2, hcv1 m h1],
    fun φ ρ e x h => htr2 _ _ _ _ (htr1 _ _ _ _ h)⟩

end eqs


/-! ## carrying the checks along a model extension, and where `SuccTyped` comes from -/

section mono
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.Gen

theorem MemL.back {M : Model V env} {env' : Env} {M' : Model V env'} {φ : LevelParam → Nat}
    (htr : ∀ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval env' φ ρ e x) {Ts : List Expr} {xs : List V}
    (hm : MemL M' φ Ts xs) : (∀ T ∈ Ts, ∃ A, ∀ ρ, Denotes M.cval env φ ρ T A) → MemL M φ Ts xs := by
  induction hm with
  | nil => intro _; exact .nil
  | cons hA hx hr ih =>
    intro hT
    obtain ⟨A0, hA0⟩ := hT _ List.mem_cons_self
    rw [Denotes_functional (hA (fun _ => empty)) (htr _ _ _ (hA0 _))] at hx
    exact .cons hA0 hx (ih fun T h => hT T (List.mem_cons_of_mem _ h))

/-- `SuccTyped` survives a model extension (Denotes-transport) -/
theorem SuccTyped.mono {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs) {K : Nat} {nS : String} {rest : List Sh}
    {res : Sh} {s : X} (hT : ∀ sh ∈ rest, tyOk tab eqs [] K (trS sh) (.sort L1) = true)
    (hres : tyOk tab eqs [] K (trS res) (.sort L1) = true)
    {env' : Env} {M' : Model V env'}
    (htr : ∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval env' φ ρ e x)
    (h : SuccTyped M nS rest res s) : SuccTyped M' nS rest res s := by
  intro φ ρ NV P RV k ih xs hN hPi hR hk hih hm
  let ρ0 : BVarIdx → V := fun _ => empty
  obtain ⟨NV0, Z0, SU, hN0⟩ := natSem hP hnat
  obtain ⟨RV0, hR0, hRU⟩ := closed_ty1 hP hnat htab heqs φ (GenIte.sc_trS res) hres
  have hRs1 : ∀ T ∈ rest.map trS, ∃ A, (∀ ρ, Denotes M.cval env φ ρ T A) ∧ A ∈ˢ univ 1 := fun T hT' => by
    obtain ⟨sh, hsh, rfl⟩ := List.mem_map.mp hT'
    exact closed_ty1 hP hnat htab heqs φ (GenIte.sc_trS sh) (hT sh hsh)
  obtain ⟨P0, hPi0, -⟩ := piV_den1 hR0 hRU _ hRs1
  obtain rfl := Denotes_functional (htr φ ρ0 _ _ ((hN0 φ).dN ρ0)) (hN ρ0)
  obtain rfl := Denotes_functional (htr φ ρ0 _ _ (hPi0 ρ0)) (hPi ρ0)
  obtain rfl := Denotes_functional (htr φ ρ0 _ _ (hR0 ρ0)) (hR ρ0)
  obtain ⟨Y, dY, hY⟩ := h φ ρ _ _ _ k ih xs (hN0 φ).dN hPi0 hR0 hk hih
    (MemL.back (htr φ) hm fun T hT' => (hRs1 T hT').imp fun A hA => hA.1)
  exact ⟨Y, htr φ _ _ _ dY, hY⟩

/-- **`LoopCk` survives a model extension** that keeps the constants found and the values of `z`'s aux defs -/
theorem LoopCk.mono {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    {sig : String → Option (List Sh × Sh)} {kf K : Nat} {nS : String} {rest : List Sh} {res : Sh} {z s : X}
    {ru : Name} {cR cC : ConstantInfo} (c : LoopCk M tab eqs sig kf K nS rest res z s ru cR cC)
    {env' : Env} {M' : Model V env'}
    (htr : ∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M'.cval env' φ ρ e x)
    (hfC' : env'.find? (nm2 "Prod" "casesOn") = some cC) (hfR' : env'.find? (nm2 "Nat" "rec") = some cR)
    (hcv : ∀ p ∈ auxRecs sig kf (Sh.nt :: rest).reverse z, M'.cval p.1 = M.cval p.1) :
    LoopCk M' tab eqs sig kf K nS rest res z s ru cR cC :=
  ⟨c.htabPr, hfC', c.hlpC, hfR', c.hrmR, c.hlpR, c.hT, c.hres, c.hokz, Del_mono htr hcv c.hdelz, c.htyz, c.hwz,
    c.hwZ, c.hwS, SuccTyped.mono hP hnat htab heqs c.hT c.hres htr c.hS⟩

/-- **where `SuccTyped` comes from**: for every `ih`, a model `M'` in which the loop name is valued by a function
that is constantly `ih` on `Nat`, and the aux defs of `s` are δ-valued. There `ntr` and `remap` type the succ
minor's body; it avoids the new names, so its value comes back to `M` (`hback`, e.g. `den_back`). -/
theorem succTyped_of_temp {M : Model V env} {sig : String → Option (List Sh × Sh)} {kf K : Nat} {nS : String}
    {rest : List Sh} {res : Sh} {s : X} (hws : EngineLam.wfk (rest.length + 1) (tr s) = true)
    (hT : ∀ (φ : LevelParam → Nat) (NV P RV ih : V), (∀ ρ, Denotes M.cval env φ ρ natC NV) →
      (∀ ρ, Denotes M.cval env φ ρ (piV (rest.map trS) (trS res)) P) →
      (∀ ρ, Denotes M.cval env φ ρ (trS res) RV) → ih ∈ˢ P →
      ∃ (env' : Env) (M' : Model V env') (tab : Tab) (eqs : List (Expr × Expr)) (cC : ConstantInfo) (F Z0 SU : V),
        CvalParams M' ∧ natLitSupported env' = true ∧ TabOk M' tab ∧ EqsOk M' eqs ∧
        tab (nm "Prod") = some GenIte.prodHead ∧ env'.find? (nm2 "Prod" "casesOn") = some cC ∧
        cC.toConstantVal.levelParams = pcN ∧
        nok sig kf K tab eqs (.nt :: (Sh.nt :: rest).reverse) s = true ∧
        ADel M' sig kf (.nt :: (Sh.nt :: rest).reverse) s ∧
        tyOk tab eqs ((.nt :: (Sh.nt :: rest).reverse).map trS) K (N (.nt :: (Sh.nt :: rest).reverse) s)
          (trS res) = true ∧
        NatSem M' φ NV Z0 SU ∧ (∀ ρ, Denotes M'.cval env' φ ρ (trS res) RV) ∧
        (∀ ρ Yc, Denotes M'.cval env' φ ρ (.const (trName nS) []) Yc → Yc = F) ∧
        (∀ k, k ∈ˢ NV → app F k = ih) ∧
        (∀ xs, MemL M φ (rest.map trS) xs → MemL M' φ (rest.map trS) xs) ∧
        (∀ ρ Y, Denotes M'.cval env' φ ρ (tr (sRemap nS rest.length s)) Y →
          Denotes M.cval env φ ρ (tr (sRemap nS rest.length s)) Y)) :
    SuccTyped M nS rest res s := by
  intro φ ρ NV P RV k ih xs hN hPi hR hk hih hm
  obtain ⟨env', M', tab, eqs, cC, F, Z0, SU, hP', hnat', htab', heqs', htabPr, hfC, hlpC, hoks, hdels, htys, hN',
    hR', hF, hFk, hmem, hback⟩ := hT φ NV P RV ih hN hPi hR hih
  obtain ⟨Y, -, hY, d⟩ := succ_body hP' hnat' htab' heqs' htabPr hfC hlpC sig kf K rest res nS s hoks hdels htys hws
    hN' hR' F hF ρ k hk xs (hmem xs hm)
  have d' := d ρ
  rw [hFk k hk] at d'
  exact ⟨Y, hback _ _ d', hY⟩

end mono


/-- **a constant valued by ANY member of its type** (no δ): the base of the temp model of `succTyped_of_temp`
(`X := lamR 1 ⟦Nat⟧ (fun _ => ih)`). Terms that avoid the new name come back (`den_back`). -/
theorem val_step {M : Model V env} (hP : CvalParams M) (hnat : natLitSupported env = true) {tab : Tab}
    (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
    (k : Name) (T v : Expr) (hint : ReducibilityHint)
    (hfk : env.find? k = none) (hkF : k ≠ falseName) (hkE : k ≠ eqName)
    (hwT : EngineLam.wfk 0 T = true) (heT : ecl T = true) (hnoC : ∀ p ∈ eqs, noC k p.1 = true)
    (X : V) (hX : ∃ P, Denotes M.cval env (fun _ => 0) (fun _ => empty) T P ∧ X ∈ˢ P) :
    ∃ M1 : Model V (ext env (.defnInfo ⟨k, [], T⟩ v hint)), CvalParams M1 ∧
      natLitSupported (ext env (.defnInfo ⟨k, [], T⟩ v hint)) = true ∧ TabOk M1 tab ∧ EqsOk M1 eqs ∧
      (∀ m, m ≠ k → M1.cval m = M.cval m) ∧
      (∀ φ ρ e x, Denotes M.cval env φ ρ e x → Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ e x) ∧
      (∀ φ ρ, Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ (.const k []) X) ∧
      ∀ φ ρ e x, noC k e = true → Denotes M1.cval (ext env (.defnInfo ⟨k, [], T⟩ v hint)) φ ρ e x →
        Denotes M.cval env φ ρ e x := by
  let cK : ConstantInfo := .defnInfo ⟨k, [], T⟩ v hint
  have hnK : cK.name = k := rfl
  have hnpK : ∀ tbl, cK ≠ .projInfo tbl := fun _ h => nomatch h
  obtain ⟨A, dA, hXA⟩ := hX
  have hXk : ∀ φ ρ, ∃ P, Denotes (upd M.cval cK.name (fun _ => X)) (ext env cK) φ ρ cK.toConstantVal.type P ∧
      X ∈ˢ P := fun φ ρ => ⟨A, den_ext hfk hnpK _
        (den_phi hP (EngineLam.den_move hwT (fun i hi => absurd hi (Nat.not_lt_zero i)) dA) heT), hXA⟩
  let M1 := Model.extend M cK hfk hnpK hkF hkE (fun _ => X) hXk
  have hk1v : ∀ ψ, M1.cval k ψ = X := fun ψ => by
    show upd M.cval cK.name (fun _ => X) k ψ = X
    rw [hnK]; simp [upd]
  refine ⟨M1, Model.extend_params M hP cK hfk hnpK hkF hkE _ hXk (fun _ _ _ => rfl), natLit_ext (c := cK) hfk hnat,
    tabOk_ext M cK hfk hnpK hkF hkE _ hXk htab, eqsOk_ext M cK hfk hnpK hkF hkE _ hXk hnat heqs hnoC, fun m hm => ?_,
    fun φ ρ e x h => den_ext hfk hnpK _ h, fun φ ρ => ?_, fun φ ρ e x hn h => den_back hfk hnpK hnat _ h hn⟩
  · have hb : (m == k) = false := by simpa [beq_iff_eq] using hm
    show upd M.cval cK.name (fun _ => X) m = M.cval m
    rw [hnK]; simp [upd, hb]
  · have := Denotes.const (cval := M1.cval) (φ := φ) (ρ := ρ) (us := [])
      (show (ext env cK).find? k = some cK by rw [find_ext, hnK]; simp) rfl
    rw [hk1v] at this; exact this


/-! ## backward transport across SEVERAL new constants (for `succTyped_of_temp`'s `hback` after a fold) -/

/-- `e` mentions no constant in `New` (and no string literal, no `let`) -/
def noCs (New : Name → Bool) : Expr → Bool
  | .const m _ => !New m
  | .app f a => noCs New f && noCs New a
  | .lam t b _ => noCs New t && noCs New b
  | .forallE t b _ => noCs New t && noCs New b
  | .proj _ _ e => noCs New e
  | .lit (.strVal _) => false
  | .letE _ _ _ => false
  | _ => true

/-- **backward transport between two models**: where the environments and the values agree off `New`, a term
avoiding `New` denotes in the smaller model what it denotes in the larger -/
theorem den_restrict {cval cval' : Name → (LevelParam → Nat) → V} {env' : Env} (New : Name → Bool)
    (hfind : ∀ m, New m = false → env'.find? m = env.find? m) (hcv : ∀ m, New m = false → cval' m = cval m)
    (hproj : ∀ T i, env'.findProj? T i = env.findProj? T i)
    (hz : New natZeroName = false) (hs : New natSuccName = false)
    {φ : LevelParam → Nat} {ρ : BVarIdx → V} {e : Expr} {v : V}
    (h : Denotes cval' env' φ ρ e v) (hn : noCs New e = true) : Denotes cval env φ ρ e v := by
  induction h with
  | bvar => exact .bvar
  | sort => exact .sort
  | @const ρ n us ci hf hlen =>
    have hne : New n = false := by simpa [noCs] using hn
    rw [hcv n hne]
    exact .const (by rw [← hfind n hne]; exact hf) hlen
  | app _ _ ihf iha =>
    simp only [noCs, Bool.and_eq_true] at hn; exact .app (ihf hn.1) (iha hn.2)
  | lam _ _ hP ihA ihF =>
    simp only [noCs, Bool.and_eq_true] at hn; exact .lam (ihA hn.1) (fun x hx => ihF x hx hn.2) hP
  | pi _ _ hP ihA ihB =>
    simp only [noCs, Bool.and_eq_true] at hn; exact .pi (ihA hn.1) (fun x hx => ihB x hx hn.2) hP
  | proj_table ht _ ih => exact .proj_table (by rw [← hproj]; exact ht) (ih hn)
  | proj_fst ht _ ih => exact .proj_fst (by rw [← hproj]; exact ht) (ih hn)
  | proj_snd ht _ ih => exact .proj_snd (by rw [← hproj]; exact ht) (ih hn)
  | @natLit ρ k X' _ ih =>
    refine .natLit (ih ?_)
    cases k with
    | zero => simp [natLitToConstructor, noCs, hz]
    | succ k => simp [natLitToConstructor, noCs, hs]
  | strLit => simp [noCs] at hn

end Bridge.Close
