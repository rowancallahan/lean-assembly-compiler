/- Bridge.GenCases: the structural fields of `GenR.Cases` (variables, fuel-loop branches, let, Prod.casesOn, calls). -/
import Bridge.GenR
import Bridge.Real.NanoF

namespace Bridge.GenCases
open ConLeche ConLeche.SetModel SetTheory Bridge Bridge.Real Bridge.Real.Engine Bridge.ModelExists2
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR
open Bridge.Real.NanoDen (encL LU8c u64C nm nm2)

universe w
variable {V : Type w} [SetTheory V]

/-! ## helpers -/

theorem substB_apps {as : List Expr} : ∀ (f : Expr) (bs : List Expr),
    substB as (Engine.apps f bs) = Engine.apps (substB as f) (bs.map (substB as))
  | _, [] => rfl
  | f, b :: bs => by simp only [Engine.apps, List.map_cons]; rw [substB_apps (.app f b) bs]; rfl

theorem bvarsE_take {ws : List Expr} : ∀ n, n ≤ ws.length → (bvarsE n).map (substB ws) = (ws.take n).reverse
  | 0, _ => rfl
  | n + 1, h => by
    have hl : n < ws.length := by omega
    simp only [bvarsE, List.map_cons, bvarsE_take (ws := ws) n (by omega), List.take_add_one, List.getElem?_eq_getElem hl,
      Option.toList_some, List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

theorem bvarsE_subst (ws : List Expr) : (bvarsE ws.length).map (substB ws) = ws.reverse := by
  rw [bvarsE_take _ (Nat.le_refl _), List.take_length]

theorem DenL.split {M : Model V env} {φ ρ} : ∀ {as bs : List Expr} {zs : List V}, DenL M φ ρ (as ++ bs) zs →
    ∃ xs ys, zs = xs ++ ys ∧ DenL M φ ρ as xs ∧ DenL M φ ρ bs ys
  | [], _, zs, h => ⟨[], zs, rfl, .nil, h⟩
  | a :: as, bs, _, .cons h1 h2 => by
    obtain ⟨xs, ys, rfl, d1, d2⟩ := DenL.split (as := as) h2
    exact ⟨_ :: xs, ys, rfl, .cons h1 d1, d2⟩

/-- replacing the last argument by a term with the same denotation -/
theorem den_apps_last {M : Model V env} {φ ρ} {h e1 e2 : Expr} {L : List Expr} {X Y : V}
    (hd : Denotes M.cval env φ ρ (Engine.apps h (L ++ [e1])) X) (h1 : Denotes M.cval env φ ρ e1 Y)
    (h2 : Denotes M.cval env φ ρ e2 Y) : Denotes M.cval env φ ρ (Engine.apps h (L ++ [e2])) X := by
  obtain ⟨F, zs, dF, dz, rfl⟩ := apps_inv hd
  obtain ⟨xs, ys, rfl, d1, d2⟩ := DenL.split dz
  cases d2 with
  | cons d hn =>
    cases hn
    obtain rfl := Denotes_functional d h1
    exact den_apps dF (d1.append (.cons h2 .nil))

/-- the encodings of a value list, typed at their shapes' types -/
theorem argsC_enc {tab : Tab} {eqs : List (Expr × Expr)} {encB : List UInt64 → Expr}
    (hty : ∀ v, HasTy tab eqs [] (encV encB v) (trS (valSh v))) :
    ∀ ws : List ExprSpec.V, ArgsC tab eqs [] (ws.map (fun v => trS (valSh v))) (ws.map (encV encB))
  | [] => .nil
  | w :: ws => .cons (hty w) (argsC_enc hty ws)

/-- `R` at a term without `Nat.casesOn` is its main branch -/
theorem R_main {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr} {o : List (String × X × X)}
    {kf : Nat} {thms : List Thm} {vs : List ExprSpec.V} {e : X} {r : ExprSpec.V} (hnc : noNC e = true)
    (h : GenR.R M φ encB o kf thms vs e r) : ∀ sh, xsh (sigOf o) kf (vs.map valSh) e = some sh →
      (∀ t ∈ auxEqs (sigOf o) kf (vs.map valSh) e, t ∈ thms) →
      Same M φ encB (substB (vs.map (encV encB)) (N (vs.map valSh) e)) r := by
  unfold GenR.R at h
  split at h
  · simp [noNC] at hnc
  · exact fun sh hx ha => h sh hnc hx ha

section
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}

/-- encodings denote (from their typing; buffers by the prelude's choice) -/
def EncDen (M : Model V env) (φ : LevelParam → Nat) (encB : List UInt64 → Expr) : Prop :=
  ∀ (v : ExprSpec.V) (ρ : BVarIdx → V), ∃ X, Denotes M.cval env φ ρ (encV encB v) X

theorem case_bv (henc : EncDen M φ encB) {vs : List ExprSpec.V} {i : Nat} {v : ExprSpec.V}
    (hi : vs[i]? = some v) : GenR.R M φ encB o kf thms vs (.bv i) v := by
  intro sh _ _ _ ρ
  have : (vs.map (encV encB)).getD i (.bvar 0) = encV encB v := by
    simp [List.getD_eq_getElem?_getD, hi]
  simp only [N, substB, this]
  obtain ⟨X, hX⟩ := henc v ρ
  exact ⟨X, hX, hX⟩

theorem natCases_none (hres : sigOf o "Nat.casesOn" = none) {Γ : List Sh} {ls : List Nat} {Mo d z T s : X} {sh : Sh}
    (hd : ∀ i, d ≠ .bv i) : xsh (sigOf o) kf Γ (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) ≠ some sh := by
  intro hx
  cases kf with
  | zero => simp [xsh] at hx
  | succ k => rw [xsh_apps] at hx; obtain ⟨i, hi⟩ := natCases_bv hres hx; exact hd i hi

theorem case_natZ (hres : sigOf o "Nat.casesOn" = none) {vs : List ExprSpec.V} {ls : List Nat} {Mo d z T s : X}
    {r : ExprSpec.V} (hd : Ev (progOf o) vs d (.n 0)) (hz : GenR.R M φ encB o kf thms vs z r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) r := by
  cases d with
  | bv fi => exact .inl ⟨NanoF.ev_bv hd, hz⟩
  | _ => intro sh _ hx; refine absurd hx (natCases_none hres ?_); intro i h; cases h

theorem case_natS (hres : sigOf o "Nat.casesOn" = none) {vs : List ExprSpec.V} {ls : List Nat} {Mo d z T s : X}
    {k : Nat} {r : ExprSpec.V} (hd : Ev (progOf o) vs d (.n (k + 1))) (hs : GenR.R M φ encB o kf thms (.n k :: vs) s r) :
    GenR.R M φ encB o kf thms vs (ExprSpec.apps (.c "Nat.casesOn" ls) [Mo, d, z, .lam T s]) r := by
  cases d with
  | bv fi => exact .inr ⟨k, NanoF.ev_bv hd, hs⟩
  | _ => intro sh _ hx; refine absurd hx (natCases_none hres ?_); intro i h; cases h
end

section sem
variable {env : Env} {M : Model V env} {φ : LevelParam → Nat} {encB : List UInt64 → Expr}
  {o : List (String × X × X)} {kf : Nat} {thms : List Thm}
  {pins : List NatOpPinSet} {ds : Array Declaration}
  (acc : Cached.checkDecls .verified pins ds = .ok env) (hP : CvalParams M) (hnat : natLitSupported env = true)
  {tab : Tab} (htab : TabOk M tab) {eqs : List (Expr × Expr)} (heqs : EqsOk M eqs)
  (hthms : ThmsOk ds tab eqs thms)
  (hty : ∀ v, HasTy tab eqs [] (encV encB v) (trS (valSh v)))
  (hps : ProgSh (progOf o) (sigOf o))
include acc hP hnat htab heqs hthms hty hps

/-- **the `let` case**: the aux equation at the env's and the value's encodings, then the body -/
theorem case_lt {vs : List ExprSpec.V} {nd : Bool} {t v b : X} {a r : ExprSpec.V}
    (hev : Ev (progOf o) vs v a) (hv : GenR.R M φ encB o kf thms vs v a)
    (hb : GenR.R M φ encB o kf thms (a :: vs) b r) : GenR.R M φ encB o kf thms vs (.lt nd t v b) r := by
  intro sh hnc hx haux ρ
  simp only [noNC, Bool.and_eq_true] at hnc
  obtain ⟨⟨-, hvn⟩, hbn⟩ := hnc
  cases kf with
  | zero => simp [xsh] at hx
  | succ k =>
    simp only [xsh] at hx
    split at hx
    · rename_i sv hsv
      split at hx
      · rename_i htsv
        have hva := ev_sh hps hev k sv hsv
        have hsv' := xsh_mono hsv
        have hx' := xsh_mono hx
        simp only [auxEqs, hsv', hx'] at haux
        -- the value and the body
        obtain ⟨Xa, dv, da⟩ := R_main hvn hv sv hsv' (fun t ht => haux t (List.mem_append_left _ ht)) ρ
        have hbm := R_main hbn hb sh (by rw [List.map_cons, hva]; exact hx')
          (by rw [List.map_cons, hva]; intro t ht; exact haux t (List.mem_append_right _ (List.mem_cons_of_mem _ ht)))
        simp only [List.map_cons, hva] at hbm
        obtain ⟨Y, dY1, dY2⟩ := hbm ρ
        -- the aux equation's instance
        let t0 := auxThm (kname (vs.map valSh) (.lt nd t v b)) (sv :: vs.map valSh) sh (N (sv :: vs.map valSh) b)
        have hmem : t0 ∈ thms := haux t0 (List.mem_append_right _ List.mem_cons_self)
        have hTs : t0.Ts = ((a :: vs).reverse).map (fun v => trS (valSh v)) := by
          simp [t0, auxThm, hva, List.map_reverse]
        have c := Conv.inst (tab := tab) (eqs := eqs) (thms := thms) (Γ := []) (t := t0)
          (as := ((a :: vs).reverse).map (encV encB)) hmem (hTs ▸ argsC_enc hty _)
        have h0 : GammaOk M φ ρ ([] : List Expr) := fun _ _ h => by simp at h
        obtain ⟨X, -, d1, d2, -, -⟩ := conv_sound acc hP hnat htab heqs hthms h0 c
        have hrev : (((a :: vs).reverse).map (encV encB)).reverse = encV encB a :: vs.map (encV encB) := by
          simp [List.map_reverse]
        rw [hrev] at d1 d2
        obtain rfl := Denotes_functional d2 dY1
        refine ⟨X, ?_, dY2⟩
        -- the let term is the aux call with the value in place of its encoding
        have e1 : substB (encV encB a :: vs.map (encV encB)) t0.lhs =
            Engine.apps (.const (kname (vs.map valSh) (.lt nd t v b)) [])
              ((vs.map (encV encB)).reverse ++ [encV encB a]) := by
          simp only [t0, auxThm, substB_apps]
          rw [show (sv :: List.map valSh vs).length = (encV encB a :: vs.map (encV encB)).length by simp,
            bvarsE_subst]
          simp [substB]
        rw [e1] at d1
        have e2 : substB (vs.map (encV encB)) (N (vs.map valSh) (.lt nd t v b)) =
            Engine.apps (.const (kname (vs.map valSh) (.lt nd t v b)) [])
              ((vs.map (encV encB)).reverse ++ [substB (vs.map (encV encB)) (N (vs.map valSh) v)]) := by
          simp only [N, substB_apps, List.map_append, List.map_cons, List.map_nil]
          rw [show (List.map valSh vs).length = (vs.map (encV encB)).length by simp, bvarsE_subst]
          simp [substB]
        rw [e2]
        exact den_apps_last d1 da dv
      · cases hx
    · cases hx
end sem

end Bridge.GenCases
