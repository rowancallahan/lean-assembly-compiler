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

/-! ## more helpers (calls) -/

theorem spine_app_head {g a : X} : (ExprSpec.spine (.app g a)).1 = (ExprSpec.spine g).1 := by
  simp [ExprSpec.spine]

/-- a head-`Prod.casesOn`-free application normalizes pointwise -/
theorem N_app {Γ : List Sh} {g a : X} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn")
    (hg : (ExprSpec.spine g).1 = .c n ls) : N Γ (.app g a) = .app (N Γ g) (N Γ a) := by
  refine N.eq_8 Γ g a (fun ls' A B M v t t1 b hf _ => ?_)
  subst hf; simp [ExprSpec.spine] at hg; exact hn hg.1.symm

theorem N_spine {Γ : List Sh} {n : String} {ls : List Nat} (hn : n ≠ "Prod.casesOn") :
    ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls →
      N Γ (ExprSpec.apps g as) = Engine.apps (N Γ g) (as.map (N Γ))
  | [], _, _ => rfl
  | a :: as, g, hg => by
    have hg' : (ExprSpec.spine (.app g a)).1 = .c n ls := by rw [spine_app_head]; exact hg
    have e : ExprSpec.apps g (a :: as) = ExprSpec.apps (.app g a) as := rfl
    rw [e, N_spine hn as (.app g a) hg', N_app hn hg]; rfl

theorem N_call {Γ : List Sh} {n : String} {as : List X} (hn : n ≠ "Prod.casesOn") :
    N Γ (ExprSpec.apps (.c n []) as) = Engine.apps (.const (trName n) []) (as.map (N Γ)) := by
  rw [N_spine hn as (.c n []) rfl]; rfl

theorem auxEqs_app {sig : String → Option (List Sh × Sh)} {k : Nat} {Γ : List Sh} {g a : X} {n : String}
    {ls : List Nat} (hn : n ≠ "Prod.casesOn") (hg : (ExprSpec.spine g).1 = .c n ls) :
    auxEqs sig k Γ (.app g a) = auxEqs sig k Γ g ++ auxEqs sig k Γ a := by
  refine auxEqs.eq_3 sig k Γ g a (fun ls' A B M v t t1 b hf _ => ?_)
  subst hf; simp [ExprSpec.spine] at hg; exact hn hg.1.symm

/-- `auxEqs` on such a spine is the arguments' (the head constant has none) -/
theorem auxEqs_spine {sig : String → Option (List Sh × Sh)} {k : Nat} {Γ : List Sh} {n : String} {ls : List Nat}
    (hn : n ≠ "Prod.casesOn") : ∀ (as : List X) (g : X), (ExprSpec.spine g).1 = .c n ls →
      ∀ t ∈ auxEqs sig k Γ (ExprSpec.apps g as), t ∈ auxEqs sig k Γ g ∨ ∃ a ∈ as, t ∈ auxEqs sig k Γ a
  | [], _, _, t, ht => .inl ht
  | a :: as, g, hg, t, ht => by
    have hg' : (ExprSpec.spine (.app g a)).1 = .c n ls := by rw [spine_app_head]; exact hg
    rcases auxEqs_spine hn as (.app g a) hg' t ht with h | ⟨a', ha', h⟩
    · rw [auxEqs_app hn hg] at h
      rcases List.mem_append.mp h with h | h
      · exact .inl h
      · exact .inr ⟨a, List.mem_cons_self, h⟩
    · exact .inr ⟨a', List.mem_cons_of_mem _ ha', h⟩

/-- `lit (k+1)` and `succ (lit k)` denote the same (`Denotes.natLit`) -/
theorem den_litS {M : Model V env} {φ ρ} {k : Nat} {X : V} :
    Denotes M.cval env φ ρ (.lit (.natVal (k + 1))) X ↔ Denotes M.cval env φ ρ (.app Tiny.succC (.lit (.natVal k))) X := by
  constructor
  · intro h; cases h with | natLit h => exact h
  · intro h; exact .natLit h

theorem substB_comp {A B : List Expr} : ∀ {k : Nat} {e : Expr}, sc k e = true → k ≤ B.length →
    substB A (substB B e) = substB (B.map (substB A)) e
  | _, .bvar j, h, hk => by
    simp only [sc, decide_eq_true_eq] at h
    have hj : j < B.length := by omega
    simp [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  | _, .sort _, _, _ | _, .const _ _, _, _ | _, .lit (.natVal _), _, _ => rfl
  | _, .app f a, h, hk => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB, substB_comp h.1 hk, substB_comp h.2 hk]
  | _, .lit (.strVal _), h, _ | _, .fvar _ _, h, _ | _, .lam _ _ _, h, _ | _, .forallE _ _ _, h, _
  | _, .letE _ _ _, h, _ | _, .proj _ _ _, h, _ => by simp [sc] at h

/-- substitution respects pointwise-equal denotations (binder-free, scoped) -/
theorem den_substB_congr {M : Model V env} {φ ρ} {A B : List Expr} (hl : A.length = B.length)
    (hAB : ∀ (j : Nat) (a b : Expr), A[j]? = some a → B[j]? = some b → ∀ X, Denotes M.cval env φ ρ a X → Denotes M.cval env φ ρ b X) :
    ∀ {k : Nat} {e : Expr} {X : V}, sc k e = true → k ≤ A.length →
      Denotes M.cval env φ ρ (substB A e) X → Denotes M.cval env φ ρ (substB B e) X
  | _, .bvar j, X, h, hk, d => by
    simp only [sc, decide_eq_true_eq] at h
    have hjA : j < A.length := by omega
    have hjB : j < B.length := by omega
    simp only [substB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB,
      Option.getD_some] at d ⊢
    exact hAB j _ _ (List.getElem?_eq_getElem hjA) (List.getElem?_eq_getElem hjB) X d
  | _, .sort _, _, _, _, d | _, .const _ _, _, _, _, d | _, .lit (.natVal _), _, _, _, d => d
  | _, .app f a, X, h, hk, d => by
    simp only [sc, Bool.and_eq_true] at h
    simp only [substB] at d ⊢
    cases d with
    | app hf ha => exact .app (den_substB_congr hl hAB h.1 hk hf) (den_substB_congr hl hAB h.2 hk ha)
  | _, .lit (.strVal _), _, h, _, _ | _, .fvar _ _, _, h, _, _ | _, .lam _ _ _, _, h, _, _
  | _, .forallE _ _ _, _, h, _, _ | _, .letE _ _ _, _, h, _, _ | _, .proj _ _ _, _, h, _, _ => by simp [sc] at h

theorem lookup_progOf : ∀ {o : List (String × X × X)} {n : String} {body : X},
    (progOf o).lookup n = some body → ∃ ty, o.lookup n = some (ty, body)
  | [], _, _, h => by simp [progOf] at h
  | (m, ty, v) :: o, n, body, h => by
    simp only [progOf, List.map_cons, List.lookup_cons] at h ⊢
    split at h
    · cases h; exact ⟨ty, rfl⟩
    · exact lookup_progOf (o := o) h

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
