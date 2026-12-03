/- Bridge.Gen.XshOk: the emitter's output is in `xsh`'s accepted shape (EXPR.md §10). For every node `emit` accepts,
the emitted term checks under `xsh` at the emitted shape (a CONTINUE: the def's result), contains no `Nat.casesOn`,
and its normal form is closed at the context's length. -/
import Bridge.GenCases

namespace Bridge.Gen.XshOk
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Real.NanoTiny (spine_c)

/-- the shapes of a binder stack (innermost first) -/
def ctx (bs : Bs) : List Sh := bs.map fun b => psSh b.2

/-- what an emitted term satisfies at shape `s` (from some fuel on) -/
def XOK (sig : String → Option (List Sh × Sh)) (Γ : List Sh) (x : X) (s : Sh) : Prop :=
  (∃ k, ∀ k', k ≤ k' → xsh sig k' Γ x = some s) ∧ noNC x = true ∧ ∀ (d : Name) (i : Nat), sc Γ.length (N d i Γ x) = true

/-- the same for an argument list at shapes `ss` -/
def XL (sig : String → Option (List Sh × Sh)) (Γ : List Sh) (xs : List X) (ss : List Sh) : Prop :=
  (∃ k, ∀ k', k ≤ k' → xs.mapM (xsh sig k' Γ) = some ss) ∧ ∀ x ∈ xs, noNC x = true ∧ ∀ (d : Name) (i : Nat), sc Γ.length (N d i Γ x) = true

theorem xsh_le {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {x : X} {s : Sh} {k : Nat}
    (h : xsh sig k Γ x = some s) : ∀ k', k ≤ k' → xsh sig k' Γ x = some s := by
  intro k' hk
  induction hk with
  | refl => exact h
  | step _ ih => exact xsh_mono ih

theorem flatSh_all : ∀ s : Sh, flatSh s = true
  | .uw | .nt | .ls | .bf => rfl
  | .p a b => by simp [flatSh, flatSh_all a, flatSh_all b]

theorem sc_eapps (k : Nat) : ∀ (as : List Expr) (f : Expr), sc k (Engine.apps f as) = (sc k f && as.all (sc k))
  | [], f => by simp [Engine.apps]
  | a :: as, f => by
    rw [show Engine.apps f (a :: as) = Engine.apps (.app f a) as from rfl, sc_eapps k as]
    simp [sc, Bool.and_assoc]

theorem sc_bvarsE {n : Nat} : ∀ m, m ≤ n → ∀ e ∈ bvarsE m, sc n e = true
  | 0, _, e, he => by simp [bvarsE] at he
  | m + 1, hm, e, he => by
    simp only [bvarsE, List.mem_cons] at he
    rcases he with rfl | he
    · simp [sc]; omega
    · exact sc_bvarsE m (by omega) e he

theorem sc_kapp {n : Nat} (c : Name) (L : List Expr) (hL : ∀ e ∈ L, sc n e = true) :
    sc n (Engine.apps (.const c []) (bvarsE n ++ L)) = true := by
  rw [sc_eapps]
  simp only [sc, Bool.true_and, List.all_eq_true, List.mem_append]
  rintro e (he | he)
  · exact sc_bvarsE n (Nat.le_refl _) e he
  · exact hL e he

/-- `N` on a shape's type: constants and applications -/
theorem sc_N_shTy {Γ : List Sh} {n : Nat} {d : Name} : ∀ (s : Sh) (i : Nat), sc n (N d i Γ (shTy s)) = true
  | .uw, _ | .nt, _ | .bf, _ => by simp [shTy, U, N, sc]
  | .ls, _ => by simp [shTy, N, sc]
  | .p a b, i => by
    rw [show shTy (.p a b) = ExprSpec.apps (.c "Prod" [0, 0]) [shTy a, shTy b] from rfl,
      N_spine (n := "Prod") ⟨by decide, by decide⟩ _ _ rfl]
    simp [sc_eapps, N, sc, spArgs, size, sc_N_shTy a, sc_N_shTy b]

theorem sc_tr_shTy {n : Nat} : ∀ s : Sh, sc n (tr (shTy s)) = true
  | .uw | .nt | .bf | .ls => by simp [shTy, U, tr, sc]
  | .p a b => by simp [shTy, ExprSpec.apps, tr, sc, sc_tr_shTy a, sc_tr_shTy b]

theorem noNC_shTy : ∀ s : Sh, noNC (shTy s) = true
  | .uw | .nt | .bf | .ls => by simp [shTy, U, noNC, outside]
  | .p a b => by simp [shTy, ExprSpec.apps, noNC, outside, noNC_shTy a, noNC_shTy b]

/-! ## binder stacks -/

theorem findSlot_ctx : ∀ {s : Nat} {bs : Bs} {i : Nat} {sh : Sh}, findSlot s bs = some (i, sh) → (ctx bs)[i]? = some sh
  | _, [], _, _, h => by simp [findSlot] at h
  | s, (s', .sh sh') :: bs, i, sh, h => by
    simp only [findSlot] at h
    split at h
    · cases h; rfl
    · obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he; simpa [ctx] using findSlot_ctx hj
  | s, (s', .inp) :: bs, i, sh, h | s, (s', .fuel) :: bs, i, sh, h => by
    simp only [findSlot] at h
    obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
    cases he; simpa [ctx] using findSlot_ctx hj

theorem findB_ctx {q : Nat × Ps → Bool} {p : Ps} (hq : ∀ b, q b = true → b.2 = p) :
    ∀ {bs : Bs} {i : Nat}, findB q bs = some i → (ctx bs)[i]? = some (psSh p)
  | [], _, h => by simp [findB] at h
  | b :: bs, i, h => by
    simp only [findB] at h
    split at h
    · rename_i hb; cases h; simp [ctx, hq b hb]
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa [ctx] using findB_ctx hq hj

theorem inpX_ctx {bs : Bs} {x : X} (h : inpX bs = some x) : ∃ i, x = .bv i ∧ (ctx bs)[i]? = some .ls := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨i, rfl, findB_ctx (p := .inp) (fun b hb => by simpa using hb) hi⟩

theorem bv_ok (sig : String → Option (List Sh × Sh)) {Γ : List Sh} {i : Nat} {s : Sh} (h : Γ[i]? = some s) :
    XOK sig Γ (.bv i) s := by
  refine ⟨⟨1, fun k' hk => ?_⟩, rfl, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    simpa [xsh] using h
  · intro d i
    simp only [N, sc, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.mp h).1

/-! ## leaves -/

theorem lit_ok (sig : String → Option (List Sh × Sh)) (Γ : List Sh) (v : UInt64) (s : Sh)
    (hs : s = .nt ∨ s = .uw) : XOK sig Γ (lit s v.toNat) s := by
  rcases hs with rfl | rfl
  · refine ⟨⟨2, fun k' hk => ?_⟩, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
      simp [lit, xsh_apps, xshApp, spine_c]
    · simp [lit, ExprSpec.apps, List.foldl, U, noNC, outside]
    · simp [lit, ExprSpec.apps, List.foldl, U, N, sc]
  · refine ⟨⟨2, fun k' hk => ?_⟩, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
      simp [lit, U, xsh_apps, xshApp, spine_c, v.toNat_lt]
    · simp [lit, ExprSpec.apps, List.foldl, U, noNC, outside]
    · simp [lit, ExprSpec.apps, List.foldl, U, N, sc]

theorem nilL_ok (sig : String → Option (List Sh × Sh)) (Γ : List Sh) :
    XOK sig Γ (.app (.c "List.nil" [0]) (.c "UInt8" [])) .ls := by
  refine ⟨⟨2, fun k' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    simp [xsh, xshApp, ExprSpec.spine]
  · simp [noNC, outside]
  · simp [N, sc]

theorem bin_ok (sig : String → Option (List Sh × Sh)) {Γ : List Sh} {op : Nat} {a b : X}
    (h1 : 1 ≤ op) (h7 : op ≤ 10) (ha : XOK sig Γ a .uw) (hb : XOK sig Γ b .uw) : XOK sig Γ (binX op a b) .uw := by
  obtain ⟨⟨ka, hka⟩, na, sa⟩ := ha
  obtain ⟨⟨kb, hkb⟩, nb, sb⟩ := hb
  have hop : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 ∨ op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by omega
  refine ⟨⟨max ka kb + 1, fun k' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    have e1 := hka k (by omega); have e2 := hkb k (by omega)
    rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [binX, xsh_apps, xshApp, spine_c, binInst, e1, e2]
  · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [binX, noNC_apps, noNC, outside, U, na, nb]
  · rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [binX, N_spine (Γ := Γ) ⟨by decide, by decide⟩ _ _ rfl, sc_eapps, N, sc, U, sa, sb, ExprSpec.apps, List.foldl]

/-! ## calls -/

/-- `xshApp` on a call of a non-reserved name: the signature, else the primitive's -/
theorem xshApp_call_eq {sig : String → Option (List Sh × Sh)} {rec : List Sh → X → Option Sh} {Γ : List Sh}
    {n : String} {as : List X} (hn : n ∉ resNames) :
    xshApp sig rec Γ (ExprSpec.apps (.c n []) as) =
      match sig n with
      | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
      | none => match VType.primSig n with
        | some (ps, res) => if as.mapM (rec Γ) = some ps then some res else none
        | none => none := by
  simp only [xshApp, spine_c]
  split
  all_goals first
    | (exfalso; simp_all [resNames, VType.binNames]; done)
    | skip
  rename_i _ n' ls' as' _ _ _ _ _ _ _ heq
  simp only [Prod.mk.injEq, X.c.injEq] at heq
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq
  have hb : n ∉ VType.binNames := fun h => hn (by simp [resNames, h])
  simp only [binInst_none hb, ite_true]
  cases sig n with
  | some p => rfl
  | none => cases VType.primSig n <;> rfl

theorem noNC_call {n : String} {as : List X} (hn : n ∉ resNames) (h : ∀ x ∈ as, noNC x = true) :
    noNC (ExprSpec.apps (.c n []) as) = true := by
  have hno : n ≠ "Nat.casesOn" := fun h => hn (by simp [resNames, h])
  simp [noNC_apps, noNC, outside, hno, List.all_eq_true.mpr h]

theorem N_call' {d : Name} {i : Nat} {Γ : List Sh} {n : String} {as : List X} (hn : n ∉ resNames) :
    N d i Γ (ExprSpec.apps (.c n []) as) =
      Engine.apps (.const (trName n) []) ((spArgs i (.c n []) as).map (fun p => N d p.2 Γ p.1)) :=
  N_call ⟨fun h => hn (by simp [resNames, h]), fun h => hn (by simp [resNames, h])⟩

/-- a call to a def or primitive of signature `(ss, r)` on arguments checked at `ss` -/
theorem call_ok {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {n : String} {xs : List X} {ss : List Sh} {r : Sh}
    (hn : n ∉ resNames)
    (hs : sig n = some (ss, r) ∨ (sig n = none ∧ VType.primSig n = some (ss, r))) (hx : XL sig Γ xs ss) :
    XOK sig Γ (ExprSpec.apps (.c n []) xs) r := by
  obtain ⟨⟨k, hk⟩, hxs⟩ := hx
  refine ⟨⟨k + 1, fun k' hk' => ?_⟩, noNC_call hn (fun x hx => (hxs x hx).1), ?_⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    rw [xsh_apps, xshApp_call_eq hn]
    rcases hs with hs | ⟨hs, hp⟩
    · simp [hs, hk j (by omega)]
    · simp [hs, hp, hk j (by omega)]
  · intro d i
    rw [N_call' hn, sc_eapps]
    simp only [sc, Bool.true_and, List.all_eq_true, List.mem_map]
    rintro _ ⟨⟨x, j⟩, hx, rfl⟩
    have hx' : x ∈ xs := by
      rw [← spArgs_fst i xs (X.c n [])]; exact List.mem_map.mpr ⟨(x, j), hx, rfl⟩
    exact (hxs x hx').2 d j

theorem XL_nil (sig : String → Option (List Sh × Sh)) (Γ : List Sh) : XL sig Γ [] [] :=
  ⟨⟨0, fun _ _ => rfl⟩, fun _ h => by simp at h⟩

theorem XL_cons {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {x : X} {s : Sh} {xs : List X} {ss : List Sh}
    (h1 : XOK sig Γ x s) (h2 : XL sig Γ xs ss) : XL sig Γ (x :: xs) (s :: ss) := by
  obtain ⟨⟨k1, hk1⟩, n1, s1⟩ := h1
  obtain ⟨⟨k2, hk2⟩, h2⟩ := h2
  refine ⟨⟨max k1 k2, fun k' hk => ?_⟩, ?_⟩
  · simp [List.mapM_cons, hk1 k' (by omega), hk2 k' (by omega)]
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨n1, s1⟩
    · exact h2 y hy

theorem XL_append {sig : String → Option (List Sh × Sh)} {Γ : List Sh} :
    ∀ {xs ys : List X} {ss ts : List Sh}, XL sig Γ xs ss → XL sig Γ ys ts → XL sig Γ (xs ++ ys) (ss ++ ts)
  | [], ys, ss, ts, h1, h2 => by
    obtain ⟨⟨k, hk⟩, -⟩ := h1
    have := hk k (Nat.le_refl _)
    simp at this; subst this; simpa using h2
  | x :: xs, ys, ss, ts, h1, h2 => by
    obtain ⟨⟨k, hk⟩, hx⟩ := h1
    have e := hk k (Nat.le_refl _)
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨s, hs, ss', hss, rfl⟩ := e
    have hx1 : XOK sig Γ x s := ⟨⟨k, fun k' hk' => by
        have e' := hk k' hk'
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at e'
        obtain ⟨s', hs', ss'', -, h⟩ := e'
        cases h; exact hs'⟩, (hx x (by simp)).1, (hx x (by simp)).2⟩
    have hxs : XL sig Γ xs ss' := ⟨⟨k, fun k' hk' => by
        have e' := hk k' hk'
        simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq] at e'
        obtain ⟨s', -, ss'', hss'', h⟩ := e'
        cases h; exact hss''⟩, fun y hy => hx y (List.mem_cons_of_mem _ hy)⟩
    simpa using XL_cons hx1 (XL_append hxs h2)

theorem XL_replicate {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {x : X} {s : Sh} (h : XOK sig Γ x s) :
    ∀ n, XL sig Γ (List.replicate n x) (List.replicate n s)
  | 0 => XL_nil sig Γ
  | n + 1 => XL_cons h (XL_replicate h n)

theorem inp_ok (sig : String → Option (List Sh × Sh)) {bs : Bs} {x : X} (h : inpX bs = some x) :
    XOK sig (ctx bs) x .ls := by
  obtain ⟨i, rfl, hi⟩ := inpX_ctx h
  exact bv_ok sig hi

theorem inps_ok (sig : String → Option (List Sh × Sh)) {bs : Bs} :
    ∀ {ps : List Ps} {xs : List X}, inps bs ps = some xs → XL sig (ctx bs) xs (ps.map psSh)
  | [], xs, h => by simp [inps] at h; subst h; exact XL_nil sig _
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind] at h
    rcases h1 : inpX bs with _ | x <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : inps bs ps with _ | ys <;> rw [h2] at h <;> simp at h
    subst h
    exact XL_cons (inp_ok sig h1) (inps_ok sig h2)
  | .fuel :: _, _, h | .sh _ :: _, _, h => by simp [inps] at h

theorem leadInp_spec : ∀ {ps : List Ps} {n : Nat} {r : List Ps}, leadInp ps = (n, r) → ps = List.replicate n .inp ++ r
  | [], n, r, h => by simp [leadInp] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .inp :: ps, n, r, h => by
    simp only [leadInp] at h
    rcases h1 : leadInp ps with ⟨n', r'⟩
    rw [h1] at h; simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [leadInp_spec h1]; simp [List.replicate_succ]
  | .fuel :: ps, n, r, h | .sh _ :: ps, n, r, h => by simp [leadInp] at h; obtain ⟨rfl, rfl⟩ := h; rfl

/-! ## `ite` -/

theorem noNC_lift (d : Nat) : ∀ (k : Nat) (x : X), noNC x = true → noNC (x.lift d k) = true
  | k, .bv i, _ => by simp [X.lift, noNC]
  | k, .c n ls, h => by simpa [X.lift] using h
  | k, .app f a, h => by simp only [noNC, Bool.and_eq_true] at h; simp [X.lift, noNC, noNC_lift d k f h.1, noNC_lift d k a h.2]
  | k, .lam t b, h => by
    simp only [noNC, Bool.and_eq_true] at h; simp [X.lift, noNC, noNC_lift d k t h.1, noNC_lift d (k + 1) b h.2]
  | k, .pi t b, h => by
    simp only [noNC, Bool.and_eq_true] at h; simp [X.lift, noNC, noNC_lift d k t h.1, noNC_lift d (k + 1) b h.2]
  | k, .lt nd t v b, h => by
    simp only [noNC, Bool.and_eq_true] at h
    simp [X.lift, noNC, noNC_lift d k t h.1.1, noNC_lift d k v h.1.2, noNC_lift d (k + 1) b h.2]
  | k, .nat _, _ => by simp [X.lift, noNC]

theorem noNC_inst {v : X} (hv : noNC v = true) : ∀ (k : Nat) (x : X), noNC x = true → noNC (X.inst v k x) = true
  | k, .bv i, _ => by unfold X.inst; split <;> simp [noNC, noNC_lift _ _ _ hv]
  | k, .c n ls, h => by simpa [X.inst] using h
  | k, .app f a, h => by
    simp only [noNC, Bool.and_eq_true] at h; simp [X.inst, noNC, noNC_inst hv k f h.1, noNC_inst hv k a h.2]
  | k, .lam t b, h => by
    simp only [noNC, Bool.and_eq_true] at h; simp [X.inst, noNC, noNC_inst hv k t h.1, noNC_inst hv (k + 1) b h.2]
  | k, .pi t b, h => by
    simp only [noNC, Bool.and_eq_true] at h; simp [X.inst, noNC, noNC_inst hv k t h.1, noNC_inst hv (k + 1) b h.2]
  | k, .lt nd t w b, h => by
    simp only [noNC, Bool.and_eq_true] at h
    simp [X.inst, noNC, noNC_inst hv k t h.1.1, noNC_inst hv k w h.1.2, noNC_inst hv (k + 1) b h.2]
  | k, .nat _, _ => by simp [X.inst, noNC]

theorem noNC_dropHead : ∀ x : X, noNC x = true → noNC x.dropHead = true
  | .lt nd t v b, h => by
    unfold X.dropHead
    split
    · exact h
    · simp only [noNC, Bool.and_eq_true] at h
      exact noNC_inst rfl 0 _ (noNC_dropHead b h.2)
  | .bv _, h | .c _ _, h | .app _ _, h | .lam _ _, h | .pi _ _, h | .nat _, h => by simpa [X.dropHead] using h

theorem ite_ok (sig : String → Option (List Sh × Sh)) {Γ : List Sh} {r : Sh} {n : Bool} {cmp : Nat} {a b t e : X}
    (hcmp : cmp = 1 ∨ cmp = 2) (ha : XOK sig Γ a (if n then .nt else .uw)) (hb : XOK sig Γ b (if n then .nt else .uw))
    (ht : XOK sig Γ t r) (he : XOK sig Γ e r) : XOK sig Γ (iteX r n cmp a b t e) r := by
  obtain ⟨⟨ka, hka⟩, na, sa⟩ := ha
  obtain ⟨⟨kb, hkb⟩, nb, sb⟩ := hb
  obtain ⟨⟨kt, hkt⟩, nt, st⟩ := ht
  obtain ⟨⟨ke, hke⟩, ne, se⟩ := he
  refine ⟨⟨max (max ka kb) (max kt ke) + 1, fun k' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    have e1 := hka k (by omega); have e2 := hkb k (by omega)
    have e3 := hkt k (by omega); have e4 := hke k (by omega)
    cases n <;> rcases hcmp with rfl | rfl <;>
      simp [iteX, beqInstU, xsh_apps, xshApp, spine_c, iteCond, decHead, flatSh_all, e1, e2, e3, e4, U]
  · have da := noNC_dropHead a na; have db := noNC_dropHead b nb
    cases n <;> rcases hcmp with rfl | rfl <;>
      simp [iteX, beqInstU, ExprSpec.apps, noNC_apps, noNC, outside, U, noNC_shTy, na, nb, nt, ne, da, db]
  · cases n <;> rcases hcmp with rfl | rfl <;>
      simp [iteX, beqInstU, ExprSpec.apps, List.foldl, N, U, sc, decOf, sc_tr_shTy, sa, sb, sc_kapp, sc_eapps,
        List.all_eq_true] <;>
      exact fun x hx => sc_bvarsE _ (Nat.le_refl _) x hx

/-! ## `let`, pairs -/

theorem let_ok (sig : String → Option (List Sh × Sh)) {Γ : List Sh} {vs R : Sh} {vx bx : X}
    (hv : XOK sig Γ vx vs) (hb : XOK sig (vs :: Γ) bx R) : XOK sig Γ (.lt true (shTy vs) vx bx) R := by
  obtain ⟨⟨kv, hkv⟩, nv, sv⟩ := hv
  obtain ⟨⟨kb, hkb⟩, nb, -⟩ := hb
  refine ⟨⟨max kv kb + 1, fun k' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    simp [xsh, hkv k (by omega), hkb k (by omega)]
  · simp [noNC, noNC_shTy, nv, nb]
  · intro d i
    simp only [N]
    exact sc_kapp _ _ (by simpa using sv d _)

theorem pairLet_ok (sig : String → Option (List Sh × Sh)) {Γ : List Sh} {l r R : Sh} {vx bx : X}
    (hv : XOK sig Γ vx (.p l r)) (hb : XOK sig (r :: l :: Γ) bx R) :
    XOK sig Γ (ExprSpec.apps (.c "Prod.casesOn" [1, 0, 0]) [shTy l, shTy r, .lam (shTy (.p l r)) (shTy R), vx,
      .lam (shTy l) (.lam (shTy r) bx)]) R := by
  obtain ⟨⟨kv, hkv⟩, nv, sv⟩ := hv
  obtain ⟨⟨kb, hkb⟩, nb, -⟩ := hb
  refine ⟨⟨max kv kb + 1, fun k' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    rw [xsh_apps]
    simp [xshApp, spine_c, hkv k (by omega), hkb k (by omega)]
  · simp [noNC_apps, noNC, outside, noNC_shTy, nv, nb]
  · intro d i
    simp only [ExprSpec.apps, List.foldl, N]
    exact sc_kapp _ _ (by simpa using sv d _)

theorem pair_ok (sig : String → Option (List Sh × Sh)) {Γ : List Sh} {A B : Sh} {ax bx : X}
    (ha : XOK sig Γ ax A) (hb : XOK sig Γ bx B) :
    XOK sig Γ (ExprSpec.apps (.c "Prod.mk" [0, 0]) [shTy A, shTy B, ax, bx]) (.p A B) := by
  obtain ⟨⟨ka, hka⟩, na, sa⟩ := ha
  obtain ⟨⟨kb, hkb⟩, nb, sb⟩ := hb
  refine ⟨⟨max ka kb + 1, fun k' hk => ?_⟩, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, k' = k + 1 := ⟨k' - 1, by omega⟩
    rw [xsh_apps]
    simp [xshApp, spine_c, flatSh_all, hka k (by omega), hkb k (by omega)]
  · simp [noNC_apps, noNC, outside, noNC_shTy, na, nb]
  · intro d i
    rw [N_spine (n := "Prod.mk") ⟨by decide, by decide⟩ _ (X.c "Prod.mk" [0, 0]) rfl, sc_eapps]
    simp [spArgs, N, sc, sc_N_shTy, sa d, sb d]

/-! ## the induction over `emit` / `args` -/

section emitInd
variable (sig : String → Option (List Sh × Sh)) (cx : ExprSpec.Cx)

/-- what the context supplies: the callees' and the loop's signatures, and no def named like a primitive -/
structure CxOK : Prop where
  defs : ∀ (i : Nat) (d : DefI), cx.defs[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some (d.params.map psSh, d.res)
  self : cx.loop = true → cx.self.1 ∉ resNames ∧ sig cx.self.1 = some (.nt :: cx.self.2.map psSh, cx.res)
  prims : ∀ n, VType.primSig n ≠ none → sig n = none

/-- **the node invariant** -/
def EP (e : Na) : Prop :=
  ∀ bs exp x os, emit cx bs exp e = some (x, os) → XOK sig (ctx bs) x (os.getD cx.res) ∧ (os = none → exp = some cx.res)

def AP (as : List Na) : Prop :=
  ∀ bs ps xs, args cx bs ps as = some xs → XL sig (ctx bs) xs (ps.map psSh)

variable {sig cx}

theorem const_case (v : UInt64) : EP sig cx (.const v) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨lit_ok sig _ v _ ?_, by simp⟩
  split <;> simp

theorem loc_case (sl w : Nat) : EP sig cx (.loc sl w) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot sl bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · cases h; exact ⟨bv_ok sig (findSlot_ctx h1), by simp⟩
  · cases h

theorem bin_case {op : Nat} {a b : Na} (iha : EP sig cx a) (ihb : EP sig cx b) : EP sig cx (.bin op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl, h1o, h7o⟩ := hc
    cases h
    exact ⟨bin_ok sig h1o h7o (iha _ _ _ _ h1).1 (ihb _ _ _ _ h2).1, by simp⟩
  · cases h

/-- a branch at the `ite`'s shape `r` -/
theorem branch {bs : Bs} {exp : Option Sh} {x : X} {ts : Option Sh} {r : Sh}
    (h : XOK sig (ctx bs) x (ts.getD cx.res) ∧ (ts = none → exp = some cx.res))
    (hr : ts = none → exp = some cx.res → r = cx.res) (ha : agree r ts = true) : XOK sig (ctx bs) x r := by
  cases ts with
  | some t => simp [agree] at ha; subst ha; simpa using h.1
  | none => rw [hr rfl (h.2 rfl)]; simpa using h.1

theorem ite_case {c : Nat} {a b t e : Na} (iha : EP sig cx a) (ihb : EP sig cx b) (iht : EP sig cx t)
    (ihe : EP sig cx e) : EP sig cx (.ite c a b t e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hn : (natE cx.nat bs a && natE cx.nat bs b) = n at h
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at h
  rcases h1 : emit cx bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;>
    simp only at h
  · cases h
  rcases h3 : emit cx bs exp t with _ | ⟨xt, st⟩ <;> rw [h3] at h <;> simp only at h
  · cases h
  rcases h4 : emit cx bs exp e with _ | ⟨xe, se⟩ <;> rw [h4] at h <;> simp only at h
  · cases h
  rcases hr : (exp <|> st <|> se) with _ | r <;> rw [hr] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hc
    obtain ⟨rfl, rfl, hcmp, hat, hae⟩ := hc
    cases h
    have ha := (iha _ _ _ _ h1).1; have hb := (ihb _ _ _ _ h2).1
    simp only [Option.getD_some] at ha hb
    have ht : XOK sig (ctx bs) xt r := by
      refine branch (iht _ _ _ _ h3) (fun _ he => ?_) hat
      subst he; simp at hr; exact hr.symm
    have he : XOK sig (ctx bs) xe r := by
      refine branch (ihe _ _ _ _ h4) (fun _ he => ?_) hae
      subst he; simp at hr; exact hr.symm
    subst ho
    exact ⟨ite_ok sig hcmp ha hb ht he, by simp⟩
  · cases h

theorem let_case {pr : Bool} {sl w : Nat} {v b : Na} (ihv : EP sig cx v) (ihb : EP sig cx b) :
    EP sig cx (.letE pr sl w v b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  generalize hv : (if (!pr && cx.nat sl && natE cx.nat bs v) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev v with _ | ⟨vx, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | vsh <;> simp only at h
  · cases h
  have hvx : XOK sig (ctx bs) vx vsh := by simpa using (ihv _ _ _ _ h1).1
  split at h
  · cases h
  cases pr with
  | true =>
    simp only [ite_true] at h
    rcases vsh with _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at h
    all_goals try cases h
    rcases h2 : emit cx ((sl + l.width, .sh r) :: (sl, .sh l) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;>
      simp only at h
    · cases h
    rcases hR : (exp <|> bsh) with _ | R <;> rw [hR] at h <;> simp only at h
    · cases h
    split at h
    · rename_i hag
      cases h
      have hb := ihb _ _ _ _ h2
      have hbx : XOK sig (r :: l :: ctx bs) bx R := by
        have := branch (bs := (sl + l.width, .sh r) :: (sl, .sh l) :: bs) hb
          (fun hn he => by subst he; simp at hR; exact hR.symm) hag
        simpa [ctx, psSh] using this
      exact ⟨pairLet_ok sig hvx hbx, by simp⟩
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((sl, .sh vsh) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hb := ihb _ _ _ _ h2
    have hbx : XOK sig (vsh :: ctx bs) bx (bsh.getD cx.res) := by simpa [ctx, psSh] using hb.1
    exact ⟨let_ok sig hvx hbx, hb.2⟩

theorem pair_case {a b : Na} (iha : EP sig cx a) (ihb : EP sig cx b) : EP sig cx (.pair [a, b]) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (expSplit exp).1 a with _ | ⟨ax, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (expSplit exp).2 b with _ | ⟨bx, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases sa with _ | A <;> simp only at h
  · cases h
  rcases sb with _ | B <;> simp only at h
  · cases h
  split at h
  · cases h
    exact ⟨pair_ok sig (by simpa using (iha _ _ _ _ h1).1) (by simpa using (ihb _ _ _ _ h2).1), by simp⟩
  · cases h

theorem pair_other {cs : List Na} (hc : cs.length ≠ 2) : EP sig cx (.pair cs) := by
  intro bs exp x os h
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

theorem call_case (H : CxOK sig cx) {i : Nat} {as : List Na} (ih : AP sig cx as)
    (iht : ∀ a0 rest, as = a0 :: rest → AP sig cx rest) : EP sig cx (.call i as) := by
  intro bs exp x os h
  unfold emit at h
  simp only [bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
  obtain ⟨hn, hs⟩ := H.defs i d h1
  split at h
  · -- G5: a non-tail self-call, `d` applied to the fuel binder and the rest
    split at h
    · cases h
    cases as with
    | nil => simp [emitSelf] at h
    | cons a0 rest =>
      simp only [emitSelf] at h
      split at h
      · cases h
      rename_i hph
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      have hfv : XOK sig (ctx bs) (.bv fi) .nt := bv_ok sig (findB_ctx (p := .fuel) (fun b hb => by simpa using hb) hfi)
      rcases hb : bs[fi]? with _ | b <;> rw [hb] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      split at h
      · cases h
      rcases h2 : args cx bs (d.params.drop 1) rest with _ | xs <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have hps : d.params = .fuel :: d.params.drop 1 := by
        rcases hp : d.params with _ | ⟨p, ps⟩ <;> simp_all
      refine ⟨call_ok hn (.inl hs) ?_, by simp⟩
      rw [hps]; simpa [psSh] using XL_cons hfv (iht a0 rest rfl _ _ _ h2)
  rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨call_ok hn (.inl hs) (ih _ _ _ h2), by simp⟩

theorem prim_names : ∀ n ∈ ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"], n ∉ resNames := by
  decide

theorem nil_case (H : CxOK sig cx) (lst : Bool) : EP sig cx (.nil lst) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq] at h
  cases lst with
  | true => simp only [ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨nilL_ok sig _, by simp⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have hb : VType.primSig "bnew" = some ([], .bf) := rfl
    exact ⟨call_ok (n := "bnew") (xs := []) (prim_names _ (by simp))
      (.inr ⟨H.prims _ (by simp [hb]), hb⟩) (XL_nil sig _), by simp⟩

theorem primInfo_ok {p : Nat} (h0 : p ≠ 0) (h5 : p ≠ 5) (h9 : p ≤ 9) :
    (primInfo p).1 ∉ resNames ∧ VType.primSig (primInfo p).1 = some ((primInfo p).2.1.map psSh, (primInfo p).2.2) := by
  have : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem prim_case (H : CxOK sig cx) {p : Nat} {as : List Na} (ih : AP sig cx as) : EP sig cx (.prim p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rename_i hp
  have h0 : p ≠ 0 := fun h => hp (.inr (.inl h))
  have h5 : p ≠ 5 := fun h => hp (.inl h)
  have h9 : p ≤ 9 := by omega
  obtain ⟨hn, hs⟩ := primInfo_ok h0 h5 h9
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at hn hs h
  simp only at h
  rcases h2 : args cx bs ps as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨call_ok hn (.inr ⟨H.prims _ (by simp [hs]), hs⟩) (ih _ _ _ h2), by simp⟩

theorem loop_case (z s : Na) : EP sig cx (.loop z s) := by
  intro bs exp x os h
  simp [emit] at h

theorem single_eq {sps : List Ps} {p : Ps} (h1 : (sps.filter (· != .inp)).length = 1)
    (hp : sps.find? (· != .inp) = some p) : ∀ q ∈ sps, q ≠ .inp → q = p := by
  intro q hq hne
  have hpm := List.mem_of_find?_eq_some hp
  have hpp := List.find?_some hp
  generalize hf : sps.filter (· != .inp) = F at h1
  match F, h1 with
  | [p'], _ =>
    have hq' : q ∈ sps.filter (· != .inp) := List.mem_filter.mpr ⟨hq, by simpa using hne⟩
    have hp' : p ∈ sps.filter (· != .inp) := List.mem_filter.mpr ⟨hpm, hpp⟩
    rw [hf] at hq' hp'
    simp at hq' hp'; rw [hq', hp']

theorem single_XL {bs : Bs} {x : X} {p : Ps} (hx : XOK sig (ctx bs) x (psSh p)) :
    ∀ {sps : List Ps} {xs : List X}, (∀ q ∈ sps, q ≠ .inp → q = p) →
      sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs → XL sig (ctx bs) xs (sps.map psSh)
  | [], xs, _, h => by simp at h; subst h; exact XL_nil sig _
  | q :: sps, xs, hq, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    have hrest := single_XL hx (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq')) hys
    by_cases hqi : q = .inp
    · subst hqi; simp at hy; exact XL_cons (inp_ok sig hy) hrest
    · have : (q == .inp) = false := by simpa using hqi
      simp [this] at hy; subst hy
      rw [hq q List.mem_cons_self hqi]
      exact XL_cons hx (by simpa [hq q List.mem_cons_self hqi] using hrest)

theorem cont_case (H : CxOK sig cx) {e : Na} (ihe : EP sig cx e) (hcs : ∀ cs, e = .pair cs → AP sig cx cs) :
    EP sig cx (.cont e) := by
  intro bs exp x os h
  unfold emit at h
  split at h
  · cases h
  rename_i hg
  simp only [not_or, Decidable.not_not, Bool.not_eq_false] at hg
  obtain ⟨hexp, hloop⟩ := hg
  rcases hself : cx.self with ⟨n, sps⟩
  rw [hself] at h; simp only at h
  have hS := H.self hloop; rw [hself] at hS; obtain ⟨hn, hsig⟩ := hS
  simp only [bind, Option.bind] at h
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> simp only at h
  · cases h
  have hfv : XOK sig (ctx bs) (.bv fi) .nt := bv_ok sig (findB_ctx (p := .fuel) (fun b hb => by simpa using hb) hfi)
  split at h
  · rename_i hlen
    rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at h <;> simp only at h
    · cases h
    rcases hee : emit cx bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    have hxe : XOK sig (ctx bs) xe (psSh p) := by simpa using (ihe _ _ _ _ hee).1
    have hxs := single_XL hxe (single_eq hlen hp) hm
    exact ⟨call_ok hn (.inl hsig) (XL_cons hfv hxs), fun _ => hexp⟩
  · cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨call_ok hn (.inl hsig) (XL_cons hfv (hcs cs rfl _ _ _ ha)), fun _ => hexp⟩
    | _ => simp at h

theorem args_nil_case : AP sig cx [] := by
  intro bs ps xs h
  simp only [args] at h
  exact inps_ok sig h

theorem args_cons_case {a : Na} {as : List Na} (iha : EP sig cx a) (ihas : AP sig cx as) : AP sig cx (a :: as) := by
  intro bs ps xs h
  simp only [args] at h
  rcases hl : leadInp ps with ⟨m, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at h <;> simp only at h
  · cases h
  have hps := leadInp_spec hl
  simp only [bind, Option.bind] at h
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true] at h
    have hrep : XL sig (ctx bs) (List.replicate 0 (X.bv 0)) (List.replicate 0 Sh.ls) := XL_nil sig _
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    have hx : XOK sig (ctx bs) x (psSh p) := by simpa using (iha _ _ _ _ h1).1
    rw [hps]
    simpa [List.map_append, List.map_replicate, psSh] using XL_append hrep (XL_cons hx (ihas _ _ _ h2))
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    have hrep : XL sig (ctx bs) (List.replicate m ix) (List.replicate m .ls) := XL_replicate (inp_ok sig hix) m
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rename_i hsx; have hsx := Decidable.not_not.mp hsx; subst hsx
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    have hx : XOK sig (ctx bs) x (psSh p) := by simpa using (iha _ _ _ _ h1).1
    rw [hps]
    simpa [List.map_append, List.map_replicate, psSh] using XL_append hrep (XL_cons hx (ihas _ _ _ h2))

variable (H : CxOK sig cx)
include H

mutual
theorem emit_ok : ∀ e : Na, EP sig cx e
  | .const v => const_case v
  | .loc sl w => loc_case sl w
  | .bin _ a b => bin_case (emit_ok a) (emit_ok b)
  | .ite _ a b t e => ite_case (emit_ok a) (emit_ok b) (emit_ok t) (emit_ok e)
  | .letE _ _ _ v b => let_case (emit_ok v) (emit_ok b)
  | .pair [a, b] => pair_case (emit_ok a) (emit_ok b)
  | .pair [] => pair_other (by simp)
  | .pair [_] => pair_other (by simp)
  | .pair (_ :: _ :: _ :: _) => pair_other (by simp)
  | .call _ [] => call_case H (args_ok []) (fun _ _ h => by cases h)
  | .call _ (a :: as) => call_case H (args_ok (a :: as)) (fun _ _ h => by cases h; exact args_ok as)
  | .prim _ as => prim_case H (args_ok as)
  | .nil l => nil_case H l
  | .loop z s => loop_case z s
  | .cont (.pair cs) => cont_case H (emit_ok (.pair cs)) (fun cs' h => by cases h; exact args_ok cs)
  | .cont (.const v) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_case H (emit_ok _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_case H (emit_ok _) (fun _ h => by cases h)
theorem args_ok : ∀ as : List Na, AP sig cx as
  | [] => args_nil_case
  | a :: as => args_cons_case (emit_ok a) (args_ok as)
end

end emitInd

end Bridge.Gen.XshOk
