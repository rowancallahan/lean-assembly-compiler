import Bridge.Gen.XshProg

set_option linter.unusedVariables false

namespace Bridge.Gen.Ann
open ConLeche Bridge Bridge.Real Bridge.Real.Engine
open ExprSpec ParSpec Bridge.Real.VType Bridge.GenNorm Bridge.GenR Bridge.GenCases
open Bridge.Real.NanoTiny (spine_c)
open Bridge.Gen.XshOk Bridge.Gen.XshProg

/-- **the annotation check** (the `nok` casesOn clause of CLOSE-B, context tracked as `xsh`/`auxEqs` do) -/
def annOk (sig : String → Option (List Sh × Sh)) (k : Nat) : List Sh → X → Bool
  | _, .bv _ | _, .c _ _ | _, .nat _ | _, .lam _ _ | _, .pi _ _ => true
  | Γ, .lt _ t v b => match xsh sig k Γ v with
    | some sv => decide (t = shTy sv) && annOk sig k Γ v && annOk sig k (sv :: Γ) b
    | none => false
  | Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    match xsh sig k Γ v with
    | some (.p l r) => match xsh sig k (r :: l :: Γ) body with
      | some sb => decide (ls = [1, 0, 0] ∧ A = shTy l ∧ B = shTy r ∧ T1 = shTy l ∧ T2 = shTy r ∧
            Mo = .lam (shTy (.p l r)) (shTy sb)) && annOk sig k Γ v && annOk sig k (r :: l :: Γ) body
      | none => false
    | _ => false
  | Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    annOk sig k Γ c && annOk sig k Γ t && annOk sig k Γ f
  | Γ, .app f a => annOk sig k Γ f && annOk sig k Γ a

open Bridge.Real.NanoTiny (apps_c_inj)

theorem annOk_apps (sig : String → Option (List Sh × Sh)) (k : Nat) (Γ : List Sh) {n : String} (ls : List Nat)
    (h1 : n ≠ "Prod.casesOn") (h2 : n ≠ "ite") :
    ∀ xs : List X, annOk sig k Γ (ExprSpec.apps (.c n ls) xs) = xs.all (annOk sig k Γ) := by
  suffices H : ∀ m, ∀ xs : List X, xs.length = m →
      annOk sig k Γ (ExprSpec.apps (.c n ls) xs) = xs.all (annOk sig k Γ) from fun xs => H _ xs rfl
  intro m
  induction m with
  | zero =>
    intro xs hn
    obtain rfl := List.length_eq_zero_iff.mp hn
    simp [ExprSpec.apps, annOk]
  | succ m ih =>
    intro xs hn
    obtain ⟨ys, y, rfl⟩ : ∃ ys y, xs = ys ++ [y] := by
      rcases List.eq_nil_or_concat xs with h | ⟨L, b, h⟩
      · subst h; simp at hn
      · exact ⟨L, b, by simpa using h⟩
    have ih := ih ys (by simpa using hn)
    have e : ExprSpec.apps (.c n ls) (ys ++ [y]) = .app (ExprSpec.apps (.c n ls) ys) y := by
      simp [ExprSpec.apps, List.foldl_append]
    rw [e, annOk.eq_9 sig k Γ _ y, ih]
    · simp
    · intro ls' A B Mo v T1 T2 body hf _
      have : ExprSpec.apps (.c n ls) ys = ExprSpec.apps (.c "Prod.casesOn" ls') [A, B, Mo, v] := by
        rw [hf]; rfl
      exact h1 (apps_c_inj this).1
    · intro ls' T c dd t hf
      have : ExprSpec.apps (.c n ls) ys = ExprSpec.apps (.c "ite" ls') [T, c, dd, t] := by
        rw [hf]; rfl
      exact h2 (apps_c_inj this).1

section aok
variable (sig : String → Option (List Sh × Sh))

/-- the annotation check from some fuel on -/
def AOK (Γ : List Sh) (x : X) : Prop := ∃ k, ∀ k', k ≤ k' → annOk sig k' Γ x = true

def AL (Γ : List Sh) (xs : List X) : Prop := ∃ k, ∀ k', k ≤ k' → ∀ x ∈ xs, annOk sig k' Γ x = true

variable {sig}

theorem AL_nil (Γ : List Sh) : AL sig Γ [] := ⟨0, fun _ _ x hx => by simp at hx⟩

theorem AL_cons {Γ : List Sh} {x : X} {xs : List X} (h1 : AOK sig Γ x) (h2 : AL sig Γ xs) : AL sig Γ (x :: xs) := by
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  refine ⟨max k1 k2, fun k' hk y hy => ?_⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact h1 k' (by omega)
  · exact h2 k' (by omega) y hy

theorem AL_append {Γ : List Sh} {xs ys : List X} (h1 : AL sig Γ xs) (h2 : AL sig Γ ys) : AL sig Γ (xs ++ ys) := by
  obtain ⟨k1, h1⟩ := h1
  obtain ⟨k2, h2⟩ := h2
  refine ⟨max k1 k2, fun k' hk y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · exact h1 k' (by omega) y hy
  · exact h2 k' (by omega) y hy

theorem AL_replicate {Γ : List Sh} {x : X} (h : AOK sig Γ x) : ∀ n, AL sig Γ (List.replicate n x)
  | 0 => AL_nil Γ
  | n + 1 => AL_cons h (AL_replicate h n)

theorem AOK_leaf {Γ : List Sh} {x : X} (h : ∀ k, annOk sig k Γ x = true) : AOK sig Γ x := ⟨0, fun k _ => h k⟩

theorem AOK_apps {Γ : List Sh} {n : String} (ls : List Nat) (h1 : n ≠ "Prod.casesOn") (h2 : n ≠ "ite")
    {xs : List X} (h : AL sig Γ xs) : AOK sig Γ (ExprSpec.apps (.c n ls) xs) := by
  obtain ⟨k, h⟩ := h
  exact ⟨k, fun k' hk => by rw [annOk_apps sig k' Γ ls h1 h2]; simpa using h k' hk⟩

theorem annOk_shTy (k : Nat) (Γ : List Sh) : ∀ s : Sh, annOk sig k Γ (shTy s) = true
  | .uw | .b8 | .big | .w32 | .huge | .any | .bf | .nt => by simp [shTy, U, annOk]
  | .ls => by simp [shTy, annOk]
  | .p a b => by
    rw [show shTy (.p a b) = ExprSpec.apps (.c "Prod" [0, 0]) [shTy a, shTy b] from rfl,
      annOk_apps sig k Γ _ (by decide) (by decide)]
    simp [annOk_shTy k Γ a, annOk_shTy k Γ b]

theorem AOK_shTy (Γ : List Sh) (s : Sh) : AOK sig Γ (shTy s) := ⟨0, fun k _ => annOk_shTy k Γ s⟩

theorem AOK_pairLet {Γ : List Sh} {l r R : Sh} {vx bx : X}
    (hv : XOK sig Γ vx (.p l r)) (hb : XOK sig (r :: l :: Γ) bx R) (av : AOK sig Γ vx) (ab : AOK sig (r :: l :: Γ) bx) :
    AOK sig Γ (ExprSpec.apps (.c "Prod.casesOn" [1, 0, 0]) [shTy l, shTy r, .lam (shTy (.p l r)) (shTy R), vx,
      .lam (shTy l) (.lam (shTy r) bx)]) := by
  obtain ⟨⟨kv, hkv⟩, -, -⟩ := hv
  obtain ⟨⟨kb, hkb⟩, -, -⟩ := hb
  obtain ⟨ka, hka⟩ := av
  obtain ⟨kc, hkc⟩ := ab
  refine ⟨max (max kv kb) (max ka kc), fun k' hk => ?_⟩
  simp only [ExprSpec.apps, List.foldl]
  rw [annOk.eq_7]
  simp [hkv k' (by omega), hkb k' (by omega), hka k' (by omega), hkc k' (by omega)]

theorem AOK_let {Γ : List Sh} {vs : Sh} {vx bx : X}
    (hv : XOK sig Γ vx vs) (av : AOK sig Γ vx) (ab : AOK sig (vs :: Γ) bx) :
    AOK sig Γ (.lt true (shTy vs) vx bx) := by
  obtain ⟨⟨kv, hkv⟩, -, -⟩ := hv
  obtain ⟨ka, hka⟩ := av
  obtain ⟨kc, hkc⟩ := ab
  refine ⟨max kv (max ka kc), fun k' hk => ?_⟩
  simp [annOk, hkv k' (by omega), hka k' (by omega), hkc k' (by omega)]

theorem AOK_iteC {Γ : List Sh} {r : Sh} {n : Bool} {cmp : Nat} {a b t e : X}
    (hcmp : cmp = 1 ∨ cmp = 2) (ha : AOK sig Γ a) (hb : AOK sig Γ b) (ht : AOK sig Γ t) (he : AOK sig Γ e) :
    AOK sig Γ (iteC r n cmp a b t e) := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  obtain ⟨kt, hkt⟩ := ht
  obtain ⟨ke, hke⟩ := he
  refine ⟨max (max ka kb) (max kt ke), fun k' hk => ?_⟩
  have e1 := hka k' (by omega); have e2 := hkb k' (by omega)
  have e3 := hkt k' (by omega); have e4 := hke k' (by omega)
  cases n <;> rcases hcmp with rfl | rfl <;>
    simp [iteC, beqInstU, ExprSpec.apps, List.foldl, annOk, e1, e2, e3, e4, U]

theorem AOK_ite {Γ : List Sh} {r : Sh} {n : Bool} {cmp : Nat} {a b t e : X}
    (hcmp : cmp = 1 ∨ cmp = 2 ∨ cmp = 4) (ha : AOK sig Γ a) (hb : AOK sig Γ b) (ht : AOK sig Γ t) (he : AOK sig Γ e) :
    AOK sig Γ (iteX r n cmp a b t e) := by
  unfold iteX
  rcases hcmp with rfl | rfl | rfl
  · exact AOK_iteC (.inl rfl) ha hb ht he
  · exact AOK_iteC (.inr rfl) ha hb ht he
  · exact AOK_iteC (.inr rfl) hb ha ht he
end aok

theorem annOk_lit (sig : String → Option (List Sh × Sh)) (k : Nat) (Γ : List Sh) (s : Sh) (v : Nat) :
    annOk sig k Γ (lit s v) = true := by
  unfold lit
  split <;> simp [ExprSpec.apps, List.foldl, annOk, U]

theorem AOK_bin {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {op : Nat} {a b : X} (hop : OpTab.OpOk op)
    (ha : AOK sig Γ a) (hb : AOK sig Γ b) : AOK sig Γ (binX op a b) := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  refine ⟨max ka kb, fun k' hk => ?_⟩
  have e1 := hka k' (by omega); have e2 := hkb k' (by omega)
  op_cases hop <;> simp [binX, ExprSpec.apps, List.foldl, annOk, U, e1, e2]

theorem AOK_binN {sig : String → Option (List Sh × Sh)} {Γ : List Sh} {op : Nat} {a b : X} (hop : NatOp op)
    (ha : AOK sig Γ a) (hb : AOK sig Γ b) : AOK sig Γ (binN op a b) := by
  obtain ⟨ka, hka⟩ := ha
  obtain ⟨kb, hkb⟩ := hb
  refine ⟨max ka kb, fun k' hk => ?_⟩
  have e1 := hka k' (by omega); have e2 := hkb k' (by omega)
  rcases hop with rfl | rfl | rfl | rfl | rfl <;> simp [binN, binName, ExprSpec.apps, List.foldl, annOk, e1, e2]

section emitInd
variable (sig : String → Option (List Sh × Sh)) (cx : ExprSpec.Cx)

def EA (e : Na) : Prop :=
  ∀ bs exp x os, emit cx bs exp e = some (x, os) → AOK sig (ctx bs) x

def AA (as : List Na) : Prop :=
  ∀ bs ps xs, args cx bs ps as = some xs → AL sig (ctx bs) xs

variable {sig cx}

theorem const_ann (v : UInt64) : EA sig cx (.const v) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact AOK_leaf (fun k => annOk_lit sig k _ _ _)

theorem loc_ann (sl w : Nat) : EA sig cx (.loc sl w) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot sl bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · cases h; exact AOK_leaf (fun k => by simp [annOk])
  · cases h

theorem bin_ann {op : Nat} {a b : Na} (iha : EA sig cx a) (ihb : EA sig cx b) : EA sig cx (.bin op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hc; cases h
    exact AOK_bin hc.2.2 (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

theorem nat_ann {op : Nat} {a b : Na} (iha : EA sig cx a) (ihb : EA sig cx b) : EA sig cx (.nat op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .nt) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .nt) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · rename_i hc; cases h
    exact AOK_binN hc.2.2 (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

theorem ite_ann {c : Nat} {a b t e : Na} (iha : EA sig cx a) (ihb : EA sig cx b) (iht : EA sig cx t)
    (ihe : EA sig cx e) : EA sig cx (.ite c a b t e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hn : (natE cx.defs bs a && natE cx.defs bs b) = n at h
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
    exact AOK_ite hcmp (iha _ _ _ _ h1) (ihb _ _ _ _ h2) (iht _ _ _ _ h3) (ihe _ _ _ _ h4)
  · cases h

theorem pair_ann {a b : Na} (iha : EA sig cx a) (ihb : EA sig cx b) : EA sig cx (.pair [a, b]) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (expP cx.defs bs exp a b).1 a with _ | ⟨ax, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (expP cx.defs bs exp a b).2 b with _ | ⟨bx, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases sa with _ | A <;> simp only at h
  · cases h
  rcases sb with _ | B <;> simp only at h
  · cases h
  split at h
  · cases h
    exact AOK_apps _ (by decide) (by decide)
      (AL_cons (AOK_shTy _ _) (AL_cons (AOK_shTy _ _) (AL_cons (iha _ _ _ _ h1) (AL_cons (ihb _ _ _ _ h2) (AL_nil _)))))
  · cases h

theorem pair_other_ann {cs : List Na} (hc : cs.length ≠ 2) : EA sig cx (.pair cs) := by
  intro bs exp x os h
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

theorem loop_ann (z s : Na) : EA sig cx (.loop z s) := by
  intro bs exp x os h
  simp [emit] at h

theorem nil_ann (lst : Bool) : EA sig cx (.nil lst) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq] at h
  cases lst with
  | true => simp only [ite_true, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact AOK_leaf (fun k => by simp [annOk])
  | false => simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact AOK_leaf (fun k => by simp [annOk])

theorem inp_ann (sig : String → Option (List Sh × Sh)) {bs : Bs} {x : X} (h : inpX bs = some x) : AOK sig (ctx bs) x := by
  obtain ⟨i, rfl, -⟩ := inpX_ctx h
  exact AOK_leaf (fun k => by simp [annOk])

theorem inps_ann (sig : String → Option (List Sh × Sh)) {bs : Bs} :
    ∀ {ps : List Ps} {xs : List X}, inps bs ps = some xs → AL sig (ctx bs) xs
  | [], xs, h => by simp [inps] at h; subst h; exact AL_nil _
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind] at h
    rcases h1 : inpX bs with _ | x <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : inps bs ps with _ | ys <;> rw [h2] at h <;> simp at h
    subst h
    exact AL_cons (inp_ann sig h1) (inps_ann sig h2)
  | .fuel :: _, _, h | .sh _ :: _, _, h => by simp [inps] at h

/-- arguments moved to their places in the source -/
theorem AL_mv {sig : String → Option (List Sh × Sh)} {Γ : List Sh} (j : Nat) {xs : List X} (h : AL sig Γ xs) : AL sig Γ (mv j xs) := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun k' hk' x hx => hk k' hk' x (mv_mem.1 hx)⟩

section emitInd2
variable {sig : String → Option (List Sh × Sh)} {cx : ExprSpec.Cx}

theorem single_AL {bs : Bs} {x : X} (hx : AOK sig (ctx bs) x) :
    ∀ {sps : List Ps} {xs : List X},
      sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs → AL sig (ctx bs) xs
  | [], xs, h => by simp at h; subst h; exact AL_nil _
  | q :: sps, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    have hrest := single_AL hx hys
    by_cases hqi : q = .inp
    · subst hqi; simp at hy; exact AL_cons (inp_ann sig hy) hrest
    · have : (q == .inp) = false := by simpa using hqi
      simp [this] at hy; subst hy
      exact AL_cons hx hrest

theorem nres_ne {n : String} (hn : n ∉ resNames) : n ≠ "Prod.casesOn" ∧ n ≠ "ite" :=
  ⟨fun h => hn (by simp [resNames, h]), fun h => hn (by simp [resNames, h])⟩

theorem call_ann (H : CxOK sig cx) {i : Nat} {as : List Na} (ih : AA sig cx as)
    (iht : ∀ a0 rest, as = a0 :: rest → AA sig cx rest) : EA sig cx (.call i as) := by
  intro bs exp x os h
  unfold emit at h
  simp only [bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
  obtain ⟨hn, hs⟩ := H.defs i d h1
  split at h
  · -- G5 self-call: the def applied to the fuel binder and the rest
    split at h
    · cases h
    cases as with
    | nil => simp [emitSelf] at h
    | cons a0 rest =>
      simp only [emitSelf] at h
      split at h
      · cases h
      rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      have hfv : AOK sig (ctx bs) (.bv fi) := AOK_leaf (fun k => by simp [annOk])
      rcases hb : bs[fi]? with _ | b <;> rw [hb] at h <;> (try simp only at h)
      · cases h
      split at h
      · cases h
      rcases h2 : args cx bs (d.params.drop 1) rest with _ | xs <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact AOK_apps _ (nres_ne hn).1 (nres_ne hn).2 (AL_mv _ (AL_cons hfv (iht a0 rest rfl _ _ _ h2)))
  rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact AOK_apps _ (nres_ne hn).1 (nres_ne hn).2 (AL_mv _ (ih _ _ _ h2))

theorem prim_ann (H : CxOK sig cx) {p : Nat} {as : List Na} (ih : AA sig cx as) : EA sig cx (.prim p as) := by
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
  exact AOK_apps _ (nres_ne hn).1 (nres_ne hn).2 (ih _ _ _ h2)

theorem blt_ann (H : CxOK sig cx) {p : Nat} {as : List Na} (ih : AA sig cx as) : EA sig cx (.blt p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rename_i hp
  obtain ⟨hn, hs⟩ := primInfo_ok (p := p) (by omega) (by omega) (by omega)
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at hn hs h
  simp only at h
  rcases h2 : args cx bs (ps.map fun q => if q == .inp then .sh .ls else q) as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  exact AOK_apps _ (nres_ne hn).1 (nres_ne hn).2 (ih _ _ _ h2)

theorem con_ann {b : Bool} {e : Na} (ih : EA sig cx e) : EA sig cx (.con b e) := by
  intro bs exp x os h
  obtain ⟨rfl, h1⟩ := con_inv h
  exact ih _ _ _ _ h1

theorem cont_ann (H : CxOK sig cx) {e : Na} (ihe : EA sig cx e) (hcs : ∀ cs, e = .pair cs → AA sig cx cs) :
    EA sig cx (.cont e) := by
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
  have hfv : AOK sig (ctx bs) (.bv fi) := AOK_leaf (fun k => by simp [annOk])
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
    exact AOK_apps _ (nres_ne hn).1 (nres_ne hn).2 (AL_mv _ (AL_cons hfv (single_AL (ihe _ _ _ _ hee) hm)))
  · cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      exact AOK_apps _ (nres_ne hn).1 (nres_ne hn).2 (AL_mv _ (AL_cons hfv (hcs cs rfl _ _ _ ha)))
    | _ => simp at h

theorem args_nil_ann : AA sig cx [] := by
  intro bs ps xs h
  simp only [args] at h
  exact inps_ann sig h

theorem args_cons_ann {a : Na} {as : List Na} (iha : EA sig cx a) (ihas : AA sig cx as) : AA sig cx (a :: as) := by
  intro bs ps xs h
  simp only [args] at h
  rcases hl : leadInp ps with ⟨m, _ | ⟨p, ps'⟩⟩ <;> rw [hl] at h <;> simp only at h
  · cases h
  simp only [bind, Option.bind] at h
  by_cases hm : m = 0
  · subst hm
    simp only [ite_true] at h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    simpa using AL_cons (iha _ _ _ _ h1) (ihas _ _ _ h2)
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    exact AL_append (AL_replicate (inp_ann sig hix) m) (AL_cons (iha _ _ _ _ h1) (ihas _ _ _ h2))

theorem let_ann (H : CxOK sig cx) {pr : Bool} {sl w : Nat} {v b : Na} (ihv : EA sig cx v) (ihb : EA sig cx b) :
    EA sig cx (.letE pr sl w v b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hv : (if (!pr && natE cx.defs bs v) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev v with _ | ⟨vx, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | vsh <;> simp only at h
  · cases h
  have hvx : XOK sig (ctx bs) vx vsh := by simpa using (emit_ok H v _ _ _ _ h1).1
  split at h
  · cases h
  cases pr with
  | true =>
    simp only [ite_true] at h
    rcases vsh with _ | _ | _ | _ | _ | _ | _ | _ | _ | ⟨l, r⟩ <;> simp only at h
    all_goals try cases h
    rcases h2 : emit cx ((sl + l.width, .sh r) :: (sl, .sh l) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;>
      simp only at h
    · cases h
    rcases hR : (exp <|> bsh) with _ | R <;> rw [hR] at h <;> simp only at h
    · cases h
    split at h
    · rename_i hag
      cases h
      have hb := emit_ok H b _ _ _ _ h2
      have hbx : XOK sig (r :: l :: ctx bs) bx R := by
        have := branch (bs := (sl + l.width, .sh r) :: (sl, .sh l) :: bs) hb
          (fun hn he => by subst he; simp at hR; exact hR.symm) hag
        simpa [ctx, psSh] using this
      have ab : AOK sig (r :: l :: ctx bs) bx := by simpa [ctx, psSh] using ihb _ _ _ _ h2
      exact AOK_pairLet hvx hbx (ihv _ _ _ _ h1) ab
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((sl, .sh vsh) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ab : AOK sig (vsh :: ctx bs) bx := by simpa [ctx, psSh] using ihb _ _ _ _ h2
    exact AOK_let hvx (ihv _ _ _ _ h1) ab

variable (H : CxOK sig cx)
include H

mutual
theorem emit_ann : ∀ e : Na, EA sig cx e
  | .const v => const_ann v
  | .loc sl w => loc_ann sl w
  | .bin _ a b => bin_ann (emit_ann a) (emit_ann b)
  | .nat _ a b => nat_ann (emit_ann a) (emit_ann b)
  | .ite _ a b t e => ite_ann (emit_ann a) (emit_ann b) (emit_ann t) (emit_ann e)
  | .letE _ _ _ v b => let_ann H (emit_ann v) (emit_ann b)
  | .pair [a, b] => pair_ann (emit_ann a) (emit_ann b)
  | .pair [] => pair_other_ann (by simp)
  | .pair [_] => pair_other_ann (by simp)
  | .pair (_ :: _ :: _ :: _) => pair_other_ann (by simp)
  | .call _ as => call_ann H (args_ann as) (fun _ rest h => by subst h; exact args_ann rest)
  | .prim _ as => prim_ann H (args_ann as)
  | .blt _ as => blt_ann H (args_ann as)
  | .con _ e => con_ann (emit_ann e)
  | .nil l => nil_ann l
  | .loop z s => loop_ann z s
  | .cont (.pair cs) => cont_ann H (emit_ann (.pair cs)) (fun cs' h => by cases h; exact args_ann cs)
  | .cont (.const v) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.nat o a b) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.blt p as) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.con b e) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_ann H (emit_ann _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_ann H (emit_ann _) (fun _ h => by cases h)
theorem args_ann : ∀ as : List Na, AA sig cx as
  | [] => args_nil_ann
  | a :: as => args_cons_ann (emit_ann a) (args_ann as)
end

end emitInd2

/-! ## defs and the table -/

/-- a def's stripped body: annotated, or (a fuel loop) its two arms -/
def bodyAnn (sig : String → Option (List Sh × Sh)) (kf : Nat) (ps : List Sh) (b : X) : Bool :=
  annOk sig kf ps.reverse b ||
  match b with
  | .app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv _)) z) (.lam _ s) =>
    annOk sig kf ps.reverse z && annOk sig kf (.nt :: ps.reverse) s
  | _ => false

def entryAnn (sig : String → Option (List Sh × Sh)) (kf : Nat) (e : String × X × X) : Bool :=
  match sigTy e.2.1 with
  | some (ps, _) => match strip ps.length e.2.2 with
    | some b => bodyAnn sig kf ps b
    | none => false
  | none => false

section
variable {sig : String → Option (List Sh × Sh)}

theorem emitDef_ann {ds : List DefI} {di : DefI} {b : Na} {ty v : X}
    (hcl : WDef di)
    (hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d → nameS d.name ∉ resNames ∧ sig (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res))
    (hself : nameS di.name ∉ resNames ∧ sig (nameS di.name) = some ((mv di.cj di.params).map psSh, di.res))
    (hP : ∀ n, VType.primSig n ≠ none → sig n = none)
    (h : emitDef ds di b = some (ty, v)) :
    ∃ k, ∀ k', k ≤ k' → entryAnn sig k' (nameS di.name, ty, v) = true := by
  unfold emitDef at h
  dsimp only at h
  generalize hcx : ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)
    = cx at h
  have H : CxOK sig cx := by
    subst hcx
    refine ⟨hD, fun hl => ?_, hP⟩
    simp only [beq_iff_eq] at hl ⊢
    rcases hps : di.params with _ | ⟨p, rest⟩
    · rw [hps] at hl; cases hl
    · rw [hps] at hl; cases hl
      rw [hps] at hself
      exact ⟨hself.1, by rw [hself.2, ← mv_map]; rfl⟩
  have hctx : ctx (srcV di.cj (binders 0 di.params [])) = ((mv di.cj di.params).map psSh).reverse := by
    exact ctx_src _ _
  split at h
  · -- fuel loop
    rename_i z s
    split at h
    · cases h
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨kz, hkz⟩ := emit_ann H z _ _ _ _ hz
      obtain ⟨ks, hks⟩ := emit_ann H s _ _ _ _ hs
      rw [hctx] at hkz
      have hctx' : ctx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) = .nt :: ((mv di.cj di.params).map psSh).reverse := by
        show psSh Ps.fuel :: ctx (srcV di.cj (binders 0 di.params [])) = _
        rw [hctx]; rfl
      rw [hctx'] at hks
      refine ⟨max kz ks, fun k' hk => ?_⟩
      simp only [entryAnn, sigTy_def hcl, List.length_map, strip_lamX, bodyAnn, Bool.or_eq_true]
      refine .inr ?_
      simp [ExprSpec.apps, List.foldl, hkz k' (by omega), hks k' (by omega)]
    · cases h
  · -- a plain body
    simp only [bind, Option.bind] at h
    rcases hb : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨kb, hkb⟩ := emit_ann H b _ _ _ _ hb
      rw [hctx] at hkb
      refine ⟨kb, fun k' hk => ?_⟩
      simp [entryAnn, sigTy_def hcl, strip_lamX, bodyAnn, hkb k' hk]
    · cases h
end

/-- **the annotation check for an emitted table** -/
theorem annTable {ds : List DefI} {as : List DefA} {st : Sd} {o : List (String × X × X)} (hw : WD ds)
    (he : emitAll ds 0 as st = some o) (hlen : ds.length = as.length) (hnd : (o.map (·.1)).Nodup)
    (hres : ∀ e ∈ o, reserved e.1 = false) :
    ∃ k, ∀ k', k ≤ k' → ∀ e ∈ o, entryAnn (sigOf o) k' e = true := by
  obtain ⟨hol, hspec⟩ := emitAll_spec he
  have hD : ∀ (i : Nat) (d : DefI), ds[i]? = some d →
      nameS d.name ∉ resNames ∧ sigOf o (nameS d.name) = some ((mv d.cj d.params).map psSh, d.res) := by
    intro i d hi
    have hil : i < as.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨di, ty, v, b, e1, e2, e3⟩ := hspec i hil
    simp only [Nat.zero_add] at e1
    rw [hi] at e1; cases e1
    have hm : (nameS d.name, ty, v) ∈ o := List.mem_of_getElem? e2
    refine ⟨reserved_res (hres _ hm), ?_⟩
    simp [sigOf, lookup_nodup hnd hm, emitDef_ty e3, sigTy_def (hw _ (List.mem_of_getElem? hi))]
  have hP : ∀ n, VType.primSig n ≠ none → sigOf o n = none := by
    intro n hn
    rcases hl : o.lookup n with _ | ⟨ty, v⟩
    · simp [sigOf, hl]
    · exact absurd (reserved_prim (hres _ (lookup_mem hl))) hn
  have hent : ∀ e ∈ o, ∃ k, ∀ k', k ≤ k' → entryAnn (sigOf o) k' e = true := by
    intro e hm
    obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
    obtain ⟨di, ty, v, b, e1, e2, e3⟩ := hspec j (by omega)
    simp only [Nat.zero_add] at e1
    rw [List.getElem?_eq_getElem hj, hje] at e2; cases e2
    exact emitDef_ann (hw _ (List.mem_of_getElem? e1)) hD (hD j di e1) hP e3
  exact fuel_all hent

/-- **E1**: for every program `emitXs` accepts, from some fuel on every def's stripped body (a fuel loop: its two arms)
is annotated exactly as the emitter writes it, in the context `ps.reverse` (resp. `.nt :: ps.reverse`). -/
theorem emitXs_ann {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∃ k, ∀ kf, k ≤ kf → ∀ e ∈ o, entryAnn (sigOf o) kf e = true := by
  obtain ⟨t0, ts, toks, ds, as, h1, h0, h2, ⟨ds0, hpd, rfl⟩, hn, he, hnd, hres, hlen, hmn⟩ := emitXs_inv h
  exact annTable (WD_words _) he hlen hnd hres

theorem beq_xsh_mono {sig : String → Option (List Sh × Sh)} {k k' : Nat} {Γ : List Sh} {x : X} {s : Sh}
    (h : (xsh sig k Γ x == some s) = true) (hk : k ≤ k') : (xsh sig k' Γ x == some s) = true := by
  simpa using xsh_le (by simpa using h) k' hk

theorem progOkB_mono {o : List (String × X × X)} {k k' : Nat} (h : Gen.progOkB k o = true) (hk : k ≤ k') :
    Gen.progOkB k' o = true := by
  simp only [Gen.progOkB, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨⟨fun e he => ?_, h2⟩, h3⟩, beq_xsh_mono h4 hk⟩
  have := h1 e he
  simp only [Gen.entryOkB] at this ⊢
  rcases hs : sigTy e.2.1 with _ | ⟨ps, res⟩ <;> simp only [hs] at this ⊢
  · cases this
  rcases hb : strip ps.length e.2.2 with _ | b <;> simp only [hb] at this ⊢
  · cases this
  simp only [Bool.and_eq_true] at this ⊢
  refine ⟨beq_xsh_mono this.1 hk, ?_⟩
  have hb := this.2
  simp only [Gen.bodyOkB, Bool.or_eq_true, Bool.and_eq_true] at hb ⊢
  rcases hb with ⟨a1, a2⟩ | hb
  · exact .inl ⟨a1, beq_xsh_mono a2 hk⟩
  · right
    split at hb
    · simp only [Bool.and_eq_true] at hb ⊢
      obtain ⟨⟨⟨⟨⟨⟨b2, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩ := hb
      exact ⟨⟨⟨⟨⟨⟨b2, b3⟩, b4⟩, beq_xsh_mono b5 hk⟩, beq_xsh_mono b6 hk⟩, b7⟩, b8⟩
    · cases hb
