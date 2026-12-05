import Bridge.Real.Scope
import Bridge.Real.Tr
import Bridge.Gen.XshProg
namespace Bridge.Gen.EmitScope
open ExprSpec ParSpec Bridge.Gen.XshProg Bridge.GenNorm Bridge.Real

def scX : Nat → X → Bool
  | k, .bv i => decide (i < k)
  | _, .c _ _ => true
  | k, .app f a => scX k f && scX k a
  | k, .lam t b => scX k t && scX (k + 1) b
  | k, .pi t b => scX k t && scX (k + 1) b
  | k, .lt _ t v b => scX k t && scX k v && scX (k + 1) b
  | _, .nat _ => true

theorem scX_apps (k : Nat) : ∀ (l : List X) (f : X), scX k (ExprSpec.apps f l) = (scX k f && l.all (scX k))
  | [], f => by simp [ExprSpec.apps]
  | a :: l, f => by
    have := scX_apps k l (.app f a)
    simp only [ExprSpec.apps, List.foldl] at this ⊢
    rw [this]; simp [scX, Bool.and_assoc]

theorem scX_shTy (k : Nat) : ∀ s : Sh, scX k (shTy s) = true
  | .uw | .nt | .bf => by simp [shTy, U, scX]
  | .ls => by simp [shTy, scX]
  | .p a b => by
    show scX k (ExprSpec.apps _ _) = true
    simp [scX_apps, scX, scX_shTy k a, scX_shTy k b]

theorem scX_lit (k : Nat) (s : Sh) (n : Nat) : scX k (lit s n) = true := by
  unfold lit; split <;> simp [scX_apps, scX, U]

theorem scX_binX (k op : Nat) {a b : X} (ha : scX k a = true) (hb : scX k b = true) : scX k (binX op a b) = true := by
  unfold binX; split <;> simp [scX_apps, scX, U, ha, hb]

theorem uses_inst : ∀ (d : X) (k j : Nat), (X.inst (.bv 0) k d).uses j = true →
    (j < k ∧ d.uses j = true) ∨ (k ≤ j ∧ (d.uses (j + 1) = true ∨ (j = k ∧ d.uses k = true)))
  | .bv i, k, j, h => by
    unfold X.inst at h
    by_cases hik : i = k
    · subst hik; simp [X.lift, X.uses] at h; simp [X.uses, h]
    · simp only [hik, ite_false] at h
      split at h <;> simp [X.uses] at h ⊢ <;> omega
  | .c _ _, _, _, h | .nat _, _, _, h => by simp [X.inst, X.uses] at h
  | .app f a, k, j, h => by
    simp only [X.inst, X.uses, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases uses_inst f k j h with h | ⟨hk, h | ⟨rfl, h⟩⟩ <;> simp [*]
    · rcases uses_inst a k j h with h | ⟨hk, h | ⟨rfl, h⟩⟩ <;> simp [*]
  | .lam t b, k, j, h | .pi t b, k, j, h => by
    simp only [X.inst, X.uses, Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · rcases uses_inst t k j h with h | ⟨hk, h | ⟨rfl, h⟩⟩ <;> simp [*]
    · rcases uses_inst b (k + 1) (j + 1) h with h | h
      · left; simp [h.2]; omega
      · right; rcases h.2 with h2 | h2
        · exact ⟨by omega, Or.inl (Or.inr h2)⟩
        · exact ⟨by omega, Or.inr ⟨by omega, Or.inr h2.2⟩⟩
  | .lt nd t v b, k, j, h => by
    simp only [X.inst, X.uses, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · rcases uses_inst t k j h with h | ⟨hk, h | ⟨rfl, h⟩⟩ <;> simp [*]
    · rcases uses_inst v k j h with h | ⟨hk, h | ⟨rfl, h⟩⟩ <;> simp [*]
    · rcases uses_inst b (k + 1) (j + 1) h with h | h
      · left; simp [h.2]; omega
      · right; rcases h.2 with h2 | h2
        · exact ⟨by omega, Or.inl (Or.inr h2)⟩
        · exact ⟨by omega, Or.inr ⟨by omega, Or.inr h2.2⟩⟩

theorem nu_dropHead : ∀ (y : X) (j : Nat), y.uses j = false → y.dropHead.uses j = false
  | .lt nd t v c, j, h => by
    unfold X.dropHead
    split
    · exact h
    · rename_i hc
      simp only [Bool.not_eq_true] at hc
      simp only [X.uses, Bool.or_eq_false_iff] at h
      cases hu : X.uses j ((X.bv 0).inst 0 c.dropHead)
      · rfl
      rcases uses_inst _ 0 j hu with h1 | h1
      · omega
      · rcases h1.2 with h2 | h2
        · have := nu_dropHead c (j + 1) h.2; simp_all
        · have := nu_dropHead c 0 hc; obtain ⟨h3, h4⟩ := h2; subst h3; simp_all
  | .bv _, _, h | .c _ _, _, h | .nat _, _, h | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => by
    simpa [X.dropHead] using h

theorem sc_inst : ∀ (d : X) (m k : Nat), scX (m + k + 1) d = true → d.uses k = false →
    scX (m + k) (X.inst (.bv 0) k d) = true
  | .bv i, m, k, h, hu => by
    have hu' : i ≠ k := by simpa [X.uses] using hu
    simp only [scX, decide_eq_true_eq] at h
    simp only [X.inst, hu', ite_false]
    split <;> simp [scX] <;> omega
  | .c _ _, _, _, _, _ | .nat _, _, _, _, _ => by simp [X.inst, scX]
  | .app f a, m, k, h, hu => by
    simp only [X.inst, scX, Bool.and_eq_true, X.uses, Bool.or_eq_false_iff] at h hu ⊢
    exact ⟨sc_inst f m k h.1 hu.1, sc_inst a m k h.2 hu.2⟩
  | .lam t b, m, k, h, hu | .pi t b, m, k, h, hu => by
    simp only [X.inst, scX, Bool.and_eq_true, X.uses, Bool.or_eq_false_iff] at h hu ⊢
    refine ⟨sc_inst t m k h.1 hu.1, ?_⟩
    have := sc_inst b m (k + 1) (by rw [show m + (k + 1) + 1 = m + k + 1 + 1 by omega]; exact h.2) hu.2
    rwa [show m + (k + 1) = m + k + 1 by omega] at this
  | .lt nd t v b, m, k, h, hu => by
    simp only [X.inst, scX, Bool.and_eq_true, X.uses, Bool.or_eq_false_iff] at h hu ⊢
    refine ⟨⟨sc_inst t m k h.1.1 hu.1.1, sc_inst v m k h.1.2 hu.1.2⟩, ?_⟩
    have := sc_inst b m (k + 1) (by rw [show m + (k + 1) + 1 = m + k + 1 + 1 by omega]; exact h.2) hu.2
    rwa [show m + (k + 1) = m + k + 1 by omega] at this

theorem sc_dropHead : ∀ (y : X) (k : Nat), scX k y = true → scX k y.dropHead = true
  | .lt nd t v c, k, h => by
    unfold X.dropHead
    split
    · exact h
    · rename_i hc
      simp only [Bool.not_eq_true] at hc
      simp only [scX, Bool.and_eq_true] at h
      have h1 := sc_dropHead c (k + 1) h.2
      have h2 := nu_dropHead c 0 hc
      simpa using sc_inst _ k 0 (by simpa using h1) h2
  | .bv _, _, h | .c _ _, _, h | .nat _, _, h | .app _ _, _, h | .lam _ _, _, h | .pi _ _, _, h => by
    simpa [X.dropHead] using h

theorem scX_iteX (k : Nat) (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X} (ha : scX k a = true) (hb : scX k b = true)
    (ht : scX k t = true) (he : scX k e = true) : scX k (iteX r n cmp a b t e) = true := by
  unfold iteX
  have := sc_dropHead a k ha; have := sc_dropHead b k hb
  by_cases hc : cmp = 1 <;> cases n <;> simp [hc, beqInstU, scX_apps, scX, scX_shTy, U, ha, hb, ht, he, *]

/-! ## the induction over `emit` / `args` -/

theorem findSlot_lt : ∀ {s : Nat} {bs : Bs} {i : Nat} {sh : Sh}, findSlot s bs = some (i, sh) → i < bs.length
  | _, [], _, _, h => by simp [findSlot] at h
  | s, (s', .sh sh') :: bs, i, sh, h => by
    simp only [findSlot] at h
    split at h
    · cases h; simp
    · obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he; simpa using findSlot_lt hj
  | s, (s', .inp) :: bs, i, sh, h | s, (s', .fuel) :: bs, i, sh, h => by
    simp only [findSlot] at h
    obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
    cases he; simpa using findSlot_lt hj

theorem findB_lt {q : Nat × Ps → Bool} : ∀ {bs : Bs} {i : Nat}, findB q bs = some i → i < bs.length
  | [], _, h => by simp [findB] at h
  | b :: bs, i, h => by
    simp only [findB] at h
    split at h
    · cases h; simp
    · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
      simpa using findB_lt hj

theorem inpX_sc {bs : Bs} {x : X} (h : inpX bs = some x) : scX bs.length x = true := by
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa [scX] using findB_lt hj

theorem inps_sc {bs : Bs} : ∀ {ps : List Ps} {xs : List X}, inps bs ps = some xs → ∀ x ∈ xs, scX bs.length x = true
  | [], xs, h => by simp [inps] at h; subst h; simp
  | .inp :: ps, xs, h => by
    simp only [inps, bind, Option.bind] at h
    rcases h1 : inpX bs with _ | x <;> rw [h1] at h <;> simp only at h
    · cases h
    rcases h2 : inps bs ps with _ | ys <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact inpX_sc h1
    · exact inps_sc h2 y hy
  | .fuel :: _, _, h | .sh _ :: _, _, h => by simp [inps] at h

section emitInd
variable (cx : ExprSpec.Cx)

def EP (e : Na) : Prop := ∀ bs exp x os, emit cx bs exp e = some (x, os) → scX bs.length x = true
def AP (as : List Na) : Prop := ∀ bs ps xs, args cx bs ps as = some xs → ∀ x ∈ xs, scX bs.length x = true

variable {cx}

theorem const_case (v : UInt64) : EP cx (.const v) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact scX_lit _ _ _

theorem loc_case (sl w : Nat) : EP cx (.loc sl w) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : findSlot sl bs with _ | ⟨i, sh⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  split at h
  · cases h; simpa [scX] using findSlot_lt h1
  · cases h

theorem bin_case {op : Nat} {a b : Na} (iha : EP cx a) (ihb : EP cx b) : EP cx (.bin op a b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  rcases h1 : emit cx bs (some .uw) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some .uw) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact scX_binX _ _ (iha _ _ _ _ h1) (ihb _ _ _ _ h2)
  · cases h

theorem ite_case {c : Nat} {a b t e : Na} (iha : EP cx a) (ihb : EP cx b) (iht : EP cx t)
    (ihe : EP cx e) : EP cx (.ite c a b t e) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  generalize hn : (natE cx.nat bs a && natE cx.nat bs b) = n at h
  generalize ho : (if n = true then Sh.nt else Sh.uw) = o at h
  rcases h1 : emit cx bs (some o) a with _ | ⟨xa, sa⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases h2 : emit cx bs (some o) b with _ | ⟨xb, sb⟩ <;> rw [h2] at h <;> simp only at h
  · cases h
  rcases h3 : emit cx bs exp t with _ | ⟨xt, st⟩ <;> rw [h3] at h <;> simp only at h
  · cases h
  rcases h4 : emit cx bs exp e with _ | ⟨xe, se⟩ <;> rw [h4] at h <;> simp only at h
  · cases h
  rcases hr : (exp <|> st <|> se) with _ | r <;> rw [hr] at h <;> simp only at h
  · cases h
  split at h
  · cases h
    exact scX_iteX _ _ _ _ (iha _ _ _ _ h1) (ihb _ _ _ _ h2) (iht _ _ _ _ h3) (ihe _ _ _ _ h4)
  · cases h

theorem let_case {pr : Bool} {sl w : Nat} {v b : Na} (ihv : EP cx v) (ihb : EP cx b) :
    EP cx (.letE pr sl w v b) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  generalize hv : (if (!pr && cx.nat sl && natE cx.nat bs v) = true then some Sh.nt else none) = ev at h
  rcases h1 : emit cx bs ev v with _ | ⟨vx, vs⟩ <;> rw [h1] at h <;> simp only at h
  · cases h
  rcases vs with _ | vsh <;> simp only at h
  · cases h
  have hvx := ihv _ _ _ _ h1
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
    · cases h
      have hbx := ihb _ _ _ _ h2
      simp only [List.length_cons] at hbx
      simp [scX_apps, scX, scX_shTy, hvx, hbx]
    · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    rcases h2 : emit cx ((sl, .sh vsh) :: bs) exp b with _ | ⟨bx, bsh⟩ <;> rw [h2] at h <;> simp only at h
    · cases h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hbx := ihb _ _ _ _ h2
    simp only [List.length_cons] at hbx
    simp [scX, scX_shTy, hvx, hbx]

theorem pair_case {a b : Na} (iha : EP cx a) (ihb : EP cx b) : EP cx (.pair [a, b]) := by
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
    simp [scX_apps, scX, scX_shTy, iha _ _ _ _ h1, ihb _ _ _ _ h2]
  · cases h

theorem pair_other {cs : List Na} (hc : cs.length ≠ 2) : EP cx (.pair cs) := by
  intro bs exp x os h
  match cs, hc with
  | [], _ => simp [emit] at h
  | [_], _ => simp [emit] at h
  | _ :: _ :: _ :: _, _ => simp [emit] at h

theorem call_case {i : Nat} {as : List Na} (ih : AP cx as) (iht : ∀ a0 rest, as = a0 :: rest → AP cx rest) :
    EP cx (.call i as) := by
  intro bs exp x os h
  unfold emit at h
  simp only [bind, Option.bind] at h
  rcases h1 : cx.defs[i]? with _ | d <;> rw [h1] at h <;> simp only at h
  · cases h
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
      rcases hb : bs[fi]? with _ | b <;> rw [hb] at h <;> (try simp only [bind, Option.bind] at h)
      · cases h
      split at h
      · cases h
      rcases h2 : args cx bs (d.params.drop 1) rest with _ | xs <;> rw [h2] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      have := iht a0 rest rfl _ _ _ h2
      simpa [scX_apps, scX, findB_lt hfi] using this
  rcases h2 : args cx bs d.params as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  simpa [scX_apps, scX] using ih _ _ _ h2

theorem nil_case (lst : Bool) : EP cx (.nil lst) := by
  intro bs exp x os h
  simp only [emit, Option.some.injEq] at h
  cases lst <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> simp [scX]

theorem prim_case {p : Nat} {as : List Na} (ih : AP cx as) : EP cx (.prim p as) := by
  intro bs exp x os h
  simp only [emit, bind, Option.bind] at h
  split at h
  · cases h
  rcases hpi : primInfo p with ⟨n, ps, r⟩
  rw [hpi] at h
  simp only at h
  rcases h2 : args cx bs ps as with _ | xs <;> rw [h2] at h <;> simp at h
  obtain ⟨rfl, rfl⟩ := h
  simpa [scX_apps, scX] using ih _ _ _ h2

theorem loop_case (z s : Na) : EP cx (.loop z s) := by
  intro bs exp x os h
  simp [emit] at h

theorem single_sc {bs : Bs} {x : X} (hx : scX bs.length x = true) :
    ∀ {sps : List Ps} {xs : List X}, sps.mapM (fun q => if q == .inp then inpX bs else some x) = some xs →
      ∀ y ∈ xs, scX bs.length y = true
  | [], xs, h => by simp at h; subst h; simp
  | q :: sps, xs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · by_cases hqi : q = .inp
      · subst hqi; simp at hy; exact inpX_sc hy
      · have : (q == .inp) = false := by simpa using hqi
        simp [this] at hy; subst hy; exact hx
    · exact single_sc hx hys z hz

theorem cont_case {e : Na} (ihe : EP cx e) (hcs : ∀ cs, e = .pair cs → AP cx cs) : EP cx (.cont e) := by
  intro bs exp x os h
  unfold emit at h
  split at h
  · cases h
  rcases hself : cx.self with ⟨n, sps⟩
  rw [hself] at h; simp only at h
  simp only [bind, Option.bind] at h
  rcases hfi : findB (fun b => b.2 == .fuel) bs with _ | fi <;> rw [hfi] at h <;> simp only at h
  · cases h
  have hfv : scX bs.length (.bv fi) = true := by simpa [scX] using findB_lt hfi
  split at h
  · rcases hp : sps.find? (· != .inp) with _ | p <;> rw [hp] at h <;> simp only at h
    · cases h
    rcases hee : emit cx bs (some (psSh p)) e with _ | ⟨xe, sx⟩ <;> rw [hee] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases hm : sps.mapM (fun q => if q == .inp then inpX bs else some xe) with _ | xs <;> rw [hm] at h <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    have := single_sc (ihe _ _ _ _ hee) hm
    simpa [scX_apps, scX] using ⟨findB_lt hfi, this⟩
  · cases e with
    | pair cs =>
      simp only at h
      rcases ha : args cx bs sps cs with _ | xs <;> rw [ha] at h <;> simp at h
      obtain ⟨rfl, rfl⟩ := h
      simpa [scX_apps, scX] using ⟨findB_lt hfi, hcs cs rfl _ _ _ ha⟩
    | _ => simp at h

theorem args_nil_case : AP cx [] := by
  intro bs ps xs h
  simp only [args] at h
  exact inps_sc h

theorem args_cons_case {a : Na} {as : List Na} (iha : EP cx a) (ihas : AP cx as) : AP cx (a :: as) := by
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
    intro y hy
    simp only [List.replicate_zero, List.nil_append, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact iha _ _ _ _ h1
    · exact ihas _ _ _ h2 y hy
  · simp only [hm, ite_false] at h
    rcases hix : inpX bs with _ | ix <;> rw [hix] at h <;> simp only at h
    · cases h
    rcases h1 : emit cx bs (some (psSh p)) a with _ | ⟨x, sx⟩ <;> rw [h1] at h <;> simp only at h
    · cases h
    split at h
    · cases h
    rcases h2 : args cx bs ps' as with _ | rest <;> rw [h2] at h <;> simp at h
    subst h
    intro y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hy
    rcases hy with ⟨-, rfl⟩ | rfl | hy
    · exact inpX_sc hix
    · exact iha _ _ _ _ h1
    · exact ihas _ _ _ h2 y hy

mutual
theorem emit_sc : ∀ e : Na, EP cx e
  | .const v => const_case v
  | .loc sl w => loc_case sl w
  | .bin _ a b => bin_case (emit_sc a) (emit_sc b)
  | .ite _ a b t e => ite_case (emit_sc a) (emit_sc b) (emit_sc t) (emit_sc e)
  | .letE _ _ _ v b => let_case (emit_sc v) (emit_sc b)
  | .pair [a, b] => pair_case (emit_sc a) (emit_sc b)
  | .pair [] => pair_other (by simp)
  | .pair [_] => pair_other (by simp)
  | .pair (_ :: _ :: _ :: _) => pair_other (by simp)
  | .call _ as => call_case (args_sc as) (fun _ rest h => by subst h; exact args_sc rest)
  | .prim _ as => prim_case (args_sc as)
  | .nil l => nil_case l
  | .loop z s => loop_case z s
  | .cont (.pair cs) => cont_case (emit_sc (.pair cs)) (fun cs' h => by cases h; exact args_sc cs)
  | .cont (.const v) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.loc s w) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.bin o a b) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.ite c a b t e) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.letE pr s w v b) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.call i as) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.prim p as) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.nil l) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.loop z s) => cont_case (emit_sc _) (fun _ h => by cases h)
  | .cont (.cont e) => cont_case (emit_sc _) (fun _ h => by cases h)
theorem args_sc : ∀ as : List Na, AP cx as
  | [] => args_nil_case
  | a :: as => args_cons_case (emit_sc a) (args_sc as)
end

end emitInd

/-! ## `tr` and the def level -/

theorem tr_wfk : ∀ (x : X) (k : Nat), EngineLam.wfk k (tr x) = scX k x
  | .bv i, k => by simp [tr, scX, EngineLam.wfk]
  | .c n ls, k => by simp [tr, scX, EngineLam.wfk]
  | .nat n, k => by simp [tr, scX, EngineLam.wfk]
  | .app f a, k => by simp [tr, scX, EngineLam.wfk, tr_wfk f, tr_wfk a]
  | .lam t b, k => by simp [tr, scX, EngineLam.wfk, tr_wfk t, tr_wfk b]
  | .pi t b, k => by simp [tr, scX, EngineLam.wfk, tr_wfk t, tr_wfk b]
  | .lt nd t v b, k => by
    simp [tr, scX, EngineLam.wfk, tr_wfk t, tr_wfk v, tr_wfk b, Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

theorem scX_piX (r : Sh) (k : Nat) : ∀ ps : List Ps, scX k (piX ps (shTy r)) = true
  | [] => scX_shTy k r
  | p :: ps => by
    show scX k (.pi (shTy (psSh p)) (piX ps (shTy r))) = true
    simp [scX, scX_shTy, scX_piX r (k + 1) ps]

theorem emitDef_scope {ds : List DefI} {nat : Nat → Bool} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef ds nat di b = some (ty, v)) :
    ∃ bx, v = lamX di.params bx ∧ EngineLam.wfk di.params.length (tr bx) = true ∧ EngineLam.wfk 0 (tr ty) = true := by
  have hty := emitDef_ty h
  rw [tr_wfk, hty]
  refine ?_
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res (di.params.head? == some Ps.fuel) nat
    = cx at h
  have hbl : (binders 0 di.params []).length = di.params.length := by simp [binders_len]
  split at h
  · rename_i z s
    split at h
    · cases h
    rename_i hhead
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (binders 0 di.params []) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: binders 0 di.params []) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
      simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have h1 := emit_sc z _ _ _ _ hz
      have h2 := emit_sc s _ _ _ _ hs
      obtain ⟨rest, hps⟩ : ∃ rest, di.params = .fuel :: rest := by
        cases hp : di.params with
        | nil => rw [hp] at hhead; simp at hhead
        | cons p rest => rw [hp] at hhead; simp at hhead; subst hhead; exact ⟨rest, rfl⟩
      refine ⟨_, rfl, ?_, scX_piX _ _ _⟩
      rw [tr_wfk]
      simp only [List.length_cons] at h2
      rw [hbl] at h1 h2 ⊢
      have hl : di.params.length - 1 < di.params.length := by rw [hps]; simp
      simp [scX_apps, scX, scX_shTy, hbl, h1, h2, hl]
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (binders 0 di.params []) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
    · cases h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      refine ⟨bx, rfl, ?_, scX_piX _ _ _⟩
      rw [tr_wfk, ← hbl]; exact emit_sc b _ _ _ _ hb
    · cases h

theorem emitXs_scope {src : List UInt8} {o : List (String × X × X)} (h : emitXs src = .ok o) :
    ∀ e ∈ o, ∀ ps res b, sigTy e.2.1 = some (ps, res) → strip ps.length e.2.2 = some b →
      EngineLam.wfk ps.length (tr b) = true := by
  obtain ⟨_, _, _, ds, as, _, _, _, _, _, he, _⟩ := emitXs_inv h
  have he' := emitAllL_spec (show emitAllL ds 0 _ as _ = some o from he)
  intro e hm ps res b hs hb
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  obtain ⟨di, ty, v, nat, b0, -, e2, e3⟩ := he'.2 j (by have := he'.1; omega)
  rw [List.getElem?_eq_getElem hj, hje] at e2
  cases e2
  obtain ⟨bx, rfl, hw, -⟩ := emitDef_scope e3
  simp only at hs hb
  rw [emitDef_ty e3, sigTy_piX] at hs
  cases hs
  rw [List.length_map, strip_lamX] at hb
  cases hb
  simpa using hw

end Bridge.Gen.EmitScope
