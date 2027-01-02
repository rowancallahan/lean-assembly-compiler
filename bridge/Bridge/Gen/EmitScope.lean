import Bridge.Real.Scope
import Bridge.Real.Tr
import Bridge.Gen.XshProg
import Nano.Expr.EmitInduct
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
  | .uw | .b8 | .big | .w32 | .huge | .any | .nt | .bf => by simp [shTy, U, scX]
  | .ls => by simp [shTy, scX]
  | .p a b => by
    show scX k (ExprSpec.apps _ _) = true
    simp [scX_apps, scX, scX_shTy k a, scX_shTy k b]

theorem scX_lit (k : Nat) (s : Sh) (n : Nat) : scX k (lit s n) = true := by
  unfold lit; split <;> simp [scX_apps, scX, U]

theorem scX_binX (k op : Nat) {a b : X} (ha : scX k a = true) (hb : scX k b = true) : scX k (binX op a b) = true := by
  unfold binX; split <;> simp [scX_apps, scX, U, ha, hb]

theorem scX_binN (k op : Nat) {a b : X} (ha : scX k a = true) (hb : scX k b = true) : scX k (binN op a b) = true := by
  unfold binN; simp [scX_apps, scX, ha, hb]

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

theorem scX_iteC (k : Nat) (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X} (ha : scX k a = true) (hb : scX k b = true)
    (ht : scX k t = true) (he : scX k e = true) : scX k (iteC r n cmp a b t e) = true := by
  unfold iteC
  have := sc_dropHead a k ha; have := sc_dropHead b k hb
  by_cases hc : cmp = 1 <;> cases n <;> simp [beqInstU, scX_apps, scX, scX_shTy, U, *]

theorem scX_iteX (k : Nat) (r : Sh) (n : Bool) (cmp : Nat) {a b t e : X} (ha : scX k a = true) (hb : scX k b = true)
    (ht : scX k t = true) (he : scX k e = true) : scX k (iteX r n cmp a b t e) = true := by
  unfold iteX; split
  · exact scX_iteC k r n 2 hb ha ht he
  · exact scX_iteC k r n cmp ha hb ht he

/-! ## the induction over `emit` / `args` -/

theorem findSlot_lt : ∀ {s : Nat} {bs : Bs} {i : Nat} {sh : Sh}, findSlot s bs = some (i, sh) → i < bs.length
  | _, [], _, _, h => by simp [findSlot] at h
  | s, (s', .sh sh') :: bs, i, sh, h => by
    simp only [findSlot] at h
    split at h
    · cases h; simp
    · obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
      cases he; simpa using findSlot_lt hj
  | s, (s', .inp) :: bs, i, sh, h => by
    simp only [findSlot] at h
    obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
    cases he; simpa using findSlot_lt hj
  | s, (s', .fuel) :: bs, i, sh, h => by
    simp only [findSlot] at h
    split at h
    · cases h; simp
    · obtain ⟨⟨j, sh''⟩, hj, he⟩ := Option.map_eq_some_iff.mp h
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

/-- `EP` / `AP` as motives of the emitter's induction principle (`ExprSpec.emit_induct`) -/
abbrev SM : MotN := fun bs _ _ x _ => scX bs.length x = true
abbrev SA : MotA := fun bs _ _ xs => ∀ x ∈ xs, scX bs.length x = true

variable {cx}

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

/-- the emit clauses: the result is well-scoped under the binders -/
theorem emit_cl : EmitCl cx SM SA where
  const := fun _ _ _ => scX_lit _ _ _
  loc := by intro bs exp s w i sh h1 _; show scX _ _ = true; simpa [scX] using findSlot_lt h1
  bin := fun _ _ _ _ _ _ _ _ _ _ na nb => scX_binX _ _ na nb
  nat := fun _ _ _ _ _ _ _ _ _ _ na nb => scX_binN _ _ na nb
  ite := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ na nb nt ne => scX_iteX _ _ _ _ na nb nt ne
  let_ := by
    intro bs exp s w e1 b ev x1 s1 bx bsh _ _ _ _ (h1 : scX bs.length x1 = true) (hbx : scX (_ :: bs).length bx = true)
    simp only [List.length_cons] at hbx
    show scX _ _ = true
    simp [scX, scX_shTy, h1, hbx]
  letp := by
    intro bs exp s w e1 b x1 l r bx bsh R _ _ _ _ _ (h1 : scX bs.length x1 = true)
      (hbx : scX (_ :: _ :: bs).length bx = true)
    simp only [List.length_cons] at hbx
    show scX _ _ = true
    simp [scX_apps, scX, scX_shTy, h1, hbx]
  pair := by
    intro bs exp a b ax bx A B _ _ _ (na : scX bs.length ax = true) (nb : scX bs.length bx = true)
    show scX _ _ = true
    simp [scX_apps, scX, scX_shTy, na, nb]
  call := by
    intro bs exp i as d xs _ _ _ (na : ∀ x ∈ xs, scX bs.length x = true)
    show scX _ _ = true
    simpa [scX_apps, scX, mv_mem] using na
  self := by
    -- G5 self-call: the def applied to the fuel binder and the rest
    intro bs exp i a0 rest d fi b xs _ _ _ _ hfi _ _ _ (na : ∀ x ∈ xs, scX bs.length x = true)
    show scX _ _ = true
    simpa [scX_apps, scX, mv_mem, findB_lt hfi] using na
  con := fun _ _ _ _ _ _ ne => ne
  nil := ⟨fun _ _ => by show scX _ _ = true; simp [scX], fun _ _ => by show scX _ _ = true; simp [scX]⟩
  prim := by
    intro bs exp p as xs _ _ (na : ∀ x ∈ xs, scX bs.length x = true)
    show scX _ _ = true
    simpa [scX_apps, scX] using na
  blt := by
    intro bs exp p as xs _ _ (na : ∀ x ∈ xs, scX bs.length x = true)
    show scX _ _ = true
    simpa [scX_apps, scX] using na
  cont := by
    intro bs exp e fi p x xs _ _ hfi _ _ _ hm ne
    have := single_sc ne hm
    show scX _ _ = true
    simpa [scX_apps, scX, mv_mem] using And.intro (findB_lt hfi) this
  contp := by
    intro bs exp cs fi xs _ _ hfi _ _ (na : ∀ x ∈ xs, scX bs.length x = true)
    show scX _ _ = true
    simpa [scX_apps, scX, mv_mem] using And.intro (findB_lt hfi) na
  anil := fun _ _ _ h => inps_sc h
  acons := by
    intro bs ps a as n p ps' ix x rest _ hix _ _ na nas y hy
    simp only [List.mem_append, List.mem_replicate, List.mem_cons] at hy
    rcases hy with ⟨hn, rfl⟩ | rfl | hy
    · exact inpX_sc (hix hn)
    · exact na
    · exact nas y hy

theorem emit_sc : ∀ e : Na, EP cx e := (emit_induct emit_cl).1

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

theorem emitDef_scope {ds : List DefI} {di : DefI} {b : Na} {ty v : X}
    (h : emitDef ds di b = some (ty, v)) :
    ∃ bx, v = lamX (mv di.cj di.params) bx ∧ EngineLam.wfk di.params.length (tr bx) = true ∧ EngineLam.wfk 0 (tr ty) = true := by
  have hty := emitDef_ty h
  rw [tr_wfk, hty]
  refine ?_
  unfold emitDef at h
  dsimp only at h
  generalize ExprSpec.Cx.mk ds (nameS di.name, List.drop 1 di.params) di.res di.cj (di.params.head? == some Ps.fuel)
    = cx at h
  have hbl : (srcV di.cj (binders 0 di.params [])).length = di.params.length := XshProg.src_len _ _
  split at h
  · rename_i z s
    split at h
    · cases h
    rename_i hhead
    simp only [bind, Option.bind] at h
    rcases hz : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) z with _ | ⟨zx, zs⟩ <;> rw [hz] at h <;> simp only at h
    · cases h
    rcases hs : emit cx ((0, .fuel) :: srcV di.cj (binders 0 di.params [])) (some di.res) s with _ | ⟨sx, ss⟩ <;> rw [hs] at h <;>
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
      have hl : di.params.length - 1 - di.cj < di.params.length := by rw [hps]; simp; omega
      simp [scX_apps, scX, scX_shTy, h1, h2, hl]
    · cases h
  · simp only [bind, Option.bind] at h
    rcases hb : emit cx (srcV di.cj (binders 0 di.params [])) (some di.res) b with _ | ⟨bx, bsh⟩ <;> rw [hb] at h <;> simp only at h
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
  obtain ⟨_, _, _, ds, as, _, _, _, ⟨_, _, hds⟩, _, he, _⟩ := emitXs_inv h
  have he' := emitAll_spec (show emitAll ds 0 as _ = some o from he)
  intro e hm ps res b hs hb
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  obtain ⟨di, ty, v, b0, e1, e2, e3⟩ := he'.2 j (by have := he'.1; omega)
  rw [List.getElem?_eq_getElem hj, hje] at e2
  cases e2
  obtain ⟨bx, rfl, hw, -⟩ := emitDef_scope e3
  simp only at hs hb
  rw [emitDef_ty e3, sigTy_def ((hds ▸ WD_words _ : WD ds) _ (List.mem_of_getElem? e1))] at hs
  cases hs
  rw [List.length_map, strip_lamX] at hb
  cases hb
  simpa [mv_length] using hw

end Bridge.Gen.EmitScope
