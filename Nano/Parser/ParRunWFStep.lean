/- Nano/Parser/ParRunWFStep: preservation of the ghost part of `WF` (`gh_all`, one `cases` over the frame; the per-frame names `gh_<frame>` are its corollaries, from `enum_family`). -/
import Nano.Parser.ParRunWF
import Nano.Base.Enum
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec

def G.le (g g' : G) : Prop := g.v = g'.v ∧ g.b = g'.b ∧ (g.t → g'.t)

theorem mkNode_eq {st tag a b sh p n st'} : mkNode st tag a b sh p n = some st' ↔
    n ≤ st.vals.length ∧ st' = { st with vals := RN.mk tag a b sh p (st.vals.take n).reverse :: st.vals.drop n,
                                         arena := st.arena ++ [RN.mk tag a b sh p (st.vals.take n).reverse] } := by
  unfold mkNode; split
  · simp_all [eq_comm]
  · simp only [reduceCtorEq, false_iff, not_and]; intro; omega

theorem locOf_eq {st bd st'} : locOf st bd = some st' ↔
    st' = { st with vals := RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) (some (bd.sh.getD .nt)) false [] :: st.vals,
                    arena := st.arena ++ [RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) (some (bd.sh.getD .nt)) false []] } := by
  simp only [locOf, Option.some.injEq]; exact eq_comm

theorem rows_len (st : St) : (rows st).length = st.defs.length + 1 := by simp [rows]

theorem rows_upd_eq (st : St) : rows st = st.defs ++ [st.cur] := rfl

set_option hygiene false in
macro "ghost_auto" : tactic => `(tactic| (
  simp only [stepF, stateF, startA, nextA, armK] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
      mkNode_eq, locOf_eq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right',
      exists_const] at h <;>
    (repeat (obtain ⟨_, h⟩ := h)) <;> (try subst_vars) <;>
    (try (have := findD_lt ‹findD _ _ = some _›)) <;>
    simp [effL, effF, St.g, St.ctx, G.le, leaf, arity, Ctx.arity, Ctx.callTgt, Ctx.callee, rows_len, Frame.final, Ctx.npar, Ctx.lkd, Ctx.lres, rows_upd_eq] at he ⊢ <;>
    (try subst g1) <;> (try (obtain ⟨_, rfl⟩ := he)) <;> (try simp_all [rows_len, Ctx.npar, Ctx.lkd, Ctx.lres, rows_upd_eq]) <;> (try omega)))

theorem gh_prim {tl} {st k st' g1} (h : stepF (.prim tl) st = some (k, st')) (he : effF st.ctx (.prim tl) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.prim tl) ∨ g1.le g2) := by
  ghost_auto
  · refine ⟨_, ⟨⟨?_, by simp [Callee.need1]⟩, rfl⟩, rfl, rfl, id⟩
    have := findD_lt ‹findD _ _ = some _›; simp at this; omega
  · rename_i t _ _ _ _ _ ht
    refine ⟨_, ⟨fun hp => ?_, rfl⟩, rfl, rfl, id⟩
    simp [Callee.need1] at hp
    obtain rfl | rfl | rfl : t = 39 ∨ t = 40 ∨ t = 41 := by omega
    all_goals decide
  · refine ⟨_, ⟨fun hp => ?_, rfl⟩, rfl, rfl, id⟩
    simp [Callee.need1] at hp; omega

theorem fr_len (j : Nat) (l : List RN) : (ParSpec.fr j l).length = l.length := ParSpec.fr_length j l

theorem gh_mkCallN {c d} {st k st' g1} (h : stepF (.mkCallN c d) st = some (k, st')) (he : effF st.ctx (.mkCallN c d) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.mkCallN c d) ∨ g1.le g2) := by
  have hl : ∃ st0 : St, k = [.argCheck c (st.vals.length - d), .mkCall c (st.vals.length - d)] ∧ st' = st0 ∧ st0.vals.length = st.vals.length ∧
      st0.ctx = st.ctx ∧ st0.binds = st.binds ∧ st0.ty = st.ty := by
    simp only [stepF] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨st, h.1.symm, h.2.symm, rfl, rfl, rfl, rfl⟩
    · split at h
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; refine ⟨_, h.1.symm, h.2.symm, ?_, rfl, rfl, rfl⟩
          simp only [List.length_append, List.length_reverse, fr_len, List.length_take, List.length_drop]; omega
        · cases h
      · cases h
  obtain ⟨st0, rfl, rfl, hv, hc, hb, ht⟩ := hl
  simp only [effF, St.g] at he
  split at he
  case isFalse => cases he
  rename_i hp
  simp only [Option.some.injEq] at he; subst he
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have hcal : st.ctx.callee c ∧ st.ctx.callTgtM c := by
    cases c with
    | df j => simp only [Ctx.callTgt] at h3; exact ⟨by simp only [Ctx.callee]; omega, by simp only [Ctx.callTgtM]; omega⟩
    | pr p => exact ⟨trivial, trivial⟩
  simp only [effL, effF, hc, St.g, hv, hb, ht]
  rw [ite_eq_left ⟨by omega, by omega, hcal.1⟩]
  simp only [Option.bind_some]
  rw [ite_eq_left ⟨by omega, hcal.2, fun h => by have := h4 h; omega⟩]
  exact ⟨_, rfl, .inr ⟨by simp only []; omega, rfl, id⟩⟩

theorem gh_selfArgs {nt} {st k st' g1} (h : stepF (.selfArgs nt) st = some (k, st')) (hi : KInv st) (he : effF st.ctx (.selfArgs nt) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.selfArgs nt) ∨ g1.le g2) := by
  simp only [effF, St.g] at he
  split at he
  case isFalse => cases he
  rename_i ha
  have ha : st.arm = true := ha
  have k1 := hi.2 ha
  have k2 := hi.1 st.cur (by simp [rows])
  simp only [Option.some.injEq] at he; subst he
  simp only [stepF, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  have hj : st.cur.kd - 1 + (st.cur.params.length - 1 - (st.cur.kd - 1)) = st.cur.params.length - 1 := by omega
  cases nt
  · simp [effL, effF, St.g, St.ctx, Ctx.arity, Ctx.callee, rows_len, rows_upd_eq, ha, Frame.final, G.le]
    rw [ite_eq_left (by omega)]
    simp only [Option.bind_some]
    rw [ite_eq_left (by omega)]
    exact ⟨_, rfl, by simp only []; omega, rfl, id⟩
  · simp [effL, effF, St.g, St.ctx, Ctx.arity, Ctx.callee, Ctx.callTgtM, leaf, rows_len, rows_upd_eq, ha, Frame.final, G.le]
    rw [ite_eq_left (by omega)]
    simp only [Option.bind_some]
    rw [ite_eq_left (by first | omega | exact ⟨by omega, by simp [Callee.need1]⟩)]
    exact ⟨_, rfl, by simp only []; omega, rfl, id⟩

theorem gh_argCheck {c n} {st k st' g1} (h : stepF (.argCheck c n) st = some (k, st')) (he : effF st.ctx (.argCheck c n) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.argCheck c n) ∨ g1.le g2) := by
  ghost_auto
  all_goals refine ⟨_, ⟨⟨by omega, ?_⟩, rfl⟩, rfl, rfl, id⟩; cases c <;> dsimp only at * <;> omega

theorem gh_assign {a sz} {st k st' g1} (h : stepF (.assign a sz) st = some (k, st')) (he : effF st.ctx (.assign a sz) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.assign a sz) ∨ g1.le g2) := by
  ghost_auto
  all_goals exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl, rfl⟩

theorem gh_armBind {stp i} {st k st' g1} (h : stepF (.armBind stp i) st = some (k, st')) (he : effF st.ctx (.armBind stp i) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.armBind stp i) ∨ g1.le g2) := by
  cases stp <;> ghost_auto

theorem gh_armCnt {stp i} {st k st' g1} (h : stepF (.armCnt stp i) st = some (k, st')) (he : effF st.ctx (.armCnt stp i) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.armCnt stp i) ∨ g1.le g2) := by
  cases stp <;> ghost_auto

/-- a step after a type of a loop's header, as one statement -/
theorem stateF_some {st : St} {k : List Frame} {st' : St} (h : stateF st = some (k, st')) :
    (∃ r cur', k = [.tyAtom, .stateTy] ∧ st' = { st with toks := r, cur := cur' } ∧ cur'.res = st.cur.res ∧ cur'.params.length = st.cur.params.length + 1 ∧
      cur'.kd = st.cur.kd) ∨
    (k = [.armsStart] ∧ st' = st) := by
  unfold stateF at h
  split at h
  case h_2 => cases h
  rename_i w hw
  dsimp only at h
  split at h
  · rename_i r hr
    generalize (if (w == Sh.ls && !(st.cur.ni || hasLs (List.map some st.cur.params))) = true then st.cur.npw else st.cur.npw + w.width) = q at h
    by_cases hq : 2 ^ 20 ≤ q
    · rw [ite_eq_left hq] at h; cases h
    · rw [ite_eq_right hq] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨r, _, rfl, rfl, rfl, by simp, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, rfl⟩

/-- the two forms of a step at the colon of a header without binders -/
theorem afterColon_some {st : St} {k : List Frame} {st' : St} (h : stepF .afterColon st = some (k, st')) :
    (∃ r, k = [.expr 0 0, .defEnd] ∧ st' = { st with toks := r, cur := { st.cur with npw := st.nx, res := st.ty, kd := 0 } }) ∨
    (∃ r, st.toks = .k 17 :: r ∧ stateF { st with cur := { st.cur with npw := 0 } } = some (k, st')) := by
  simp only [stepF] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨_, rfl, rfl⟩
  · exact .inr ⟨_, ‹_›, h⟩
  · cases h

theorem gh_afterColon {st k st' g1} (h : stepF .afterColon st = some (k, st')) (he : effF st.ctx .afterColon st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final .afterColon ∨ g1.le g2) := by
  have ht : st.ty.isSome = true ∧ st.arm = false := by simp only [effF, St.g] at he; split at he; assumption; cases he
  rcases afterColon_some h with ⟨r, rfl, rfl⟩ | ⟨r, -, h⟩
  · simp only [effL, effF, Option.bind_some, Ctx.lres, St.ctx, rows_upd_eq, List.getLast?_append, List.getLast?_singleton, Option.some_or]
    rw [ite_eq_left ht.1]; exact ⟨_, rfl, .inl rfl⟩
  rcases stateF_some h with ⟨r, cur', rfl, rfl, -, h1, -⟩ | ⟨rfl, rfl⟩
  · simp only [effL, effF, Option.bind_some, Ctx.npar, St.ctx, rows_upd_eq, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.map_some, Option.getD_some]
    rw [ite_eq_left ⟨trivial, by simp only at h1; omega, ht.2⟩]; exact ⟨_, rfl, .inl rfl⟩
  · simp only [effL, effF, St.g]
    rw [ite_eq_left ht.1]; exact ⟨_, rfl, .inl rfl⟩

theorem gh_armsStart {st k st' g1} (h : stepF .armsStart st = some (k, st')) (he : effF st.ctx .armsStart st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final .armsStart ∨ g1.le g2) := by
  simp only [stepF, startA] at h
  split at h
  case isFalse => cases h
  rename_i hp
  have hl := hp.1
  have ht : st.ty.isSome = true := by simp only [effF, St.g] at he; split at he; assumption; cases he
  split at h
  case h_2 => cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  split <;>
    simp [effL, effF, Ctx.npar, Ctx.lkd, Ctx.lres, St.ctx, rows_upd_eq, ParSpec.fr_length, Frame.final, ht] <;> exact hl

theorem gh_mkCall {c n} {st k st' g1} (h : stepF (.mkCall c n) st = some (k, st')) (he : effF st.ctx (.mkCall c n) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.mkCall c n) ∨ g1.le g2) := by
  cases c with
  | df j => ghost_auto
  | pr p =>
    obtain ⟨rfl, hn, v, ar, rfl, -⟩ := mkCall_pr h
    simp only [effF] at he; split at he
    · cases he; exact ⟨_, rfl, .inr (by simp [St.g, G.le])⟩
    · cases he

theorem gh_all (f : Frame) {st k st' g1} (h : stepF f st = some (k, st')) (hi : KInv st)
    (he : effF st.ctx f st.g = some g1) : ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final f ∨ g1.le g2) := by
  cases f with
  | prim tl => exact gh_prim h he
  | mkCallN c d => exact gh_mkCallN h he
  | mkCall c n => exact gh_mkCall h he
  | selfArgs nt => exact gh_selfArgs h hi he
  | argCheck c n => exact gh_argCheck h he
  | assign a sz => exact gh_assign h he
  | afterColon => exact gh_afterColon h he
  | armsStart => exact gh_armsStart h he
  | armBind stp i => exact gh_armBind h he
  | armCnt stp i => exact gh_armCnt h he
  | mkBin op =>
    obtain ⟨rfl, y, x, r, e, ⟨-, rfl⟩ | ⟨-, w, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := mkBin_inv h <;> (simp [effL, effF, St.g, e] at he ⊢; subst he; simp [Frame.final, G.le])
  | _ => clear hi; ghost_auto

enum_family gh from gh_all

end ParRun
