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

theorem locOf_eq {st bd st'} : locOf st bd = some st' ↔ bd.sh ≠ some .nt ∧
    st' = { st with vals := RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) bd.sh false [] :: st.vals,
                    arena := st.arena ++ [RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) bd.sh false []] } := by
  unfold locOf; by_cases hn : bd.sh = some .nt
  · simp [hn]
  · simp only [hn, if_false, Option.some.injEq, ne_eq, not_false_eq_true, true_and]; exact eq_comm

theorem findD_lt {l : List DefR} {x j} (h : findD l x = some j) : j < l.length := by
  unfold findD at h
  cases h' : (l.reverse.findIdx? fun d => d.name == x) with
  | none => simp [h'] at h
  | some i => simp [h'] at h; have := List.findIdx?_eq_some_iff_findIdx_eq.mp h'; simp at this; omega

theorem rows_len (st : St) : (rows st).length = st.defs.length + 1 := by simp [rows]

theorem rows_upd_eq (st : St) : rows st = st.defs ++ [st.cur] := rfl

set_option hygiene false in
macro "ghost_auto" : tactic => `(tactic| (
  simp only [stepF] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
      mkNode_eq, locOf_eq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right',
      exists_const] at h <;>
    (repeat (obtain ⟨_, h⟩ := h)) <;> (try subst_vars) <;>
    (try (have := findD_lt ‹findD _ _ = some _›)) <;>
    simp [effL, effF, St.g, St.ctx, G.le, leaf, arity, Ctx.arity, Ctx.callTgt, Ctx.callee, rows_len, Frame.final, Ctx.npar, rows_upd_eq] at he ⊢ <;>
    (try subst g1) <;> (try (obtain ⟨_, rfl⟩ := he)) <;> (try simp_all [rows_len, Ctx.npar, rows_upd_eq]) <;> (try omega)))

theorem gh_prim {tl} {st k st' g1} (h : stepF (.prim tl) st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome) (he : effF st.ctx (.prim tl) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.prim tl) ∨ g1.le g2) := by
  ghost_auto
  · refine ⟨_, ⟨⟨by omega, ?_, by simp [Callee.need1]⟩, rfl⟩, rfl, rfl, id⟩
    have := findD_lt ‹findD _ _ = some _›; simp at this; omega
  · rename_i t _ _ _ _ _ ht
    refine ⟨_, ⟨⟨by omega, fun hp => ?_⟩, rfl⟩, rfl, rfl, id⟩
    simp [Callee.need1] at hp
    obtain rfl | rfl | rfl : t = 39 ∨ t = 40 ∨ t = 41 := by omega
    all_goals decide

theorem gh_mkCallN {c d} {st k st' g1} (h : stepF (.mkCallN c d) st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome) (he : effF st.ctx (.mkCallN c d) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.mkCallN c d) ∨ g1.le g2) := by
  ghost_auto
  cases c <;> dsimp only at * <;> simp_all
  · rename_i hl
    rw [if_pos (by omega)]; simp only [Option.bind_some]; rw [if_pos ⟨by omega, by simp [Ctx.callTgtM]; omega, by simp [Callee.need1]⟩]
    exact ⟨_, rfl, by simp; omega, rfl, id⟩
  · rename_i hl
    exact ⟨_, ⟨⟨trivial, fun hp => by have := hl.2.2 hp; omega⟩, rfl⟩, by simp; omega, rfl, id⟩

theorem gh_selfArgs {nt} {st k st' g1} (h : stepF (.selfArgs nt) st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome) (he : effF st.ctx (.selfArgs nt) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.selfArgs nt) ∨ g1.le g2) := by
  ghost_auto
  all_goals (rw [if_pos (by omega)]; simp only [Option.bind_some]; rw [if_pos (by first | omega | exact ⟨by omega, by simp [Ctx.callTgtM]⟩)]
             exact ⟨_, rfl, by simp <;> omega, rfl, id⟩)

theorem gh_argCheck {c n} {st k st' g1} (h : stepF (.argCheck c n) st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome) (he : effF st.ctx (.argCheck c n) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.argCheck c n) ∨ g1.le g2) := by
  ghost_auto
  all_goals refine ⟨_, ⟨⟨by omega, ?_⟩, rfl⟩, rfl, rfl, id⟩; cases c <;> dsimp only at * <;> omega

theorem gh_assign {a sz} {st k st' g1} (h : stepF (.assign a sz) st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome) (he : effF st.ctx (.assign a sz) st.g = some g1) :
    ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final (.assign a sz) ∨ g1.le g2) := by
  ghost_auto
  all_goals exact ⟨_, ⟨by omega, rfl⟩, rfl, rfl, rfl⟩

theorem gh_all (f : Frame) {st k st' g1} (h : stepF f st = some (k, st')) (hv : ∀ x ∈ st.vals, x.sh.isSome)
    (he : effF st.ctx f st.g = some g1) : ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (Frame.final f ∨ g1.le g2) := by
  cases f with
  | prim tl => exact gh_prim h hv he
  | mkCallN c d => exact gh_mkCallN h hv he
  | selfArgs nt => exact gh_selfArgs h hv he
  | argCheck c n => exact gh_argCheck h hv he
  | assign a sz => exact gh_assign h hv he
  | _ => ghost_auto

enum_family gh from gh_all

end ParRun
