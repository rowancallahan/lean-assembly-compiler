/- Nano/Parser/ParRunWFInv: preservation of the state parts of `WF` (stack values have a shape code, finished defs and the
current def in a loop step arm have a result code), `si_all` (one `cases` over the frame; the per-frame names
`si_<frame>` are its corollaries, from `enum_family`). -/
import Nano.Parser.ParRunWFStep
import Nano.Base.Enum
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec


theorem rows_get_lt {st : St} {j d} (hj : j < st.defs.length) (h : (st.defs ++ [st.cur])[j]? = some d) : d ∈ st.defs := by
  rw [List.getElem?_append_left hj] at h; exact List.mem_of_getElem? h

set_option hygiene false in
macro "si_auto" : tactic => `(tactic| (
  simp only [stepF, stateF, startA, nextA, armK] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, Option.map_eq_some_iff, Option.bind_eq_some_iff, reduceCtorEq,
      mkNode_eq, locOf_eq, and_assoc, exists_and_left, exists_eq_left, exists_eq_left', exists_eq_right, exists_eq_right',
      exists_const] at h <;>
    (repeat (obtain ⟨_, h⟩ := h)) <;> (try subst_vars) <;>
    (try (have := findB_mem ‹findB _ _ = some _›)) <;>
    simp [SInv, effF, St.g, St.ctx, leaf, Ctx.callTgt, rows_upd_eq, Ctx.npar] at hi he ⊢ <;>
    (try simp_all [SInv, rows_upd_eq]) <;>
    (try (intro a ha; first | exact hi.1 a (List.mem_of_mem_drop ha) | exact hi.1 a (List.mem_of_mem_tail ha))) <;> (try omega)))

theorem rows_res {st : St} (hi : SInv st) {j d} (hj : st.ctx.callTgtM (.df j)) (h : (rows st)[j]? = some d) : d.res.isSome := by
  obtain ⟨hj1, hj2⟩ := hj
  simp only [St.ctx, rows_upd_eq] at hj1 hj2 h
  by_cases hl : j < st.defs.length
  · exact hi.2.1 _ (rows_get_lt hl h)
  · have e : j = st.defs.length := by simp at hj1; omega
    subst e
    simp at h; subst h
    exact hi.2.2 (hj2 (by simp))

theorem si_mkCall {c n} {st k st' g1} (h : stepF (.mkCall c n) st = some (k, st')) (he : effF st.ctx (.mkCall c n) st.g = some g1)
    (hi : SInv st) : SInv st' := by
  si_auto
  exact ⟨rows_res hi he.1.2.1 ‹_›, fun a ha => hi.1 a (List.mem_of_mem_drop ha)⟩

theorem si_mkCont {f n} {st k st' g1} (h : stepF (.mkCont f n) st = some (k, st')) (he : effF st.ctx (.mkCont f n) st.g = some g1)
    (hi : SInv st) : SInv st' := by
  have hv := hi.1
  si_auto
  all_goals first | exact fun a ha => hv a (List.mem_of_mem_drop ha) | exact fun a ha => hv a (List.mem_of_mem_tail ha)

theorem si_argName {st k st' g1} (h : stepF .argName st = some (k, st')) (he : effF st.ctx .argName st.g = some g1)
    (hi : SInv st) : SInv st' := by
  si_auto
  exact hi.2.1 _ (List.mem_of_getElem? ‹_›)

theorem si_mkLoop {st k st' g1} (h : stepF .mkLoop st = some (k, st')) (he : effF st.ctx .mkLoop st.g = some g1)
    (hi : SInv st) : SInv st' := by
  si_auto
  exact fun a ha => hi.1.2 a (List.mem_of_mem_tail ha)

theorem si_defClose {st k st' g1} (h : stepF .defClose st = some (k, st')) (he : effF st.ctx .defClose st.g = some g1)
    (hi : SInv st) : SInv st' := by
  si_auto
  rintro d (hd | rfl)
  · exact hi.2 d hd
  · exact he.1

theorem si_mkCallN {c d} {st k st'} (h : stepF (.mkCallN c d) st = some (k, st')) (hi : SInv st) : SInv st' := by
  simp only [stepF] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hi
  · split at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
        refine ⟨fun x hx => hi.1 x ?_, hi.2⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_of_mem_take (List.mem_reverse.1 (ParSpec.fr_mem.1 (List.mem_reverse.1 hx)))
        · exact List.mem_of_mem_drop hx
      · cases h
    · cases h

/-- `hb` is needed only by `prim` and `argAtom`; for every other frame it is `True` and filled in by `trivial`. -/
theorem si_all (f : Frame) {st k st' g1} (h : stepF f st = some (k, st')) (he : effF st.ctx f st.g = some g1) (hi : SInv st)
    (hb : (match f with | .prim _ | .argAtom => ∀ bd ∈ st.binds, bd.sh.isSome | _ => True) := by exact trivial) :
    SInv st' := by
  cases f with
  | mkCall c n => exact si_mkCall h he hi
  | mkCallN c d => exact si_mkCallN h hi
  | mkCont f n => exact si_mkCont h he hi
  | argName => exact si_argName h he hi
  | mkLoop => exact si_mkLoop h he hi
  | defClose => exact si_defClose h he hi
  | _ => dsimp only at hb; si_auto

enum_family si from si_all

end ParRun
