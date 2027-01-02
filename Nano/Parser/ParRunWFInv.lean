/- Nano/Parser/ParRunWFInv: preservation of the state parts of `WF` (finished defs and the
current def in a loop step arm have a result code), `si_all` (one `cases` over the frame; the per-frame names
`si_<frame>` are its corollaries, from `enum_family`). -/
import Nano.Parser.ParRunWFStep
import Nano.Parser.ParRunCtr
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
    simp [SInv, effF, St.g, St.ctx, leaf, Ctx.callTgt, rows_upd_eq, Ctx.npar, Ctx.lres] at hi he ⊢ <;>
    (try simp_all [SInv, rows_upd_eq]) <;> (try omega)))

theorem rows_res {st : St} (hi : SInv st) {j d} (hj : st.ctx.callTgtM (.df j)) (h : (rows st)[j]? = some d) : d.res.isSome := by
  obtain ⟨hj1, hj2⟩ := hj
  simp only [St.ctx, rows_upd_eq] at hj1 hj2 h
  by_cases hl : j < st.defs.length
  · exact hi.1 _ (rows_get_lt hl h)
  · have e : j = st.defs.length := by simp at hj1; omega
    subst e
    simp at h; subst h
    exact hi.2 (hj2 (by simp))

theorem si_defClose {st k st' g1} (h : stepF .defClose st = some (k, st')) (he : effF st.ctx .defClose st.g = some g1)
    (hi : SInv st) : SInv st' := by
  si_auto
  rintro d (hd | rfl)
  · exact hi d hd
  · exact he.1

theorem si_mkCallN {c d} {st k st'} (h : stepF (.mkCallN c d) st = some (k, st')) (hi : SInv st) : SInv st' := by
  obtain ⟨-, e, -⟩ := mkCallN_step h
  rw [e]; exact hi

theorem si_all (f : Frame) {st k st' g1} (h : stepF f st = some (k, st')) (he : effF st.ctx f st.g = some g1) (hi : SInv st) : SInv st' := by
  cases f with
  | mkCallN c d => exact si_mkCallN h hi
  | defClose => exact si_defClose h he hi
  | mkCall c n =>
    cases c with
    | pr p => obtain ⟨-, -, v, ar, rfl, -⟩ := mkCall_pr h; exact hi
    | df j => si_auto
  | mkBin op => obtain ⟨-, y, x, r, -, ⟨-, rfl⟩ | ⟨-, w, -, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := mkBin_inv h <;> exact hi
  | _ => si_auto

enum_family si from si_all

end ParRun
