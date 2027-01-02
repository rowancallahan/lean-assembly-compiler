/- Nano/Parser/ParRunSmall: the WIDTH CAP invariant of Layer 2 (pure).  In every state reachable from `init`,
the next slot `nx`, the parameter width `npw` and every shape the machine stores a width word for (values, bindings, the
type register, the current row's result / params, the defs' results, pending `tyPair` frames) are below 2^20, so Par1's
64-bit width and slot cells equal ParRun's `Nat`s (Layer 3 uses it to match Par1's cap checks). -/
import Nano.Parser.ParRunCInv
import Nano.Parser.ParRunCtr
import Nano.Base.Enum
namespace ParRun
open ParSpec

def Small (c : List Frame × St) : Prop :=
  c.2.nx < 2 ^ 20 ∧ c.2.cur.npw < 2 ^ 20 ∧ cw c.2.ty < 2 ^ 20 ∧ cw c.2.cur.res < 2 ^ 20 ∧
  (∀ s ∈ c.2.cur.params, s.width < 2 ^ 20) ∧ (∀ v ∈ c.2.vals, cw v.sh < 2 ^ 20) ∧ (∀ b ∈ c.2.binds, cw b.sh < 2 ^ 20) ∧
  (∀ d ∈ c.2.defs, cw d.res < 2 ^ 20) ∧ (∀ l, Frame.tyPair l ∈ c.1 → l.width < 2 ^ 20)

theorem mkNode_eqS {st st' : St} {t a b : Nat} {sh : Option Sh} {p : Bool} {n : Nat} (h : mkNode st t a b sh p n = some st') :
    st' = { st with vals := RN.mk t a b sh p (st.vals.take n).reverse :: st.vals.drop n,
                    arena := st.arena ++ [RN.mk t a b sh p (st.vals.take n).reverse] } := by
  unfold mkNode at h; split at h <;> cases h; rfl

theorem locOf_eqS {st st' : St} {bd : Bd} (h : locOf st bd = some st') :
    st' = { st with vals := RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) (some (bd.sh.getD .nt)) false [] :: st.vals,
                    arena := st.arena ++ [RN.mk 2 bd.slot (if bd.inp then 0 else cw bd.sh) (some (bd.sh.getD .nt)) false []] } := by
  unfold locOf at h; cases h; rfl

theorem small_init (toks : List Tok) : Small ([.defs], init toks) := by
  simp [Small, init, DefR.fresh, cw]

theorem cw_some (s : Sh) : cw (some s) = s.width := rfl

theorem primRes_w (p : Nat) : (primRes p).width = 1 := by unfold primRes; split <;> (try split) <;> (try split) <;> rfl

theorem rows_small {st : St} (h8 : ∀ d ∈ st.defs, cw d.res < 2 ^ 20) (h4 : cw st.cur.res < 2 ^ 20) {j : Nat} {d : DefR}
    (h : (rows st)[j]? = some d) : cw d.res < 2 ^ 20 := by
  have hm : d ∈ rows st := List.mem_of_getElem? h
  simp only [rows, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h8 d hm
  · exact h4

theorem ty_small {st : St} (h3 : cw st.ty < 2 ^ 20) {w : Sh} (h : st.ty = some w) : w.width < 2 ^ 20 := by
  rw [h] at h3; exact h3

theorem cw_none : cw none = 1 := rfl

theorem width_ntS (o : Option Sh) : (ntS o).width = cw o := by unfold ntS; split <;> rfl
theorem width_uwS (o : Option Sh) : (uwS o).width = cw o := by unfold uwS; split <;> rfl
theorem cw_numS (v : Nat) : cw (numS v) = 1 := by unfold numS; split <;> (try split) <;> rfl
theorem width_getD (o : Option Sh) : (o.getD .nt).width = cw o := by cases o <;> rfl

theorem joinS_small {a b w : Option Sh} (h : joinS a b = some w) (ha : cw a < 2 ^ 20) (hb : cw b < 2 ^ 20) : cw w < 2 ^ 20 := by
  unfold joinS at h
  (repeat' split at h) <;> cases h <;> assumption

theorem pair_small {v : RN} {n : Nat} {l r : Sh} (hv : v.sh = some (.p l r)) (hc : ¬ 2 ^ 20 ≤ n + cw v.sh) :
    l.width < 2 ^ 20 ∧ r.width < 2 ^ 20 := by
  rw [hv] at hc; simp only [cw, Sh.width] at hc; omega

theorem fresh_small (x : List Nat) (u : Bool) : (DefR.fresh x u).npw = 0 ∧ cw (DefR.fresh x u).res = 1 ∧ (DefR.fresh x u).params = [] := ⟨rfl, rfl, rfl⟩

/-! ## the header's and the patterns' tasks, and task 45 -/
theorem small_of {fs k : List Frame} {st st' : St} (h : Small (fs, st)) (nx : st'.nx < 2 ^ 20) (npw : st'.cur.npw < 2 ^ 20) (ty : st'.ty = st.ty)
    (res : cw st'.cur.res < 2 ^ 20) (ps : ∀ s ∈ st'.cur.params, s.width < 2 ^ 20) (vals : st'.vals = st.vals)
    (binds : ∀ b ∈ st'.binds, cw b.sh < 2 ^ 20) (defs : st'.defs = st.defs) (hk : ∀ l, Frame.tyPair l ∉ k) : Small (k ++ fs, st') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨nx, npw, by simp only [ty]; exact h3, res, ps, by simp only [vals]; exact h6, binds, by simp only [defs]; exact h8,
    fun l hl => by rcases List.mem_append.mp hl with hl | hl; exact absurd hl (hk l); exact h9 l hl⟩

theorem small_stateF {fs k : List Frame} {st st' : St} (hi : Small (fs, st)) (h : stateF st = some (k, st')) : Small (k ++ fs, st') := by
  have hi' := hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi'
  unfold stateF at h
  split at h
  case h_2 => cases h
  rename_i w hw
  have hw20 : w.width < 2 ^ 20 := ty_small h3 hw
  dsimp only at h
  split at h
  · generalize hq0 : (if (w == Sh.ls && !(st.cur.ni || hasLs (List.map some st.cur.params))) = true then st.cur.npw else st.cur.npw + w.width) = q at h
    by_cases hq : 2 ^ 20 ≤ q
    · rw [ite_eq_left hq] at h; cases h
    · rw [ite_eq_right hq] at h
      cases h
      refine small_of hi h1 (by show q < _; omega) rfl h4 (fun s hs => ?_) rfl h7 rfl (by simp)
      rcases List.mem_append.mp hs with hs | hs
      · exact h5 s hs
      · rw [List.mem_singleton.mp hs]; exact hw20
  · cases h; exact small_of hi h1 h2 rfl h4 h5 rfl h7 rfl (by simp)

theorem small_nextA {fs k : List Frame} {st st' : St} {stp : Bool} {b : Nat} {t : Tok} (hi : Small (fs, st)) (h : nextA stp b t st = some (k, st')) : Small (k ++ fs, st') := by
  have hi' := hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi'
  obtain ⟨rfl, hk⟩ := nextA_ctr h
  exact small_of hi h1 h2 rfl h4 h5 rfl h7 rfl (by rcases hk with ⟨_, _, rfl⟩ | rfl | ⟨rfl, -⟩ <;> simp)

theorem small_startA {fs k : List Frame} {st st' : St} {stp : Bool} (hi : Small (fs, st)) (h : startA stp st = some (k, st')) : Small (k ++ fs, st') := by
  have hi' := hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi'
  obtain ⟨⟨r, -, rfl⟩, hk⟩ := startA_ctr h
  exact small_of hi h1 h2 rfl h4 h5 rfl (by simp) rfl (by rcases hk with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)

/-- the frame's own `tyPair` does not matter -/
theorem Small.tail {f : Frame} {fs : List Frame} {st : St} (h : Small (f :: fs, st)) : Small (fs, st) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun l hl => h9 l (List.mem_cons_of_mem _ hl)⟩

theorem small_ctr {f : Frame} {fs k : List Frame} {st st' : St} (hf : f.isCtr = true) (hi : Small (f :: fs, st)) (h : stepF f st = some (k, st')) :
    Small (k ++ fs, st') := by
  have ht := hi.tail
  have hi' := ht
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi'
  cases f
  case stateTy => exact small_stateF ht h
  case afterColon =>
    simp only [stepF] at h
    split at h
    · cases h; exact small_of ht h1 h1 rfl h3 h5 rfl h7 rfl (by simp)
    · refine small_stateF ?_ h
      exact ⟨h1, show (0 : Nat) < 2 ^ 20 by decide, h3, h4, h5, h6, h7, h8, h9⟩
    · cases h
  case armsStart =>
    simp only [stepF] at h
    split at h
    · exact small_startA (st := { st with cur := { st.cur with res := st.ty, kd := cntAt (st.toks.drop 1) + 1, params := fr (cntAt (st.toks.drop 1)) st.cur.params }, nx := st.cur.npw })
        ⟨h2, h2, h3, h3, fun s hs => h5 s (fr_mem.1 hs), h6, h7, h8, h9⟩ h
    · cases h
  case zeroDone =>
    simp only [stepF] at h
    split at h
    · split at h
      · exact small_startA (st := { st with arm := true }) ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ h
      · cases h
    · cases h
  case armBind stp b =>
    simp only [stepF] at h
    split at h
    case h_2 => cases h
    rename_i w x t r hw hr
    have hw20 := h5 _ (List.mem_of_getElem? hw)
    split at h
    · cases h
    · have hb : ∀ (bd : Bd), bd.sh = some w → ∀ c ∈ st.binds ++ [bd], cw c.sh < 2 ^ 20 := fun bd e c hc => by
        rcases List.mem_append.mp hc with hc | hc
        · exact h7 c hc
        · rw [List.mem_singleton.mp hc, e]; exact hw20
      split at h
      · split at h
        · cases h; exact small_of ht h1 h2 rfl h4 h5 rfl (hb _ rfl) rfl (by simp)
        · cases h
      · refine small_nextA ?_ h; exact ⟨h1, h2, h3, h4, h5, h6, hb _ rfl, h8, h9⟩
  case armCnt stp b =>
    cases stp <;> simp only [stepF] at h
    · split at h
      · refine small_nextA ?_ h; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · cases h
    · split at h
      · split at h
        · cases h
        · refine small_nextA ?_ h
          exact ⟨h1, h2, h3, h4, h5, h6, fun c hc => by rcases List.mem_append.mp hc with hc | hc; exact h7 c hc; rw [List.mem_singleton.mp hc]; exact show (1 : Nat) < 2 ^ 20 by decide, h8, h9⟩
      · cases h
  all_goals cases hf

theorem small_mkCallN {c : Callee} {d : Nat} {fs k : List Frame} {st st' : St} (hi : Small (.mkCallN c d :: fs, st)) (h : stepF (.mkCallN c d) st = some (k, st')) :
    Small (k ++ fs, st') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi.tail
  obtain ⟨rfl, est, pv⟩ := mkCallN_step h
  rw [est]
  exact ⟨h1, h2, h3, h4, h5, fun v hv => h6 v (pv.mem_iff.mp hv), h7, h8, fun l hl => h9 l (by simpa using hl)⟩

theorem small_pr {p n : Nat} {fs k : List Frame} {st st' : St} (hi : Small (.mkCall (.pr p) n :: fs, st)) (h : stepF (.mkCall (.pr p) n) st = some (k, st')) :
    Small (k ++ fs, st') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi.tail
  obtain ⟨rfl, -, v, ar, rfl, w, hv, hw⟩ := mkCall_pr h
  refine ⟨h1, h2, h3, h4, h5, fun u hu => ?_, h7, h8, h9⟩
  rcases List.mem_cons.mp hu with rfl | hu
  · rw [hv, cw_some, hw]; decide
  · exact h6 u (List.mem_of_mem_drop hu)

theorem small_bin {op : Nat} {fs k : List Frame} {st st' : St} (hi : Small (.mkBin op :: fs, st)) (h : stepF (.mkBin op) st = some (k, st')) : Small (k ++ fs, st') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi.tail
  obtain ⟨rfl, y, x, r, e, ⟨-, rfl⟩ | ⟨-, w, hw, -, rfl⟩ | ⟨-, -, rfl⟩⟩ := mkBin_inv h <;>
    refine ⟨h1, h2, h3, h4, h5, fun u hu => ?_, h7, h8, h9⟩ <;>
    (rcases List.mem_cons.mp hu with rfl | hu
     · first | (show 1 < 2 ^ 20; decide) | (rename_i hw _; unfold byteRN; simp only; rcases hw with rfl | rfl <;> split <;> (show 1 < 2 ^ 20; decide)) | (unfold natRN; split <;> (show 1 < 2 ^ 20; decide))
     · exact h6 u (by rw [e]; simp [hu]))

/-- the frames in four groups: `small_step` is proved per group (`small_step_0` … `small_step_3`), so that Lean elaborates
the groups in parallel -/
def Frame.grp : Frame → Fin 4
  | .expr .. | .binLoop .. | .prim .. | .rparen | .mkBin .. | .ifCmp .. | .ifThen .. | .ifElse | .mkIte .. | .letSemi .. | .letEnd ..
  | .parenClose => 0
  | .letStart .. | .mkPair | .argAtom | .args .. | .mkCallN .. | .selfArgs .. | .argCheck .. | .mkCall .. | .letPairX ..
  | .letPairY .. | .stash .. => 1
  | .letPairSemi .. | .mkCont .. | .argName | .defs | .tyAtom | .tyCross | .tyPair .. | .binders | .group .. | .assign .. | .plainBody
  | .afterColon => 2
  | _ => 3

set_option hygiene false in
/-- `small_step` for one frame (the goal after `cases f`) -/
macro "small_frame" : tactic => `(tactic| (
    simp only [stepF] at h <;> (repeat' split at h) <;>
      first
      | (cases h; done)
      | (first
         | (obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h; cases he
            first | (have e := mkNode_eqS hm; subst e) | (have e := locOf_eqS hm; subst e))
         | (obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h; cases he
            obtain ⟨st1, h1', h2'⟩ := Option.bind_eq_some_iff.mp hm
            have e2 := mkNode_eqS h2'; subst e2
            split at h1'
            · cases h1'
            · have e1 := mkNode_eqS h1'; subst e1
            · have e1 := mkNode_eqS h1'; subst e1)
         | (obtain ⟨st2, hm, he⟩ := Option.map_eq_some_iff.mp h; cases he
            obtain ⟨st1, h1', h2'⟩ := Option.bind_eq_some_iff.mp hm
            have e2 := mkNode_eqS h2'; subst e2
            have e1 := mkNode_eqS h1'; subst e1)
         | cases h)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [leaf]) <;>
          (try simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_nil, List.nil_append, List.cons_append,
            RN.sh_mk, cw_some, Sh.width, primRes_w, List.drop_zero, fresh_small, and_true, true_and]) <;>
          (try simp only [List.mem_cons, List.mem_append, Frame.tyPair.injEq, reduceCtorEq, false_or, or_false,
            List.not_mem_nil, false_imp_iff, implies_true, and_true, cw_none]) <;>
          first
          | assumption
          | omega
          | trivial
          | exact h6' _
          | exact ⟨joinS_small ‹joinS _ _ = some _› (h6 _ (by rw [‹st.vals = _›]; simp)) (h6 _ (by rw [‹st.vals = _›]; simp)), h6' _⟩
          | exact ⟨h7, by rw [width_getD]; omega⟩
          | exact ⟨h7, by rw [width_ntS]; omega⟩
          | exact ⟨by rw [cw_numS]; decide, h6⟩
          | exact fun b hb => h7 b (List.mem_of_mem_take hb)
          | (intro _ hf; exact hf.elim)
          | exact ⟨by decide, h6' _⟩
          | exact ⟨by decide, h6⟩
          | exact ⟨by omega, h6' _⟩
          | exact ⟨Nat.lt_of_le_of_lt (Nat.le_of_eq (cw_nt _)) (h7 _ (findB_mem ‹_›)), h6⟩
          | exact ⟨h7 _ (findB_mem ‹_›), h6⟩
          | exact ⟨rows_small h8 h4 ‹_›, h6' _⟩
          | exact ⟨rows_small h8 h4 ‹_›, h6⟩
          | exact ⟨h6 _ (by rw [‹st.vals = _›]; simp), h6' _⟩
          | exact ty_small h3 ‹_›
          | exact ⟨h7, by omega⟩
          | exact ⟨h7, ty_small h3 ‹_›⟩
          | exact ⟨h5, ty_small h3 ‹_›⟩
          | exact ⟨h5, by decide⟩
          | exact ⟨h7, by decide⟩
          | exact ⟨h7, pair_small ‹_› ‹_›⟩
          | exact ⟨h7, h5 _ (List.mem_of_getElem? ‹_›)⟩
          | exact ⟨h8 _ (List.mem_of_getElem? ‹_›), h6⟩
          | (intro l hl; rcases hl with rfl | hl
             · exact ty_small h3 ‹_›
             · exact h9' l hl)
          | (intro b hb; rcases List.mem_or_eq_of_mem_set hb with hb | rfl
             · exact h7 b hb
             · exact ty_small h3 ‹_›)
          | skip
      | skip))

enum_lemmas G over [0, 1, 2, 3] in
set_option maxHeartbeats 1000000 in
theorem small_step_G {f : Frame} {fs : List Frame} {st st' : St} {k : List Frame} (hf : f.grp = G) (hi : Small (f :: fs, st))
    (h : stepF f st = some (k, st')) : Small (k ++ fs, st') := by
  have hi0 := hi
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hi
  dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [List.mem_cons] at h9
  have h9' : ∀ l, Frame.tyPair l ∈ fs → l.width < 2 ^ 20 := fun l hl => h9 l (Or.inr hl)
  have h6' : ∀ n, ∀ v ∈ st.vals.drop n, cw v.sh < 2 ^ 20 := fun n v hv => h6 v (List.mem_of_mem_drop hv)
  cases f <;> (try (rename_i c _; cases c)) <;> first | (cases hf; done) | exact small_pr hi0 h | exact small_bin hi0 h | exact small_ctr rfl hi0 h | exact small_mkCallN hi0 h | small_frame

theorem small_step {f : Frame} {fs : List Frame} {st st' : St} {k : List Frame} (hi : Small (f :: fs, st))
    (h : stepF f st = some (k, st')) : Small (k ++ fs, st') := by
  generalize hf : f.grp = i
  enum_cases i
  · exact small_step_0 hf hi h
  · exact small_step_1 hf hi h
  · exact small_step_2 hf hi h
  · exact small_step_3 hf hi h

theorem stepS_small {c d : List Frame × St} (hs : stepS c = some d) (hi : Small c) : Small d := by
  obtain ⟨fs, st⟩ := c
  cases fs with
  | nil => simp [stepS] at hs
  | cons f rest =>
    obtain ⟨k, st', h1, rfl⟩ := stepS_some.mp hs
    exact small_step hi h1

theorem Star.small {c d : List Frame × St} (h : Star c d) (hi : Small c) : Small d := by
  induction h with
  | refl => exact hi
  | step hs _ ih => exact ih (stepS_small hs hi)

end ParRun