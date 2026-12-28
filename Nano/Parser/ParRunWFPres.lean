/- Nano/Parser/ParRunWFPres: `wf_step`: one step of a WF configuration is WF; `wf_star`: every configuration reachable from
`([defs], init toks)` is WF. -/
import Nano.Parser.ParRunWFFr
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec

theorem effL_append (c : Ctx) (k r : List Frame) (g : G) : effL c (k ++ r) g = (effL c k g).bind (effL c r) := by
  induction k generalizing g with
  | nil => simp [effL]
  | cons f k ih =>
    simp only [List.cons_append, effL]
    cases effF c f g with
    | none => rfl
    | some g1 => simp [ih]

theorem effF_mono {c f g g' g1} (h : effF c f g = some g1) (hl : g.le g') : ∃ g1', effF c f g' = some g1' ∧ g1.le g1' := by
  obtain ⟨v, b, t⟩ := g
  obtain ⟨v', b', t'⟩ := g'
  obtain ⟨rfl, rfl, ht⟩ := hl
  simp only at ht
  cases f <;> simp only [effF] at h ⊢ <;> (repeat' split at h) <;> (try simp only [Option.some.injEq, reduceCtorEq] at h) <;>
    (try subst g1) <;> (try contradiction) <;> (cases t <;> cases t' <;> simp_all [G.le])

theorem effL_mono {c fs g g'} (h : (effL c fs g).isSome) (hl : g.le g') : (effL c fs g').isSome := by
  induction fs generalizing g g' with
  | nil => simp [effL]
  | cons f r ih =>
    simp only [effL] at h ⊢
    cases hf : effF c f g with
    | none => simp [hf] at h
    | some g1 =>
      rw [hf] at h
      obtain ⟨g1', hf', hl'⟩ := effF_mono hf hl
      rw [hf']; exact ih h hl'

theorem finalsLast_append {k r : List Frame} (hk : ∀ x ∈ k, x.final = false) (hr : finalsLast r = true) :
    finalsLast (k ++ r) = true := by
  induction k with
  | nil => simpa using hr
  | cons x k ih =>
    have hx := hk x (by simp)
    have ih' := ih (fun y hy => hk y (by simp [hy]))
    cases hkr : k ++ r with
    | nil => simp only [List.cons_append, hkr, finalsLast]
    | cons y t => simp only [List.cons_append, hkr, finalsLast, hx, Bool.not_false, Bool.true_and]; rw [← hkr]; exact ih'

theorem finalsLast_cons {f r} (h : finalsLast (f :: r) = true) : finalsLast r = true ∧ (f.final = true → r = []) := by
  cases r with
  | nil => simp [finalsLast]
  | cons y t => simp only [finalsLast, Bool.and_eq_true, Bool.not_eq_true'] at h; simp [h.2, h.1]

theorem shape_step {f r k} (hs : Shape (f :: r)) (hk : KOK f k) : Shape (k ++ r) := by
  obtain ⟨hfl, hgr, has⟩ := hs
  obtain ⟨hk1, hk2, hk3, hk4, hk5⟩ := hk
  obtain ⟨hr, hfr⟩ := finalsLast_cons hfl
  by_cases hf : f.final = true
  · have hr0 := hfr hf; subst hr0
    simp only [List.append_nil]
    refine ⟨hk1, fun a ha => (hk4 a ha).1, fun a sz ha => ?_⟩
    rcases hk5 a sz ha with ⟨_, hk⟩ | ⟨rfl, _, _⟩
    · exact ⟨[.tyAtom, .rparen], by simp [Frame.isTy], by simp [hk]⟩
    · simp [Frame.final] at hf
  · have hf' : f.final = false := by simpa using hf
    refine ⟨finalsLast_append (hk2 hf') hr, fun a ha => ?_, fun a sz ha => ?_⟩
    · rcases List.mem_append.mp ha with ha | ha
      · rw [(hk4 a ha).2] at hf'; simp at hf'
      · have := hgr a (List.mem_cons_of_mem _ ha); simp at this; obtain ⟨_, rfl⟩ := this; simp at ha
    · rcases List.mem_append.mp ha with ha | ha
      · rcases hk5 a sz ha with ⟨rfl, _⟩ | ⟨rfl, ha1, rfl⟩
        · simp [Frame.final] at hf'
        · obtain ⟨tys, hty, heq⟩ := has (a - 1) sz (by simp)
          cases tys with
          | nil => simp at heq; obtain ⟨_, rfl⟩ := heq; exact ⟨[], by simp, rfl⟩
          | cons t tys => simp at heq; obtain ⟨rfl, _⟩ := heq; simp [Frame.isTy] at hty
      · obtain ⟨tys, hty, heq⟩ := has a sz (List.mem_cons_of_mem _ ha)
        cases tys with
        | nil => simp at heq; obtain ⟨rfl, rfl⟩ := heq; simp at ha
        | cons t tys =>
          simp at heq; obtain ⟨rfl, rfl⟩ := heq
          refine ⟨k ++ tys, fun x hx => ?_, by simp⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact hk3 (hty f (by simp)) x hx
          · exact hty x (by simp [hx])

theorem noPh {f r st} (hs : Shape (f :: r)) (hp : PhOK (f :: r) st) (hf : f.isTy = false) (hg : ∀ a, f ≠ .group a)
    (ha : ∀ a sz, f ≠ .assign a sz) : ∀ bd ∈ st.binds, bd.sh.isSome := by
  intro bd hbd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbd
  cases hsh : st.binds[i].sh with
  | some _ => rfl
  | none =>
    exfalso
    obtain ⟨a, _, hw | ⟨sz, hw⟩⟩ := hp i hi hsh
    · have := hs.2.1 a hw; simp at this; exact hg a this.1
    · obtain ⟨tys, hty, heq⟩ := hs.2.2 a sz hw
      cases tys with
      | nil => simp at heq; exact ha a sz heq.1
      | cons t tys => simp at heq; obtain ⟨rfl, _⟩ := heq; rw [hty f (by simp)] at hf; simp at hf

theorem ph_of_all {fs st} (h : ∀ bd ∈ st.binds, bd.sh.isSome) : PhOK fs st := by
  intro i hi hn
  have := h _ (List.getElem_mem hi); rw [hn] at this; simp at this

theorem ph_same {f r k st st'} (hp : PhOK (f :: r) st) (hb : st'.binds = st.binds) (hf : ∀ a, f ≠ .group a ∧ ∀ sz, f ≠ .assign a sz) :
    PhOK (k ++ r) st' := by
  intro i hi hn
  rw [hb] at hi
  have hn' : st.binds[i].sh = none := by simpa [hb] using hn
  obtain ⟨a, hai, hw | hw⟩ := hp i hi hn'
  · rcases List.mem_cons.mp hw with hw | hw
    · exact absurd hw.symm (hf a).1
    · exact ⟨a, hai, Or.inl (List.mem_append_right _ hw)⟩
  · obtain ⟨sz, hw⟩ := hw
    rcases List.mem_cons.mp hw with hw | hw
    · exact absurd hw.symm ((hf a).2 sz)
    · exact ⟨a, hai, Or.inr ⟨sz, List.mem_append_right _ hw⟩⟩

theorem ph_group {a st k st'} (h : stepF (.group a) st = some (k, st')) (hab : a ≤ st.binds.length)
    (hp : PhOK [.group a] st) : PhOK k st' := by
  step_norm
  · intro i hi hn
    simp at hi
    by_cases hlt : i < st.binds.length
    · have hn' : st.binds[i].sh = none := by simpa [List.getElem_append_left hlt] using hn
      obtain ⟨a', hai, hw | ⟨_, hw⟩⟩ := hp i hlt hn' <;> simp at hw
      exact ⟨a', hai, Or.inl (by simp [hw])⟩
    · exact ⟨a, by omega, Or.inl (by simp)⟩
  · intro i hi hn
    obtain ⟨a', hai, hw | ⟨_, hw⟩⟩ := hp i hi hn <;> simp at hw
    subst hw
    exact ⟨_, hai, Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩⟩

theorem ph_assign {a sz st k st'} (h : stepF (.assign a sz) st = some (k, st'))
    (hp : PhOK [.assign a sz, .binders] st) : PhOK (k ++ [.binders]) st' := by
  step_norm
  · intro i hi hn
    obtain ⟨a', hai, hw | ⟨_, hw⟩⟩ := hp i hi hn <;> simp at hw
    omega
  all_goals
    intro i hi hn
    simp at hi
    have hne : i ≠ a := by
      rintro rfl; simp at hn
    have hn' : st.binds[i].sh = none := by simpa [List.getElem_set, Ne.symm hne] using hn
    obtain ⟨a', hai, hw | ⟨_, hw⟩⟩ := hp i hi hn' <;> simp at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨_, Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hai (Ne.symm hne)), Or.inr ⟨_, List.mem_append_left _ (List.mem_singleton_self _)⟩⟩

theorem wf_gen {f : Frame} {r k : List Frame} {st st' : St} {g1 : G} (hs : Shape (f :: r)) (hg : (effL st.ctx r g1).isSome)
    (hgh : ∃ g2, effL st'.ctx k st'.g = some g2 ∧ (f.final = true ∨ g1.le g2)) (hk : KOK f k)
    (hr : f.final = false → ∀ g g', g.le g' → (effL st.ctx r g).isSome → (effL st'.ctx r g').isSome)
    (hsi : SInv st') (hph : PhOK (k ++ r) st') (hki : KInv st') : WF (k ++ r) st' := by
  refine ⟨?_, shape_step hs hk, hph, hsi, hki⟩
  obtain ⟨g2, hk2, hfin⟩ := hgh
  rw [effL_append, hk2]
  simp only [Option.bind_some]
  cases hf : f.final
  · rcases hfin with hfin | hfin
    · simp [hf] at hfin
    · exact hr hf g1 g2 hfin hg
  · have := (finalsLast_cons hs.1).2 hf; subst this; simp [effL]

theorem hr_ctx {f : Frame} {r : List Frame} {st st' : St} (hc : st'.ctx = st.ctx) : f.final = false → ∀ g g', g.le g' → (effL st.ctx r g).isSome → (effL st'.ctx r g').isSome :=
  fun _ _ _ hl h => by rw [hc]; exact effL_mono h hl

theorem hr_final {f : Frame} {r : List Frame} {st st' : St} (hf : f.final = true) : f.final = false → ∀ g g', g.le g' → (effL st.ctx r g).isSome → (effL st'.ctx r g').isSome :=
  fun h => by rw [hf] at h; cases h

/-- a frame that keeps the context keeps `KInv` -/
theorem KInv.ctx {st st' : St} (h : KInv st) (hc : st'.ctx = st.ctx) : KInv st' := by
  have h1 : rows st' = rows st := congrArg Ctx.rows hc
  have h2 : st'.arm = st.arm := congrArg Ctx.arm hc
  have h3 : st'.cur = st.cur := by
    have := congrArg List.getLast? h1; simpa [rows] using this
  exact ⟨by rw [h1]; exact h.1, by rw [h2, h3]; exact h.2⟩
/-- a new current row -/
theorem KInv.cur {st st' : St} (h : KInv st) (hd : st'.defs = st.defs) (h1 : st'.cur.kd ≤ st'.cur.params.length) (h2 : st'.arm = true → 1 ≤ st'.cur.kd) :
    KInv st' := by
  refine ⟨fun d hm => ?_, h2⟩
  simp only [rows, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · exact h.1 d (by simp only [rows, List.mem_append]; exact .inl (hd ▸ hm))
  · exact h1

theorem ki_all {f : Frame} {st k st' g1} (h : stepF f st = some (k, st')) (he : effF st.ctx f st.g = some g1) (hi : KInv st) : KInv st' := by
  by_cases hc : f.keepsCtx = true
  · exact hi.ctx (cx_all h hc)
  have hcur : st.cur.kd ≤ st.cur.params.length := hi.1 _ (by simp [rows])
  have am : st.arm = false → ∀ {n : Nat}, st.arm = true → 1 ≤ n := fun h0 _ h2 => by rw [h0] at h2; cases h2
  cases f with
  | afterColon =>
    have ha : st.arm = false := by simp only [effF] at he; split at he; exact (‹_ ∧ _›).2; cases he
    rcases afterColon_some h with ⟨r, rfl, rfl⟩ | ⟨r, -, h⟩
    · exact hi.cur rfl (Nat.zero_le _) (am ha)
    · rcases stateF_some h with ⟨r, cur', rfl, rfl, -, h1, h2⟩ | ⟨rfl, rfl, -⟩
      · exact hi.cur rfl (by rcases h2 with h2 | h2 <;> simp only at h1 h2 ⊢ <;> omega) (am ha)
      · exact hi.cur rfl (Nat.zero_le _) (am ha)
  | stateTy =>
    have ha : st.arm = false := by simp only [effF] at he; split at he; exact (‹_ ∧ _ ∧ _›).2.2; cases he
    rcases stateF_some h with ⟨r, cur', rfl, rfl, -, h1, h2⟩ | ⟨rfl, rfl, -⟩
    · exact hi.cur rfl (by rcases h2 with h2 | h2 <;> simp only at h1 h2 ⊢ <;> omega) (am ha)
    · exact hi
  | plainBody =>
    have ha : st.arm = false := by simp only [effF] at he; split at he; exact (‹_ ∧ _›).2; cases he
    step_norm
    exact hi.cur rfl (Nat.zero_le _) (am ha)
  | assign a sz =>
    have ha : st.arm = false := by simp only [effF] at he; split at he; exact (‹_ ∧ _ ∧ _›).2.2; cases he
    step_norm
    · exact hi
    all_goals exact hi.cur rfl (by simp only [List.length_append]; omega) (am ha)
  | defs =>
    step_norm
    · exact ⟨hi.1, hi.2⟩
    all_goals exact hi.cur rfl (Nat.le_refl _) (fun h => by cases h)
  | defClose =>
    step_norm
    refine ⟨fun d hm => hi.1 d ?_, hi.2⟩
    simp only [rows, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with (hm | hm) | hm
    · exact .inl hm
    · exact .inr hm
    · exact .inr hm
  | zeroDone =>
    have hz : 1 ≤ st.cur.kd := by
      simp only [effF] at he; split at he
      · have := (‹_ ∧ _ ∧ _›).2.2; simpa [Ctx.lkd, St.ctx, rows] using this
      · cases he
    step_norm <;> exact hi.cur rfl hcur (fun _ => hz)
  | binders => step_norm <;> exact ⟨hi.1, hi.2⟩
  | group a => step_norm <;> exact ⟨hi.1, hi.2⟩
  | armsStart => step_norm <;> exact hi.cur rfl hcur hi.2
  | armBind s i => cases s <;> step_norm <;> exact ⟨hi.1, hi.2⟩
  | armCnt s i => cases s <;> step_norm <;> exact ⟨hi.1, hi.2⟩
  | defEnd => step_norm <;> exact ⟨hi.1, hi.2⟩
  | _ => exact absurd rfl hc

theorem wf_step {f r k st st'} (h : stepF f st = some (k, st')) (hw : WF (f :: r) st) : WF (k ++ r) st' := by
  obtain ⟨hg, hs, hp, hi, hk⟩ := hw
  simp only [effL] at hg
  cases he : effF st.ctx f st.g with
  | none => simp [he] at hg
  | some g1 =>
  rw [he] at hg
  simp only [Option.bind_some] at hg
  have hr0 : f.final = true → r = [] := (finalsLast_cons hs.1).2
  have nph := noPh hs hp
  have hki := ki_all h he hk
  cases f with
  | group a => exact wf_gen hs hg (gh_group h hi.1 hk he) (ks_all h) (hr_final rfl) (si_group h he hi) (by have := hr0 rfl; subst this; simp only [List.append_nil]; exact ph_group h (by simp only [effF, St.g] at he; split at he; exact (‹_ ∧ _›).1; simp at he) hp) hki
  | assign a sz =>
    have ha' : st'.ctx.arm = false := by
      have ha : st.arm = false := by simp only [effF] at he; split at he; exact (‹_ ∧ _ ∧ _›).2.2; cases he
      step_norm <;> exact ha
    exact wf_gen hs hg (gh_assign h he) (ks_all h) (fun _ _ _ _ _ => by obtain ⟨tys, _, heq⟩ := hs.2.2 _ _ (List.mem_cons_self ..); cases tys with | nil => (simp at heq; obtain ⟨_, rfl⟩ := heq; simp [effL, effF, ha']) | cons t _ => (simp at heq; obtain ⟨rfl, _⟩ := heq; simp [Frame.isTy] at *)) (si_assign h he hi) (by obtain ⟨tys, hty, heq⟩ := hs.2.2 _ _ (List.mem_cons_self ..); cases tys with | nil => (simp at heq; obtain ⟨_, rfl⟩ := heq; exact ph_assign h hp) | cons t _ => (simp at heq; obtain ⟨rfl, _⟩ := heq; simp [Frame.isTy] at hty)) hki
  | _ =>
    exact wf_gen hs hg (gh_all _ h hi.1 hk he) (ks_all h) (by first | exact hr_ctx (cx_all h rfl) | exact hr_final rfl)
      (by first | exact si_all _ h he hi | exact si_all _ h he hi (nph rfl (by intro _ h; cases h) (by intro _ _ h; cases h)))
      (by first
        | exact ph_of_all (bs_all h rfl hi (nph rfl (by intro _ h; cases h) (by intro _ _ h; cases h)))
        | exact ph_same hp (by step_norm <;> rfl)
            (by intro _; exact ⟨(by intro h; cases h), (by intro _ h; cases h)⟩)) hki


/-- every configuration reachable from the initial one is WF -/
theorem wf_reach {c d : List Frame × St} (h : Star c d) : WF c.1 c.2 → WF d.1 d.2 := by
  induction h with
  | refl => exact id
  | @step c0 d0 e0 hs _ ih =>
    intro hc
    match c0, hs, hc with
    | (f :: r, st), hs, hc =>
      obtain ⟨k, st', h1, rfl⟩ := stepS_some.mp hs
      exact ih (wf_step h1 hc)
    | ([], st), hs, _ => simp [stepS] at hs

theorem wf_star {toks fs st} (h : Star ([.defs], init toks) (fs, st)) : WF fs st := wf_reach h (wf_init toks)

/-- for box C: in a WF configuration the top frame's precondition holds (operand depth, `ty` set, index ranges, …) -/
theorem wf_pre {f r st} (h : WF (f :: r) st) : ∃ g1, effF st.ctx f st.g = some g1 := by
  have := h.ghost; simp only [effL] at this
  cases he : effF st.ctx f st.g with
  | none => simp [he] at this
  | some g1 => exact ⟨g1, rfl⟩

end ParRun
