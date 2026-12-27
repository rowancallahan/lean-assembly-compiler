/- Nano/Parser/ParRunObl: pure Layer-2 reachability facts for `Obl` (box B): `assignTy`, `selfP`, `prev`, `names`. -/
import Nano.Parser.ParRunNames
import Nano.Parser.ParRunDef
import Nano.Lexer.ParTokWF
namespace ParRun
open ParSpec

theorem mkNode_eqO {st st' : St} {t a b : Nat} {s : Option Sh} {p : Bool} {n : Nat}
    (h : mkNode st t a b s p n = some st') : ∃ v ar, st' = { st with vals := v, arena := ar } := by
  unfold mkNode at h; split at h <;> cases h; exact ⟨_, _, rfl⟩

theorem locOf_eqO {st st' : St} {bd : Bd} (h : locOf st bd = some st') : ∃ v ar, st' = { st with vals := v, arena := ar } := by
  unfold locOf at h; split at h <;> cases h; exact ⟨_, _, rfl⟩

/-- per-handler facts behind the obligations -/
theorem stepF_obl {f : Frame} {st st' : St} {k : List Frame} (h : stepF f st = some (k, st')) :
    (st.ty.isSome = true → st'.ty.isSome = true) ∧
    (Frame.afterColon ∈ k → f = .defs ∧ k = [.tyAtom, .afterColon]) ∧
    (Frame.stateTy ∈ k → (f = .afterColon ∨ f = .stateTy) ∧ k = [.tyAtom, .stateTy]) := by
  cases f with
  | mkCallN c d => obtain ⟨rfl, est, pv⟩ := mkCallN_step h; rw [est]; simp
  | afterColon | stateTy | armsStart | zeroDone | armBind s i | armCnt s i =>
    have c := ctr_step rfl h
    have e : st'.ty = st.ty := by rw [c.eq]
    refine ⟨fun x => by rw [e]; exact x, ?_, ?_⟩ <;>
      rcases c.push with rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | ⟨rfl, -⟩ <;> simp
  | _ =>
   simp only [stepF] at h <;> (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all [leaf]; done)
    | (cases h; simp_all; intro e; simp [e] at *)
    | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
       first
       | (obtain ⟨v, ar, rfl⟩ := mkNode_eqO h2; simp_all; done)
       | (obtain ⟨v, ar, rfl⟩ := locOf_eqO h2; simp_all; done)
       | (obtain ⟨s1, h1, h2'⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨v, ar, rfl⟩ := mkNode_eqO h2'
          first | (obtain ⟨v, ar, rfl⟩ := mkNode_eqO h1) | cases h1
          all_goals simp_all))

theorem Star.lift {P : List Frame × St → Prop} (hp : ∀ {c d}, stepS c = some d → StkInv c → DInv c → P c → P d)
    {c d : List Frame × St} (h : Star c d) (hk : StkInv c) (hd : DInv c) (hi : P c) : P d := by
  induction h with
  | refl => exact hi
  | step hs _ ih => exact ih (stepS_stkinv hs hk) (stepS_dinv hs hk hd) (hp hs hk hd hi)

/-! ## assignTy: below an `.assign` there is always a pending `.tyAtom` until the type is set -/
def TA : List Frame → Bool
  | [] => true
  | .tyAtom :: _ => true
  | .assign .. :: _ => false
  | _ :: r => TA r

theorem stepF_ta {f : Frame} {st st' : St} {k rest : List Frame} (h : stepF f st = some (k, st'))
    (hi : st.ty.isSome = true ∨ TA (f :: rest) = true) : st'.ty.isSome = true ∨ TA (k ++ rest) = true := by
  rcases hi with hi | hi
  · exact .inl ((stepF_obl h).1 hi)
  cases f with
  | mkCallN c d =>
    obtain ⟨rfl, est, pv⟩ := mkCallN_step h
    rw [est]; revert hi; simp [TA]
  | afterColon | stateTy | armsStart | zeroDone | armBind s i | armCnt s i =>
    have c := ctr_step rfl h
    have e : st'.ty = st.ty := by rw [c.eq]
    rw [e]
    revert hi; rcases c.push with rfl | rfl | rfl | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | rfl | ⟨rfl, -⟩ <;> simp [TA]
  | _ =>
   simp only [stepF] at h <;> (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all [TA, leaf]; done)
    | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
       first
       | (obtain ⟨v, ar, rfl⟩ := mkNode_eqO h2; simp_all [TA]; done)
       | (obtain ⟨v, ar, rfl⟩ := locOf_eqO h2; simp_all [TA]; done)
       | (obtain ⟨s1, h1, h2'⟩ := Option.bind_eq_some_iff.mp h2
          obtain ⟨v, ar, rfl⟩ := mkNode_eqO h2'
          first | (obtain ⟨v, ar, rfl⟩ := mkNode_eqO h1) | cases h1
          all_goals simp_all [TA]))

theorem reach_assignTy {toks : List Tok} {i sz : Nat} {fs : List Frame} {st : St}
    (h : Star ([.defs], init toks) (.assign i sz :: fs, st)) : st.ty.isSome = true := by
  have := h.lift (P := fun c => c.2.ty.isSome = true ∨ TA c.1 = true) (fun {c d} hs _ _ hi => by
      obtain ⟨fs, st⟩ := c
      cases fs with
      | nil => simp [stepS] at hs
      | cons f rest =>
        obtain ⟨k, st', h1, rfl⟩ := stepS_some.mp hs
        exact stepF_ta h1 hi) (stkinv_init toks) (dinv_init toks) (.inr rfl)
  simpa [TA] using this

/-! ## names -/
theorem idsOK_of_tokL {ts : List UInt64} {toks : List Tok} (h : ParSpec.TokL ts toks) : IdsOK toks := by
  induction h with
  | nil => intro x hx; simp at hx
  | kw _ _ _ _ _ ih => intro x hx; simp at hx; exact ih x hx
  | num _ _ _ _ ih => intro x hx; simp at hx; exact ih x hx
  | id nm hn _ ih =>
    intro x hx; simp at hx
    rcases hx with rfl | hx
    · simpa using hn.1
    · exact ih x hx

theorem reach_names {ts : List UInt64} {toks : List Tok} (hT : ParSpec.TokL ts toks) {fs : List Frame} {st : St}
    (h : Star ([.defs], init toks) (fs, st)) : ∀ d ∈ st.defs, d.name ≠ [] :=
  (h.ninv (ninv_init (idsOK_of_tokL hT))).2.1

/-! ## prev: above `.afterColon` and `.stateTy` only type frames run, and each leaves a keyword token just before the cursor -/
def Frame.isHdr : Frame → Bool
  | .afterColon | .stateTy => true
  | _ => false

def PInv (c : List Frame × St) : Prop :=
  (∃ pre, c.2.all = pre ++ c.2.toks) ∧
  ((∃ g ∈ c.1, g.isHdr = true) → (∀ g ∈ c.1, g.isHdr = true ∨ Frame.isTy g = true) ∧
    (c.1.head? ≠ some .tyAtom → ∃ t, prevTok c.2 = some t ∧ ∀ v, t ≠ .num v))

theorem prevTok_eq {st : St} {pre : List Tok} (h : st.all = pre ++ st.toks) : prevTok st = pre.getLast? := by
  simp only [prevTok, h, List.length_append, Nat.add_sub_cancel, List.take_left']

theorem prevTok_cons1 {st st' : St} {pre r : List Tok} {t : Tok} (h : st.all = pre ++ st.toks) (ht : st.toks = t :: r)
    (ha : st'.all = st.all) (hr : st'.toks = r) : prevTok st' = some t := by
  rw [prevTok_eq (pre := pre ++ [t]) (by rw [ha, h, ht, hr]; simp)]; simp

theorem prevTok_cons2 {st st' : St} {pre r : List Tok} {t u : Tok} (h : st.all = pre ++ st.toks) (ht : st.toks = t :: u :: r)
    (ha : st'.all = st.all) (hr : st'.toks = r) : prevTok st' = some u := by
  rw [prevTok_eq (pre := pre ++ [t, u]) (by rw [ha, h, ht, hr]; simp)]; simp

theorem stepS_pinv {c d : List Frame × St} (hs : stepS c = some d) (hk : StkInv c) (hd : DInv c) (hi : PInv c) : PInv d := by
  obtain ⟨⟨pre, hpre⟩, hac⟩ := hi
  obtain ⟨ha', ⟨q, hq⟩⟩ := (Star.step hs (.refl _)).toks
  refine ⟨⟨pre ++ q, by rw [ha', hpre, ← hq, List.append_assoc]⟩, ?_⟩
  obtain ⟨fs, st⟩ := c
  cases fs with
  | nil => simp [stepS] at hs
  | cons f rest =>
  obtain ⟨k, st', h1, rfl⟩ := stepS_some.mp hs
  simp only at hpre hac ⊢
  intro hm
  obtain ⟨g0, hm, hg0⟩ := hm
  have alone : ∀ g : Frame, isD g = true → g = f → rest = [] := fun g h1 h2 => by
    rcases stackOK_cons hk.1 with ⟨e, _⟩ | ⟨_, hD, _⟩
    · exact e
    · rw [← h2, h1] at hD; cases hD
  rcases List.mem_append.mp hm with hm | hm
  · have key : rest = [] ∧ (k = [.tyAtom, .afterColon] ∨ k = [.tyAtom, .stateTy]) := by
      cases g0 <;> cases hg0
      · obtain ⟨rfl, rfl⟩ := (stepF_obl h1).2.1 hm; exact ⟨alone .defs rfl rfl, .inl rfl⟩
      · obtain ⟨e, rfl⟩ := (stepF_obl h1).2.2 hm
        exact ⟨e.elim (fun e => alone .afterColon rfl e.symm) (fun e => alone .stateTy rfl e.symm), .inr rfl⟩
    obtain ⟨rfl, rfl | rfl⟩ := key <;> refine ⟨fun g hg => ?_, fun hh => absurd rfl hh⟩ <;> simp at hg <;> rcases hg with rfl | rfl <;> simp [Frame.isTy, Frame.isHdr]
  · obtain ⟨hall, hpv⟩ := hac ⟨g0, List.mem_cons_of_mem _ hm, hg0⟩
    have hrest : ∀ g ∈ rest, g.isHdr = true ∨ Frame.isTy g = true := fun g hg => hall g (List.mem_cons_of_mem _ hg)
    rcases hall f (by simp) with hf | hf
    · have : rest = [] := alone f (by cases f <;> cases hf <;> rfl) rfl
      subst this; cases hm
    cases f <;> simp [Frame.isTy] at hf <;> simp only [stepF] at h1 <;> (repeat' split at h1) <;> (try cases h1) <;>
      (refine ⟨fun g hg => ?_, fun hh => ?_⟩
       · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
         rcases hg with hg | hg
         · first | (subst hg; simp [Frame.isTy]) | (rcases hg with rfl | rfl | rfl <;> simp [Frame.isTy]) | (rcases hg with rfl | rfl <;> simp [Frame.isTy])
         · exact hrest g hg
       · first
         | exact absurd rfl hh
         | exact ⟨_, prevTok_cons1 hpre (by assumption) rfl rfl, by simp⟩
         | exact ⟨_, prevTok_cons2 hpre (by assumption) rfl rfl, by simp⟩
         | exact hpv (by simp))

theorem reach_prev {toks : List Tok} {f : Frame} {fs : List Frame} {st : St} (hf : f.isHdr = true)
    (h : Star ([.defs], init toks) (f :: fs, st)) : ∃ t, prevTok st = some t ∧ ∀ v, t ≠ .num v := by
  have := h.lift (P := PInv) (fun hs hk hd hi => stepS_pinv hs hk hd hi) (stkinv_init toks) (dinv_init toks)
    ⟨⟨[], by simp [init]⟩, fun ⟨g, e, e2⟩ => by simp at e; subst e; cases e2⟩
  exact (this.2 ⟨f, by simp, hf⟩).2 (by cases f <;> cases hf <;> simp)

end ParRun
