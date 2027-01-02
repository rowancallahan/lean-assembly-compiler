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
  unfold locOf at h; cases h; exact ⟨_, _, rfl⟩

theorem byteNode_eqO {st st' : St} {op : Nat} {w : Sh} (h : byteNode st op w = some st') : ∃ v ar, st' = { st with vals := v, arena := ar } :=
  byteNode_ind (P := fun s => ∃ v ar, s = { st with vals := v, arena := ar }) h
    (fun _ _ _ _ _ _ _ _ hn ⟨_, _, e⟩ => by obtain ⟨v, ar, h⟩ := mkNode_eqO hn; exact ⟨v, ar, by rw [h, e]⟩) ⟨_, _, rfl⟩
theorem natNode_eqO {st st' : St} {op : Nat} (h : natNode st op = some st') : ∃ v ar, st' = { st with vals := v, arena := ar } :=
  natNode_ind (P := fun s => ∃ v ar, s = { st with vals := v, arena := ar }) h
    (fun _ _ _ _ _ _ _ _ hn ⟨_, _, e⟩ => by obtain ⟨v, ar, h⟩ := mkNode_eqO hn; exact ⟨v, ar, by rw [h, e]⟩) ⟨_, _, rfl⟩

/-- per-handler facts behind the obligations -/
theorem stepF_obl {f : Frame} {st st' : St} {k : List Frame} (h : stepF f st = some (k, st')) :
    (st.ty.isSome = true → st'.ty.isSome = true) ∧
    (Frame.afterColon ∈ k → f = .defs ∧ k = [.tyAtom, .afterColon]) ∧
    (Frame.stateTy ∈ k → isD f = true ∧ k = [.tyAtom, .stateTy]) := by
  cases f with
  | mkCallN c d => obtain ⟨rfl, est, pv⟩ := mkCallN_step h; rw [est]; simp
  | afterColon | stateTy | armsStart | zeroDone | armBind s i | armCnt s i =>
    have c := ctr_step rfl h
    have e : st'.ty = st.ty := by rw [c.eq]
    refine ⟨fun x => by rw [e]; exact x, ?_, ?_⟩ <;>
      rcases c.push with rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | rfl | ⟨rfl, -⟩ <;> simp [isD]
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
       | (obtain ⟨-, rfl⟩ := bltNode_inv h2; simp_all; done)
       | (obtain ⟨-, v, r, -, -, rfl⟩ := markNode_inv h2; simp_all; done)
       | (obtain ⟨v, ar, rfl⟩ := byteNode_eqO h2; simp_all; done)
       | (obtain ⟨v, ar, rfl⟩ := natNode_eqO h2; simp_all; done)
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
    rw [est]; revert hi; exact Or.inr
  | afterColon | stateTy | armsStart | zeroDone | armBind s i | armCnt s i =>
    have c := ctr_step rfl h
    have e : st'.ty = st.ty := by rw [c.eq]
    rw [e]
    revert hi; rcases c.push with rfl | rfl | rfl | ⟨s, i, rfl⟩ | ⟨s, i, rfl⟩ | rfl | ⟨rfl, -⟩ <;> first | exact Or.inr | (simp [TA]; done)
  | _ =>
   simp only [stepF] at h <;> (repeat' split at h) <;>
    first
    | (cases h; done)
    | (cases h; simp_all [TA, leaf]; done)
    | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
       first
       | (obtain ⟨v, ar, rfl⟩ := mkNode_eqO h2; simp_all [TA]; done)
       | (obtain ⟨v, ar, rfl⟩ := locOf_eqO h2; simp_all [TA]; done)
       | (obtain ⟨-, rfl⟩ := bltNode_inv h2; simp_all [TA]; done)
       | (obtain ⟨-, v, r, -, -, rfl⟩ := markNode_inv h2; simp_all [TA]; done)
       | (obtain ⟨v, ar, rfl⟩ := byteNode_eqO h2; simp_all [TA]; done)
       | (obtain ⟨v, ar, rfl⟩ := natNode_eqO h2; simp_all [TA]; done)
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
theorem idsOK_of_tokL {ts : List UInt64} {toks : List Tok} (h : ParSpec.TokM ts toks) : IdsOK toks := by
  induction h with
  | nil => intro x hx; simp at hx
  | kw _ _ _ _ _ ih => intro x hx; simp at hx; exact ih x hx
  | num _ _ _ _ ih => intro x hx; simp at hx; exact ih x hx
  | id nm hn _ ih =>
    intro x hx; simp at hx
    rcases hx with rfl | hx
    · simpa using hn.1
    · exact ih x hx

theorem reach_names {ts : List UInt64} {toks : List Tok} (hT : ParSpec.TokM ts toks) {fs : List Frame} {st : St}
    (h : Star ([.defs], init toks) (fs, st)) : ∀ d ∈ st.defs, d.name ≠ [] :=
  (h.ninv (ninv_init (idsOK_of_tokL hT))).2.1

end ParRun
