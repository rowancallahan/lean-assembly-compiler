/- Nano/Parser/ParRunCtr: what one step of a loop's header or of an arm's pattern (tasks 73-78) may change, and what task 45 may change.
The proofs that go through all tasks use these two lemmas for these tasks. -/
import Nano.Parser.ParRunStar
import Nano.Parser.ParInduct
namespace ParRun
open ParSpec

/-- the tasks of a loop's header and of its arms' patterns -/
def Frame.isCtr : Frame → Bool
  | .afterColon | .stateTy | .armsStart | .armBind .. | .armCnt .. | .zeroDone => true
  | _ => false

/-- the step of a header or pattern task -/
structure CtrStep (f : Frame) (st : St) (k : List Frame) (st' : St) : Prop where
  eq : st' = { st with toks := st'.toks, nx := st'.nx, binds := st'.binds, cur := st'.cur, arm := st'.arm, sslot := st'.sslot }
  toks : st'.toks <:+ st.toks
  pre : st.cur.params <+: st'.cur.params
  nni : st'.cur.nni + st.cur.params.length ≤ st.cur.nni + st'.cur.params.length
  push : k = [.expr 0 0, .defEnd] ∨ k = [.tyAtom, .stateTy] ∨ k = [.armsStart] ∨ (∃ s i, k = [.armCnt s i]) ∨ (∃ s i, k = [.armBind s i]) ∨
    k = [.expr 0 1, .mkLoop, .defEnd] ∨ (k = [.expr 0 0, .zeroDone] ∧ (st.cur.params ≠ [] ∨ ∃ i, f = .armCnt false i ∧ st.cur.params.length ≤ i))
  arm : st'.arm = true → st.arm = true ∨ f = .zeroDone
  name : st'.cur.name = st.cur.name

theorem nextA_ctr {stp : Bool} {b : Nat} {t : Tok} {st st' : St} {k : List Frame} (h : nextA stp b t st = some (k, st')) :
    st' = st ∧ ((∃ s i, k = [.armBind s i]) ∨ k = [.expr 0 1, .mkLoop, .defEnd] ∨ (k = [.expr 0 0, .zeroDone] ∧ stp = false ∧ st.cur.params.length ≤ b)) := by
  unfold nextA at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, .inl ⟨_, _, rfl⟩⟩
    · cases h
  · split at h
    · cases h; refine ⟨rfl, .inr ?_⟩; cases stp
      · exact .inr ⟨rfl, rfl, by omega⟩
      · exact .inl rfl
    · cases h

theorem startA_ctr {stp : Bool} {st st' : St} {k : List Frame} (h : startA stp st = some (k, st')) :
    (∃ r, st.toks = .k 18 :: r ∧ st' = { st with toks := r, binds := [], sslot := 1 }) ∧ ((∃ s i, k = [.armCnt s i]) ∨ (∃ s i, k = [.armBind s i])) := by
  unfold startA at h
  split at h
  · cases h; refine ⟨⟨_, ‹_›, rfl⟩, ?_⟩; split
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
  · cases h

theorem stateF_ctr {f : Frame} {st st' : St} {k : List Frame} (h : stateF st = some (k, st')) : CtrStep f st k st' := by
  unfold stateF at h
  split at h
  case h_2 => cases h
  dsimp only at h
  split at h
  · rename_i r hr
    split at h
    · split at h
      · cases h; exact ⟨rfl, by rw [hr]; exact List.suffix_cons _ _, List.prefix_refl _, Nat.le_refl _, .inr (.inl rfl), .inl, rfl⟩
      · cases h
    · rename_i w _ _ _
      generalize (if (w == Sh.ls && !hasLs (List.map some st.cur.params)) = true then st.cur.npw else st.cur.npw + w.width) = q at h
      by_cases hq : 2 ^ 20 ≤ q
      · rw [ite_eq_left hq] at h; cases h
      · rw [ite_eq_right hq] at h
        cases h
        refine ⟨rfl, by rw [hr]; exact List.suffix_cons _ _, List.prefix_append _ _, ?_, .inr (.inl rfl), .inl, rfl⟩
        simp only [List.length_append, List.length_singleton]; split <;> omega
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, List.suffix_refl _, List.prefix_refl _, Nat.le_refl _, .inr (.inr (.inl rfl)), .inl, rfl⟩

theorem ctr_step {f : Frame} {st st' : St} {k : List Frame} (hf : f.isCtr = true) (h : stepF f st = some (k, st')) : CtrStep f st k st' := by
  have sfx : ∀ {l : List Tok} (a : List Tok) {r : List Tok}, l = a ++ r → r <:+ l := fun a _ e => ⟨a, e.symm⟩
  cases f
  case stateTy => exact stateF_ctr h
  case afterColon =>
    simp only [stepF] at h
    split at h
    · rename_i r hr
      split at h
      · cases h
      · cases h; exact ⟨rfl, sfx [_] hr, List.prefix_refl _, Nat.le_refl _, .inl rfl, .inl, rfl⟩
    · have c := stateF_ctr (f := .afterColon) h
      have c2 := c.nni; have c3 := c.pre; have c1 := c.eq
      simp only [List.length_append, List.length_singleton] at c2
      refine ⟨c1, c.toks, (List.prefix_append _ _).trans c3, by omega, ?_, c.arm, c.name⟩
      rcases c.push with e | e | e | e | e | e | ⟨e, -⟩
      · exact .inl e
      · exact .inr (.inl e)
      · exact .inr (.inr (.inl e))
      · exact .inr (.inr (.inr (.inl e)))
      · exact .inr (.inr (.inr (.inr (.inl e))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl e)))))
      · exfalso
        unfold stateF at h; dsimp only at h
        (repeat' split at h) <;> cases h <;> cases e
    · cases h
  case armsStart =>
    simp only [stepF] at h
    split at h
    · cases h
    · obtain ⟨⟨r, hr, rfl⟩, p⟩ := startA_ctr h
      refine ⟨rfl, sfx [_] hr, List.prefix_refl _, Nat.le_refl _, ?_, .inl, rfl⟩
      rcases p with p | p
      · exact .inr (.inr (.inr (.inl p)))
      · exact .inr (.inr (.inr (.inr (.inl p))))
  case zeroDone =>
    simp only [stepF] at h
    split at h
    · split at h
      · obtain ⟨⟨r, hr, rfl⟩, p⟩ := startA_ctr h
        refine ⟨rfl, sfx [_] hr, List.prefix_refl _, Nat.le_refl _, ?_, fun _ => .inr rfl, rfl⟩
        rcases p with p | p
        · exact .inr (.inr (.inr (.inl p)))
        · exact .inr (.inr (.inr (.inr (.inl p))))
      · cases h
    · cases h
  case armBind stp b =>
    simp only [stepF] at h
    split at h
    case h_2 => cases h
    rename_i w x t r hw hr
    have hne : st.cur.params ≠ [] := by intro e; rw [e] at hw; simp at hw
    split at h
    · cases h
    · split at h
      · split at h
        · cases h; exact ⟨rfl, sfx [_, _] hr, List.prefix_refl _, Nat.le_refl _, .inr (.inr (.inr (.inl ⟨_, _, rfl⟩))), .inl, rfl⟩
        · cases h
      · obtain ⟨rfl, p⟩ := nextA_ctr h
        refine ⟨rfl, sfx [_, _] hr, List.prefix_refl _, Nat.le_refl _, ?_, .inl, rfl⟩
        rcases p with p | p | ⟨p, -⟩
        · exact .inr (.inr (.inr (.inr (.inl p))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl p)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨p, .inl hne⟩)))))
  case armCnt stp b =>
    cases stp <;> simp only [stepF] at h
    · split at h
      · rename_i t r hr
        obtain ⟨rfl, p⟩ := nextA_ctr h
        refine ⟨rfl, sfx [_, _] hr, List.prefix_refl _, Nat.le_refl _, ?_, .inl, rfl⟩
        rcases p with p | p | ⟨p, -, q⟩
        · exact .inr (.inr (.inr (.inr (.inl p))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl p)))))
        · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨p, .inr ⟨_, rfl, q⟩⟩)))))
      · cases h
    · split at h
      · rename_i nb t r hr
        split at h
        · cases h
        · obtain ⟨rfl, p⟩ := nextA_ctr h
          refine ⟨rfl, sfx [_, _, _, _] hr, List.prefix_refl _, Nat.le_refl _, ?_, .inl, rfl⟩
          rcases p with p | p | ⟨-, p, -⟩
          · exact .inr (.inr (.inr (.inr (.inl p))))
          · exact .inr (.inr (.inr (.inr (.inr (.inl p)))))
          · cases p
      · cases h
  all_goals cases hf

/-- task 45 puts the counter's argument first in the operands and changes nothing else -/
theorem mkCallN_step {c : Callee} {d : Nat} {st st' : St} {k : List Frame} (h : stepF (.mkCallN c d) st = some (k, st')) :
    k = [.argCheck c (st.vals.length - d), .mkCall c (st.vals.length - d)] ∧ st' = { st with vals := st'.vals } ∧ st'.vals.Perm st.vals := by
  simp only [stepF] at h
  split at h
  · cases h; exact ⟨rfl, rfl, .refl _⟩
  · split at h
    · split at h
      · cases h
        refine ⟨rfl, rfl, ?_⟩
        have e := ((List.reverse_perm _).trans ((ParSpec.fr_perm (place st c - 1) _).trans (List.reverse_perm (st.vals.take (st.vals.length - d))))).append_right (st.vals.drop (st.vals.length - d))
        rwa [List.take_append_drop] at e
      · cases h
    · cases h

end ParRun
