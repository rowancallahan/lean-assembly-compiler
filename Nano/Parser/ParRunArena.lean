/- Nano/Parser/ParRunArena: arena facts the validation of task 60 needs (parser lead), pure.
* `kids_lt_arena` : under `ArenaInv`, every arena node has fewer kids than the arena has nodes;
* `CallInv` : every CALL node in the arena targets a FINISHED def (`a < |defs|`), an invariant of every reachable state (with B's `WF`). -/
import Nano.Parser.ParTreeOK
import Nano.Parser.ParRunWFPres
set_option backward.isDefEq.respectTransparency false
namespace ParRun
open ParSpec

mutual
theorem nodes_len_pos : ∀ n : RN, 0 < (nodes n).length
  | .mk .. => by simp [nodes]
theorem nodesL_len_ge : ∀ ks : List RN, ks.length ≤ (nodesL ks).length
  | [] => by simp [nodesL]
  | k :: r => by
    have := nodes_len_pos k; have := nodesL_len_ge r
    simp [nodesL]; omega
end

theorem kids_lt_nodes (n : RN) : n.kids.length < (nodes n).length := by
  cases n with
  | mk t a b s p ks => have := nodesL_len_ge ks; simp [nodes, RN.kids]; omega

mutual
/-- a subtree has at most as many nodes as the tree -/
theorem nodes_sub : ∀ (v : RN) (m : RN), m ∈ nodes v → (nodes m).length ≤ (nodes v).length
  | .mk t a b s p ks, m, hm => by
    simp only [nodes, List.mem_append, List.mem_singleton] at hm ⊢
    rcases hm with hm | rfl
    · have := nodesL_sub ks m hm; simp; omega
    · simp [nodes]
theorem nodesL_sub : ∀ (ks : List RN) (m : RN), m ∈ nodesL ks → (nodes m).length ≤ (nodesL ks).length
  | [], m, hm => by simp [nodesL] at hm
  | k :: r, m, hm => by
    simp only [nodesL, List.mem_append, List.length_append] at hm ⊢
    rcases hm with hm | hm
    · have := nodes_sub k m hm; omega
    · have := nodesL_sub r m hm; omega
end

theorem kids_lt_arena {st : St} (hA : ArenaInv st) {m : RN} (hm : m ∈ st.arena) : m.kids.length < st.arena.length := by
  rw [hA.length_eq]
  replace hm := hA.mem_iff.mp hm
  rw [← nodesL_eq] at hm ⊢
  have := nodesL_sub _ m hm
  have := kids_lt_nodes m
  omega

/-- G5: CALL nodes target finished defs, or (a non-tail self-call) the current def: `a ≤ |defs|` (once the def is closed the
current row is in `defs`, so the bound is strict again) -/
def CallInv (st : St) : Prop := ∀ m ∈ st.arena, m.tag = 8 → m.a ≤ st.defs.length

theorem callInv_mkNode {st st' : St} {t a b : Nat} {sh : Option Sh} {p : Bool} {n : Nat}
    (h : mkNode st t a b sh p n = some st') (ht : t = 8 → a ≤ st.defs.length) (hi : CallInv st) : CallInv st' := by
  unfold mkNode at h; split at h
  · cases h
    intro m hm h8
    rcases List.mem_append.mp hm with hm | hm
    · exact hi m hm h8
    · rw [List.mem_singleton.mp hm] at h8 ⊢; exact ht h8
  · cases h

theorem callInv_leaf {st : St} {t a b : Nat} {s : Option Sh} (ht : t ≠ 8) (hi : CallInv st) : CallInv (leaf st t a b s) := by
  intro m hm h8
  rcases List.mem_append.mp hm with hm | hm
  · exact hi m hm h8
  · rw [List.mem_singleton.mp hm] at h8; exact absurd h8 ht

theorem callInv_mono {st st' : St} (ha : st'.arena = st.arena) (hd : st.defs.length ≤ st'.defs.length) (hi : CallInv st) :
    CallInv st' := fun m hm h8 => by rw [ha] at hm; have := hi m hm h8; omega

/-- `CallInv` is preserved by every handler of a WF configuration -/
theorem stepF_callInv {f : Frame} {r k : List Frame} {st st' : St} (hw : WF (f :: r) st) (h : stepF f st = some (k, st'))
    (hi : CallInv st) : CallInv st' := by
  obtain ⟨g1, hg⟩ := wf_pre hw
  cases f
  case mkCall c n =>
    cases c with
    | pr p =>
      simp only [stepF] at h
      split at h
      · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
        exact bltNode_ind h2 (fun _ t _ _ _ _ _ ht hn => callInv_mkNode hn (fun e => by subst e; simp at ht)) hi
      split at h
      · split at h
        · cases h
        obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
        exact callInv_mkNode h2 (fun e => absurd e (by decide)) hi
      split at h
      · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
        exact markNode_ind h2 (fun _ t _ _ _ _ _ ht hn => callInv_mkNode hn (fun e => by subst e; simp at ht)) hi
      · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
        exact callInv_mkNode h2 (fun e => absurd e (by decide)) hi
    | df j =>
      simp only [effF, Ctx.callTgtM, St.ctx, rows] at hg
      split at hg
      · rename_i hc
        have hj : j ≤ st.defs.length := by simp at hc; omega
        simp only [stepF] at h
        split at h
        · obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
          exact callInv_mkNode h2 (fun _ => hj) hi
        · cases h
      · cases hg
  case mkBin op =>
    simp only [stepF] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
         first
         | exact callInv_mkNode h2 (fun e => absurd e (by decide)) hi
         | exact byteNode_ind h2 (fun _ t _ _ _ _ _ ht hn => callInv_mkNode hn (fun e => by subst e; simp at ht)) hi
         | exact natNode_ind h2 (fun _ t _ _ _ _ _ ht hn => callInv_mkNode hn (fun e => by subst e; simp at ht)) hi)
  case argName =>
    simp only [stepF] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; exact callInv_leaf (by decide) hi)
      | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
         exact callInv_mkNode h2 (fun _ => by have := findD_lt ‹findD _ _ = some _›; simp only; omega) hi)
  case mkCont f n =>
    simp only [effF, St.ctx, rows] at hg
    have hf : f ≤ st.defs.length := by
      split at hg
      · rename_i hc; simp at hc; omega
      · cases hg
    simp only [stepF] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
         first
         | (obtain ⟨s1, h1, h2'⟩ := Option.bind_eq_some_iff.mp h2
            exact callInv_mkNode h2' (fun e => by cases e) (callInv_mkNode h1 (fun e => by cases e) hi))
         | exact callInv_mkNode h2 (fun e => by cases e) hi)
      | (cases h; intro m hm h8
         simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
         rcases hm with hm | rfl | rfl
         · exact hi m hm h8
         · simp [RN.tag] at h8
         · simpa [RN.a] using hf)
  case afterColon => have c := ctr_step rfl h; exact callInv_mono (st := st) (by rw [c.eq]) (by rw [c.eq]; exact Nat.le_refl _) hi
  case stateTy => have c := ctr_step rfl h; exact callInv_mono (st := st) (by rw [c.eq]) (by rw [c.eq]; exact Nat.le_refl _) hi
  case armsStart => have c := ctr_step rfl h; exact callInv_mono (st := st) (by rw [c.eq]) (by rw [c.eq]; exact Nat.le_refl _) hi
  case zeroDone => have c := ctr_step rfl h; exact callInv_mono (st := st) (by rw [c.eq]) (by rw [c.eq]; exact Nat.le_refl _) hi
  case armBind => have c := ctr_step rfl h; exact callInv_mono (st := st) (by rw [c.eq]) (by rw [c.eq]; exact Nat.le_refl _) hi
  case armCnt => have c := ctr_step rfl h; exact callInv_mono (st := st) (by rw [c.eq]) (by rw [c.eq]; exact Nat.le_refl _) hi
  case mkCallN => obtain ⟨-, est, -⟩ := mkCallN_step h; exact callInv_mono (st := st) (by rw [est]) (by rw [est]; exact Nat.le_refl _) hi
  all_goals simp only [stepF] at h
  all_goals (repeat' split at h)
  all_goals first
    | (cases h; done)
    | (cases h; exact hi)
    | (cases h; intro m hm; simp at hm; done)
    | (cases h; exact callInv_mono (st := st) rfl (by simp) hi)
    | (cases h; exact callInv_leaf (by decide) hi)
    | (obtain ⟨s2, h2, h3⟩ := Option.map_eq_some_iff.mp h; cases h3
       first
       | (unfold locOf at h2; cases h2
          intro m hm h8
          rcases List.mem_append.mp hm with hm | hm
          · exact hi m hm h8
          · rw [List.mem_singleton.mp hm] at h8; simp [RN.tag] at h8)
       | (unfold mkNode at h2; split at h2 <;> cases h2
          intro m hm h8
          rcases List.mem_append.mp hm with hm | hm
          · exact hi m hm h8
          · rw [List.mem_singleton.mp hm] at h8; simp [RN.tag] at h8)
       | (obtain ⟨s1, h1, h2'⟩ := Option.bind_eq_some_iff.mp h2
          first | (unfold mkNode at h1; split at h1 <;> cases h1) | cases h1
          all_goals (unfold mkNode at h2'; split at h2' <;> cases h2')
          all_goals (intro m hm h8
                     simp only [List.mem_append, List.mem_singleton, or_assoc] at hm
                     rcases hm with hm | hm
                     · exact hi m hm h8
                     · first
                       | (subst hm; simp [RN.tag] at h8; done)
                       | (rcases hm with hm | hm <;> (subst hm; simp [RN.tag] at h8)))))


end ParRun
