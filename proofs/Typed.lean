-- SPDX-License-Identifier: GPL-2.0-only
import Blind
import Cut
/-! # The first point, for the rights that were typed
`typed_writes`: from the moment on at which the typed rights are given, up to the next prompt, also if the power is cut in between: only a block that these rights allow to write has changed; and what a power cut damages in physical sectors that were written before. -/
namespace Sys
open Sandbox (Space Rights)
section
variable {E : Mem → Prop} {L K : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s t u : State}
/-- in a round that is not one of a running command nothing is written -/
theorem part_quiet (G : Good E False L D d s) (f : n8 s.mem (CEL + 32) ≠ 8 ∧ n8 s.mem (CEL + 32) ≠ 12) (h : Part s t) (e q : Nat) : t.disk e q = s.disk e q := by
  obtain ⟨o, o', h1, h2, h3⟩ := h; obtain ⟨l, h4, hl⟩ := m_made s.next
  have p := first_records (h4.symm.trans h1) h2; rw [p] at h3
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  refine records_disk e q (fun w => ?_) _ _ _ rfl (fun r hr => hl r (List.mem_of_mem_take hr)) h3
  rcases w with w | w <;> rw [w] at c4
  · exact absurd c4.symm f.1
  · exact absurd c4.symm f.2
/-- while a command runs with the rights `K`, only blocks that `K` allows are written -/
theorem part_typed (R : Runs E L K D d s) (h : Part s t) (e q : Nat) (hq : e ≠ d % 4294967296 ∨ ¬ Sandbox.may K.write q) : t.disk e q = s.disk e q := by
  by_cases f : n8 s.mem (CEL + 32) = 8 ∨ n8 s.mem (CEL + 32) = 12
  · obtain ⟨o, o', h1, h2, h3⟩ := h; obtain ⟨l, h4, hl⟩ := m_made s.next
    have p := first_records (h4.symm.trans h1) h2; rw [p] at h3
    refine records_disk e q (fun _ => ?_) _ _ _ rfl (fun r hr => hl r (List.mem_of_mem_take hr)) h3
    rw [(cell R.1 9 (by decide)).trans R.1.inv.ours]
    obtain ⟨_, _, r⟩ := seen R (by unfold running; omega)
    exact hq.imp id fun n m => n (Sandbox.may_part _ _ _ (r (by omega) (by omega)).2.2.2 m)
  · exact part_quiet R.1 (by omega) h e q
end
/-- an order to write comes only in a round in which a process has asked -/
theorem order_asks {e q : Nat} (G : Good E False L D d s) (h : Order s e q) : n8 s.mem (CEL + 32) = 8 ∨ n8 s.mem (CEL + 32) = 12 := by
  obtain ⟨n, h1, h2, _, _⟩ := h; have w := (only_with_a_right s.next n h1 h2).1
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  rcases w with w | w <;> rw [w] at c4
  · exact Or.inl c4.symm
  · exact Or.inr c4.symm
/-- and while a command runs with the rights `K`, only for a block that `K` allows -/
theorem order_typed {e q : Nat} (R : Runs E L K D d s) (h : Order s e q) : (e = d % 4294967296) ∧ (Sandbox.may K.write q) := by
  have f := order_asks R.1 h; refine ⟨(order_may R.1 h).1, ?_⟩
  obtain ⟨n, h1, h2, h3, h4⟩ := h; obtain ⟨_, _, a, b, _⟩ := only_with_a_right s.next n h1 h2
  obtain ⟨_, _, r⟩ := seen R (by unfold running; omega)
  rw [← h4, a]; exact Sandbox.may_part _ _ _ (r (by omega) (by omega)).2.2.2 b
/-- rounds from `s` on, up to a prompt and not beyond it -/
inductive Through (s : State) : State → Prop where
  | none : Through s s
  | more {t u} : Through s t → n8 t.mem (CEL + 32) ≠ 3 → Round t u → Through s u
theorem round_part {s t : State} (h : Round s t) (l : (m s.next).length % 16 = 0) : Part s t := ⟨m s.next, [], by simp, l, h⟩
theorem m_length (x : List UInt8) : (m x).length % 16 = 0 := by obtain ⟨l, e, _⟩ := m_made x; rw [e, records_length]; omega
section
variable {E : Mem → Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s t u : State}
/-- where a command stands: its rights are typed; its file is being looked for; it runs, or the prompt is back -/
def Stands (E : Mem → Prop) (L K : Rights) (D : Nat → Nat → List UInt8) (d : Nat) (s t : State) : Prop := (t = s) ∨ ((Good E False L D d t) ∧ (Loads K t)) ∨ (Runs E L K D d t)
theorem stands (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (G : Good E False L D d s) (f : n8 s.mem (CEL + 32) = 17) (h : Through s t) :
    (Stands E L (typed s.next) D d s t) ∧ (∀ (e q : Nat), (e ≠ d % 4294967296 ∨ ¬ Sandbox.may (typed s.next).write q) → t.disk e q = s.disk e q) := by
  induction h with
  | none => exact ⟨Or.inl rfl, fun _ _ _ => rfl⟩
  | @more t u _ n r ih =>
    obtain ⟨st, k⟩ := ih; have p := round_part r (m_length _)
    rcases st with rfl | ⟨G1, l⟩ | R
    · exact ⟨Or.inr (Or.inl ⟨run_stage hE G u r, typed_rights G f u r⟩), fun e q _ => part_quiet G (by omega) p e q⟩
    · have l' := l.resolve_left n; have q9 := l'.1; unfold finding at q9
      refine ⟨?_, fun e q hq => (part_quiet G1 (by omega) p e q).trans (k e q hq)⟩
      by_cases f9 : n8 t.mem (CEL + 32) = 9
      · exact Or.inr (Or.inr (run_begins hE G1 f9 l u r))
      · exact Or.inr (Or.inl ⟨run_stage hE G1 u r, loading G1 (by omega) l u r⟩)
    · refine ⟨Or.inr (Or.inr ?_), fun e q hq => (part_typed R p e q hq).trans (k e q hq)⟩
      have e := R.2; unfold End at e; exact runs_on hE R (e.resolve_left fun h => n h.1).1 u r
end
/-- an order to write since `s`, before the next prompt -/
def Since (s : State) (e q : Nat) : Prop := ∃ (w : State), (Through s w) ∧ (Order w e q)
section
variable {M : Mem} {B T R : Nat} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s t : State} {E : Mem → Prop} {P : Mem → Prop} {x o : List UInt8}
theorem prompt_3 (h : After o s (I E L D d P)) : After (prompt x o) s (fun t => n8 t.mem (CEL + 32) = 3) := by
  unfold prompt; exact after_mono (nxt_p (Z := True) (r5_a (ce_ (say_a (any (clean_a h)))) (by st_)) (by decide) (by decide) (fun _ => rfl) (fun _ => trivial)) fun t h => h.2
/-- typed rights to write that are not whole physical sectors are refused -/
theorem typed_whole (G : Good (EL M D B T R d) False L D d s) (f : n8 s.mem (CEL + 32) = 17) : After (m s.next) s (fun t => (n8 t.mem (CEL + 32) = 3) ∨ (Whole (lowOf M d) (perOf M d) (typed s.next).write)) := by
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have c28 : (g s.next 26).toNat = lowOf M d := (cell G 26 (by decide)).trans G.inv.more.2.1
  have c29 : (g s.next 27).toNat = perOf M d := (cell G 27 (by decide)).trans G.inv.more.2.2.1
  have a : After [] s (I (EL M D B T R d) L D d Any) := after_nil ⟨G.inv, trivial⟩
  rw [m_17 (c4.trans f)]; unfold grant; split; split
  · rename_i e k; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at e; have n := UInt64.le_iff_toNat_le.1 e.1.1.2; simp only [UInt64.reduceToNat] at n
    have w := whole_of 9 _ _ _ _ _ (by omega) (beq_iff_eq.1 k); rw [c28, c29] at w; exact fun _ _ => Or.inr w
  · exact after_mono (prompt_3 (say_a a)) fun _ h => Or.inl h
  · unfold bad; exact after_mono (prompt_3 (say_a a)) fun _ h => Or.inl h
/-- so no order comes before the next prompt, or they are whole -/
theorem through_whole (hE : ∀ (m : Mem), EL M D B T R d m → ∀ (j : Nat), j < 4 → Right m j) (G : Good (EL M D B T R d) False L D d s) (f : n8 s.mem (CEL + 32) = 17) (h : Through s t) : (t = s) ∨ (n8 t.mem (CEL + 32) = 3) ∨ (Whole (lowOf M d) (perOf M d) (typed s.next).write) := by
  induction h with
  | none => exact Or.inl rfl
  | @more t u _ n r ih =>
    rcases ih with rfl | k | k
    · exact Or.inr (typed_whole G f u r)
    · exact absurd k n
    · exact Or.inr (Or.inr k)
/-- orders since the typed rights were given are for blocks that these rights allow, and these are whole physical sectors -/
theorem since_typed (hE : ∀ (m : Mem), EL M D B T R d m → ∀ (j : Nat), j < 4 → Right m j) (G : Good (EL M D B T R d) False L D d s) (f : n8 s.mem (CEL + 32) = 17) {e q : Nat} (h : Since s e q) : (e = d % 4294967296) ∧ (Sandbox.may (typed s.next).write q) ∧ (Whole (lowOf M d) (perOf M d) (typed s.next).write) := by
  obtain ⟨w, r, o⟩ := h; obtain ⟨st, _⟩ := stands hE G f r; have wh := through_whole hE G f r
  rcases st with rfl | ⟨G1, l⟩ | R
  · have := order_asks G o; omega
  · have := order_asks G1 o; rcases l with l | ⟨l, _⟩ <;> unfold finding at * <;> omega
  · have a := order_asks R.1 o; obtain ⟨o1, o2⟩ := order_typed R o
    refine ⟨o1, o2, ?_⟩; rcases wh with rfl | k | k
    · omega
    · omega
    · exact k
end
/-- **The first point.** The machine has started (`b`) and has come to the moment at which the typed rights are given (`s`, state 17; `typed s.next` are these rights). Then: whatever rounds come up to the next prompt (`t`), and whatever part of one more is done when the power is cut (`u`): a block has changed only if it is one of our disk and the typed rights allow to write it; or the power cut has damaged it, because it lies in the physical sector of a block that was ordered before `s` (`F`), by an earlier command that did not flush. -/
theorem typed_writes {b s t u : State} (B : Start b) (h : Rounds b s) (f : n8 s.mem (CEL + 32) = 17) (c : Through s t) {F : Nat → Nat → Prop} (p : Dark b.mem (fun e q => (F e q) ∨ (Since s e q)) t u) (e q : Nat) : (u.disk e q = s.disk e q) ∨ ((Ours (b.disk e 0)) ∧ (Sandbox.may (typed s.next).write q)) ∨ (∃ (a : Nat), (F e a) ∧ (Near (lowOf b.mem e) (perOf b.mem e) a q)) := by
  obtain ⟨v, p, dk⟩ := p
  cases always h B with
  | begins G f' => omega
  | first d G f' => omega
  | tables d i _ G f' => omega
  | gates d G f' => omega
  | search d G f' => omega
  | mark d G f' => omega
  | limits d G f' => omega
  | runs d L G ow l w W q6 =>
    have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
    obtain ⟨st, k⟩ := stands hE G f c
    rcases dk e q with dk | ⟨a, a1 | a1, a2⟩
    · rw [dk]; by_cases q2 : e = d % 4294967296 ∧ Sandbox.may (typed s.next).write q
      · obtain ⟨rfl, q2⟩ := q2; exact Or.inr (Or.inl ⟨ow, q2⟩)
      · have hq : e ≠ d % 4294967296 ∨ ¬ Sandbox.may (typed s.next).write q := by by_cases x : e = d % 4294967296; exact Or.inr fun y => q2 ⟨x, y⟩; exact Or.inl x
        refine Or.inl (Eq.trans ?_ (k e q hq))
        rcases st with rfl | ⟨G1, l'⟩ | R
        · exact part_quiet G (by omega) p e q
        · refine part_quiet G1 ?_ p e q; rcases l' with l' | ⟨l', _⟩ <;> unfold finding at * <;> omega
        · exact part_typed R p e q hq
    · exact Or.inr (Or.inr ⟨a, a1, a2⟩)
    · obtain ⟨s1, s2, s3⟩ := since_typed hE G f a1; have ed : e = d := by omega
      subst ed; rw [← s1] at ow; exact Or.inr (Or.inl ⟨ow, near_may s3 s2 a2⟩)
end Sys
