-- SPDX-License-Identifier: GPL-2.0-only
import Typed
/-! # At the prompt nothing that was written is still under way
A disk may keep what it was told to write in its own memory, until a flush. If the power is cut before, the sectors of these orders may be damaged (`Dark` in Cut.lean). Here: which orders are still under way (`Track`); `nothing_open`: at the prompt there are none, for each command ends with a flush, or this flush was not answered with 0, and then the user reads so. `typed_only`: so what stands under "The first point" in Typed.lean has no exception else. -/
namespace Sys
open Sandbox (Space Rights)
def phase (t : State) : Nat := n8 t.mem (CEL + 32)
/-- what the disk said last -/
def said (t : State) : Nat := n8 t.mem (CEL + 24)
/-- in the round from `s` to `t` disk `e` is told to put all on its medium, it says 0, and no order to write comes behind this -/
def Flushed (s t : State) (e : Nat) : Prop := ∃ (o : List UInt8) (r : Rec) (l : List Rec) (v w : State), (m s.next = o ++ enc r ++ l.flatMap enc) ∧ (Exec o s v) ∧ (r.1 = 14) ∧ (r.2.1.toNat % 4294967296 = e) ∧ (Exec (enc r) v w) ∧ (said w = 0) ∧ (Exec (l.flatMap enc) w t) ∧ (∀ q ∈ l, q.1 ≠ 6)
/-- the rounds from `b` on, and the orders to write that are still under way: a flush that was answered with 0 ends all that came before it -/
inductive Track (b : State) : (Nat → Nat → Prop) → State → Prop where
  | none : Track b (fun _ _ => False) b
  | more {F t u} : Track b F t → Round t u → Track b (fun e q => ((F e q) ∨ (Order t e q)) ∧ (¬ Flushed t u e)) u
theorem track_rounds {b t : State} {F : Nat → Nat → Prop} (h : Track b F t) : Rounds b t := by
  induction h with
  | none => exact .none _
  | more _ r ih => exact .more ih r
theorem start_phase {s : State} (b : Start s) : phase s = 0 := by
  have z := fun i h => b.1 i (.inl h)
  unfold phase n8; unfold CEL; rw [z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega), z _ (by omega)]; rfl
/-- once since the start the system has asked for a flush and the answer was not 0: `settled` in sys.lean says so to the user -/
def Refused (b t : State) : Prop := ∃ (w : State), (Rounds b w) ∧ (Rounds w t) ∧ (phase w = 19) ∧ (said w ≠ 0)
section
variable {s : State} {x o : List UInt8} {d : Nat}
theorem yes (o : List UInt8) (s : State) : After o s (fun _ => True) := fun _ _ => trivial
/-- a round leaves the number of the next one -/
theorem nxt_f {f a n : UInt64} (hn : n.toNat ≤ 4096) : After (nxt x f a n o) s (fun t => phase t = f.toNat) := by
  unfold nxt run
  refine after_rcd (after_rcd (after_rcd (after_rcd (yes o s) (R := fun t => phase t = f.toNat) fun t u _ g => ?_) (R := fun t => phase t = f.toNat) fun t u p g => ?_) (R := fun t => phase t = f.toNat) fun t u p g => ?_) fun t u p g => ?_
  · simp [Obey, cEL] at g; obtain ⟨_, _, _, g4⟩ := g; exact n8_poke (fun j hj => (g4 j hj).trans (value f j hj)) f.toNat_lt
  · simp [Obey, cEL] at g; obtain ⟨_, _, g3, _⟩ := g; unfold phase at *; rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1; omega)]; exact p
  · simp [Obey] at g; obtain ⟨_, _, g3, _⟩ := g; unfold phase at *; rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1; omega)]; exact p
  · simp [Obey] at g; unfold phase at *; rw [g.2.1]; exact p
/-- the output so far has a flush of disk `d`, no order behind it, and what the disk said to it still stands -/
def Sync (s : State) (d : Nat) (o : List UInt8) (t : State) : Prop := ∃ (o1 : List UInt8) (r : Rec) (l : List Rec) (v w : State), (o = o1 ++ enc r ++ l.flatMap enc) ∧ (Exec o1 s v) ∧ (r.1 = 14) ∧ (r.2.1.toNat % 4294967296 = d) ∧ (Exec (enc r) v w) ∧ (said t = said w) ∧ (Exec (l.flatMap enc) w t) ∧ (∀ q ∈ l, q.1 ≠ 6)
theorem asked_first {a b c : UInt64} (ha : a.toNat % 4294967296 = d) : After (rcd x 14 a b c o) s (Sync s d (rcd x 14 a b c o)) := by
  intro t h; rw [rcd_eq] at h ⊢; obtain ⟨v, h1, h2⟩ := exec_snoc h
  have one : Exec (enc (14, a, b, c)) v t := by have := Exec.snoc (Exec.nil v) (enc_length (14, a, b, c)) h2; rwa [List.nil_append] at this
  exact ⟨o, (14, a, b, c), [], v, t, by simp, h1, rfl, ha, one, rfl, .nil t, by simp⟩
theorem asked_more {k a b c : UInt64} (h : After o s (Sync s d o)) (hk : k ≠ 6) (g : ∀ (t u : State), Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) t u → said u = said t) : After (rcd x k a b c o) s (Sync s d (rcd x k a b c o)) := by
  intro u hu; rw [rcd_eq] at hu ⊢; obtain ⟨t, h1, h2⟩ := exec_snoc hu
  obtain ⟨o1, r, l, v, w, e, p1, p2, p3, p4, p5, p6, p7⟩ := h t h1
  refine ⟨o1, r, l ++ [(k, a, b, c)], v, w, by rw [e]; simp, p1, p2, p3, p4, ?_, ?_, ?_⟩
  · obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b c; rw [e1, e2, e3, e4] at h2; exact (g t u h2).trans p5
  · rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact .snoc p6 (enc_length _) h2
  · intro q hq; rcases List.mem_append.1 hq with q1 | q1
    · exact p7 q q1
    · rw [List.mem_singleton.1 q1]; exact hk
/-- what a round of a running command leads to: it goes on, or the disk was asked -/
def Goes (f : Nat) : Prop := f = 8 ∨ f = 10 ∨ f = 11 ∨ f = 12
def Ends (s : State) (d : Nat) (o : List UInt8) (t : State) : Prop := (Goes (phase t)) ∨ ((phase t = 19) ∧ (Sync s d o t))
theorem leave_e (hd : (g x 9).toNat % 4294967296 = d) : After (leave x o) s (Ends s d (leave x o)) := by
  intro t ht; refine Or.inr ⟨nxt_f (by decide) t ht, ?_⟩; revert t; show After _ _ _
  unfold leave nxt run cp ce pk
  refine asked_more (k := 3) (asked_more (k := 1) (asked_more (k := 1) (asked_more (k := 2) (asked_first hd) (by decide) fun t u g => ?_) (by decide) fun t u g => ?_) (by decide) fun t u g => ?_) (by decide) fun t u g => ?_
  · simp [Obey, cEL] at g; exact n8_same fun i h1 h2 => g.2.2.1 i (by unfold CEL at h2; omega)
  · simp [Obey, cEL] at g; exact n8_same fun i h1 h2 => g.2.2.1 i (by unfold CEL at h1; omega)
  · simp [Obey] at g; exact n8_same fun i h1 h2 => g.2.2 i (by unfold CEL at h1; omega)
  · simp [Obey] at g; unfold said; rw [g.2.1]
theorem quit_e {k : UInt64} (hd : (g x 9).toNat % 4294967296 = d) : After (quit x k o) s (Ends s d (quit x k o)) := by unfold quit; exact leave_e hd
theorem nxt_e {f a n : UInt64} (hf : Goes f.toNat) (hn : n.toNat ≤ 4096) : After (nxt x f a n o) s (Ends s d (nxt x f a n o)) := fun t ht => Or.inl (by rw [nxt_f hn t ht]; exact hf)
theorem go_e {i : UInt64} : After (go x i o) s (Ends s d (go x i o)) := by unfold go; exact nxt_e (by unfold Goes; decide) (by decide)
theorem answer_e {r : UInt64} : After (answer x r o) s (Ends s d (answer x r o)) := by unfold answer; exact go_e
theorem told_e : After (told x o) s (Ends s d (told x o)) := by unfold told; exact go_e
theorem halt_e : After (halt x o) s (Ends s d (halt x o)) := halt_a (yes o s)
theorem over_e {r : UInt64} (hd : (g x 9).toNat % 4294967296 = d) : After (over x r o) s (Ends s d (over x r o)) := by
  unfold over; dsimp only; split
  · exact leave_e hd
  · exact go_e
theorem waits_e : After (waits x o) s (Ends s d (waits x o)) := by
  unfold waits hand; dsimp only
  repeat' (first | with_reducible exact go_e | with_reducible exact answer_e | with_reducible exact nxt_e (by unfold Goes; decide) (by decide) | split)
theorem asks_e (hd : (g x 9).toNat % 4294967296 = d) : After (asks x o) s (Ends s d (asks x o)) := by
  unfold asks; dsimp only
  repeat' (first | with_reducible exact over_e hd | with_reducible exact told_e | with_reducible exact answer_e | with_reducible exact nxt_e (by unfold Goes; decide) (by decide) | split)
theorem left_e (hd : (g x 9).toNat % 4294967296 = d) : After (left x o) s (Ends s d (left x o)) := by
  unfold left; dsimp only; split
  · exact halt_e
  split
  · exact go_e
  split
  · exact over_e hd
  split
  · exact quit_e hd
  split
  · exact nxt_e (by unfold Goes; decide) (by decide)
  split
  · exact nxt_e (by unfold Goes; decide) (by decide)
  · exact asks_e hd
theorem child_e : After (child x o) s (Ends s d (child x o)) := by
  delta child; extract_lets i c n p q; split
  · unfold begin'; exact go_e
  · exact answer_e
theorem resume_e (hd : (g x 9).toNat % 4294967296 = d) : After (resume x o) s (Ends s d (resume x o)) := by
  unfold resume; split
  · exact quit_e hd
  · exact go_e
theorem run_e (f : Goes (g s.next 4).toNat) (hd : (g s.next 9).toNat % 4294967296 = d) : After (m s.next) s (Ends s d (m s.next)) := by
  rcases f with f | f | f | f
  · rw [m_8 f]; exact left_e hd
  · rw [m_10 f]; exact child_e
  · rw [m_11 f]; exact resume_e hd
  · rw [m_12 f]; split
    · exact quit_e hd
    split
    · exact waits_e
    · exact asks_e hd
/-- a command that ends: the disk said something else than 0, or all is on it -/
theorem flushed_or {t : State} (h : Sync s d (m s.next) t) : (said t ≠ 0) ∨ (Flushed s t d) := by
  obtain ⟨o, r, l, v, w, e, p1, p2, p3, p4, p5, p6, p7⟩ := h
  by_cases z : said t = 0
  · exact Or.inr ⟨o, r, l, v, w, e, p1, p2, p3, p4, p5.symm.trans z, p6, p7⟩
  · exact Or.inl z
end
/-- where the orders that are under way stand, once a disk is ours -/
structure Open (b : State) (d : Nat) (F : Nat → Nat → Prop) (t : State) : Prop where
  good : ∃ (L : Rights), Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d t
  ours : ∀ (e q : Nat), F e q → e = d % 4294967296
  how : (Refused b t) ∨ (Goes (phase t)) ∨ ((phase t = 19) ∧ (said t ≠ 0)) ∨ (∀ (e q : Nat), ¬ F e q)
theorem open_next {b t u : State} {d : Nat} {F : Nat → Nat → Prop} (B : Start b) (rb : Rounds b t) (h : Open b d F t) (r : Round t u) : Open b d (fun e q => ((F e q) ∨ (Order t e q)) ∧ (¬ Flushed t u e)) u := by
  obtain ⟨⟨L, G⟩, k, w⟩ := h
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
  have k' : ∀ (e q : Nat), ((F e q) ∨ (Order t e q)) → e = d % 4294967296 := fun e q h => h.elim (k e q) fun o => (order_may G o).1
  refine ⟨⟨L, run_stage hE G u r⟩, fun e q h => k' e q h.1, ?_⟩
  have none : ¬ Goes (phase t) → ∀ (e q : Nat), ¬ Order t e q := fun n e q o => n (by have := order_asks G o; unfold Goes phase; omega)
  rcases w with w | w | w | w
  · obtain ⟨v, a1, a2, a3⟩ := w; exact Or.inl ⟨v, a1, .more a2 r, a3⟩
  · have c4 : (g t.next 4).toNat = phase t := cell G 4 (by decide)
    have c9 : (g t.next 9).toNat % 4294967296 = d % 4294967296 := by rw [(cell G 9 (by decide)).trans G.inv.ours]
    rcases run_e (by rw [c4]; exact w) c9 u r with q | ⟨q1, q2⟩
    · exact Or.inr (Or.inl q)
    · rcases flushed_or q2 with z | z
      · exact Or.inr (Or.inr (Or.inl ⟨q1, z⟩))
      · refine Or.inr (Or.inr (Or.inr fun e q h => h.2 ?_)); rw [k' e q h.1]; exact z
  · exact Or.inl ⟨t, rb, .more (.none t) r, w.1, w.2⟩
  · by_cases q : Goes (phase t)
    · have c4 : (g t.next 4).toNat = phase t := cell G 4 (by decide)
      have c9 : (g t.next 9).toNat % 4294967296 = d % 4294967296 := by rw [(cell G 9 (by decide)).trans G.inv.ours]
      rcases run_e (by rw [c4]; exact q) c9 u r with q | ⟨q1, q2⟩
      · exact Or.inr (Or.inl q)
      · rcases flushed_or q2 with z | z
        · exact Or.inr (Or.inr (Or.inl ⟨q1, z⟩))
        · refine Or.inr (Or.inr (Or.inr fun e q h => h.2 ?_)); rw [k' e q h.1]; exact z
    · exact Or.inr (Or.inr (Or.inr fun e a h => h.1.elim (w e a) (none q e a)))
/-- from the start on -/
theorem open_always {b t : State} {F : Nat → Nat → Prop} (B : Start b) (h : Track b F t) : (∃ (d : Nat), Open b d F t) ∨ (∀ (e q : Nat), ¬ F e q) := by
  induction h with
  | none => exact Or.inr fun _ _ h => h
  | @more F t u T r ih =>
    have rb := track_rounds T
    have up : (∃ (d : Nat), Open b d F t) ∨ ((∀ (e q : Nat), ¬ F e q) ∧ (∀ (e q : Nat), ¬ Order t e q)) := by
      rcases ih with ih | ih
      · exact Or.inl ih
      · cases always rb B with
        | begins G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | first d G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | tables d i _ G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | gates d G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | search d G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | mark d G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | limits d G => exact Or.inr ⟨ih, fun e q o => absurd (order_may G o).2 (no_may q)⟩
        | runs d L G => exact Or.inl ⟨d, ⟨L, G⟩, fun e q f => absurd f (ih e q), Or.inr (Or.inr (Or.inr ih))⟩
    rcases up with ⟨d, o⟩ | ⟨a, c⟩
    · exact Or.inl ⟨d, open_next B rb o r⟩
    · exact Or.inr fun e q h => h.1.elim (a e q) (c e q)
/-- **When no command runs, no order to write is under way**, or a flush was refused once since the start -/
theorem nothing_open {b t : State} {F : Nat → Nat → Prop} (B : Start b) (h : Track b F t) (f : ¬ running (phase t)) : (Refused b t) ∨ (∀ (e q : Nat), ¬ F e q) := by
  rcases open_always B h with ⟨d, o⟩ | o
  · rcases o.how with w | w | w | w
    · exact Or.inl w
    · exact absurd (by unfold running; unfold Goes at w; omega) f
    · exact absurd (by unfold running; omega) f
    · exact Or.inr w
  · exact Or.inr o
/-- **The first point, for the rights that were typed, without an exception.** From the moment at which the typed rights are given (`s`, state 17), up to the next prompt (`t`), and also if the power is cut in the round after it (`u`): a block has changed only if it is one of our disk and the typed rights allow to write it; or a flush was refused before, and the user has read it (`settled` in sys.lean; on a disk in the old IDE mode it says nothing, for nothing is written there). `F`: the orders that are under way at `s`. -/
theorem typed_only {b s t u : State} {F : Nat → Nat → Prop} (B : Start b) (h : Track b F s) (f : n8 s.mem (CEL + 32) = 17) (c : Through s t) (p : Dark b.mem (fun e q => (F e q) ∨ (Since s e q)) t u) (e q : Nat) : (u.disk e q = s.disk e q) ∨ ((Ours (b.disk e 0)) ∧ (Sandbox.may (typed s.next).write q)) ∨ (Refused b s) := by
  rcases nothing_open B h (by unfold running phase; omega) with w | w
  · exact Or.inr (Or.inr w)
  · rcases typed_writes B (track_rounds h) f c p e q with k | k | ⟨a, k, _⟩
    · exact Or.inl k
    · exact Or.inr (Or.inl k)
    · exact absurd k (w e a)
end Sys
