-- SPDX-License-Identifier: GPL-2.0-only
import Onward
import Asking
/-! # A process that has come back
`sys` stands in phase 8 behind a round in which a process went on. Here: which one (the cell 14), and that the numbers at its place are still those that came out of ring 3: after record 9 the round touches no context any more. `N`: what is known of each record; for the machine: of record 9 its step into ring 3, of record 4 that the disk is there (`Known`, March.lean). And so our disk, in cell 9, is one that is there: `settled_on`. -/
set_option autoImplicit false
namespace Sys.Sprung
open Sys
open Sandbox (Space Rights)
/-- an output: it ends in another phase than 8; or the machine stops; or process `i` goes on, whose number then stands in cell 14 -/
def Form (s : State) (x out : List UInt8) : Prop := (∃ (f a n : UInt64) (o : List UInt8), (f ≠ 8) ∧ (n.toNat ≤ 16777216) ∧ (out = nxt x f a n o)) ∨ (∃ (o : List UInt8), out = halt x o) ∨
  (∃ (i : UInt64) (o : List UInt8), (i.toNat ≤ 3) ∧ (out = go x i o) ∧ (After o s fun t => who i t.mem))
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8} {P : Mem → Prop}
theorem nxt_o {f a n : UInt64} (h : f ≠ 8) (hn : n.toNat ≤ 16777216) : Form s x (nxt x f a n o) := .inl ⟨f, a, n, o, h, hn, rfl⟩
theorem halt_f : Form s x (halt x o) := .inr (.inl ⟨o, rfl⟩)
theorem go_f {i : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d (who i))) : Form s x (go x i o) := .inr (.inr ⟨i, o, hi, rfl, fun t g => (h t g).2⟩)
theorem prompt_f : Form s x (prompt x o) := by delta prompt; exact nxt_o (by decide) (by decide)
theorem bad_f {k : UInt64} : Form s x (bad x k o) := prompt_f
theorem leave_f : Form s x (leave x o) := nxt_o (by decide) (by decide)
theorem quit_f {k : UInt64} : Form s x (quit x k o) := leave_f
theorem ask_f {n : UInt64} : Form s x (ask x n o) := nxt_o (by decide) (by decide)
theorem tables_f {i : UInt64} : Form s x (tables x i o) := nxt_o (by decide) (by decide)
syntax "lastly" : tactic
macro_rules | `(tactic| lastly) => `(tactic| repeat' (first | with_reducible exact halt_f | with_reducible exact prompt_f | with_reducible exact bad_f | with_reducible exact leave_f | with_reducible exact quit_f | with_reducible exact ask_f | with_reducible exact tables_f | with_reducible exact nxt_o (by decide) (by decide) | split))
theorem line_f : Form s x (line x o) := by unfold line; lastly
theorem name_f {p : UInt64} : Form s x (name x p o) := by unfold name; dsimp only; lastly
theorem rights_f (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), Form s x (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o; exact bad_f
  | succ n ih => intro p r w o; unfold rights; dsimp only; repeat' split
                 all_goals first | with_reducible exact ih _ _ _ _ | with_reducible exact name_f | lastly
theorem again_f : Form s x (again x o) := by unfold again front; split; exact rights_f _ _ _ _ _; exact halt_f
theorem fat_f (h : (g x 1).toNat ≤ 16777216) : Form s x (fat x o) := by
  unfold fat; dsimp only; repeat' split
  all_goals first | with_reducible exact nxt_o (by decide) h | lastly
theorem more_f : Form s x (more x o) := by unfold more; dsimp only; lastly
theorem made_f : Form s x (made x o) := by unfold made; dsimp only; lastly
theorem gates_f : Form s x (gates x o) := by unfold gates; lastly
theorem disk_f {i : UInt64} : Form s x (disk x i o) := by unfold disk; lastly
theorem dev_f : Form s x (dev x o) := by
  unfold dev; split
  · lastly
  · exact disk_f
theorem mark_f : Form s x (mark x o) := by
  unfold mark; dsimp only; split
  · lastly
  · exact disk_f
theorem limits_f : Form s x (limits x o) := by unfold limits; extract_lets l z; lastly
theorem grant_f : Form s x (grant x o) := by unfold grant; lastly
theorem settled_f : Form s x (settled x o) := by unfold settled; lastly
theorem key_f : Form s x (key x o) := by unfold key; dsimp only; lastly
/-! The same proofs as in Unwritten.lean, for the outputs in which a process may go on -/
theorem begin_f {i n : UInt64} (hi : i.toNat ≤ 3) (h : After o s (I E L D d Any)) : Form s x (begin' x i n o) := by
  unfold begin'; refine go_f (E := E) (L := L) (D := D) (d := d) hi (who_a (P := Any) hi ?_)
  refine reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) (reg_a' hi (by decide) ?_)))))))
  have h1 : After (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o)) s (I E L D d Any) := cp_ (cp_ h)
  have h2 : After (zer x (pRC x i) 1024 (cp x (pRC x i + 1024) (mEM x i + 0x1FF100) 272 (cp x (eND x) (mEM x i + 0x1FF000) 64 o))) s (I E L D d Any) := zer_ h1
  exact pk_ h2
theorem program_f (h : After o s (I E L D d P)) : Form s x (program x o) := by
  unfold program; split
  · exact halt_f
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; obtain ⟨q1, q2⟩ := q
    exact begin_f (by decide) (ce_ (ce_ (cp_ (file_a _ _ _ _ _ _ _ (by num_) (by num_) (zer_ (early_a h))))))
theorem answer_f {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : Form s x (answer x r o) := by unfold answer; exact go_f h14 (reg_a h14 (by decide) h)
theorem told_f (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : Form s x (told x o) := by unfold told; exact go_f h14 (cp_ h)
theorem over_f {r : UInt64} (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : Form s x (over x r o) := by
  unfold over; dsimp only; split
  · split
    · exact leave_f
    · exact leave_f
  · rename_i q; have q' : (g x 14).toNat ≠ 0 := fun e => q (by rw [beq_iff_eq]; exact UInt64.toNat_inj.1 e)
    have hi : (g x 14 - 1).toNat ≤ 3 := by num_
    exact go_f hi (who_a hi (reg_a' hi (by decide) (reg_a' hi (by decide) (any h))))
theorem waits_f (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : Form s x (waits x o) := by
  unfold waits; dsimp only; split
  · exact answer_f h14 h
  split
  · exact answer_f h14 h
  split
  · exact go_f h14 (gives_w (out_w h) h14)
  split
  · exact go_f h14 (gives_w h h14)
  split
  · exact answer_f h14 (ce_ h)
  · exact nxt_o (by decide) (by decide)
theorem asks_f (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I E L D d (who (g x 14)))) : Form s x (asks x o) := by
  unfold asks; dsimp only; split
  · exact over_f h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, bne_iff_ne] at c; have p := spot_in h14 c.1; simp only [UInt64.reduceToNat] at p
      exact told_f h14 (cp_a (fetch_a h (by st_) (by st_)) (by unfold Clear; simp only [UInt64.reduceToNat, Nat.reduceMod]; omega) (still_who' (by omega)))
    · exact answer_f h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, beq_iff_eq] at c
      exact told_f h14 (store_a hd (Sandbox.may_part _ _ _ hr.2 (may_of 9 _ _ _ _ c.2)) (cp_ h) (by st_))
    · exact answer_f h14 h
  split
  · split
    · rename_i c; simp only [Bool.and_eq_true, decide_eq_true_eq] at c; exact answer_f h14 (raw_a (by simpa using UInt64.le_iff_toNat_le.1 c.2) h)
    · exact answer_f h14 h
  split
  · split
    · exact nxt_o (by decide) (by decide)
    · exact answer_f h14 h
  split
  · split
    · exact answer_f h14 h
    · exact told_f h14 (r14_a h (by st_))
  · exact answer_f h14 h
theorem left_f (h14 : (g x 14).toNat ≤ 3) (hd : (g x 9).toNat = d) (hr : (rights' x).within L) (h : After o s (I E L D d (who (g x 14)))) : Form s x (left x o) := by
  have q : After (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) s (I E L D d (who (g x 14))) := by
    split
    · exact ce_ (ce_ h)
    · exact h
  unfold left; dsimp only; split
  · exact halt_f
  split
  · exact go_f h14 h
  split
  · unfold say; exact over_f h14 (r8_a (run_ (pk_ (pk_ h))))
  split
  · exact quit_f
  split
  · exact nxt_o (by decide) (by decide)
  split
  · exact nxt_o (by decide) (by decide)
  · exact asks_f h14 hd hr q
theorem resume_f (h14 : (g x 14).toNat ≤ 3) (h : After o s (I E L D d (who (g x 14)))) : Form s x (resume x o) := by
  unfold resume; split
  · exact quit_f
  · exact go_f h14 (take_w h)
theorem child_f (h14 : (g x 14).toNat ≤ 3) (hn : ((l8 x 704).toNat ≤ 8) ∧ ((l8 x 712).toNat ≤ 8)) (hr : (rights' x).within L)
    (h : After o s (I E L D d (fun m => (who (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j))))) : Form s x (child x o) := by
  delta child; extract_lets i c n p q; split
  · rename_i e; simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at e; obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩, e8⟩, _⟩ := e
    have hi : i.toNat < 3 := UInt64.lt_iff_toNat_lt.1 e0; have n3 := UInt64.le_iff_toNat_le.1 e3; have n4 := UInt64.le_iff_toNat_le.1 e4; have n5 := UInt64.le_iff_toNat_le.1 e5; have n6 := UInt64.le_iff_toNat_le.1 e6
    simp only [UInt64.reduceToNat] at n3 n4 n5 n6
    have w1 := (part_iff 9 x 720 (l8 x 704) 1032 (l8 x 1016) (by omega) (by omega)).1 e7; have w2 := (part_iff 9 x 848 (l8 x 712) 1160 (l8 x 1024) (by omega) (by omega)).1 e8
    obtain ⟨t1, t2⟩ := table_look x 1016 1024 1032 1160 rfl rfl rfl (by decide) n5 n6
    have hw : (table (look x) 1016).within L := by have : (⟨spaces (l8 x 1016).toNat x 1032, spaces (l8 x 1024).toNat x 1160, false, false, false⟩ : Rights).within L := within_trans (b := rights' x) ⟨w1, w2⟩ hr; rw [t1] at this; exact this
    have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    have z : ∀ a n : Nat, 0x2000000 ≤ a → Still (fun m => (who (g x 14) m) ∧ (∀ j, j < 272 → m (PRC (g x 14).toNat + 1336 + j) = look x (1016 + j))) a n := by
      intro a n ha m m' hm ⟨p1, p2⟩; refine ⟨still_who' (Or.inr (by omega)) m m' hm p1, fun j hj => ?_⟩; rw [hm _ (Or.inl (by unfold PRC; omega))]; exact p2 j hj
    have m1 : (mEM x (i + 1)).toNat = 0x2000000 + (i.toNat + 1) * 0x4000000 := by unfold mEM; rw [UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    have m2 : (mEM x (i + 1) + 0x200000).toNat = 0x2200000 + (i.toNat + 1) * 0x4000000 := by rw [UInt64.toNat_add, m1]; simp only [UInt64.reduceToNat]; omega
    have a1 : (pRC x i + 1336).toNat % 4294967296 = PRC i.toNat + 1336 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
    have a2 : (pRC x (i + 1) + 1296).toNat % 4294967296 = PRC (i.toNat + 1) + 1296 := by unfold pRC PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    refine begin_f (E := E) (L := L) (D := D) (d := d) (by omega) (pk_a (row_a (i.toNat + 1) (by omega) ?_ (cp_a (cp_a (zer_a h ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_ (z _ _ ?_)) ?_) (by rw [a2]; unfold Clear PRC; omega) (still_any _ _))
    · unfold pRC ROW PRC; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, i1]; simp only [UInt64.reduceToNat]; omega
    · rw [m1]; simp only [UInt64.reduceToNat]; unfold Clear; omega
    · rw [m1]; omega
    · rw [m1]; unfold Clear; omega
    · rw [m1]; omega
    · rw [m2]; unfold Clear; omega
    · rw [m2]; omega
    · intro m hm; rw [a1]; obtain ⟨f1, f2⟩ := from_input hm.2 t2; exact ⟨f2, by rw [f1]; exact hw⟩
  · exact answer_f h14 (weak h fun _ q => q.1)
/-- each output of `sys` is one of the three -/
theorem forms (G : Good E Z L D d s) : Form s s.next (m s.next) := by
  have c14 : (g s.next 14).toNat = n8 s.mem (CEL + 112) := cell G 14 (by decide)
  have c4 : (g s.next 4).toNat = n8 s.mem (CEL + 32) := cell G 4 (by decide)
  have h14 : (g s.next 14).toNat ≤ 3 := by rw [c14]; exact G.inv.who
  have h1 : (g s.next 1).toNat ≤ 16777216 := by rw [cell G 1 (by decide)]; exact G.inv.long
  have h9 : (g s.next 9).toNat = d := by rw [cell G 9 (by decide)]; exact G.inv.ours
  have w : After [] s (I E L D d (who (g s.next 14))) := after_nil ⟨G.inv, c14.symm⟩
  have ph : ∀ f : UInt64, (g s.next 4 == f) = true → n8 s.mem (CEL + 32) = f.toNat := by intro f e; rw [← c4, beq_iff_eq.1 e]
  have row := row_of G h14
  have ite : ∀ {a b : List UInt8} {c : Prop} [Decidable c], (c → Form s s.next a) → (¬ c → Form s s.next b) → Form s s.next (if c then a else b) := fun h k => by split <;> rename_i e; exact h e; exact k e
  unfold m; dsimp only
  refine ite (fun e => left_f h14 h9 (row (.inl (ph _ e))).2 w) fun _ => ite (fun _ => resume_f h14 w) fun _ => ite (fun e => ite (fun _ => quit_f) fun _ => ite (fun _ => waits_f h14 w) fun _ => asks_f h14 h9 (row (.inr (.inl (ph _ e)))).2 (take_w w)) fun _ => ite (fun e => ?_) fun _ => ?_
  · have f := ph _ e; obtain ⟨n, r⟩ := row (Or.inr (Or.inr f)); refine (child_f h14 n r (after_nil ⟨G.inv, c14.symm, fun j hj => ?_⟩))
    have := G.shown (504 + j) (by unfold shows; rw [f]; simp; omega); rw [show 1016 + j = 512 + (504 + j) by omega, this, c14]; congr 1; unfold shows; rw [f]; simp; omega
  refine ite (fun _ => key_f) fun _ => ite (fun _ => line_f) fun _ => ite (fun _ => again_f) fun _ => ite (fun _ => fat_f h1) fun _ => ite (fun _ => more_f) fun _ => ite (fun _ => program_f w) fun _ => ?_
  exact ite (fun _ => nxt_o (by decide) (by decide)) fun _ => ite (fun _ => tables_f) fun _ => ite (fun _ => made_f) fun _ => ite (fun _ => gates_f) fun _ => ite (fun _ => dev_f) fun _ => ite (fun _ => mark_f) fun _ => ite (fun _ => disk_f) fun _ => ite (fun _ => limits_f) fun _ => ite (fun _ => grant_f) fun _ => ite (fun _ => settled_f) fun _ => halt_f
end
/-! ## The records, and what is known of record 9 -/
/-- records, one after the other (`Exec`), and `N` of each: its kind, its first number, the state before and after it -/
inductive Tale (N : Nat → Nat → State → State → Prop) : List UInt8 → State → State → Prop
  | nil (s : State) : Tale N [] s s
  | snoc {o c : List UInt8} {s t u : State} : Tale N o s t → c.length = 16 → Obey (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) t u → N (field c 0 3) (field c 0 0) t u → Tale N (o ++ c) s u
variable {N : Nat → Nat → State → State → Prop} {s t : State} {x o : List UInt8}
theorem Tale.exec (h : Tale N o s t) : Exec o s t := by
  induction h with
  | nil => exact .nil _
  | snoc _ a b _ ih => exact .snoc ih a b
theorem tale_rcd {k a b c : UInt64} (h : Tale N (rcd x k a b c o) s t) : ∃ (v : State), (Tale N o s v) ∧ (Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) v t) ∧ (N (k.toNat % 4294967296) (a.toNat % 4294967296) v t) := by
  rw [rcd_eq] at h; generalize e : o ++ enc (k, a, b, c) = w at h; cases h with
  | nil => have := congrArg List.length e; rw [List.length_append, enc_length] at this; simp at this
  | snoc h1 h2 h3 h4 =>
    obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [enc_length, h2]); subst e1; subst e2
    obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b c; rw [f1, f2, f3, f4] at h3; rw [f1, f2] at h4; exact ⟨_, h1, h3, h4⟩
/-- behind record 9 only the input and the cells change, and of these not 7, 8, 14 -/
theorem nxt_tale {f a n : UInt64} (hn : n.toNat ≤ 4096) (h : Tale N (nxt x f a n o) s t) : ∃ (u : State), (Tale N o s u) ∧ (Far u t) := by
  unfold nxt run cp ce pk at h
  obtain ⟨u1, h1, o1, _⟩ := tale_rcd h; obtain ⟨u2, h2, o2, _⟩ := tale_rcd h1; obtain ⟨u3, h3, o3, _⟩ := tale_rcd h2; obtain ⟨u4, h4, o4, _⟩ := tale_rcd h3
  simp [Obey, cEL] at o1 o2 o3 o4
  refine ⟨u4, h4, fun i a b => ?_, by rw [o1.1, o2.1, o3.1, o4.1]⟩
  rw [o1.2.1, o2.2.2.1 i (by omega), o3.2.2.1 i (by omega), o4.2.2.1 i (by unfold CEL at b; omega)]
/-- **process `i` has come back**: its number stands in cell 14, and its context is as record 9 has left it -/
def Sprung (N : Nat → Nat → State → State → Prop) (t : State) : Prop := ∃ (i : Nat) (v u : State), (i ≤ 3) ∧ (n8 t.mem (CEL + 112) = i) ∧ (N 9 (PRC i) v u) ∧ (n8 v.mem (CEL + 112) = i) ∧ (Quiet u t)
theorem phase_of {f a n : UInt64} (hn : n.toNat ≤ 16777216) : After (nxt x f a n o) s (fun t => phase t = f.toNat) := by
  unfold nxt run
  refine after_rcd (after_rcd (after_rcd (after_rcd (yes o s) (R := fun t => phase t = f.toNat) fun t u _ g => ?_) (R := fun t => phase t = f.toNat) fun t u p g => ?_) (R := fun t => phase t = f.toNat) fun t u p g => ?_) fun t u p g => ?_
  · simp [Obey, cEL] at g; obtain ⟨_, _, _, g4⟩ := g; exact n8_poke (fun j hj => (g4 j hj).trans (value f j hj)) f.toNat_lt
  · simp [Obey, cEL] at g; obtain ⟨_, _, g3, _⟩ := g; unfold phase at *; rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1; omega)]; exact p
  · simp [Obey] at g; obtain ⟨_, _, g3, _⟩ := g; unfold phase at *; rw [n8_same (m := t.mem) fun i h1 h2 => g3 i (by unfold CEL at h1; omega)]; exact p
  · simp [Obey] at g; unfold phase at *; rw [g.2.1]; exact p
/-- **a round after which `sys` stands in phase 8** is one in which a process went on. `hN`: record 9 leaves cell 14 alone -/
theorem sprung {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} (G : Good E Z L D d s) (hN : ∀ (i : Nat) (v u : State), i ≤ 3 → N 9 (PRC i) v u → n8 u.mem (CEL + 112) = n8 v.mem (CEL + 112))
    (h : Tale N (m s.next) s t) (f : phase t = 8) : Sprung N t := by
  rcases forms G with ⟨f', a, n, o, h1, h2, h3⟩ | ⟨o, h3⟩ | ⟨i, o, hi, h3, w⟩
  · rw [h3] at h; exact absurd (UInt64.toNat_inj.1 (show f'.toNat = (8 : UInt64).toNat from (phase_of h2 t h.exec).symm.trans f)) h1
  · rw [h3] at h; exact (halt_a (R := fun _ => False) (yes o s) t h.exec).elim
  · rw [h3] at h; unfold go at h; obtain ⟨u, h4, F⟩ := nxt_tale (by decide) h; obtain ⟨v, h5, _, h7⟩ := tale_rcd h4
    have e1 : (pRC s.next i).toNat % 4294967296 = PRC i.toNat := by num_
    have nv : N 9 _ v u := h7; rw [e1] at nv; have wv : n8 v.mem (CEL + 112) = i.toNat := w v h5.exec
    exact ⟨i.toNat, v, u, hi, (n8_same fun j a b => F.quiet.mem j (.inr (.inl ⟨a, b⟩))).trans ((hN _ _ _ hi nv).trans wv), nv, wv, F.quiet⟩
/-! ## Our disk -/
/-- from here on `sys` has settled on a disk: its number stands in cell 9 -/
def Settled (t : State) : Prop := phase t = 18 ∨ ¬ starting (phase t)
/-- an output of the start: another phase of it comes next; or the machine stops; or block 1 of the disk in cell 9 is read, and that disk is the one -/
def Form' (s : State) (d : Nat) (out : List UInt8) : Prop := (∃ (x : List UInt8) (f a n : UInt64) (o : List UInt8), (starting f.toNat) ∧ (f ≠ 18) ∧ (n.toNat ≤ 16777216) ∧ (out = nxt x f a n o)) ∨ (∃ (x o : List UInt8), out = halt x o) ∨
  ((d < 600) ∧ (∃ (x o : List UInt8) (a b c : UInt64), ((g x 9).toNat = d) ∧ (out = nxt x 18 (bLK x) 560 (cp x a (bLK x + 544) 16 (rcd x 4 (g x 9) b c o)))) ∧ (After out s fun t => n8 t.mem (CEL + 72) = d))
section
variable {E : Mem → Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {x o : List UInt8}
theorem nxt_g {f a n : UInt64} (h : starting f.toNat) (h' : f ≠ 18) (hn : n.toNat ≤ 16777216) : Form' s d (nxt x f a n o) := .inl ⟨x, f, a, n, o, h, h', hn, rfl⟩
theorem halt_g : Form' s d (halt x o) := .inr (.inl ⟨x, o, rfl⟩)
macro "nxt_" : term => `(nxt_g (by unfold starting; decide) (by decide) (by decide))
theorem disk_g {i : UInt64} (h9 : (g x 9).toNat = d) (a : After o s (I E L D d Any)) : Form' s d (disk x i o) := by
  unfold disk; split
  · exact nxt_
  split
  · exact halt_g
  · rename_i q
    have q6 : d < 600 := by rw [← h9]; exact Nat.lt_of_not_le fun l => q (UInt64.le_iff_toNat_le.2 l)
    refine .inr (.inr ⟨q6, ⟨x, _, _, _, _, h9, rfl⟩, ?_⟩)
    have k : After (cp x (iNF x + 64 + 48 * g x 9) (bLK x + 544) 16 (load x 1 (pk x (bLK x + 536) (g x 10 + 1 - g x 23) (pk x (bLK x + 528) (g x 23) (pk x (bLK x + 520) (g x 10 + 1) (pk x (bLK x + 512) 0 o)))))) s (I E L D d Any) := cp_ (r4_a (pk_ (pk_ (pk_ (pk_ a)))) (by st_))
    exact after_mono (nxt_a (Z := True) k high_any (by decide) (by decide) (fun _ _ _ _ _ => .inr ⟨rfl, show 0x1200028 ≤ BLK by decide, show BLK < 4294967296 by decide⟩) fun _ => trivial) fun t h => h.inv.ours
theorem dev_g (h9 : (g x 9).toNat = d) (a : After o s (I E L D d Any)) : Form' s d (dev x o) := by
  unfold dev; split
  · exact nxt_
  · exact disk_g h9 a
theorem mark_g (h9 : (g x 9).toNat = d) (a : After o s (I E L D d Any)) : Form' s d (mark x o) := by
  unfold mark; dsimp only; split
  · split
    · exact halt_g
    · exact nxt_
  · exact disk_g h9 a
theorem tables_g {i : UInt64} : Form' s d (tables x i o) := nxt_
theorem made_g : Form' s d (made x o) := by
  unfold made; dsimp only; split
  · exact halt_g
  split
  · exact tables_g
  · exact nxt_
theorem gates_g : Form' s d (gates x o) := by
  unfold gates; split
  · exact halt_g
  · exact nxt_
end
/-- **our disk is one that was there**: `P`: what record 4 says of a disk that it has read -/
theorem settled_on {P : Nat → Prop} {M : Mem} {B T R : Nat} {D : Nat → Nat → List UInt8} (hB' : B + 0x200000 < 18446744073709551616) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) (S : Stage M B T R D s)
    (hN : ∀ (a : Nat) (v u : State), N 4 a v u → P a) (old : Settled s → P (n8 s.mem (CEL + 72))) (h : Tale N (m s.next) s t) (f : Settled t) : P (n8 t.mem (CEL + 72)) := by
  have c4 : ∀ {E Z L d}, Good E Z L D d s → (g s.next 4).toNat = n8 s.mem (CEL + 32) := fun G => cell G 4 (by decide)
  have c9 : ∀ {E Z L d}, Good E Z L D d s → (g s.next 9).toNat = d := fun G => (cell G 9 (by decide)).trans G.inv.ours
  have a : ∀ {E Z L d}, Good E Z L D d s → After [] s (I E L D d Any) := fun G => after_nil ⟨G.inv, trivial⟩
  have use : ∀ {d : Nat}, Form' s d (m s.next) → P (n8 t.mem (CEL + 72)) := fun {d} F => by
    rcases F with ⟨x, f', a, n, o, h1, h2, h3, h4⟩ | ⟨x, o, h4⟩ | ⟨q, ⟨x, o, a, b, c, e9, h4⟩, w⟩
    · rw [h4] at h; have p := phase_of h3 t h.exec
      rcases f with f | f
      · exact absurd (UInt64.toNat_inj.1 (show f'.toNat = (18 : UInt64).toNat from p.symm.trans f)) h2
      · exact absurd (by rw [p]; exact h1) f
    · rw [h4] at h; exact (halt_a (R := fun _ => False) (yes o s) t h.exec).elim
    · rw [w t h.exec]; rw [h4] at h; obtain ⟨_, h5, _⟩ := nxt_tale (by decide) h; obtain ⟨_, h6, _⟩ := tale_rcd h5; obtain ⟨_, _, _, h7⟩ := tale_rcd h6
      have := hN _ _ _ h7; rw [e9, Nat.mod_eq_of_lt (by omega)] at this; exact this
  cases S with
  | begins G f0 => exact use (d := 0) (by rw [m_0 ((c4 G).trans f0)]; exact nxt_)
  | first d G f0 => exact use (d := d) (by rw [m_15 ((c4 G).trans f0)]; exact tables_g)
  | tables d i hi G f0 k => exact use (d := d) (by rw [m_1 ((c4 G).trans f0)]; exact made_g)
  | gates d G f0 k => exact use (d := d) (by rw [m_2 ((c4 G).trans f0)]; exact gates_g)
  | search d G f0 =>
    rcases f0 with f0 | f0
    · exact use (by rw [m_13 ((c4 G).trans f0)]; exact dev_g (c9 G) (a G))
    · exact use (by rw [m_16 ((c4 G).trans f0)]; exact disk_g (c9 G) (a G))
  | mark d G f0 hb => exact use (by rw [m_14 ((c4 G).trans f0)]; exact mark_g (c9 G) (a G))
  | limits d G f0 hd hb h5 h6 =>
    have e := h.exec; rw [m_18 ((c4 G).trans f0)] at e; rw [(limits_stage G f0 hd hb h5 h6 t e).2, ← G.inv.ours]; exact old (.inl f0)
  | runs d L G => rw [(run_stage (fun m h => right_of hB' hR hr m h.1) G t h.exec).inv.ours, ← G.inv.ours]; exact old (.inr G.early)
end Sys.Sprung
