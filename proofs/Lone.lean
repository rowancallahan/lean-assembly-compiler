-- SPDX-License-Identifier: GPL-2.0-only
import Neat
import Asking
/-! # At most one record 9 in a round
A round of `sys` lets a process run at most once, and behind that record there are only the four that call `sys` again. So a round that is cut off behind its record 9 can always be finished, and what `answers` says of whole rounds can be used at this moment, too (`round_on`). -/
set_option autoImplicit false
namespace Sys
/-- an output with no record 9, or with one, and behind it only what calls `sys` again -/
def One (x o : List UInt8) : Prop := (Shut False o) ∨ (∃ (o' : List UInt8) (i : UInt64), (More False o') ∧ (o = go x i o'))
section
variable {x o : List UInt8}
theorem go_lone {i : UInt64} (h : More False o) : One x (go x i o) := .inr ⟨o, i, h, rfl⟩
theorem shut_lone (h : Shut False o) : One x o := .inl h
theorem ite_lone {a b : List UInt8} {c : Prop} [Decidable c] (h : One x a) (k : One x b) : One x (if c then a else b) := by split; exact h; exact k
theorem begin_lone {i n : UInt64} (h : More False o) : One x (begin' x i n o) := by unfold begin'; refine go_lone ?_; neat
theorem program_lone (h : More False o) : One x (program x o) := by
  unfold program; split
  · exact .inl (halt_n h)
  · exact begin_lone (ce_n (ce_n (cp_n (file_n _ _ _ _ _ _ _ (zer_n (early_n h))))))
theorem answer_lone {r : UInt64} (h : More False o) : One x (answer x r o) := go_lone (reg_n h)
theorem told_lone (h : More False o) : One x (told x o) := go_lone (cp_n h)
theorem over_lone {s : UInt64} (h : More False o) : One x (over x s o) := by
  unfold over; dsimp only; split
  · refine shut_lone (leave_n ?_); split
    · exact h
    · exact say_n h
  · exact go_lone (ce_n (reg_n (reg_n h)))
theorem gives_lone {k : UInt64} (h : More False o) : One x (hand x k o) := go_lone (reg_n (reg_n (ce_n h)))
theorem waits_lone (h : More False o) : One x (waits x o) := by
  unfold waits; dsimp only; split
  · exact answer_lone h
  split
  · exact answer_lone h
  split
  · exact gives_lone (ce_n (ce_n (take_n h)))
  split
  · exact gives_lone h
  split
  · exact answer_lone (ce_n h)
  · exact shut_lone (nxt_n (any_n (by decide) (ce_n h)))
theorem asks_lone (h : More False o) : One x (asks x o) := by
  unfold asks; dsimp only; repeat' split
  all_goals first | with_reducible exact over_lone h | with_reducible exact answer_lone h | with_reducible exact told_lone (cp_n (fetch_n h)) | with_reducible exact told_lone (store_n (cp_n h)) | with_reducible exact answer_lone (raw_n h) | with_reducible exact shut_lone (nxt_n (cp_n h)) | (with_reducible refine told_lone (any_n ?_ h); decide)
theorem child_lone (h : More False o) : One x (child x o) := by
  unfold child; dsimp only; split
  · exact begin_lone (pk_n (cp_n (cp_n (cp_n (zer_n h)))))
  · exact answer_lone h
theorem left_lone (h : More False o) : One x (left x o) := by
  have q : More False (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by neat
  unfold left; dsimp only; split
  · exact .inl (halt_n h)
  split
  · exact go_lone h
  split
  · exact over_lone (say_n h)
  split
  · refine .inl (quit_n ?_); split
    · exact q
    · exact any_n (by decide) q
  split
  · exact .inl (nxt_n (any_n (by decide) (any_n (by decide) q)))
  split
  · exact .inl (nxt_n (any_n (by decide) (ce_n (ce_n q))))
  · exact asks_lone q
theorem resume_lone (h : More False o) : One x (resume x o) := by
  unfold resume; split
  · exact shut_lone (quit_n h)
  · exact go_lone (take_n h)
end
theorem m_one (x : List UInt8) : One x (m x) := by
  have h : More False [] := nil_n
  unfold m; dsimp only
  refine ite_lone (left_lone h) (ite_lone (resume_lone h) (ite_lone (ite_lone (.inl (quit_n h)) (ite_lone (waits_lone h) (asks_lone (take_n h)))) (ite_lone (child_lone h) ?_)))
  refine ite_lone (.inl (key_n h)) (ite_lone (.inl (line_n h)) (ite_lone (.inl (again_n h)) (ite_lone (.inl (fat_n h)) (ite_lone (.inl (more_n h)) (ite_lone (program_lone h) ?_)))))
  exact .inl (ite_n (fun _ => nxt_n (cp_n h)) (ite_n (fun _ => tables_n h) (ite_n (fun _ => made_n h) (ite_n (fun _ => gates_n h) (ite_n (fun _ => dev_n h) (ite_n (fun _ => mark_n h) (ite_n (fun _ => disk_n h) (ite_n (fun _ => limits_n h) (ite_n (fun _ => grant_n h) (ite_n (fun _ => settled_n h) (halt_n h)))))))))))
/-- so what stands behind a record 9 is known, and before it there is none -/
theorem only_nine {x o c r : List UInt8} (e : m x = o ++ (c ++ r)) (q : o.length % 16 = 0) (lc : c.length = 16) (k : field c 0 3 = 9) : ∃ (i : UInt64), (More False o) ∧ (c = enc (9, pRC x i, tAB x i, 0)) ∧ (m x = go x i o) := by
  -- no record 9 among these
  have no : ∀ {l : List Rec} {y : Rec}, (∀ r ∈ l, Fine False r) → y ∈ l → c = enc y → False := fun {l y} h m ec => by
    obtain ⟨hk, _, _, h9⟩ := h y m; obtain ⟨k', a, b, n⟩ := y; obtain ⟨_, _, _, _⟩ := field_enc k' a b n
    have : k'.toNat % 4294967296 = 9 := by rw [ec] at k; simp_all
    exact h9 (UInt64.toNat_inj.1 (show k'.toNat = 9 by dsimp only at hk; omega))
  rcases m_one x with (⟨l, e1, h⟩ | ⟨p, z, ⟨l, e1, h⟩, fz, e2⟩) | ⟨o', i, ⟨l, rfl, h⟩, e1⟩
  · obtain ⟨l1, y, l2, rfl, _, ec, _⟩ := nth_record (e1.symm.trans e) q lc
    exact (no (fun r hr => (h r hr).1) (by simp) ec).elim
  · have e3 : (l ++ [z]).flatMap enc = o ++ (c ++ r) := by rw [← e, e2, e1]; simp
    obtain ⟨l1, y, l2, el, _, ec, _⟩ := nth_record e3 q lc
    refine (no (l := l ++ [z]) (fun r hr => ?_) (by rw [el]; simp) ec).elim
    rcases List.mem_append.1 hr with hr | hr
    · exact (h r hr).1
    · rw [List.mem_singleton.1 hr]; exact fz
  · let T : List Rec := [(2, cEL x + 8 * 4, 8, (8 : UInt64) >>> 32), (1, cEL x, 0, 512), (1, pRC x i + 832, 512, 472), (3, 0, 512 + 472, 0)]
    have e3 : (l ++ (9, pRC x i, tAB x i, 0) :: T).flatMap enc = go x i (l.flatMap enc) := by
      unfold go nxt run cp ce pk; simp only [rcd_eq, T, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    obtain ⟨l1, y, l2, el, eo, ec, _⟩ := nth_record (e3.trans (e1.symm.trans e)) q lc
    have tail : ∀ r ∈ T, Fine False r := by
      intro r hr; simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨by simp, fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩
    have whole : l1 = l ∧ y = (9, pRC x i, tAB x i, 0) := by
      rcases List.append_eq_append_iff.1 el with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
      · cases z with
        | nil => rw [List.nil_append] at h2; injection h2 with a b; exact ⟨by rw [h1, List.append_nil], a.symm⟩
        | cons w z => rw [List.cons_append] at h2; injection h2 with _ b; exact (no tail (by rw [b]; simp) ec).elim
      · cases z with
        | nil => rw [List.nil_append] at h2; injection h2 with a b; exact ⟨by rw [h1, List.append_nil], a⟩
        | cons w z => rw [List.cons_append] at h2; injection h2 with a b; subst a; exact (no (fun r hr => (h r hr).1) (by rw [h1]; simp) ec).elim
    obtain ⟨rfl, rfl⟩ := whole; subst eo; exact ⟨i, ⟨_, rfl, h⟩, ec, e1⟩
section
variable {N N' : Nat → State → State → Prop} {d : Nat} {s t u v : State} {x o : List UInt8} {l : List Files.Order}
/-- `N` speaks only of records 9 -/
theorem log_change (h : Log N d o s t l) : ∀ (r : List UInt8), More False (o ++ r) → Log N' d o s t l := by
  induction h with
  | nil => intro r _; exact .nil _
  | @snoc o c s t u l lg lc g ih =>
    intro r M
    refine .snoc (ih (c ++ r) (by rw [← List.append_assoc]; exact M)) lc ⟨g.1, g.2.1, fun k => ?_, g.2.2.2⟩
    exfalso; obtain ⟨l, e, h⟩ := M; rw [List.append_assoc] at e
    obtain ⟨l1, y, l2, rfl, _, ec, _⟩ := nth_record e.symm (log_whole lg) lc
    obtain ⟨⟨hk, _, _, h9⟩, _⟩ := h y (by simp); obtain ⟨k', a, b, n⟩ := y; have f := (field_enc k' a b n).1
    rw [ec, f] at k; dsimp only at hk; exact h9 (UInt64.toNat_inj.1 (show k'.toNat = 9 by omega))
/-- one record more that tells the disk nothing -/
theorem log_more {k a b c : UInt64} (h : Log N d o s t l) (g : Obey (k.toNat % 4294967296) (a.toNat % 4294967296) (b.toNat % 4294967296) (c.toNat % 4294967296) t u) (h6 : k.toNat % 4294967296 ≠ 6) (h9 : k.toNat % 4294967296 ≠ 9) (h14 : k.toNat % 4294967296 ≠ 14) : Log N d (rcd x k a b c o) s u l := by
  obtain ⟨f1, f2, f3, f4⟩ := field_enc k a b c
  have := Log.snoc h (enc_length (k, a, b, c)) (u := u) (by rw [f1, f2, f3, f4]; exact ⟨g, fun z => absurd z h6, fun z => absurd z h9, fun z => absurd z h6⟩)
  rw [f1, f2, f3, f4, order, if_neg (fun e => h6 e.1), if_neg (fun e => h14 e.1), List.append_nil] at this; rw [rcd_eq]; exact this
theorem copy_some (a b c : Nat) (t : State) : ∃ (u : State), (Obey 1 a b c t u) ∧ (u.disk = t.disk) :=
  ⟨⟨fun i => if b ≤ i ∧ i < b + c then t.mem (a + (i - b)) else t.mem i, t.disk, t.next⟩, .inl ⟨rfl, rfl, rfl, fun i hi => if_neg (by omega), fun i hi => by show (if _ then _ else _) = _; rw [if_pos (by omega), Nat.add_sub_cancel_left]⟩, rfl⟩
theorem poke_some (a b c : Nat) (t : State) : ∃ (u : State), (Obey 2 a b c t u) ∧ (u.disk = t.disk) :=
  ⟨⟨fun i => if a ≤ i ∧ i < a + 8 then ((b + 4294967296 * c) / 256 ^ (i - a)).toUInt8 else t.mem i, t.disk, t.next⟩, .inr (.inl ⟨rfl, rfl, rfl, fun i hi => if_neg (by omega), fun i hi => by show (if _ then _ else _) = _; rw [if_pos (by omega), Nat.add_sub_cancel_left]⟩), rfl⟩
theorem again_some (b c : Nat) (t : State) : ∃ (u : State), (Obey 3 0 b c t u) ∧ (u.disk = t.disk) := ⟨⟨t.mem, t.disk, slice t.mem 0 b⟩, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)), rfl⟩
/-- **A round that has just done its record 9 can be finished**, and what is left tells the disk nothing. `o`: the records before it, `N'`: what is known of this run in ring 3 -/
theorem round_on {c r : List UInt8} (e : m s.next = o ++ (c ++ r)) (lc : c.length = 16) (k : field c 0 3 = 9) (h : Log N d o s v l) (g : Obeys N' (field c 0 3) (field c 0 0) (field c 0 1) (field c 0 2) v u) :
    ∃ (t : State), (Log N' d (m s.next) s t l) ∧ (t.disk = u.disk) ∧ (phase t = 8) := by
  obtain ⟨i, M, rfl, e2⟩ := only_nine e (log_whole h) lc k
  have h1 := Log.snoc (log_change (N' := N') h [] (by rw [List.append_nil]; exact M)) lc g
  rw [order, if_neg (fun z => by have := k.symm.trans z.1; omega), if_neg (fun z => by have := k.symm.trans z.1; omega), List.append_nil, ← rcd_eq s.next] at h1
  obtain ⟨t1, g1, d1⟩ := poke_some ((cEL s.next + 8 * 4).toNat % 4294967296) ((8 : UInt64).toNat % 4294967296) (((8 : UInt64) >>> 32).toNat % 4294967296) u
  obtain ⟨t2, g2, d2⟩ := copy_some ((cEL s.next).toNat % 4294967296) ((0 : UInt64).toNat % 4294967296) ((512 : UInt64).toNat % 4294967296) t1
  obtain ⟨t3, g3, d3⟩ := copy_some ((pRC s.next i + 832).toNat % 4294967296) ((512 : UInt64).toNat % 4294967296) ((472 : UInt64).toNat % 4294967296) t2
  obtain ⟨t4, g4, d4⟩ := again_some ((512 + 472 : UInt64).toNat % 4294967296) ((0 : UInt64).toNat % 4294967296) t3
  have h5 : Log N' d (go s.next i o) s t4 l := by
    unfold go nxt run cp ce pk
    exact log_more (log_more (log_more (log_more h1 g1 (by decide) (by decide) (by decide)) g2 (by decide) (by decide) (by decide)) g3 (by decide) (by decide) (by decide)) g4 (by decide) (by decide) (by decide)
  exact ⟨t4, by rw [e2]; exact h5, by rw [d4, d3, d2, d1], nxt_f (by decide) t4 (log_exec h5)⟩
end
end Sys
