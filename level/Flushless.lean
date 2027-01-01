-- SPDX-License-Identifier: GPL-2.0-only
import Neat
/-! # When `sys` gives no record 14
Record 14 (flush) comes only where a command ends, or where a program asks for it. So in the phases that lead to the start of a program there is none, and none in a round that answers a read. The theorems go through `sys.lean` piece by piece, as in Neat.lean. -/
set_option autoImplicit false
namespace Sys.NoSync
/-- one record; `W`: may there be a flush? -/
def Fine (W : Prop) (r : Rec) : Prop := (r.1.toNat < 256) ∧ (r.1 = 11 → r.2.2.2.toNat % 4294967296 % 8 = 0) ∧ (r.1 = 13 → (0x8000 ≤ r.2.2.1.toNat % 4294967296) ∧ (r.2.2.1.toNat % 4294967296 + r.2.2.2.toNat % 4294967296 ≤ 0xA000)) ∧ (r.1 = 14 → W)
/-- records after which more may come: `sys` does not run again in them -/
def More (W : Prop) (o : List UInt8) : Prop := ∃ (l : List Rec), (o = l.flatMap enc) ∧ (∀ r ∈ l, (Fine W r) ∧ (r.1 = 3 → r.2.1.toNat % 4294967296 ≠ 0))
/-- a whole output -/
def Shut (W : Prop) (o : List UInt8) : Prop := (More W o) ∨ (∃ (o' : List UInt8) (r : Rec), (More W o') ∧ (Fine W r) ∧ (o = o' ++ enc r))
section
variable {W : Prop} {x o : List UInt8}
theorem nil_n : More W [] := ⟨[], rfl, by simp⟩
theorem rcd_n' {k a b c : UInt64} (f : Fine W (k, a, b, c)) (h3 : k = 3 → a.toNat % 4294967296 ≠ 0) (h : More W o) : More W (rcd x k a b c o) := by
  obtain ⟨l, rfl, hl⟩ := h; refine ⟨l ++ [(k, a, b, c)], by simp [rcd_eq], fun r hr => ?_⟩
  rcases List.mem_append.mp hr with q | q
  · exact hl r q
  · rw [List.mem_singleton.mp q]; exact ⟨f, h3⟩
theorem any_n {k a b c : UInt64} (hk : (k.toNat < 256) ∧ (k ≠ 11) ∧ (k ≠ 13) ∧ (k ≠ 14) ∧ (k ≠ 3)) (h : More W o) : More W (rcd x k a b c o) :=
  rcd_n' ⟨hk.1, fun e => (hk.2.1 e).elim, fun e => (hk.2.2.1 e).elim, fun e => (hk.2.2.2.1 e).elim⟩ (fun e => (hk.2.2.2.2 e).elim) h
theorem cp_n {a b n} (h : More W o) : More W (cp x a b n o) := any_n (by decide) h
theorem pk_n {a s} (h : More W o) : More W (pk x a s o) := any_n (by decide) h
theorem ce_n {i s} (h : More W o) : More W (ce x i s o) := pk_n h
theorem load_n {s} (h : More W o) : More W (load x s o) := any_n (by decide) h
theorem fetch_n {s} (h : More W o) : More W (fetch x s o) := any_n (by decide) h
theorem store_n {s} (h : More W o) : More W (store x s o) := any_n (by decide) h
theorem run_n {k n} (h : More W o) (hk : k.toNat % 4294967296 ≠ 0 := by decide) : More W (run x k n o) := rcd_n' ⟨(by decide : (3 : UInt64).toNat < 256), fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩ (fun _ => hk) h
theorem zer_n {a n} (h : More W o) (e : n.toNat % 4294967296 % 8 = 0 := by decide) : More W (zer x a n o) := rcd_n' ⟨(by decide : (11 : UInt64).toNat < 256), fun _ => e, fun e => by simp at e, fun e => by simp at e⟩ (fun e => by simp at e) h
theorem boss_n {a b n} (h : More W o) (e : (0x8000 ≤ b.toNat % 4294967296) ∧ (b.toNat % 4294967296 + n.toNat % 4294967296 ≤ 0xA000) := by decide) : More W (rcd x 13 a b n o) := rcd_n' ⟨(by decide : (13 : UInt64).toNat < 256), fun e => by simp at e, fun _ => e, fun e => by simp at e⟩ (fun e => by simp at e) h
theorem ring_n {a b c} (h : More W o) : More W (rcd x 9 a b c o) := any_n (by decide) h
theorem sync_n {a b c} (w : W) (h : More W o) : More W (rcd x 14 a b c o) := rcd_n' ⟨(by decide : (14 : UInt64).toNat < 256), fun e => by simp at e, fun e => by simp at e, fun _ => w⟩ (fun e => by simp at e) h
theorem say_n {k a c} (h : More W o) : More W (say x k a c o) := any_n (by decide) (run_n (pk_n (pk_n h)))
theorem raw_n {a n c} (h : More W o) : More W (raw x a n c o) := any_n (by decide) (run_n (cp_n (pk_n h)))
theorem reg_n {i r s} (h : More W o) : More W (reg x i r s o) := pk_n h
theorem clean_n (h : More W o) : More W (clean x o) := any_n (by decide) (zer_n (zer_n (zer_n (zer_n (zer_n (zer_n h))))))
/-- one step back -/
syntax "neat14" : tactic
macro_rules | `(tactic| neat14) => `(tactic| repeat' (first | with_reducible assumption | with_reducible exact nil_n | with_reducible apply cp_n | with_reducible apply ce_n | with_reducible apply reg_n | with_reducible apply pk_n | with_reducible apply load_n | with_reducible apply fetch_n | with_reducible apply store_n | with_reducible apply say_n | with_reducible apply raw_n | with_reducible refine run_n ?_ | with_reducible refine zer_n ?_ | with_reducible refine boss_n ?_ | with_reducible apply clean_n | with_reducible refine any_n (by decide) ?_ | split))
theorem note_n (h : More W o) : More W (note x o) := by unfold note; neat14
theorem file_n (n : Nat) : ∀ (p s j a e : UInt64) (o : List UInt8), More W o → More W (file n x p s j a e o) := by
  induction n with
  | zero => intro p s j a e o h; unfold file; exact h
  | succ n ih => intro p s j a e o h; unfold file; split
                 · split
                   · exact ih _ _ _ _ _ _ h
                   · exact ih _ _ _ _ _ _ (cp_n (load_n h))
                 · exact h
/-! ### Whole outputs -/
theorem nxt_n {f a n} (h : More W o) : Shut W (nxt x f a n o) := .inr ⟨_, (3, 0, 512 + n, 0), cp_n (cp_n (ce_n h)), ⟨(by decide : (3 : UInt64).toNat < 256), fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩, rcd_eq ..⟩
theorem halt_n (h : More W o) : Shut W (halt x o) := .inl (any_n (by decide) h)
theorem prompt_n (h : More W o) : Shut W (prompt x o) := nxt_n (any_n (by decide) (ce_n (say_n (clean_n h))))
theorem bad_n {k} (h : More W o) : Shut W (bad x k o) := prompt_n (say_n h)
theorem leave_n (w : W) (h : More W o) : Shut W (leave x o) := nxt_n (sync_n w h)
theorem quit_n {k} (w : W) (h : More W o) : Shut W (quit x k o) := leave_n w (say_n h)
theorem ask_n {n} (h : More W o) : Shut W (ask x n o) := nxt_n (run_n (cp_n (ce_n h)))
theorem go_n {i} (h : More W o) : Shut W (go x i o) := nxt_n (ring_n h)
/-- the same for the last step of an output -/
syntax "shut14" : tactic
macro_rules | `(tactic| shut14) => `(tactic| repeat' (first | with_reducible apply nxt_n | with_reducible apply halt_n | with_reducible apply prompt_n | with_reducible apply bad_n | with_reducible refine leave_n ‹_› ?_ | with_reducible refine quit_n ‹_› ?_ | with_reducible apply ask_n | with_reducible apply go_n | split))
theorem settled_n (h : More W o) : Shut W (settled x o) := by unfold settled; exact prompt_n (by neat14)
theorem key_n (h : More W o) : Shut W (key x o) := by unfold key; dsimp only; shut14 <;> neat14
theorem line_n (h : More W o) : Shut W (line x o) := by unfold line; shut14 <;> neat14
theorem name_n {p} (h : More W o) : Shut W (name x p o) := by unfold name; dsimp only; split <;> shut14 <;> neat14
theorem rights_n (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), More W o → Shut W (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o h; unfold rights; exact bad_n h
  | succ n ih => intro p r w o h; unfold rights; dsimp only; split
                 · repeat' split
                   all_goals first | with_reducible exact bad_n h | with_reducible exact ih _ _ _ _ (pk_n (pk_n h))
                 · exact name_n (pk_n (pk_n h))
theorem again_n (h : More W o) : Shut W (again x o) := by unfold again; split; exact rights_n _ _ _ _ _ h; exact halt_n h
theorem fat_n (h : More W o) : Shut W (fat x o) := by unfold fat; dsimp only; shut14 <;> neat14
theorem more_n (h : More W o) : Shut W (more x o) := by unfold more; dsimp only; shut14 <;> neat14
theorem grant_n (h : More W o) : Shut W (grant x o) := by unfold grant; shut14 <;> neat14
theorem begin_n {i n} (h : More W o) : Shut W (begin' x i n o) := by unfold begin'; refine go_n ?_; neat14
theorem program_n (h : More W o) : Shut W (program x o) := by
  unfold program; split
  · exact halt_n h
  · exact begin_n (ce_n (ce_n (cp_n (file_n _ _ _ _ _ _ _ (zer_n h)))))
theorem answer_n {r} (h : More W o) : Shut W (answer x r o) := go_n (reg_n h)
theorem told_n (h : More W o) : Shut W (told x o) := go_n (cp_n h)
theorem over_n {s} (w : W) (h : More W o) : Shut W (over x s o) := by unfold over; dsimp only; shut14 <;> neat14
theorem asks_n (w : W) (h : More W o) : Shut W (asks x o) := by
  unfold asks; dsimp only; repeat' split
  all_goals first | with_reducible exact over_n w h | with_reducible exact answer_n h | with_reducible exact told_n (cp_n (fetch_n h)) | with_reducible exact told_n (store_n (cp_n h)) | with_reducible exact answer_n (raw_n h) | with_reducible exact nxt_n (cp_n h) | with_reducible exact told_n (sync_n w h)
theorem child_n (h : More W o) : Shut W (child x o) := by
  unfold child; dsimp only; split
  · exact begin_n (cp_n (cp_n (cp_n (zer_n h))))
  · exact answer_n h
theorem left_n (w : W) (h : More W o) : Shut W (left x o) := by
  have q : More W (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by neat14
  unfold left; dsimp only; split
  · exact halt_n h
  split
  · exact go_n h
  split
  · exact over_n w (say_n h)
  split
  · refine quit_n w ?_; split
    · exact q
    · exact any_n (by decide) q
  split
  · exact nxt_n (any_n (by decide) (any_n (by decide) q))
  split
  · exact nxt_n (any_n (by decide) (ce_n q))
  · exact asks_n w q
theorem resume_n (w : W) (h : More W o) : Shut W (resume x o) := by unfold resume; shut14 <;> neat14
theorem tables_n {i} (h : More W o) : Shut W (tables x i o) := by unfold tables; dsimp only; shut14; neat14
theorem disk_n {i} (h : More W o) : Shut W (disk x i o) := by unfold disk; shut14 <;> neat14
theorem made_n (h : More W o) : Shut W (made x o) := by
  unfold made; dsimp only; split
  · exact halt_n h
  split
  · exact tables_n (cp_n h)
  · shut14; neat14
theorem gates_n (h : More W o) : Shut W (gates x o) := by unfold gates; shut14 <;> neat14
theorem limits_n (h : More W o) : Shut W (limits x o) := by
  unfold limits; split
  · extract_lets l z; split
    · exact prompt_n (note_n (say_n (cp_n (ce_n (ce_n h)))))
    · exact halt_n (say_n h)
  · exact halt_n (say_n h)
theorem dev_n (h : More W o) : Shut W (dev x o) := by
  unfold dev; split
  · shut14; neat14
  · exact disk_n h
theorem mark_n (h : More W o) : Shut W (mark x o) := by
  unfold mark; dsimp only; split
  · shut14 <;> neat14
  · exact disk_n h
end
theorem ite_n {W : Prop} {a b : List UInt8} {c : Prop} [Decidable c] (h : c → Shut W a) (k : Shut W b) : Shut W (if c then a else b) := by
  split
  · rename_i e; exact h e
  · exact k
/-- in these phases a command may end -/
def leaves (f : Nat) : Prop := f = 8 ∨ f = 11 ∨ f = 12
theorem m_shut (x : List UInt8) : Shut (leaves (g x 4).toNat) (m x) := by
  have h : ∀ {W : Prop}, More W [] := nil_n
  have w : ∀ (f : UInt64), leaves f.toNat → (g x 4 == f) = true → leaves (g x 4).toNat := fun f q e => by rw [beq_iff_eq.1 e]; exact q
  unfold m; dsimp only
  refine ite_n (fun e => left_n (w 8 (by unfold leaves; decide) e) h) (ite_n (fun e => resume_n (w 11 (by unfold leaves; decide) e) h) (ite_n (fun e => ite_n (fun _ => quit_n (w 12 (by unfold leaves; decide) e) h) (asks_n (w 12 (by unfold leaves; decide) e) h)) (ite_n (fun _ => child_n h) ?_)))
  refine ite_n (fun _ => key_n h) (ite_n (fun _ => line_n h) (ite_n (fun _ => again_n h) (ite_n (fun _ => fat_n h) (ite_n (fun _ => more_n h) (ite_n (fun _ => program_n h) ?_)))))
  exact ite_n (fun _ => nxt_n (cp_n h)) (ite_n (fun _ => tables_n h) (ite_n (fun _ => made_n h) (ite_n (fun _ => gates_n h) (ite_n (fun _ => dev_n h) (ite_n (fun _ => mark_n h) (ite_n (fun _ => disk_n h) (ite_n (fun _ => limits_n h) (ite_n (fun _ => grant_n h) (ite_n (fun _ => settled_n h) (halt_n h))))))))))
/-- what that means for a record of the round -/
theorem shut_14 {x o c o' : List UInt8} (h : Shut False (m x)) (e : m x = o ++ (c ++ o')) (ev : o.length % 16 = 0) (lc : c.length = 16) : field c 0 3 ≠ 14 := by
  have all : ∃ (l : List Rec), (m x = l.flatMap enc) ∧ (∀ y ∈ l, Fine False y) := by
    rcases h with ⟨l, e, h⟩ | ⟨o', y, ⟨l, e, h⟩, f, e2⟩
    · exact ⟨l, e, fun y hy => (h y hy).1⟩
    · refine ⟨l ++ [y], by rw [e2, e]; simp, fun z hz => ?_⟩
      rcases List.mem_append.1 hz with q | q
      · exact (h z q).1
      · rw [List.mem_singleton.1 q]; exact f
  obtain ⟨l, el, hl⟩ := all
  intro k
  obtain ⟨l1, y, l2, rfl, _, ec, _⟩ := nth_record (el.symm.trans e) ev lc
  obtain ⟨hk, _, _, f⟩ := hl y (by simp); obtain ⟨a, b, c', d⟩ := y; obtain ⟨q, _, _, _⟩ := field_enc a b c' d; dsimp only at hk f
  rw [ec, q] at k; exact f (UInt64.toNat_inj.1 (show a.toNat = 14 by omega))
end Sys.NoSync
