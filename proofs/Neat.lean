-- SPDX-License-Identifier: GPL-2.0-only
import Cut
import Typed
/-! # What the base may rely on
The theorems about the base's machine code (does_these to does_wipe) ask something of a record: of 11 that its length is a multiple of 8, of 13 that it stays in the window of BOSS, of 9 that the page tables are there. And the base forgets what is left of an output when `sys` runs again, so that order must be the last one. `orders`: every output of `sys` is so. -/
namespace Sys
open Sandbox (Space Rights)
/-- one record; `W`: may a process run? -/
def Fine (W : Prop) (r : Rec) : Prop := (r.1.toNat < 256) ∧ (r.1 = 11 → r.2.2.2.toNat % 4294967296 % 8 = 0) ∧ (r.1 = 13 → (0x8000 ≤ r.2.2.1.toNat % 4294967296) ∧ (r.2.2.1.toNat % 4294967296 + r.2.2.2.toNat % 4294967296 ≤ 0xA000)) ∧ (r.1 = 9 → W)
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
theorem any_n {k a b c : UInt64} (hk : (k.toNat < 256) ∧ (k ≠ 11) ∧ (k ≠ 13) ∧ (k ≠ 9) ∧ (k ≠ 3)) (h : More W o) : More W (rcd x k a b c o) :=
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
theorem ring_n {a b c} (w : W) (h : More W o) : More W (rcd x 9 a b c o) := rcd_n' ⟨(by decide : (9 : UInt64).toNat < 256), fun e => by simp at e, fun e => by simp at e, fun _ => w⟩ (fun e => by simp at e) h
theorem say_n {k a c} (h : More W o) : More W (say x k a c o) := any_n (by decide) (run_n (pk_n (pk_n h)))
theorem raw_n {a n c} (h : More W o) : More W (raw x a n c o) := any_n (by decide) (run_n (cp_n (pk_n h)))
theorem reg_n {i r s} (h : More W o) : More W (reg x i r s o) := pk_n h
theorem clean_n (h : More W o) : More W (clean x o) := any_n (by decide) (zer_n (zer_n (zer_n (zer_n (zer_n (zer_n h))))))
/-- one step back -/
syntax "neat" : tactic
macro_rules | `(tactic| neat) => `(tactic| repeat' (first | with_reducible assumption | with_reducible exact nil_n | with_reducible apply cp_n | with_reducible apply ce_n | with_reducible apply reg_n | with_reducible apply pk_n | with_reducible apply load_n | with_reducible apply fetch_n | with_reducible apply store_n | with_reducible apply say_n | with_reducible apply raw_n | with_reducible refine run_n ?_ | with_reducible refine zer_n ?_ | with_reducible refine boss_n ?_ | with_reducible apply clean_n | with_reducible refine any_n (by decide) ?_ | split))
theorem note_n (h : More W o) : More W (note x o) := by unfold note; neat
theorem file_n (n : Nat) : ∀ (p s j a e : UInt64) (o : List UInt8), More W o → More W (file n x p s j a e o) := by
  induction n with
  | zero => intro p s j a e o h; unfold file; exact h
  | succ n ih => intro p s j a e o h; unfold file; split
                 · split
                   · exact ih _ _ _ _ _ _ h
                   · exact ih _ _ _ _ _ _ (cp_n (load_n h))
                 · exact h
/-! ## Whole outputs -/
theorem nxt_n {f a n} (h : More W o) : Shut W (nxt x f a n o) := .inr ⟨_, (3, 0, 512 + n, 0), cp_n (cp_n (ce_n h)), ⟨(by decide : (3 : UInt64).toNat < 256), fun e => by simp at e, fun e => by simp at e, fun e => by simp at e⟩, rcd_eq ..⟩
theorem halt_n (h : More W o) : Shut W (halt x o) := .inl (any_n (by decide) h)
theorem prompt_n (h : More W o) : Shut W (prompt x o) := nxt_n (any_n (by decide) (ce_n (say_n (clean_n h))))
theorem bad_n {k} (h : More W o) : Shut W (bad x k o) := prompt_n (say_n h)
theorem leave_n (h : More W o) : Shut W (leave x o) := nxt_n (any_n (by decide) h)
theorem quit_n {k} (h : More W o) : Shut W (quit x k o) := leave_n (say_n h)
theorem ask_n {n} (h : More W o) : Shut W (ask x n o) := nxt_n (run_n (cp_n (ce_n h)))
theorem go_n {i} (w : W) (h : More W o) : Shut W (go x i o) := nxt_n (ring_n w h)
/-- the same for the last step of an output -/
syntax "shut" : tactic
macro_rules | `(tactic| shut) => `(tactic| repeat' (first | with_reducible apply nxt_n | with_reducible apply halt_n | with_reducible apply prompt_n | with_reducible apply bad_n | with_reducible apply leave_n | with_reducible apply quit_n | with_reducible apply ask_n | with_reducible refine go_n ‹_› ?_ | split))
theorem empty_n (h : More W o) : More W (empty x o) := empty_ind (fun _ _ _ h => any_n (by decide) h) h
theorem settled_n (h : More W o) : Shut W (settled x o) := by unfold settled; exact prompt_n (empty_n (by neat))
theorem key_n (h : More W o) : Shut W (key x o) := by unfold key; dsimp only; shut <;> neat
theorem line_n (h : More W o) : Shut W (line x o) := by unfold line; shut <;> neat
theorem name_n {p} (h : More W o) : Shut W (name x p o) := by unfold name; dsimp only; split <;> shut <;> neat
theorem rights_n (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), More W o → Shut W (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o h; unfold rights; exact bad_n h
  | succ n ih => intro p r w o h; unfold rights; dsimp only; split
                 · repeat' split
                   all_goals first | with_reducible exact bad_n h | with_reducible exact ih _ _ _ _ (pk_n (pk_n h))
                 · exact name_n (pk_n (pk_n h))
theorem front_n (h : More W o) : Shut W (front x o) := by unfold front; split; exact rights_n _ _ _ _ _ (ce_n h); exact rights_n _ _ _ _ _ h
theorem again_n (h : More W o) : Shut W (again x o) := by unfold again; split; exact front_n h; exact halt_n h
theorem early_n (h : More W o) : More W (early x o) := by unfold early; exact empty_n (by neat)
theorem fat_n (h : More W o) : Shut W (fat x o) := by 
  unfold fat; dsimp only; split
  · exact bad_n h
  split
  · split
    · exact bad_n h
    · exact nxt_n (load_n (ce_n h))
  split
  · exact bad_n h
  split
  · exact bad_n h
  · exact nxt_n (empty_n h)
theorem more_n (h : More W o) : Shut W (more x o) := by unfold more; dsimp only; shut <;> neat
theorem grant_n (h : More W o) : Shut W (grant x o) := by unfold grant; shut <;> neat
theorem begin_n {i n} (w : W) (h : More W o) : Shut W (begin' x i n o) := by unfold begin'; refine go_n w ?_; neat
theorem program_n (w : W) (h : More W o) : Shut W (program x o) := by
  unfold program; split
  · exact halt_n h
  · exact begin_n w (ce_n (ce_n (cp_n (file_n _ _ _ _ _ _ _ (zer_n (early_n h))))))
theorem answer_n {r} (w : W) (h : More W o) : Shut W (answer x r o) := go_n w (reg_n h)
theorem told_n (w : W) (h : More W o) : Shut W (told x o) := go_n w (cp_n h)
theorem over_n {s} (w : W) (h : More W o) : Shut W (over x s o) := by unfold over; dsimp only; shut <;> neat
theorem take_n (h : More W o) : More W (take x o) := by unfold take; dsimp only; split; exact h; exact ce_n (ce_n h)
theorem gives_n {k} (w : W) (h : More W o) : Shut W (hand x k o) := go_n w (reg_n (reg_n (ce_n h)))
theorem waits_n (w : W) (h : More W o) : Shut W (waits x o) := by
  unfold waits; dsimp only; split
  · exact answer_n w h
  split
  · exact answer_n w h
  split
  · exact gives_n w (ce_n (ce_n (take_n h)))
  split
  · exact gives_n w h
  split
  · exact answer_n w (ce_n h)
  · exact nxt_n (any_n (by decide) (ce_n h))
theorem asks_n (w : W) (h : More W o) : Shut W (asks x o) := by
  unfold asks; dsimp only; repeat' split
  all_goals first | with_reducible exact over_n w h | with_reducible exact answer_n w h | with_reducible exact told_n w (cp_n (fetch_n h)) | with_reducible exact told_n w (store_n (cp_n h)) | with_reducible exact answer_n w (raw_n h) | with_reducible exact nxt_n (cp_n h) | with_reducible exact told_n w (any_n (by decide) h)
theorem child_n (w : W) (h : More W o) : Shut W (child x o) := by
  unfold child; dsimp only; split
  · exact begin_n w (cp_n (cp_n (cp_n (zer_n h))))
  · exact answer_n w h
theorem left_n (w : W) (h : More W o) : Shut W (left x o) := by
  have q : More W (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) := by neat
  unfold left; dsimp only; split
  · exact halt_n h
  split
  · exact go_n w h
  split
  · exact over_n w (say_n h)
  split
  · apply quit_n; split
    · exact q
    · exact any_n (by decide) q
  split
  · exact nxt_n (any_n (by decide) (any_n (by decide) q))
  split
  · exact nxt_n (any_n (by decide) (ce_n (ce_n q)))
  · exact asks_n w q
theorem resume_n (w : W) (h : More W o) : Shut W (resume x o) := by unfold resume; split; exact quit_n h; exact go_n w (take_n h)
theorem tables_n {i} (h : More W o) : Shut W (tables x i o) := by unfold tables; dsimp only; shut; neat
theorem disk_n {i} (h : More W o) : Shut W (disk x i o) := by unfold disk; shut <;> neat
theorem made_n (h : More W o) : Shut W (made x o) := by
  unfold made; dsimp only; split
  · exact halt_n h
  split
  · exact tables_n (cp_n h)
  · shut; neat
theorem gates_n (h : More W o) : Shut W (gates x o) := by unfold gates; shut <;> neat
theorem limits_n (h : More W o) : Shut W (limits x o) := by
  unfold limits; split
  · extract_lets l z; split
    · exact prompt_n (note_n (say_n (cp_n (ce_n (ce_n h)))))
    · exact halt_n (say_n h)
  · exact halt_n (say_n h)
theorem dev_n (h : More W o) : Shut W (dev x o) := by
  unfold dev; split
  · shut; neat
  · exact disk_n h
theorem mark_n (h : More W o) : Shut W (mark x o) := by
  unfold mark; dsimp only; split
  · shut <;> neat
  · exact disk_n h
end
theorem ite_n {W : Prop} {a b : List UInt8} {c : Prop} [Decidable c] (h : c → Shut W a) (k : Shut W b) : Shut W (if c then a else b) := by
  split
  · rename_i e; exact h e
  · exact k
/-- in these phases a process may run -/
def goes (f : Nat) : Prop := f = 8 ∨ f = 9 ∨ f = 10 ∨ f = 11 ∨ f = 12
theorem m_shut (x : List UInt8) : Shut (goes (g x 4).toNat) (m x) := by
  have h : ∀ {W : Prop}, More W [] := nil_n
  have w : ∀ (f : UInt64), goes f.toNat → (g x 4 == f) = true → goes (g x 4).toNat := fun f q e => by rw [beq_iff_eq.1 e]; exact q
  unfold m; dsimp only
  refine ite_n (fun e => left_n (w 8 (by unfold goes; decide) e) h) (ite_n (fun e => resume_n (w 11 (by unfold goes; decide) e) h) (ite_n (fun e => ite_n (fun _ => quit_n h) (ite_n (fun _ => waits_n (w 12 (by unfold goes; decide) e) h) (asks_n (w 12 (by unfold goes; decide) e) (take_n h)))) (ite_n (fun e => child_n (w 10 (by unfold goes; decide) e) h) ?_)))
  refine ite_n (fun _ => key_n h) (ite_n (fun _ => line_n h) (ite_n (fun _ => again_n h) (ite_n (fun _ => fat_n h) (ite_n (fun _ => more_n h) (ite_n (fun e => program_n (w 9 (by unfold goes; decide) e) h) ?_)))))
  exact ite_n (fun _ => nxt_n (cp_n h)) (ite_n (fun _ => tables_n h) (ite_n (fun _ => made_n h) (ite_n (fun _ => gates_n h) (ite_n (fun _ => dev_n h) (ite_n (fun _ => mark_n h) (ite_n (fun _ => disk_n h) (ite_n (fun _ => limits_n h) (ite_n (fun _ => grant_n h) (ite_n (fun _ => settled_n h) (halt_n h))))))))))
/-! ## Record 9 finds the page tables -/
section
variable {x o : List UInt8}
/-- rights that allow all: only what else `Tame` says is of use here -/
def ALL : Rights := ⟨[⟨0, 2 ^ 65⟩], [⟨0, 2 ^ 65⟩], false, false⟩
theorem spaces_all (n : Nat) : ∀ (x : List UInt8) (p : UInt64), Sandbox.part (spaces n x p) ALL.read := by
  induction n with
  | zero => intro x p s hs; simp [spaces] at hs
  | succ n ih =>
    intro x p s hs; simp only [spaces, List.mem_cons] at hs; rcases hs with rfl | hs
    · have a := (l8 x p).toNat_lt; have b := (l8 x (p + 8)).toNat_lt
      exact ⟨_, List.mem_singleton.2 rfl, by unfold Sandbox.Space.inside; dsimp only; omega⟩
    · exact ih _ _ s hs
theorem file_t (n : Nat) : ∀ (p q j a e : UInt64) (o : List UInt8), 0x2000000 ≤ a.toNat → e.toNat ≤ 0x2100000 → Tame ALL x o → Tame ALL x (file n x p q j a e o) := by
  induction n with
  | zero => intro p q j a e o _ _ h; unfold file; exact h
  | succ n ih =>
    intro p q j a e o ha he h; unfold file; split
    · rename_i c; have c' := UInt64.lt_iff_toNat_lt.1 c; split
      · exact ih _ _ _ _ _ _ ha he h
      · have l : (if e - a < 512 then e - a else (512 : UInt64)).toNat ≤ 512 := by
          split
          · rename_i q; have := UInt64.lt_iff_toNat_lt.1 q; simp only [UInt64.reduceToNat] at this; omega
          · decide
        have r : ∀ (s : UInt64), Sandbox.may ALL.read s.toNat := fun s => ⟨_, List.mem_singleton.2 rfl, by unfold Sandbox.Space.has; dsimp only; have := s.toNat_lt; omega⟩
        exact ih _ _ _ _ _ _ (by num_) he (cp_t _ (by unfold Free; omega) (rcd_t (by decide) ⟨fun _ => ⟨rfl, rfl, r _⟩, no_, no_, no_, no_, by simp⟩ h))
    · exact h
theorem program_t (h : Tame ALL x o) : Tame ALL x (program x o) := by
  unfold program; split
  · exact halt_t h
  · rename_i q; simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat] at q; obtain ⟨q1, q2⟩ := q
    exact begin_t _ (by decide) (ce_t _ (by fr_) (ce_t _ (by fr_) (cp_t _ (by fr_) (file_t _ _ _ _ _ _ _ (by num_) (by num_) (zer_t (by fr_) (early_t h))))))
end
/-- in these phases the output leaves the page tables alone, and a process runs with its own ones -/
theorem goes_tame {x : List UInt8} (h14 : (g x 14).toNat ≤ 3) (f : goes (g x 4).toNat) : Tame ALL x (m x) := by
  rcases Classical.em ((g x 4).toNat = 9) with n | n
  · rw [m_9 n]; exact program_t (nil_t x)
  · exact run_tame h14 (by unfold goes at f; unfold running; omega) fun _ _ => ⟨spaces_all _ _ _, spaces_all _ _ _⟩
theorem records_right {s : State} {x : List UInt8} (w0 : ∀ (j : Nat), j < 4 → Right s.mem j) (n : Nat) : ∀ (l : List Rec) (t : State), l.length = n → (∀ r ∈ l, (r.1.toNat < 256) ∧ (Fit ALL x r)) → Exec (l.flatMap enc) s t → ∀ (j : Nat), j < 4 → Right t.mem j := by
  induction n with
  | zero =>
    intro l t hl _ b; have : l = [] := List.eq_nil_of_length_eq_zero hl
    subst this; exact after_nil (Q := fun t => ∀ (j : Nat), j < 4 → Right t.mem j) w0 t b
  | succ n ih =>
    intro l u hl hr bo
    obtain ⟨l', r, rfl⟩ : ∃ l' r, l = l' ++ [r] := ⟨l.dropLast, l.getLast (by intro e; subst e; simp at hl), (List.dropLast_concat_getLast _).symm⟩
    rw [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at bo; obtain ⟨t, h1, ob⟩ := exec_snoc bo
    have wt := ih l' t (by simpa using hl) (fun q hq => hr q (List.mem_append_left _ hq)) h1
    obtain ⟨hk, f⟩ := hr r (by simp); obtain ⟨k, a, b, c⟩ := r; obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b c; rw [e1, e2, e3, e4] at ob; dsimp only at hk
    rw [Nat.mod_eq_of_lt (show k.toNat < 4294967296 by omega)] at ob
    exact fun j hj => right_last hj (extra_kept hk f wt ob) (wt j hj)
/-- the next one of the records -/
theorem nth_record {l : List Rec} {o c o' : List UInt8} (e : l.flatMap enc = o ++ (c ++ o')) (q : o.length % 16 = 0) (lc : c.length = 16) : ∃ (l1 : List Rec) (r : Rec) (l2 : List Rec), (l = l1 ++ r :: l2) ∧ (o = l1.flatMap enc) ∧ (c = enc r) ∧ (o' = l2.flatMap enc) := by
  have h1 := first_records e q
  have h2 : (l.drop (o.length / 16)).flatMap enc = c ++ o' := by
    have h : l.flatMap enc = (l.take (o.length / 16)).flatMap enc ++ (l.drop (o.length / 16)).flatMap enc := by rw [← List.flatMap_append, List.take_append_drop]
    rw [← h1, e] at h; exact (List.append_cancel_left h).symm
  cases hd : l.drop (o.length / 16) with
  | nil => rw [hd] at h2; have := congrArg List.length h2; rw [List.length_append, lc] at this; simp at this; omega
  | cons r l2 =>
    rw [hd, List.flatMap_cons] at h2; obtain ⟨e1, e2⟩ := List.append_inj h2 (by rw [enc_length, lc])
    exact ⟨_, r, l2, by rw [← hd, List.take_append_drop], h1, e1.symm, e2.symm⟩
/-- what the base may rely on, whatever `sys` was in: only for record 9 it must be known that the page tables are right. `o`: the records that are done, `c`: the next one, `o'`: what is left -/
theorem orders_of {s t : State} (who : (g s.next 14).toNat ≤ 3) (w : goes (g s.next 4).toNat → ∀ (j : Nat), j < 4 → Right s.mem j)
    {o c o' : List UInt8} (e : m s.next = o ++ (c ++ o')) (q : o.length % 16 = 0) (lc : c.length = 16) (x : Exec o s t) :
    (field c 0 3 = 11 → field c 0 2 % 8 = 0) ∧ (field c 0 3 = 13 → (0x8000 ≤ field c 0 1) ∧ (field c 0 1 + field c 0 2 ≤ 0xA000)) ∧ (field c 0 3 = 3 → field c 0 0 = 0 → o' = []) ∧
    (field c 0 3 = 9 → ∃ (j : Nat), (j < 4) ∧ (field c 0 0 = PRC j) ∧ (field c 0 1 = TAB j) ∧ (Right t.mem j)) := by
  -- the record is one of the list, and `Fine`
  have fine : ∃ (r : Rec), (c = enc r) ∧ (Fine (goes (g s.next 4).toNat) r) ∧ (r.1 = 3 → r.2.1.toNat % 4294967296 = 0 → o' = []) := by
    rcases m_shut s.next with ⟨l, e1, h⟩ | ⟨p, z, ⟨l, e1, h⟩, fz, e2⟩
    · obtain ⟨l1, r, l2, rfl, _, ec, _⟩ := nth_record (e1.symm.trans e) q lc
      obtain ⟨f, n⟩ := h r (by simp); exact ⟨r, ec, f, fun a b => absurd b (n a)⟩
    · have e3 : (l ++ [z]).flatMap enc = o ++ (c ++ o') := by rw [← e, e2, e1]; simp
      obtain ⟨l1, r, l2, el, _, ec, eo⟩ := nth_record e3 q lc
      rcases List.eq_nil_or_concat l2 with rfl | ⟨l3, y, rfl⟩
      · obtain ⟨_, rz⟩ := List.append_inj' el rfl; cases rz; exact ⟨_, ec, fz, fun _ _ => eo⟩
      · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at el; obtain ⟨el, _⟩ := List.append_inj' el rfl
        obtain ⟨f, n⟩ := h r (by rw [el]; simp); exact ⟨r, ec, f, fun a b => absurd b (n a)⟩
  obtain ⟨⟨k, a, b, n⟩, ec, ⟨hk, f11, f13, f9⟩, f3⟩ := fine; obtain ⟨e1, e2, e3, e4⟩ := field_enc k a b n
  dsimp only at hk f11 f13 f9 f3
  have up : ∀ (z : UInt64), z.toNat < 256 → k.toNat % 4294967296 = z.toNat → k = z := fun z _ h => UInt64.toNat_inj.1 (by omega)
  rw [ec, e1, e2, e3, e4]
  refine ⟨fun h => f11 (up 11 (by decide) h), fun h => f13 (up 13 (by decide) h), fun h => f3 (up 3 (by decide) h), fun h => ?_⟩
  have go := f9 (up 9 (by decide) h)
  replace w := w go
  obtain ⟨l, el, hl⟩ := goes_tame who go
  obtain ⟨l1, r, l2, rfl, eo, ec', _⟩ := nth_record (el.symm.trans e) q lc
  obtain ⟨hk', f⟩ := hl r (by simp); obtain ⟨k', a', b', n'⟩ := r; obtain ⟨g1, g2, g3, _⟩ := field_enc k' a' b' n'
  rw [← ec', ec, e1] at g1; rw [← ec', ec, e2] at g2; rw [← ec', ec, e3] at g3; dsimp only at hk'
  obtain ⟨j, hj, p1, p2⟩ := f.2.2.2.2.1 (UInt64.toNat_inj.1 (show k'.toNat = 9 by omega)); dsimp only at p1 p2
  exact ⟨j, hj, g2.trans p1, g3.trans p2, records_right w l1.length l1 t rfl (fun r hr => hl r (List.mem_append_left _ hr)) (by rw [← eo]; exact x) j hj⟩
/-- **what the base may rely on**: `o`: the records that are done, `c`: the next one, `o'`: what is left -/
theorem orders {M : Mem} {B T R : Nat} {D : Nat → Nat → List UInt8} {s t : State} (hB : B + 0x200000 < 18446744073709551616) (hR : R = T) (hr : R + 0x12000000 < 18446744073709551616) (S : Stage M B T R D s)
    {o c o' : List UInt8} (e : m s.next = o ++ (c ++ o')) (q : o.length % 16 = 0) (lc : c.length = 16) (x : Exec o s t) :
    (field c 0 3 = 11 → field c 0 2 % 8 = 0) ∧ (field c 0 3 = 13 → (0x8000 ≤ field c 0 1) ∧ (field c 0 1 + field c 0 2 ≤ 0xA000)) ∧ (field c 0 3 = 3 → field c 0 0 = 0 → o' = []) ∧
    (field c 0 3 = 9 → ∃ (j : Nat), (j < 4) ∧ (field c 0 0 = PRC j) ∧ (field c 0 1 = TAB j) ∧ (Right t.mem j)) := by
  have no : ∀ {E : Mem → Prop} {Z : Prop} {L : Rights} {d : Nat}, Good E Z L D d s → ¬ goes (n8 s.mem (CEL + 32)) → ((g s.next 14).toNat ≤ 3) ∧ (goes (g s.next 4).toNat → ∀ (j : Nat), j < 4 → Right s.mem j) := fun G h => ⟨by rw [cell G 14 (by decide)]; exact G.inv.who, fun go => (h (by have c := cell G 4 (by decide); rw [← show (g s.next 4).toNat = n8 s.mem (CEL + 32) from c]; exact go)).elim⟩
  suffices z : ((g s.next 14).toNat ≤ 3) ∧ (goes (g s.next 4).toNat → ∀ (j : Nat), j < 4 → Right s.mem j) from orders_of z.1 z.2 e q lc x
  cases S with
  | begins G f => exact no G (by rw [f]; unfold goes; decide)
  | first d G f => exact no G (by rw [f]; unfold goes; decide)
  | tables d i _ G f => exact no G (by rw [f]; unfold goes; decide)
  | gates d G f => exact no G (by rw [f]; unfold goes; decide)
  | search d G f => exact no G (by rcases f with f | f <;> rw [f] <;> unfold goes <;> decide)
  | mark d G f => exact no G (by rw [f]; unfold goes; decide)
  | limits d G f => exact no G (by rw [f]; unfold goes; decide)
  | runs d L G => exact ⟨by rw [cell G 14 (by decide)]; exact G.inv.who, fun _ j hj => right_of hB hR hr _ G.inv.more.1 j hj⟩
end Sys
