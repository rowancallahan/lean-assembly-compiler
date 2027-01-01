-- SPDX-License-Identifier: GPL-2.0-only
import Guarded
/-! # The output of `sys` is short
`m_short`: for every input at most 540000 bytes: 2 MiB is its place in the base (REC in base.lean), and behind it lie the block buffer and the base's own numbers, on which all rights hang. The bound comes from the rules in sys.lean alone, not from a limit of nano's lists. -/
namespace Sys
section
variable {x o : List UInt8}
theorem rcd_l (x : List UInt8) (k a b c : UInt64) (o : List UInt8) : (rcd x k a b c o).length = o.length + 16 := by rw [rcd_eq, List.length_append, enc_length]
/-- counts the records of a function without a choice -/
macro "count" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| simp only [cp, pk, ce, run, zer, halt, load, fetch, store, nxt, say, raw, rcd_l, Nat.add_assoc, Nat.reduceAdd, $ts,*])
theorem clean_l : (clean x o).length = o.length + 112 := by unfold clean; count []
theorem prompt_l' : (prompt x o).length = o.length + 272 := by unfold prompt; count [clean_l]
theorem bad_l' {k : UInt64} : (bad x k o).length = o.length + 336 := by unfold bad; count [prompt_l']
theorem leave_l : (leave x o).length = o.length + 80 := by unfold leave; count []
theorem quit_l {k : UInt64} : (quit x k o).length = o.length + 144 := by unfold quit; count [leave_l]
theorem ask_l' {n : UInt64} : (ask x n o).length = o.length + 112 := by unfold ask; count []
theorem go_l {i : UInt64} : (go x i o).length = o.length + 80 := by unfold go; count []
theorem reg_l {i r s : UInt64} : (reg x i r s o).length = o.length + 16 := by unfold reg; count []
theorem begin_l {i n : UInt64} : (begin' x i n o).length = o.length + 288 := by unfold begin'; count [go_l, reg_l]
theorem answer_l {r : UInt64} : (answer x r o).length = o.length + 96 := by unfold answer; count [go_l, reg_l]
theorem told_l : (told x o).length = o.length + 96 := by unfold told; count [go_l]
theorem tables_l {i : UInt64} : (tables x i o).length = o.length + 208 := by unfold tables; count []
/-- the same behind a choice: each way ends with a number -/
macro "ways" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (repeat' split) <;> (try count [clean_l, prompt_l', bad_l', leave_l, quit_l, ask_l', go_l, reg_l, begin_l, answer_l, told_l, tables_l, $ts,*]) <;> omega)
theorem empty_l : (empty x o).length = o.length + 4096 := by
  have all : ∀ (n : Nat) (o : List UInt8), (looks n x o).length = o.length + 16 * n := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun o => by unfold looks; rw [ih, rcd_l]; omega
  unfold empty; rw [all, rcd_l]
theorem settled_s : (settled x o).length ≤ o.length + 4600 := by unfold settled; ways [empty_l]
theorem key_s : (key x o).length ≤ o.length + 400 := by unfold key; dsimp only; ways []
theorem note_s : (note x o).length ≤ o.length + 64 := by unfold note; ways []
theorem name_s {p : UInt64} : (name x p o).length ≤ o.length + 400 := by delta name; extract_lets e d t; ways []
theorem if_s {c : Prop} [Decidable c] {a b : List UInt8} {n : Nat} (h : a.length ≤ n) (k : b.length ≤ n) : (if c then a else b).length ≤ n := by split; exact h; exact k
theorem rights_s (n : Nat) : ∀ {p r w : UInt64} {o : List UInt8}, (rights n x p r w o).length ≤ o.length + 32 * n + 432 := by
  induction n with
  | zero => intro p r w o; unfold rights; count [bad_l']; omega
  | succ n ih =>
    intro p r w o; unfold rights; extract_lets e z k a q
    refine if_s ?_ ?_
    · refine if_s ?_ (if_s ?_ ?_)
      · count [bad_l']; omega
      all_goals (refine Nat.le_trans ih ?_; show (pk x _ _ (pk x _ _ o)).length + _ + _ ≤ _; count []; omega)
    · refine Nat.le_trans name_s ?_; count []; omega
theorem front_s : (front x o).length ≤ o.length + 992 := by unfold front; refine if_s (Nat.le_trans (rights_s 17) ?_) (Nat.le_trans (rights_s 17) (by omega)); count []; omega
theorem again_s : (again x o).length ≤ o.length + 992 := by unfold again; refine if_s front_s ?_; count []; omega
theorem line_s : (line x o).length ≤ o.length + 400 := by unfold line; ways []
theorem fat_s : (fat x o).length ≤ o.length + 4600 := by unfold fat; dsimp only; ways [empty_l]
theorem more_s : (more x o).length ≤ o.length + 400 := by unfold more; dsimp only; ways []
theorem file_s (n : Nat) : ∀ {p s j a e : UInt64} {o : List UInt8}, (file n x p s j a e o).length ≤ o.length + 32 * n := by
  induction n with
  | zero => intro p s j a e o; unfold file; omega
  | succ n ih =>
    intro p s j a e o; unfold file; split
    · split
      · exact Nat.le_trans ih (by omega)
      · refine Nat.le_trans ih ?_; count []; omega
    · omega
theorem early_l : (early x o).length ≤ o.length + 4600 := by unfold early; rw [empty_l]; ways []
theorem program_s : (program x o).length ≤ o.length + 275000 := by
  unfold program; split
  · count []; omega
  · count [begin_l]; have := file_s (x := x) 8192 (p := 518) (s := 0) (j := 0) (a := mEM x 0) (e := mEM x 0 + b4 x 514) (o := zer x (mEM x 0) 0x4000000 (early x o)); have := early_l (x := x) (o := o); simp only [zer, rcd_l] at *; omega
theorem over_s {s : UInt64} : (over x s o).length ≤ o.length + 400 := by unfold over; dsimp only; ways []
theorem take_s : (take x o).length ≤ o.length + 32 := by unfold take; dsimp only; ways []
theorem gives_l {k : UInt64} : (hand x k o).length = o.length + 128 := by unfold hand; count [go_l, reg_l]
theorem waits_s : (waits x o).length ≤ o.length + 500 := by unfold waits; dsimp only; have := take_s (x := x) (o := o); ways [gives_l]
theorem asks_s : (asks x o).length ≤ o.length + 500 := by
  unfold asks; dsimp only; split
  · exact Nat.le_trans over_s (by omega)
  · ways []
theorem child_s : (child x o).length ≤ o.length + 500 := by delta child; extract_lets i c n p q; ways []
theorem left_s : (left x o).length ≤ o.length + 700 := by
  have q : (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o).length ≤ o.length + 32 := by ways []
  unfold left; dsimp only; generalize (if g x 15 == 0 then ce x 15 (rg x 22) (ce x 16 (rg x 22) o) else o) = q' at q ⊢
  split
  · count []; omega
  split
  · count [go_l]; omega
  split
  · refine Nat.le_trans over_s ?_; count []; omega
  split
  · count [quit_l]; ways []
  split
  · count []; omega
  split
  · count []; omega
  · exact Nat.le_trans asks_s (by omega)
theorem resume_s : (resume x o).length ≤ o.length + 400 := by unfold resume; have := take_s (x := x) (o := o); ways []
theorem disk_s {i : UInt64} : (disk x i o).length ≤ o.length + 400 := by unfold disk; ways []
theorem made_s : (made x o).length ≤ o.length + 400 := by unfold made; dsimp only; ways []
theorem gates_s : (gates x o).length ≤ o.length + 400 := by unfold gates; ways []
theorem limits_s : (limits x o).length ≤ o.length + 700 := by
  unfold limits; extract_lets l z; refine if_s (if_s ?_ ?_) ?_
  · rw [prompt_l']; refine Nat.le_trans (Nat.add_le_add_right note_s _) ?_; count []; omega
  · count []; omega
  · count []; omega
theorem dev_s : (dev x o).length ≤ o.length + 400 := by
  unfold dev; split
  · count []; omega
  · exact disk_s
theorem mark_s : (mark x o).length ≤ o.length + 400 := by
  unfold mark; dsimp only; split
  · ways []
  · exact disk_s
theorem grant_s : (grant x o).length ≤ o.length + 500 := by unfold grant; ways []
/-- **the bound** -/
theorem m_short (x : List UInt8) : (m x).length ≤ 540000 := by
  have l : ∀ {f : List UInt8} (K : Nat), f.length ≤ ([] : List UInt8).length + K → K ≤ 540000 → f.length ≤ 540000 := fun K h k => by rw [List.length_nil] at h; omega
  have e : ∀ {f : List UInt8} (K : Nat), f.length = ([] : List UInt8).length + K → K ≤ 540000 → f.length ≤ 540000 := fun K h k => l K (Nat.le_of_eq h) k
  unfold m; dsimp only
  refine if_s (l 700 left_s (by omega)) (if_s (l 400 resume_s (by omega)) (if_s (if_s (e 144 quit_l (by omega)) (if_s (l 500 waits_s (by omega)) (l 532 (Nat.le_trans asks_s (by have := take_s (x := x) (o := []); omega)) (by omega)))) (if_s (l 500 child_s (by omega)) ?_)))
  refine if_s (l 400 key_s (by omega)) (if_s (l 400 line_s (by omega)) (if_s (l 992 again_s (by omega)) (if_s (l 4600 fat_s (by omega)) (if_s (l 400 more_s (by omega)) (if_s (l 275000 program_s (by omega)) ?_)))))
  refine if_s (e 80 (by count []) (by omega)) (if_s (e 208 tables_l (by omega)) (if_s (l 400 made_s (by omega)) (if_s (l 400 gates_s (by omega)) ?_)))
  refine if_s (l 400 dev_s (by omega)) (if_s (l 400 mark_s (by omega)) (if_s (l 400 disk_s (by omega)) (if_s (l 700 limits_s (by omega)) (if_s (l 500 grant_s (by omega)) (if_s (l 4600 settled_s (by omega)) (e 16 (by count []) (by omega)))))))
end
end Sys
