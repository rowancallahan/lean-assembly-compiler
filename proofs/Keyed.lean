-- SPDX-License-Identifier: GPL-2.0-only
import Enter
/-! # From the keys to the rights
`typed_keys`: the prompt has come, these keys were pressed, then Enter: three rounds later the rights are those that the line of these keys means (spec/Typing.lean), or the prompt is back. A key is what the firmware reported: it stands in cell 2. -/
set_option autoImplicit false
namespace Sys.Keyed
open Sys
open Sandbox (Space Rights Layout pressed)
/-! ## Each new prompt has an empty line -/
/-- how an output ends: with a prompt, with another state than 3, or the machine stops; and before the states 11 and 12 there is a look for a key -/
def Ends (x o : List UInt8) : Prop := (∃ (o' : List UInt8), o = prompt x o') ∨ (∃ (f a n : UInt64) (o' : List UInt8), (f ≠ 3) ∧ (n.toNat ≤ 16777216) ∧ (f = 11 ∨ f = 12 → ∃ (b : UInt64) (o2 : List UInt8), o' = rcd x 12 b 0 0 o2) ∧ (o = nxt x f a n o')) ∨ (∃ (o' : List UInt8), o = halt x o')
section
variable {x o : List UInt8}
theorem nxt_e {f a n : UInt64} (h : f ≠ 3) (hn : n.toNat ≤ 16777216) (w : (f ≠ 11) ∧ (f ≠ 12) := by decide) : Ends x (nxt x f a n o) := .inr (.inl ⟨f, a, n, o, h, hn, fun e => e.elim (fun e => absurd e w.1) fun e => absurd e w.2, rfl⟩)
theorem look_e {f a n b : UInt64} (h : f ≠ 3) (hn : n.toNat ≤ 16777216) : Ends x (nxt x f a n (rcd x 12 b 0 0 o)) := .inr (.inl ⟨f, a, n, _, h, hn, fun _ => ⟨b, o, rfl⟩, rfl⟩)
theorem halt_e : Ends x (halt x o) := .inr (.inr ⟨o, rfl⟩)
theorem prompt_e : Ends x (prompt x o) := .inl ⟨o, rfl⟩
theorem bad_e {k : UInt64} : Ends x (bad x k o) := prompt_e
theorem leave_e : Ends x (leave x o) := nxt_e (by decide) (by decide)
theorem quit_e {k : UInt64} : Ends x (quit x k o) := leave_e
theorem ask_e {n : UInt64} : Ends x (ask x n o) := nxt_e (by decide) (by decide)
theorem go_e {i : UInt64} : Ends x (go x i o) := nxt_e (by decide) (by decide)
theorem answer_e {r : UInt64} : Ends x (answer x r o) := go_e
theorem told_e : Ends x (told x o) := go_e
theorem begin_e {i n : UInt64} : Ends x (begin' x i n o) := go_e
theorem tables_e {i : UInt64} : Ends x (tables x i o) := nxt_e (by decide) (by decide)
syntax "lastly" : tactic
macro_rules | `(tactic| lastly) => `(tactic| repeat' (first | with_reducible exact halt_e | with_reducible exact prompt_e | with_reducible exact bad_e | with_reducible exact leave_e | with_reducible exact quit_e | with_reducible exact ask_e | with_reducible exact go_e | with_reducible exact answer_e | with_reducible exact told_e | with_reducible exact begin_e | with_reducible exact tables_e | with_reducible exact nxt_e (by decide) (by decide) | with_reducible exact look_e (by decide) (by decide) | split))
theorem over_e {s : UInt64} : Ends x (over x s o) := by unfold over; dsimp only; lastly
theorem waits_e : Ends x (waits x o) := by unfold waits hand; dsimp only; lastly
theorem asks_e : Ends x (asks x o) := by
  unfold asks; dsimp only; repeat' split
  all_goals first | with_reducible exact over_e | lastly
theorem left_e : Ends x (left x o) := by
  unfold left; dsimp only; repeat' split
  all_goals first | with_reducible exact over_e | with_reducible exact asks_e | lastly
theorem resume_e : Ends x (resume x o) := by unfold resume; lastly
theorem child_e : Ends x (child x o) := by unfold child; dsimp only; lastly
theorem line_e : Ends x (line x o) := by unfold line; lastly
theorem name_e {p : UInt64} : Ends x (name x p o) := by unfold name; dsimp only; lastly
theorem rights_e (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), Ends x (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o; exact bad_e
  | succ n ih => intro p r w o; unfold rights; dsimp only; repeat' split
                 all_goals first | with_reducible exact ih _ _ _ _ | with_reducible exact name_e | lastly
theorem front_e : Ends x (front x o) := by unfold front; split <;> exact rights_e _ _ _ _ _
theorem again_e : Ends x (again x o) := by unfold again; split; exact front_e; exact halt_e
theorem fat_e (h : (g x 1).toNat ≤ 16777216) : Ends x (fat x o) := by
  unfold fat; dsimp only; repeat' split
  all_goals first | with_reducible exact nxt_e (by decide) h | lastly
theorem more_e : Ends x (more x o) := by unfold more; dsimp only; lastly
theorem program_e : Ends x (program x o) := by unfold program; lastly
theorem made_e : Ends x (made x o) := by unfold made; dsimp only; lastly
theorem gates_e : Ends x (gates x o) := by unfold gates; lastly
theorem disk_e {i : UInt64} : Ends x (disk x i o) := by unfold disk; lastly
theorem dev_e : Ends x (dev x o) := by
  unfold dev; split
  · lastly
  · exact disk_e
theorem mark_e : Ends x (mark x o) := by
  unfold mark; dsimp only; split
  · lastly
  · exact disk_e
theorem limits_e : Ends x (limits x o) := by unfold limits; extract_lets l z; lastly
theorem grant_e : Ends x (grant x o) := by unfold grant; lastly
theorem settled_e : Ends x (settled x o) := by unfold settled; lastly
theorem ite_e {a b : List UInt8} {c : Prop} [Decidable c] (h : c → Ends x a) (k : ¬ c → Ends x b) : Ends x (if c then a else b) := by
  split
  · rename_i e; exact h e
  · rename_i e; exact k e
/-- the key round is another matter, unless the key is Enter -/
theorem m_ends (h : (g x 1).toNat ≤ 16777216) (f : (g x 4).toNat ≠ 3 ∨ (g x 2).toNat = 13) : Ends x (m x) := by
  unfold m; dsimp only
  refine ite_e (fun _ => left_e) fun _ => ite_e (fun _ => resume_e) fun _ => ite_e (fun _ => ite_e (fun _ => quit_e) fun _ => ite_e (fun _ => waits_e) fun _ => asks_e) fun _ => ite_e (fun _ => child_e) fun _ => ?_
  refine ite_e (fun e => ?_) fun _ => ite_e (fun _ => line_e) fun _ => ite_e (fun _ => again_e) fun _ => ite_e (fun _ => fat_e h) fun _ => ite_e (fun _ => more_e) fun _ => ite_e (fun _ => program_e) fun _ => ?_
  · have k : g x 2 = 13 := by
      rcases f with f | f
      · exact absurd (congrArg UInt64.toNat (beq_iff_eq.1 e)) f
      · exact UInt64.toNat_inj.1 f
    unfold key; dsimp only; rw [k, if_pos (by decide)]; lastly
  exact ite_e (fun _ => nxt_e (by decide) (by decide)) fun _ => ite_e (fun _ => tables_e) fun _ => ite_e (fun _ => made_e) fun _ => ite_e (fun _ => gates_e) fun _ => ite_e (fun _ => dev_e) fun _ => ite_e (fun _ => mark_e) fun _ => ite_e (fun _ => disk_e) fun _ => ite_e (fun _ => limits_e) fun _ => ite_e (fun _ => grant_e) fun _ => ite_e (fun _ => settled_e) fun _ => halt_e
end
/-- the letters typed so far, how many of them count, and the last block of the disk -/
def Row (c : Nat) (l : List UInt8) (e : Nat) (m : Mem) : Prop := (n8 m (CEL + 96) = c) ∧ (∀ (i : Nat), i < l.length → m (LIN + i) = l.getD i 0) ∧ (n8 m (CEL + 80) = e)
theorem Row.line {l : List UInt8} {e : Nat} {s : State} (h : Row l.length l e s.mem) : lineOf s = l := by
  unfold lineOf; rw [h.1]; apply List.ext_getElem (by simp [slice]); intro i i1 i2
  simp only [slice, List.getElem_map, List.getElem_range]; rw [h.2.1 i i2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2]; rfl
/-- a write that touches neither -/
theorem Row.keep {l : List UInt8} {e : Nat} {m m' : Mem} {c : Nat} (q : Row c l e m) (hl : l.length ≤ 200) {a n : Nat} (h : ∀ (i : Nat), (i < a ∨ a + n ≤ i) → m' i = m i) (r : a + n ≤ 18874448 ∨ (18874456 ≤ a ∧ a + n ≤ 18874464) ∨ (18874472 ≤ a ∧ a + n ≤ 20058112)) : Row c l e m' := by
  have e1 : LIN = 20058112 := rfl
  have e2 : CEL = 18874368 := rfl
  exact ⟨(n8_congr fun j hj => h _ (by omega)).trans q.1, fun i hi => (h _ (by omega)).trans (q.2.1 i hi), (n8_congr fun j hj => h _ (by omega)).trans q.2.2⟩
section
variable {x o : List UInt8} {s : State} {l : List UInt8} {e c : Nat}
theorem prog_row {n : UInt64} (hl : l.length ≤ 200) (h : After o s (fun t => Row c l e t.mem)) : After (run x 1 n o) s (fun t => Row c l e t.mem) :=
  prog_st (.inl rfl) h fun m m' out q _ _ _ _ k => by
    have e1 : LIN = 20058112 := rfl
    have e2 : CEL = 18874368 := rfl
    exact ⟨(n8_congr fun j hj => k _ (by omega) (by omega)).trans q.1, fun i hi => (k _ (by omega) (by omega)).trans (q.2.1 i hi), (n8_congr fun j hj => k _ (by omega) (by omega)).trans q.2.2⟩
theorem say_row {k a b : UInt64} (hl : l.length ≤ 200) (h : After o s (fun t => Row c l e t.mem)) : After (say x k a b o) s (fun t => Row c l e t.mem) :=
  print_st (prog_row hl (pk_st (pk_st h fun _ _ q k _ => q.keep hl k (by decide)) fun _ _ q k _ => q.keep hl k (by decide)))
theorem raw_row {a b : UInt64} (hl : l.length ≤ 200) (h : After o s (fun t => Row c l e t.mem)) : After (raw x a 1 b o) s (fun t => Row c l e t.mem) :=
  print_st (prog_row hl (cp_st (pk_st h fun _ _ q k _ => q.keep hl k (by decide)) fun _ _ q k _ => q.keep hl k (by decide)))
theorem wait_row (hl : l.length ≤ 200) (h : After o s (fun t => Row c l e t.mem)) : After (rcd x 5 0 0 0 o) s (fun t => Row c l e t.mem) :=
  after_rcd h fun t u q ob => by
    simp [Obey] at ob; exact q.keep hl (a := CEL + 16) (n := 8) ob.2.2 (by decide)
/-- and the next round reads a key again -/
theorem again (hl : l.length ≤ 200) (h : After o s (fun t => Row c l e t.mem)) : After (nxt x 3 0 0 (rcd x 5 0 0 0 o)) s (fun t => (phase t = 3) ∧ (Row c l e t.mem)) :=
  after_mono (nxt_st (f := 3) (a := 0) (n := 0) (Q := Row c l e) (by decide) (.inl rfl) (wait_row hl h)) fun t ⟨m, q, f, k, _⟩ => by
    have e1 : LIN = 20058112 := rfl
    have e2 : CEL = 18874368 := rfl
    have z : (0 : UInt64).toNat = 0 := rfl
    rw [z] at k; exact ⟨f, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q.1, fun i hi => (k _ (by omega) (by omega)).trans (q.2.1 i hi), (n8_congr fun j hj => k _ (by omega) (by omega)).trans q.2.2⟩
end
theorem press_len (l : List UInt8) (k : Nat) (h : l.length ≤ 200) : (Sandbox.press l k).length ≤ 200 := by
  unfold Sandbox.press; split
  · simp; omega
  split
  · simp; omega
  · exact h
theorem press_plain (l : List UInt8) (k : Nat) (h : 0 ∉ l) : 0 ∉ Sandbox.press l k := by
  unfold Sandbox.press; split
  · exact fun m => h (List.dropLast_subset _ m)
  split
  · rename_i q; intro m; rcases List.mem_append.1 m with m | m
    · exact h m
    · have := congrArg UInt8.toNat (List.mem_singleton.1 m); simp at this; omega
  · exact h
section
variable {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : State} {l : List UInt8} {e : Nat}
/-- **one key**, not Enter -/
theorem key_round (G : Good E Z L D d s) (f : phase s = 3) (k : n8 s.mem (CEL + 16) ≠ 13) (h : Row l.length l e s.mem) (hl : l.length ≤ 200) :
    After (m s.next) s (fun t => (phase t = 3) ∧ (Row (Sandbox.press l (n8 s.mem (CEL + 16))).length (Sandbox.press l (n8 s.mem (CEL + 16))) e t.mem)) := by
  have c : ∀ (i : UInt64), i.toNat < 64 → (g s.next i).toNat = n8 s.mem (CEL + 8 * i.toNat) := fun i hi => cell G i hi
  have c2 : (g s.next 2).toNat = n8 s.mem (CEL + 16) := c 2 (by decide)
  have c12 : (g s.next 12).toNat = l.length := (c 12 (by decide)).trans h.1
  rw [m_3 ((c 4 (by decide)).trans f), ← c2]; rw [← c2] at k; unfold key; dsimp only
  generalize s.next = x at *; generalize g x 2 = k' at *; generalize g x 12 = n at *; clear c c2
  have h0 : After [] s (fun t => Row l.length l e t.mem) := after_nil h
  have b0 : ¬ (k' == 13) = true := by rw [beq_iff_eq]; intro q; exact k (by rw [q]; rfl)
  rw [if_neg b0]
  have e8 : ((k' == 8) = true) ↔ (k'.toNat = 8) := by rw [beq_iff_eq, ← UInt64.toNat_inj]; rfl
  have en : (0 < n) ↔ (0 < l.length) := by rw [UInt64.lt_iff_toNat_lt, c12]; rfl
  have e1 : LIN = 20058112 := rfl
  have e2 : CEL = 18874368 := rfl
  by_cases a : (k'.toNat = 8) ∧ (0 < l.length)
  · rw [if_pos (by rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨e8.2 a.1, en.2 a.2⟩)]; unfold Sandbox.press; rw [if_pos a.1]
    have n1 : (n - 1).toNat = l.dropLast.length := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega), c12]; simp
    refine again (by simp; omega) (pk_st (Q := Row l.length l e) (say_row hl h0) fun m m' q h g => ?_)
    have ea : (cEL x + 8 * 12).toNat % 4294967296 = 18874464 := by simp only [cEL]; decide
    rw [ea] at h g; refine ⟨by rw [e2]; exact g.trans n1, fun i hi => ?_, (n8_congr fun j hj => h _ (by omega)).trans q.2.2⟩
    rw [h _ (by omega), q.2.1 i (by simp at hi; omega)]; simp only [List.length_dropLast] at hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_dropLast, if_pos hi]
  rw [if_neg (by rw [Bool.and_eq_true, decide_eq_true_eq, e8, en]; exact a)]
  by_cases b : (32 ≤ k'.toNat) ∧ (k'.toNat ≤ 126) ∧ (l.length < 200)
  · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, c12]; exact ⟨⟨b.1, b.2.1⟩, b.2.2⟩)]
    unfold Sandbox.press; rw [if_neg (by omega), if_pos b]
    have n1 : (n + 1).toNat = (l ++ [k'.toNat.toUInt8]).length := by rw [UInt64.toNat_add, c12]; simp; omega
    have an : (lIN x + n).toNat % 4294967296 = 20058112 + l.length := by unfold lIN; rw [UInt64.toNat_add, c12]; simp only [UInt64.reduceToNat]; omega
    have ll : (l ++ [k'.toNat.toUInt8]).length = l.length + 1 := by simp
    -- the letter lies behind the line, but does not count yet
    have hk : After (pk x (lIN x + n) k' []) s (fun t => Row l.length (l ++ [k'.toNat.toUInt8]) e t.mem) := pk_st h0 fun m m' q h g => by
      rw [an] at h g; refine ⟨(n8_congr fun j hj => h _ (by omega)).trans q.1, fun i hi => ?_, (n8_congr fun j hj => h _ (by omega)).trans q.2.2⟩
      rcases Nat.lt_or_ge i l.length with lt | ge
      · rw [h _ (by omega), q.2.1 i lt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left lt]
      · have : i = l.length := by omega
        subst this; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]; simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        apply UInt8.toNat_inj.1; unfold n8 at g; rw [e1, UInt8.toNat_ofNat']; have := (m' (20058112 + l.length)).toNat_lt; omega
    refine again (by omega) (pk_st (Q := Row l.length (l ++ [k'.toNat.toUInt8]) e) (raw_row (by omega) hk) fun m m' q h g => ?_)
    have ea : (cEL x + 8 * 12).toNat % 4294967296 = 18874464 := by simp only [cEL]; decide
    rw [ea] at h g; exact ⟨by rw [e2]; exact g.trans n1, fun i hi => (h _ (by omega)).trans (q.2.1 i hi), (n8_congr fun j hj => h _ (by omega)).trans q.2.2⟩
  · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, c12]; exact fun q => b ⟨q.1.1, q.1.2, q.2⟩)]
    have p : Sandbox.press l k'.toNat = l := by
      unfold Sandbox.press; split
      · rename_i q; have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [this]; rfl
      · rfl
    rw [p]; exact again hl h0
end
/-! ## From the prompt to the rights -/
/-- the key that `sys` sees in this round: record 5 put it into cell 2 -/
def keyOf (s : State) : Nat := n8 s.mem (CEL + 16)
/-- from `p` on these keys came, one in each round, and none of them was Enter; now it is `s` -/
inductive Keys (p : State) : List Nat → State → Prop
  | none : Keys p [] p
  | more {ks : List Nat} {s t : State} : Keys p ks s → (keyOf s ≠ 13) → Round s t → Keys p (ks ++ [keyOf s]) t
/-- in `p` a new prompt has come: the round before was not one for a key, or its key was Enter -/
def Fresh (b p : State) : Prop := ∃ (q : State), (Rounds b q) ∧ (Round q p) ∧ (phase q ≠ 3 ∨ keyOf q = 13) ∧ (phase p = 3)
theorem long {b s : State} (B : Start b) (r : Rounds b s) : ((g s.next 1).toNat ≤ 16777216) ∧ ((g s.next 4).toNat = phase s) ∧ ((g s.next 2).toNat = keyOf s) := by
  have w : ∀ {E : Mem → Prop} {Z : Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat}, Good E Z L D d s → ((g s.next 1).toNat ≤ 16777216) ∧ ((g s.next 4).toNat = phase s) ∧ ((g s.next 2).toNat = keyOf s) :=
    fun G => ⟨by rw [cell G 1 (by decide)]; exact G.inv.long, cell G 4 (by decide), cell G 2 (by decide)⟩
  cases always r B with
  | begins G e => exact w G
  | first d G e => exact w G
  | tables d i _ G e => exact w G
  | gates d G e => exact w G
  | search d G e => exact w G
  | mark d G e => exact w G
  | limits d G e => exact w G
  | runs d L G => exact w G
theorem prompt_empty {x o : List UInt8} {s : State} : After (prompt x o) s (fun t => n8 t.mem (CEL + 96) = 0) := by
  have e2 : CEL = 18874368 := rfl
  let Q : Mem → Prop := fun m => n8 m (CEL + 96) = 0
  have h1 : After (ce x 12 0 (say x 1 0 10 (clean x o))) s (fun t => Q t.mem) := pk_st (Q := fun _ => True) (yes _ s) fun m m' _ h g => g
  have h2 : After (rcd x 5 0 0 0 (ce x 12 0 (say x 1 0 10 (clean x o)))) s (fun t => Q t.mem) := after_rcd h1 fun t u q ob => by
    simp [Obey] at ob; exact (n8_congr fun j hj => ob.2.2 _ (by omega)).trans q
  unfold prompt; exact after_mono (nxt_st (f := 3) (a := 0) (n := 0) (Q := Q) (by decide) (.inl rfl) h2) fun t ⟨m, q, _, k, _⟩ => by
    have z : (0 : UInt64).toNat = 0 := rfl
    rw [z] at k; exact (n8_congr fun j hj => k _ (by omega) (by omega)).trans q
theorem nxt_phase {x o : List UInt8} {s : State} {f a n : UInt64} (hn : n.toNat ≤ 16777216) : After (nxt x f a n o) s (fun t => phase t = f.toNat) := by
  let Q : Mem → Prop := fun m => n8 m 18874400 = f.toNat
  have h1 : After (ce x 4 f o) s (fun t => Q t.mem) := pk_st (Q := fun _ => True) (yes _ s) fun m m' _ h g => g
  have h2 : After (cp x (cEL x) 0 512 (ce x 4 f o)) s (fun t => Q t.mem) := cp_st (Q := Q) h1 fun m m' q h _ => (n8_congr fun j hj => h _ (by simp; omega)).trans q
  have h3 : After (cp x a 512 n (cp x (cEL x) 0 512 (ce x 4 f o))) s (fun t => Q t.mem) := cp_st (Q := Q) h2 fun m m' q h _ => (n8_congr fun j hj => h _ (by simp; omega)).trans q
  unfold nxt; exact after_mono (run_st (Q := Q) h3) fun t h => h.1
/-- a new prompt: no letter of an earlier line is left in it -/
theorem fresh_empty {b p : State} (B : Start b) (h : Fresh b p) : n8 p.mem (CEL + 96) = 0 := by
  obtain ⟨q, r, r1, f, fp⟩ := h; obtain ⟨l1, l4, l2⟩ := long B r; unfold Round at r1
  rcases m_ends l1 (by rw [l4, l2]; exact f) with ⟨o', e⟩ | ⟨f', a, n, o', h3, hn, _, e⟩ | ⟨o', e⟩
  · rw [e] at r1; exact prompt_empty p r1
  · rw [e] at r1; exact absurd (UInt64.toNat_inj.1 ((nxt_phase hn p r1).symm.trans (fp.trans (show 3 = (3 : UInt64).toNat from rfl)))) h3
  · rw [e] at r1; exact (halt_a (Q := fun _ => True) (R := fun _ => False) (yes _ _) p r1).elim
/-- **The keys make the line.** `p`: a new prompt; then the keys `ks` came, none of them Enter. Then the line is the one of the spec, no letter of it is 0, `sys` waits for a key, and disk and layout are as in `p` -/
theorem keys_line {b p s : State} {ks : List Nat} (B : Start b) (F : Fresh b p) (K : Keys p ks s) : (Rounds b s) ∧ (phase s = 3) ∧ (lineOf s = pressed ks) ∧ (n8 s.mem (CEL + 96) = (pressed ks).length) ∧ ((pressed ks).length ≤ 200) ∧ (0 ∉ pressed ks) ∧ (layoutOf s = layoutOf p) := by
  have F0 := fresh_empty B F; obtain ⟨q, r, r1, _, fp⟩ := F
  have rp : Rounds b p := .more r r1
  obtain ⟨d, L, G⟩ := started B rp (by have fp : n8 p.mem (CEL + 32) = 3 := fp; rw [fp]; unfold starting; decide)
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1
  suffices h : (Rounds b s) ∧ (Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d s) ∧ (phase s = 3) ∧ (Row (pressed ks).length (pressed ks) (n8 p.mem (CEL + 80)) s.mem) ∧ ((pressed ks).length ≤ 200) ∧ (0 ∉ pressed ks) ∧ (∀ (e q : Nat), s.disk e q = p.disk e q) by
    obtain ⟨h1, Gs, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h3, h4.line, h4.1, h5, h6, by unfold layoutOf; rw [h4.2.2, Gs.inv.ours, G.inv.ours, h7]⟩
  induction K with
  | none => exact ⟨rp, G, fp, ⟨F0, fun i hi => absurd hi (Nat.not_lt_zero _), rfl⟩, by decide, by simp [pressed], fun _ _ => rfl⟩
  | more _ n1 rt ih =>
    obtain ⟨h1, Gs, h3, h4, h5, h6, h7⟩ := ih
    have ps : ∀ (ks : List Nat) (k : Nat), pressed (ks ++ [k]) = Sandbox.press (pressed ks) k := fun ks k => by simp [pressed]
    obtain ⟨t3, tr⟩ := key_round Gs h3 n1 h4 h5 _ rt
    have h3' : n8 _ (CEL + 32) = 3 := h3
    rw [ps]; exact ⟨.more h1 rt, run_stage hE Gs _ rt, t3, tr, press_len _ _ h5, press_plain _ _ h6, fun e q => (part_quiet Gs (by omega) (round_part rt (m_length _)) e q).trans (h7 e q)⟩
/-- **What is typed is what is given, from the keyboard on.** `p`: a new prompt; the keys `ks` came, then Enter, and the line of these keys is not empty. Three rounds later: if it means (spec/Typing.lean, with the partitions of our disk) that a program runs with the rights `k`, then `sys` is in state 17, where `machine_typed` begins, and the typed rights are `k`. In all other cases the prompt is back. -/
theorem typed_keys {b p s t u v : State} {ks : List Nat} (B : Start b) (F : Fresh b p) (K : Keys p ks s) (enter : keyOf s = 13) (some' : pressed ks ≠ []) (big : (layoutOf p).last + 1 < 18446744073709551616) (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) :
    match Sandbox.line (layoutOf p) (pressed ks) with
    | .runs k _ _ => (phase v = 17) ∧ (typed v.next = flat k)
    | _ => phase v = 3 := by
  obtain ⟨r, f, l, n, n2, z, layIn⟩ := keys_line B F K; rw [← layIn] at big
  have h := typed_line B r f enter (by rw [n]; exact List.length_pos_iff.2 some') (by rw [n]; exact n2) (by rw [l]; exact z) big r1 r2 r3
  rw [l, layIn] at h; exact h
end Sys.Keyed
