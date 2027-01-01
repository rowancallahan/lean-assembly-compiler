-- SPDX-License-Identifier: GPL-2.0-only
import Moment
import OnlyReads
/-! # From the Enter key to the prompt: which blocks are read
`machine_blind` (Kin.lean) begins where a program runs. Before that its file is looked for and read, and for this the typed rights are not asked: the file may lie in blocks that the program itself may not read. Here: from Enter on nothing else is read than blocks 0 and 1 (is it still our disk?), partition 1 (the files), and, when the program runs, what the typed rights allow (`command_reads`). So two machines whose disks are the same there go the same way from Enter to the prompt (`machine_blind_line`). -/
set_option autoImplicit false
namespace Sys
open Sandbox (Rights)
/-- the rights `k`, and to read blocks 0 and 1 and the `N` blocks from `A` on, too -/
def withFile (k : Rights) (A N : Nat) : Rights := { k with read := ⟨0, 2⟩ :: ⟨A, N⟩ :: k.read }
theorem file_may {k : Rights} {A N q : Nat} : Sandbox.may (withFile k A N).read q ↔ (q < 2) ∨ (In1 A N q) ∨ (Sandbox.may k.read q) := by
  unfold withFile Sandbox.may In1; simp only [List.mem_cons, exists_eq_or_imp, Sandbox.Space.has, Nat.zero_le, true_and, Nat.zero_add]
section
variable {x o : List UInt8} {P : Nat → Prop}
theorem ite_4 {a b : List UInt8} {c : Prop} [Decidable c] (h : Asks4 x P a) (k : Asks4 x P b) : Asks4 x P (if c then a else b) := by split; exact h; exact k
theorem pk_4 {a b : UInt64} (h : Asks4 x P o) : Asks4 x P (pk x a b o) := other_4 h
theorem ce_4 {a b : UInt64} (h : Asks4 x P o) : Asks4 x P (ce x a b o) := other_4 h
theorem name_4 {p : UInt64} (h : Asks4 x P o) : Asks4 x P (name x p o) := by
  delta name; refine ite_4 (bad_4 h) ?_
  exact nxt_4 (ce_4 (ce_4 (ce_4 (ce_4 (pk_4 (pk_4 h))))))
theorem rights_4 (n : Nat) : ∀ (p r w : UInt64) (o : List UInt8), Asks4 x P o → Asks4 x P (rights n x p r w o) := by
  induction n with
  | zero => intro p r w o h; exact bad_4 h
  | succ n ih =>
    intro p r w o h; unfold rights; dsimp only
    exact ite_4 (ite_4 (bad_4 h) (ite_4 (ih _ _ _ _ (pk_4 (pk_4 h))) (ih _ _ _ _ (pk_4 (pk_4 h))))) (name_4 (pk_4 (pk_4 h)))
theorem again_4 : Asks4 x P (again x []) := by
  unfold again front; split
  · split
    · exact rights_4 _ _ _ _ _ (ce_4 nil_4)
    · exact rights_4 _ _ _ _ _ nil_4
  · exact other_4 nil_4
theorem key_4 : Asks4 x P (key x []) := by
  have raw4 : ∀ {a n c : UInt64} {o : List UInt8}, Asks4 x P o → Asks4 x P (raw x a n c o) := fun h => other_4 (other_4 (other_4 (other_4 h)))
  have say4 : ∀ {k a c : UInt64} {o : List UInt8}, Asks4 x P o → Asks4 x P (say x k a c o) := fun h => other_4 (other_4 (other_4 (other_4 h)))
  unfold key; dsimp only; split
  · split
    · exact prompt_4 (raw4 (other_4 nil_4))
    split
    · exact other_4 nil_4
    · exact nxt_4 (other_4 (other_4 (raw4 (other_4 nil_4))))
  split
  · exact nxt_4 (other_4 (other_4 (say4 nil_4)))
  split
  · exact nxt_4 (other_4 (other_4 (raw4 (other_4 nil_4))))
  · exact nxt_4 (other_4 nil_4)
theorem line_4 (h0 : P 0) (h1 : P 1) : Asks4 x P (line x []) := by
  unfold line; split
  · exact other_4 nil_4
  · exact nxt_4 (load_4 (other_4 (other_4 (load_4 (other_4 (other_4 (other_4 (other_4 nil_4)))) h1))) h0)
theorem m_6' (h : (g x 4).toNat = 6) : m x = again x [] := by
  unfold m; dsimp only; rw [show g x 4 = 6 from UInt64.toNat_inj.1 h, if_neg (show ¬ ((6 : UInt64) == 8) = true by decide), if_neg (show ¬ ((6 : UInt64) == 11) = true by decide), if_neg (show ¬ ((6 : UInt64) == 12) = true by decide), if_neg (show ¬ ((6 : UInt64) == 10) = true by decide), if_neg (show ¬ ((6 : UInt64) == 3) = true by decide), if_neg (show ¬ ((6 : UInt64) == 4) = true by decide), if_pos (show ((6 : UInt64) == 6) = true by decide)]
theorem Asks4.wider {Q : Nat → Prop} (h : Asks4 x P o) (w : ∀ (q : Nat), P q → Q q) : Asks4 x Q o := by
  obtain ⟨l, e, a⟩ := h; exact ⟨l, e, fun r m => ⟨(a r m).1, (a r m).2.1, fun k => ⟨((a r m).2.2 k).1, ((a r m).2.2 k).2.1, w _ ((a r m).2.2 k).2.2⟩⟩⟩
end
/-- **Enter is pressed**, in state `s` of a machine that started in `b`: the line means that the program `w` runs with the rights `k` and the words `ws` -/
structure Entered (b s : State) (k : Rights) (w : List UInt8) (ws : List (List UInt8)) : Prop where
  start : Start b
  rounds : Rounds b s
  waits : phase s = 3
  key : n8 s.mem (CEL + 16) = 13
  some : 0 < n8 s.mem (CEL + 96)
  most : n8 s.mem (CEL + 96) ≤ 200
  whole : 0 ∉ lineOf s
  last : n8 s.mem (CEL + 80) + 1 < 18446744073709551616
  full : ∀ (e : Nat), (s.disk (n8 s.mem (CEL + 72) % 4294967296) e).length = 512
  means : Sandbox.line (layoutOf s) (lineOf s) = .runs k w ws
/-- `u` belongs to the command that begins with this Enter: it is `s`, or a later state, and the prompt has not been back before it -/
def Command (s u : State) : Prop := (u = s) ∨ (∃ (t : State), (Round s t) ∧ (Through t u))
/-- what a program with the rights `k` finds the same in two machines: what `k` allows to read, blocks 0 and 1, and partition 1 of our disk -/
def shared (s : State) (k : Rights) : Rights := withFile k (begin1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) (blocks1 s)
theorem through_cases {t u : State} (h : Through t u) : (u = t) ∨ (Round t u) ∨ (∃ (x v : State), (Round t x) ∧ (Round x v) ∧ (Through v u)) := by
  induction h with
  | none => exact .inl rfl
  | more h n r ih =>
    rcases ih with rfl | a | ⟨x, v, a, b, c⟩
    · exact .inr (.inl r)
    · exact .inr (.inr ⟨_, _, a, r, .none⟩)
    · exact .inr (.inr ⟨x, v, a, b, .more c n r⟩)
theorem command_next {s u v : State} (h : Command s u) (f : (u = s) ∨ (phase u ≠ 3)) (r : Round u v) : Command s v := by
  rcases h with rfl | ⟨t, r1, h⟩
  · exact .inr ⟨v, r, .none⟩
  · rcases f with rfl | f
    · exact .inr ⟨v, r, .none⟩
    · exact .inr ⟨t, r1, .more h f r⟩
section
variable {b s u v : State} {k : Rights} {w : List UInt8} {ws : List (List UInt8)}
/-- from state 17 on: the file is looked for, or the program runs -/
theorem seeks_or_runs {E : Mem → Prop} {L : Rights} {D : Nat → Nat → List UInt8} {d : Nat} (hE : ∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) (G : Good E False L D d v) (f : phase v = 17) (h : Through v u) : (u = v) ∨ (∃ (n : Nat), Seeks n v u) ∨ (Runs E L (typed v.next) D d u) := by
  induction h with
  | none => exact .inl rfl
  | @more x u h n r ih =>
    have n' : phase x ≠ 3 := n
    have go : Runs E L (typed v.next) D d x → Runs E L (typed v.next) D d u := fun R => by
      have e := R.2; unfold End at e; exact runs_on hE R (e.resolve_left fun h => n h.1).1 u r
    rcases ih with rfl | ⟨j, a⟩ | R
    · exact .inr (.inl ⟨1, .first r⟩)
    · rcases (stands hE G f h).1 with rfl | ⟨G1, l⟩ | R
      · exact .inr (.inl ⟨1, .first r⟩)
      · have q := (l.resolve_left n).1; unfold finding at q
        by_cases f9 : phase x = 9
        · exact .inr (.inr (run_begins hE G1 f9 l u r))
        · exact .inr (.inl ⟨j + 1, .more a (by unfold phase at *; omega) r⟩)
      · exact .inr (.inr (go R))
    · exact .inr (.inr (go R))
/-- **which blocks are read from Enter on**: in each round of the command, the last one before the prompt, too, the records read only what `shared` allows, and no block has changed; or the program runs with the rights `k`, which were given in state `v` -/
theorem command_reads (T : Entered b s k w ws) : ∃ (E : Mem → Prop) (L : Rights), (∀ (m : Mem), E m → ∀ (j : Nat), j < 4 → Right m j) ∧ (∀ (u : State), Command s u → (u = s ∨ phase u ≠ 3) →
    (Good E False L b.disk (n8 s.mem (CEL + 72)) u) ∧ (((¬ running (phase u)) ∧ (Asks4 u.next (Sandbox.may (shared s k).read) (m u.next)) ∧ (∀ (e q : Nat), u.disk e q = s.disk e q)) ∨
      ((Runs E L k b.disk (n8 s.mem (CEL + 72)) u) ∧ (running (phase u)) ∧ (∃ (v : State), (Rounds b v) ∧ (phase v = 17) ∧ (typed v.next = flat k) ∧ (∀ (e q : Nat), v.disk e q = s.disk e q) ∧ (Through v u))))) := by
  have f' : n8 s.mem (CEL + 32) = 3 := T.waits
  obtain ⟨d, L, G⟩ := started T.start T.rounds (by rw [f']; unfold starting; decide)
  have hE : ∀ (m : Mem), EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d m → ∀ (j : Nat), j < 4 → Right m j := fun m h => right_of (D := b.disk) (d := d) T.start.2.2.2 rfl T.start.2.2.1 m h.1
  rw [G.inv.ours]; refine ⟨_, L, hE, fun u c nu => ?_⟩
  rcases nu with rfl | n3
  · exact ⟨G, .inl ⟨by rw [T.waits]; unfold running; decide, by rw [m_3 ((cell G 4 (by decide)).trans f')]; exact key_4, fun _ _ => rfl⟩⟩
  rcases c with rfl | ⟨t, r1, c⟩
  · exact absurd f' n3
  have Gt := run_stage hE G t r1; have pt := (enter_round G f' T.key T.some T.most t r1).1
  rcases through_cases c with rfl | r2 | ⟨x, v, r2, r3, c⟩
  · exact ⟨Gt, .inl ⟨by rw [show phase _ = 4 from pt]; unfold running; decide, by rw [m_4 ((cell Gt 4 (by decide)).trans pt)]; exact line_4 (file_may.2 (.inl (by decide))) (file_may.2 (.inl (by decide))), quiet G (by rw [T.waits]; decide) r1⟩⟩
  · have Gu := run_stage hE Gt u r2
    obtain ⟨_, _, _, _, _, f6, _, _, _, _, _, _, _, _, dx⟩ := line_there T.start T.rounds T.waits T.key T.some T.most T.whole r1 r2
    exact ⟨Gu, .inl ⟨by rw [show phase _ = 6 from (cell Gu 4 (by decide)).symm.trans f6]; unfold running; decide, by rw [m_6' f6]; exact again_4, dx⟩⟩
  have Gv := run_stage hE (run_stage hE Gt x r2) v r3
  obtain ⟨p17, tk, _, _, _, R⟩ := typed_named T.start T.rounds T.waits T.key T.some T.most T.whole T.last r1 r2 r3 T.means
  obtain ⟨_, _, _, _, Gx, f6, _, _, _, _, _, _, _, _, dx⟩ := line_there T.start T.rounds T.waits T.key T.some T.most T.whole r1 r2
  have x6 : phase x = 6 := (cell Gx 4 (by decide)).symm.trans f6
  have dv : ∀ (e q : Nat), v.disk e q = s.disk e q := fun e q => (quiet Gx (by rw [x6]; decide) r3 e q).trans (dx e q)
  have wide : phase u ≠ 3 → (u = v ∨ ∃ (n : Nat), Seeks n v u) → Asks4 u.next (Sandbox.may (shared s k).read) (m u.next) := fun n3 h => by
    have a : ∃ (n : Nat), (u = v ∨ Seeks n v u) := by
      rcases h with h | ⟨n, h⟩
      · exact ⟨0, .inl h⟩
      · exact ⟨n, .inr h⟩
    obtain ⟨n, a⟩ := a
    refine (found_reads hE Gv p17 (entry_len w) R.ask (by rw [R.start]; exact begin_lt _) (fun q => by rw [dv, ← G.inv.ours]; exact T.full q) a n3).wider fun q h => file_may.2 (.inr (.inl ?_))
    rw [R.start, R.count] at h; exact h
  have Gu : Good (EL b.mem b.disk (n8 b.mem 0x1300010) (n8 b.mem 0x1300018) (Real b) d) False L b.disk d u := by
    rcases (stands hE Gv p17 c).1 with rfl | ⟨G1, _⟩ | R
    · exact Gv
    · exact G1
    · exact R.1
  refine ⟨Gu, ?_⟩; rcases seeks_or_runs hE Gv p17 c with h | h | R
  · exact .inl ⟨by rw [h, p17]; unfold running; decide, wide n3 (.inl h), by rw [h]; exact dv⟩
  · obtain ⟨n, h'⟩ := h
    obtain ⟨_, D, _, S⟩ := found hE Gv p17 (entry_len w) R.ask (by rw [R.start]; exact begin_lt _) (fun q => by rw [dv, ← G.inv.ours]; exact T.full q) h'
    refine .inl ⟨fun x => ?_, wide n3 (.inr ⟨n, h'⟩), fun e q => (D e q).trans (dv e q)⟩
    unfold running at x; cases S with
    | rights p => omega
    | none _ _ p _ => omega
    | asked _ _ _ _ _ _ H => have := H.phase; omega
    | wanted _ _ _ _ _ _ _ _ H => have := H.phase; omega
    | known _ _ _ _ _ _ _ _ H => have := H.phase; omega
  · rw [tk] at R; have e := R.2; unfold End at e; exact .inr ⟨R, (e.resolve_left fun h => n3 h.1).1, v, .more (.more (.more T.rounds r1) r2) r3, p17, tk, dv, c⟩
/-- **the prompt that ends the command has an empty line**: so it is not the state `s` in which Enter was pressed -/
theorem command_waits (T : Entered b s k w ws) (h : Command s u) (f : u = s ∨ phase u ≠ 3) {z : State} (x : Round u z) (p : phase z = 3) : Waits z := by
  rcases f with rfl | f
  · exact round_waits T.start T.rounds (.inr T.key) x p
  · refine round_waits T.start ?_ (.inl f) x p; rcases h with rfl | ⟨t, r1, c⟩
    · exact T.rounds
    · exact through_rounds (.more T.rounds r1) c
/-- where Enter was pressed, the line was not empty -/
theorem Entered.busy (T : Entered b s k w ws) : ¬ Waits s := fun h => by have := T.some; have := h.2; omega
end
end Sys
namespace Sand
open Base Asm
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [F : Firm]
section
variable {s0 b s t u : Sys.State} {k : Sandbox.Rights} {w : List UInt8} {ws : List (List UInt8)} {d e : Disks} {c : Cpu} {o r : List UInt8} {p : Nat}
/-- the rights `k` are a part of `shared` -/
theorem more_shared {q : Nat} (h : Sandbox.may k.read q) : Sandbox.may (Sys.shared s k).read q := Sys.file_may.2 (.inr (.inr h))
/-- a record 4 or 15 that comes now, in a round whose output `Asks4` describes -/
theorem reads_asked {Q : Nat → Prop} (A : Sys.Asks4 t.next Q (Sys.m t.next)) (H : Head s0 d c t o r p) (l16 : 16 ≤ r.length) (k : nat4 r 12 = 4 ∨ nat4 r 12 = 15) :
    (nat4 r 0 = (Sys.g t.next 9).toNat % 4294967296) ∧ (Q (nat4 r 4 + 4294967296 * nat4 r 8)) := by
  obtain ⟨l, el, hl⟩ := A; obtain ⟨⟨k', a, b, n⟩, hq, er⟩ := at_record (el.symm.trans H.whole) H.even l16
  obtain ⟨lt, _, fit⟩ := hl _ hq; dsimp only at lt fit
  obtain ⟨e3, e0, e1, e2⟩ := Sys.field_enc k' a b n; rw [← er] at e0 e1 e2 e3
  rw [field_nat r 3 (by decide)] at e3; rw [field_nat r 0 (by decide)] at e0; rw [field_nat r 1 (by decide)] at e1; rw [field_nat r 2 (by decide)] at e2; simp only [Nat.reduceMul] at e0 e1 e2 e3
  have k4 : k' = 4 ∨ k' = 15 := k.imp (fun k => UInt64.toNat_inj.1 (by show k'.toNat = 4; omega)) (fun k => UInt64.toNat_inj.1 (by show k'.toNat = 15; omega))
  obtain ⟨f1, f2, f3⟩ := fit k4
  have eb : nat4 r 4 + 4294967296 * nat4 r 8 = b.toNat := by
    rw [show nat4 r 4 = _ from e1, show nat4 r 8 = _ from e2, f2, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; have := b.toNat_lt; omega
  exact ⟨by rw [show nat4 r 0 = _ from e0, f1], by rw [eb]; exact f3⟩
/-- **from Enter to the prompt the base is told to read only blocks of our disk that `shared` allows** -/
theorem command_asked (T : Sys.Entered b s k w ws) (h : Sys.Command s u) (n : u = s ∨ Sys.phase u ≠ 3) (H : Head b d c u o r p) (k4 : nat4 r 12 = 4 ∨ nat4 r 12 = 15) :
    (nat4 r 0 = Sys.n8 s.mem (Sys.CEL + 72) % 4294967296) ∧ (Sandbox.may (Sys.shared s k).read (nat4 r 4 + 4294967296 * nat4 r 8)) := by
  have l16 : 16 ≤ r.length := by
    rcases Nat.lt_or_ge r.length 16 with lt | ge
    · have := H.even'; have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this; rcases k4 with k | k <;> exact absurd k (by decide)
    · exact ge
  obtain ⟨E, L, _, w⟩ := Sys.command_reads T; obtain ⟨G, ⟨_, A, _⟩ | ⟨R, f, _⟩⟩ := w u h n
  · have a := reads_asked A H l16 k4; exact ⟨a.1.trans (congrArg (· % 4294967296) ((Sys.cell G 9 (by decide)).trans G.inv.ours)), a.2⟩
  · have a := reads_typed R f H l16 k4; exact ⟨a.1, more_shared a.2⟩
theorem kin_line (T : Sys.Entered b s k w ws) (box : Boxed F) (n : Nat) : ∀ (d e : Disks) (c : Cpu) (u : Sys.State) (o r : List UInt8) (p : Nat), Sys.Command s u → (u = s ∨ Sys.phase u ≠ 3) → Head b d c u o r p → Agree (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) d e →
    Kin b (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) n d e (behind Code.loop) c := by
  generalize ei : Sys.n8 s.mem (Sys.CEL + 72) = i
  induction n with
  | zero => intro d e c u o r p _ _ _ a; exact a
  | succ n ih =>
    intro d e c u o r p h f H a; refine ⟨a, ?_⟩
    letI S : Scope := ⟨fun j q => (j = i % 4294967296) ∧ (Sandbox.may (Sys.shared s k).read q), fun _ _ => True, fun _ _ _ => True⟩
    have F1 := step (S := S) T.start box H (fun k4 => by have := command_asked T h f H k4; rw [ei] at this; exact this) (fun _ => trivial) fun _ _ _ _ => trivial
    refine (F1.pair e fun j q m => by rw [m.1]; exact a q m.2).mono ?_
    rintro d' e' l c' ⟨g, x⟩; have a' : Agree (Sys.shared s k) i d' e' := fun q m => x _ q (a q m)
    rcases g with ⟨g, _⟩ | ⟨rfl, u', o2, r2, p2, H', y⟩
    · exact .inl ⟨g, a'⟩
    · refine .inr ⟨rfl, H.later T.start ⟨u', o2, r2, p2, H', y⟩, ?_⟩; rcases y with ⟨rfl, _⟩ | ⟨_, x, rfl, rfl, rfl⟩
      · exact .inr (ih _ _ _ _ _ _ _ h f H' a')
      · have h' := Sys.command_next h f x
        rcases Classical.em (Sys.phase u' = 3) with g | g
        · exact .inl ⟨a', u', H', Sys.command_waits T h f x g⟩
        · exact .inr (ih _ _ _ _ _ _ _ h' (.inr g) H' a')
/-- **From Enter to the prompt, nothing depends on another block.** The machine started in `b`; in state `s` Enter is pressed, and the line means that the program `w` runs with the rights `k`. It is at the head of its loop, anywhere in a round `u` of this command: when Enter comes, while the file is looked for and read, or while the program runs. A second machine has the same registers and the same memory, and its disks `e` are the same in the blocks that `shared` allows to read: those of `k`, blocks 0 and 1, and partition 1 of our disk. All other blocks may differ. Then for any number of records, up to the prompt or a stop: after each one both are at the same instruction, with the same registers and the same memory, and those blocks are the same -/
theorem machine_blind_line (T : Sys.Entered b s k w ws) (box : Boxed F) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) (H : Head b d c u o r p) (a : Agree (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) d e) (n : Nat) :
    Kin b (Sys.shared s k) (Sys.n8 s.mem (Sys.CEL + 72)) n d e (behind Code.loop) c := kin_line T box n _ _ _ _ _ _ _ h f H a
/-- **and what is written from Enter on**: before the program runs, nothing: all disks are as they were; and as long as the command goes on, only blocks have changed that `k` allows to write, on a disk with our mark -/
theorem command_writes (T : Sys.Entered b s k w ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) (H : Head b d c u o r p) : (¬ Sys.running (Sys.phase u) → d = s.disk) ∧ (Within b.disk k s.disk d) := by
  obtain ⟨E, L, _, y⟩ := Sys.command_reads T; obtain ⟨_, ⟨g, _, D⟩ | ⟨_, g, v, r1, p17, tk, dv, c⟩⟩ := y u h f
  · have e : d = s.disk := (quiet T.start H (by unfold Sys.running at g; omega)).trans (funext fun e => funext fun q => D e q)
    exact ⟨fun _ => e, fun e' q => .inl (by rw [e])⟩
  · refine ⟨fun n => absurd g n, fun e q => ?_⟩
    have x := within_part T.start r1 p17 c H e q; rw [tk, dv] at x; exact x
/-- the same in the middle of a record: `d'`, beyond `d` only blocks have changed for which this round has an order -/
theorem command_amid (T : Sys.Entered b s k w ws) (h : Sys.Command s u) (f : u = s ∨ Sys.phase u ≠ 3) (H : Head b d c u o r p) {d' : Disks} (t : ∀ (e q : Nat), (d' e q = d e q) ∨ (Sys.Order u e q)) : Within b.disk k s.disk d' := by
  obtain ⟨E, L, _, y⟩ := Sys.command_reads T; obtain ⟨G, ⟨g, _⟩ | ⟨_, g, v, r1, p17, tk, dv, c⟩⟩ := y u h f
  · have e : d' = d := funext fun e => funext fun q => (t e q).resolve_right fun x => by
      have := Sys.order_asks G x; unfold Sys.running Sys.phase at g; omega
    rw [e]; exact (command_writes T h f H).2
  · have x := (H.amid t).typed T.start r1 p17 c; rw [tk] at x; exact fun e q => by have := x e q; rw [dv] at this; exact this
end
end Sand
