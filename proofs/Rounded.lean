-- SPDX-License-Identifier: GPL-2.0-only
import Lap
import Hears
/-! # Each round of `sys` comes to its end
`round_ok`: from any record of any round, at the start, at the prompt or while programs run, the machine gets to the head of its loop with the next round of `sys`, or it has stopped, and then for one of the reasons of `Because`. `lap` (Lap.lean) says more, but only of rounds in which `sys` has settled on a disk. -/
set_option autoImplicit false
namespace Sand
open Asm Base
open _root_.Code (Ins)
variable [P : Progs] [F : Firm]
/-- **`sys` itself asks for something that the base does not do**: among the records of its round there is one that is no order (`sys` ends the machine with such a one, number 7), or one for a disk that is not there or is a partition, or for a place outside of its memory. This is a matter of `t` and of the list of disks alone -/
def Refuses (t : Sys.State) : Prop := ∃ (o r : List UInt8), (Sys.m t.next = o ++ r) ∧ (o.length % 16 = 0) ∧ (r ≠ []) ∧ ((Odd r) ∨ (Ill (Z := ⟨False, fun _ => False, fun _ => False⟩) r) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12))
/-- in the round `t`, behind the records `o`, comes the one that runs program `k` on `n` bytes, and the memory is `m` then -/
def Calls3 (t : Sys.State) (k n : Nat) (m : Sys.Mem) : Prop := ∃ (o r : List UInt8) (D : Disks), (Sys.m t.next = o ++ r) ∧ (o.length % 16 = 0) ∧ (nat4 r 12 = 3) ∧ (nat4 r 0 = k) ∧ (nat4 r 4 = n) ∧ (Sys.Exec o t ⟨m, D, t.next⟩)
/-- why the machine has stopped in the round `t`; `m`: its memory then. The third: its last order was to run program `k` on `n` bytes, and the program gave up; or it gave nothing, which only the two that check the tables at the start can do -/
def Because [Z : Hist] (t : Sys.State) (m : Mem) : Prop := (Z.sick) ∨ (∃ (i : Nat), Z.gone i) ∨ (∃ (k n : Nat), (k < 6) ∧ (n ≤ 1048576) ∧ (Order m k n) ∧ (Calls3 t k n (view m)) ∧ ((P.poor k (slice (view m) 0 n)) ∨ ((k = 4 ∨ k = 5) ∧ (P.sem k (slice (view m) 0 n) = [])))) ∨ (Refuses t)
variable {s t : Sys.State} {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat}
theorem because [Z : Hist] {m' : Mem} (b : Sys.Start s) (h : Head s d c t o r p) (ne : r ≠ []) (e : Ends r c.mem m') : Because t m' := by
  have l16 : 16 ≤ r.length := by have := h.even'; have := List.length_pos_iff.2 ne; omega
  have no : (Odd r) ∨ (Ill (Z := ⟨False, fun _ => False, fun _ => False⟩) r) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12) → Because t m' := fun q => .inr (.inr (.inr ⟨o, r, h.whole, h.even, ne, q⟩))
  rcases e with e | ⟨⟨k3, e⟩, v, u⟩ | e | e | e
  · exact no (.inl e)
  · by_cases q : Odd r
    · exact no (.inl q)
    · have q' : ¬ (6 ≤ nat4 r 0 ∨ 1048576 < nat4 r 4) := fun w => q (.inr (.inr (.inr (.inr ⟨k3, w⟩))))
      refine .inr (.inr (.inl ⟨nat4 r 0, nat4 r 4, by omega, by omega, u, by rw [v]; exact ⟨o, r, d, h.whole, h.even, k3, rfl, rfl, h.done⟩, ?_⟩)); rw [v]
      rcases e with e | e
      · exact .inl e
      · refine .inr ⟨?_, e⟩
        by_cases a : nat4 r 0 = 0
        · exact absurd e (runs_some b h l16 k3 a)
        · by_cases a' : nat4 r 0 = 1 ∨ nat4 r 0 = 2 ∨ nat4 r 0 = 3
          · exact absurd e (gives a' _)
          · omega
  · rcases e with e | ⟨q, e | e | e⟩ | e
    · exact no (.inr (.inl (.inl e)))
    · exact no (.inr (.inl (.inr (.inl ⟨q, .inl e⟩))))
    · exact no (.inr (.inl (.inr (.inl ⟨q, .inr (.inl e)⟩))))
    · exact .inr (.inl ⟨_, e⟩)
    · exact no (.inr (.inl (.inr (.inr e))))
  · exact .inl e.1
  · exact no (.inr (.inr e))
/-- what comes of a round: the next one begins, and if `sys` stands there in state 3, where it looks at a key, then the firmware has reported this key; or the machine has stopped -/
def Rounds9 [Z : Hist] (s t : Sys.State) (d' : Disks) (l' : List Ins) (c' : Cpu) : Prop := ((l' = behind Code.loop) ∧ (∃ (t' : Sys.State), (Sys.Round t t') ∧ (Turn s t' d' c') ∧ (Sys.phase t' = 3 → Z.press (Sys.Keyed.keyOf t')))) ∨ ((Over l' c') ∧ (Because t c'.mem))
/-- behind a record that is not the run of `sys` there is another one -/
theorem goes_more (b : Sys.Start s) (h : Head s d c t o r p) (l16 : 16 ≤ r.length) (n : ¬ (nat4 r 12 = 3 ∧ nat4 r 0 = 0)) {u v : Sys.State} (g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) u v) : r.drop 16 ≠ [] := by
  intro z
  have er : r.take 16 = r := List.take_of_length_le (List.drop_eq_nil_iff.1 z)
  have lr : r.length = 16 := by have := List.drop_eq_nil_iff.1 z; omega
  have same : ∀ {q : List UInt8} {x : Sys.Rec}, Sys.m t.next = q ++ Sys.enc x → r.take 16 = Sys.enc x := fun {q x} e => by
    rw [er]; exact (List.append_inj' (h.whole.symm.trans e) (by rw [lr, Sys.enc_length])).2
  rcases last_run b h.rounds with ⟨q, k, e⟩ | ⟨q, e⟩
  · obtain ⟨a0, _, _, a3⟩ := nat4_enc (same e); exact n ⟨a3, a0⟩
  · obtain ⟨_, _, _, a3⟩ := nat4_enc (same e)
    have k7 : nat4 r 12 = 7 := a3
    rw [k7] at g; simp [Sys.Obey] at g
/-- what one record adds to `Hears` -/
theorem hears_on {Z Z' : Hist} (le : Z.le Z') {u : Sys.State} {m' : Mem} {d' : Disks} {y : List UInt8} (l16 : 16 ≤ r.length) (K : Sys.Hears Z.press o u ⟨view c.mem, d, t.next⟩) (T : Tells (Z := Z') r c.mem d d' m') (g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view m', d', y⟩) :
    Sys.Hears Z'.press (o ++ r.take 16) u ⟨view m', d', y⟩ := by
  have f3 := field_nat r 3 (by decide); have f0 := field_nat r 0 (by decide); have f1 := field_nat r 1 (by decide); have f2 := field_nat r 2 (by decide)
  exact .snoc (K.later le.2.2) (by rw [List.length_take]; omega) (by rw [f0, f1, f2, f3]; exact g) fun e => T.2.2.2.2 (by rw [f3] at e; exact e)
/-- the piece of the run that is looked at leaves nothing out: every block may be asked for, and around.S may be called as `sys` calls it in the round `t` of the run from `s` on; `sync` if this round has a record 14 -/
def Opened [S : Scope] (s t : Sys.State) : Prop := (∀ (e q : Nat), S.may e q) ∧ (∀ (e q : Nat), S.put e q) ∧
  (∀ {d : Disks} {c : Cpu} {o r : List UInt8} {p j : Nat}, Head s d c t o r p → j < 4 → nat4 r 12 = 9 → Sys.Right (view c.mem) j → S.ring (Sys.PRC j) (Sys.TAB j) (view c.mem)) ∧
  (∀ {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat}, Head s d c t o r p → nat4 r 12 = 14 → S.sync)
theorem opened (s t : Sys.State) : Opened (F := F) (S := everything) s t := ⟨fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ => trivial⟩
/-- **one round, of any kind** -/
theorem round_ok [S : Scope] (op : Opened (F := F) s t) (b : Sys.Start s) (box : Boxed F) : ∀ (n : Nat) [Z : Hist] {d : Disks} {c : Cpu} {o r : List UInt8} {p : Nat}, r.length ≤ 16 * n → r ≠ [] → Head s d c t o r p → Sys.Hears Z.press o t ⟨view c.mem, d, t.next⟩ → Flow (Rounds9 s t) d (behind Code.loop) c := by
  intro n; induction n with
  | zero => intro _ d c o r p h ne _ _; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) ne
  | succ n ih =>
    intro Z d c o r p hn ne H K
    refine (tread b box H (fun _ => op.1 _ _) (fun _ => op.2.1 _ _) (fun j hj k9 Rt => op.2.2.1 H hj k9 Rt) fun k14 => op.2.2.2 H k14).bind ?_
    rintro Z' le d' l' c' (⟨u, rfl, e⟩ | ⟨rfl, l16, T, ⟨n3, H', g⟩ | ⟨z, y, g, R, H'⟩⟩)
    · exact .now (.inr ⟨u, because b H ne e⟩)
    · exact ih (by rw [List.length_drop]; omega) (goes_more b H l16 n3 g) H' (hears_on le l16 K T g)
    · have w := hears_on le l16 K T g
      have er : r.take 16 = r := List.take_of_length_le (List.drop_eq_nil_iff.1 z)
      rw [er, ← H.whole] at w
      exact .now (.inl ⟨rfl, _, R, H', Sys.hears b H.rounds w⟩)
/-- the same from the head of a round, and the first record apart: behind it the base's number for the place of the next record is another one, so time has gone on -/
theorem round_first [S : Scope] (op : Opened (F := F) s t) (b : Sys.Start s) (box : Boxed F) [Z : Hist] (H : Turn s t d c) : Flow (fun [Z : Hist] d' l' c' => ((l' = behind Code.loop) ∧ (∃ (o r : List UInt8), (r ≠ []) ∧ (Head s d' c' t o r (Code.REC + 16)) ∧ (Sys.Hears Hist.press o t ⟨view c'.mem, d', t.next⟩))) ∨ ((Over l' c') ∧ (Because t c'.mem))) d (behind Code.loop) c := by
  have big := sys_long b H.rounds
  have ne : Sys.m t.next ≠ [] := by
    rcases big with l | ⟨q, l⟩
    · intro e; rw [e] at l; simp at l
    · rw [l]; unfold Sys.halt; rw [Sys.rcd_eq]; intro e; have := congrArg List.length e; rw [List.length_append, Sys.enc_length] at this; simp at this
  have here : (⟨view c.mem, d, t.next⟩ : Sys.State) = t := (Sys.after_nil (Q := fun v => v = t) rfl) _ H.done
  have K : Sys.Hears (fun _ => False) [] t ⟨view c.mem, d, t.next⟩ := by rw [here]; exact .nil t
  refine (tread b box H (fun _ => op.1 _ _) (fun _ => op.2.1 _ _) (fun j hj k9 Rt => op.2.2.1 H hj k9 Rt) fun k14 => op.2.2.2 H k14).mono ?_
  rintro Z' d' l' c' (⟨u, rfl, e⟩ | ⟨rfl, l16, T, ⟨n3, H', g⟩ | ⟨z, y, g, R, H'⟩⟩)
  · exact .inr ⟨u, because b H ne e⟩
  · exact .inl ⟨rfl, _, _, goes_more b H l16 n3 g, H', hears_on (Z := ⟨False, fun _ => False, fun _ => False⟩) ⟨False.elim, fun _ => False.elim, fun _ => False.elim⟩ l16 K T g⟩
  · exfalso; have lr := List.drop_eq_nil_iff.1 z
    rcases big with l | ⟨q, l⟩
    · omega
    · unfold Sys.halt at l; rw [Sys.rcd_eq] at l; have n := congrArg List.length l; rw [List.length_append, Sys.enc_length] at n
      rw [List.eq_nil_of_length_eq_zero (by omega : q.length = 0), List.nil_append] at l
      have k7 : nat4 (Sys.m t.next) 12 = 7 := (nat4_enc (r := Sys.m t.next) (x := (7, 0, 0, 0)) (by rw [List.take_of_length_le lr]; exact l)).2.2.2
      rw [k7] at g; simp [Sys.Obey] at g
end Sand
