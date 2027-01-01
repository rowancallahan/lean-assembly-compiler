-- SPDX-License-Identifier: GPL-2.0-only
import Home
import Pressed
import Flushes
import Rings
import Wiped
import Neat
import Settled
import Emptied
import Sprung
/-! # The machine code of the base does what `sys` says, record after record
`step`: at the head of the loop, between two records, the machine goes over the next one, whatever it is, and is at the head again, or it stops; and what it has done is a part of a round of `sys` (`Rounds`, `Part`). So all that is proved of rounds holds for the machine: `machine_never`. -/
set_option autoImplicit false
namespace Sand
open Base Asm
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [F : Firm] {T : List Ins → Cpu → Prop} {d : Disks} {c : Cpu}
/-- what is known of record 9: process `j`, whose context lies at `a`, has been in ring 3, from the memory of `s` to that of `t`; and the cell 14 is as before -/
def Ring [F : Firm] (a : Nat) (s t : Sys.State) : Prop := ∃ (j : Nat), (j < 4) ∧ (a = Sys.PRC j) ∧ (Sys.Right s.mem j) ∧ (F.ring (Sys.PRC j) (Sys.TAB j) s.mem t.mem) ∧ (Sys.n8 t.mem (Sys.CEL + 112) = Sys.n8 s.mem (Sys.CEL + 112))
/-- what is known of a record that is done: of 9 that, and of 4 that the disk is there, a whole one -/
def Known [F : Firm] (k a : Nat) (s t : Sys.State) : Prop := (k = 9 → Ring a s t) ∧ (k = 4 → (a < F.disks) ∧ (F.whole a))
/-- **at the head of the loop, some records after `s`**: whole rounds up to `t`, then the records `o` of the next one up to now; `o'` are still to come, the first one at `p` -/
structure Head (s : Sys.State) (d : Disks) (c : Cpu) (t : Sys.State) (o o' : List UInt8) (p : Nat) : Prop where
  rounds : Sys.Rounds s t
  whole : Sys.m t.next = o ++ o'
  even : o.length % 16 = 0
  tale : Sys.Sprung.Tale Known o t ⟨view c.mem, d, t.next⟩
  at' : At o' p c
  home : Home c.mem
  place : p = Code.REC + o.length
  /-- if the round begins in phase 8, then a process has come back out of ring 3, and its context is the one that it left -/
  back : Sys.phase t = 8 → Sys.Sprung.Sprung Known t
  /-- once `sys` has settled on a disk, it is one that is there, a whole one -/
  ours : Sys.Sprung.Settled t → (Sys.n8 t.mem (Sys.CEL + 72) < F.disks) ∧ (F.whole (Sys.n8 t.mem (Sys.CEL + 72)))
theorem Head.done {s : Sys.State} {d : Disks} {c : Cpu} {t : Sys.State} {o o' : List UInt8} {p : Nat} (h : Head s d c t o o' p) : Sys.Exec o t ⟨view c.mem, d, t.next⟩ := h.tale.exec
/-- the same, whatever the rest is -/
def Between (s : Sys.State) (d : Disks) (c : Cpu) : Prop := ∃ (t : Sys.State) (o o' : List UInt8) (p : Nat), Head s d c t o o' p
/-- the same, one record later: `n` bytes were still to come. In the same round as before, `t`, or at the beginning of the one after it -/
def Ahead (s t : Sys.State) (n : Nat) (d : Disks) (c : Cpu) : Prop := ∃ (t' : Sys.State) (o o' : List UInt8) (p : Nat), (Head s d c t' o o' p) ∧ (((t' = t) ∧ (o'.length + 16 = n)) ∨ ((n = 16) ∧ (Sys.Round t t') ∧ (o = []) ∧ (o' = Sys.m t'.next) ∧ (p = Code.REC)))
theorem Ahead.between {s t : Sys.State} {n : Nat} (h : Ahead s t n d c) : Between s d c := by obtain ⟨t', o, o', p, h, _⟩ := h; exact ⟨t', o, o', p, h⟩
/-- after one record more: the machine has stopped, and no disk has changed, or it is at the head of the loop -/
def Steps (s t : Sys.State) (n : Nat) (d d' : Disks) (l : List Ins) (c' : Cpu) : Prop := ((Over l c') ∧ (d' = d)) ∨ ((l = behind Code.loop) ∧ (Ahead s t n d' c'))
/-- **why the machine stops at a record** `r`, with the memory `m`: one that the base does not take (`Odd`, `Ill`, or a kind that is not there; 7 is none, so `sys` stops the machine with it); a program had no more memory (`Fails`), and its input still lies there; the firmware said so (`Ill`, `sick`) -/
def Ends [Z : Hist] (r : List UInt8) (m m' : Mem) : Prop := (Odd r) ∨ ((Fails r m) ∧ (view m' = view m) ∧ (Order m' (nat4 r 0) (nat4 r 4))) ∨ (Ill r) ∨ ((Z.sick) ∧ (nat4 r 12 = 4)) ∨ (∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12)
/-- what the records that read and write say of the disk, more than `Obey`: an error has a reason; and after a write without one the block is the 512 bytes that `sys` gave; whatever the answer, it has 512 bytes; and the key in cell 2 is one that the firmware has reported -/
def Tells [Z : Hist] (r : List UInt8) (m : Mem) (d d' : Disks) (m' : Mem) : Prop := ((nat4 r 12 = 15 ∨ nat4 r 12 = 6) → ld8 m' (Code.W + 0x1200018) ≠ 0 → Z.sick) ∧ ((nat4 r 12 = 6 ∨ nat4 r 12 = 14) → ld8 m' (Code.W + 0x1200018) = 0 ∨ ld8 m' (Code.W + 0x1200018) = 0xFFFFFFFFFFFFFFFB) ∧
  (nat4 r 12 = 6 → ld8 m' (Code.W + 0x1200018) = 0 → d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8) = slice m (Code.W + 0x1320000) 512) ∧
  (nat4 r 12 = 6 → (d (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).length = 512 → (d' (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)).length = 512) ∧
  (nat4 r 12 = 5 → Z.press (Sys.n8 (view m') (Sys.CEL + 16))) ∧ (nat4 r 12 = 12 → Z.key (Sys.n8 (view m') (Sys.CEL + 16))) ∧ (nat4 r 12 = 12 → nat4 r 0 ≠ 0 → Z.rest)
/-- **one record, to the letter**: the machine has stopped, and why (`Ends`); or the record is done, what it did is `Obey` and `Tells`, and the next record is at hand; or `sys` has run, and a new round begins -/
def Tread [Z : Hist] (s t : Sys.State) (o r : List UInt8) (p : Nat) (m : Mem) (d d' : Disks) (l : List Ins) (c' : Cpu) : Prop := ((Over l c') ∧ (d' = d) ∧ (Ends r m c'.mem)) ∨ ((l = behind Code.loop) ∧ (16 ≤ r.length) ∧ (Tells r m d d' c'.mem) ∧
  (((¬ (nat4 r 12 = 3 ∧ nat4 r 0 = 0)) ∧ (Head s d' c' t (o ++ r.take 16) (r.drop 16) (p + 16)) ∧ (Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view m, d, t.next⟩ ⟨view c'.mem, d', t.next⟩)) ∨
    ((r.drop 16 = []) ∧ (∃ (y : List UInt8), (Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view m, d, t.next⟩ ⟨view c'.mem, d', y⟩) ∧ (Sys.Round t ⟨view c'.mem, d', y⟩) ∧ (Head s d' c' ⟨view c'.mem, d', y⟩ [] (Sys.m y) Code.REC)))))
theorem Tread.steps [Z : Hist] {s t : Sys.State} {o r : List UInt8} {p : Nat} {m : Mem} {d d' : Disks} {l : List Ins} {c' : Cpu} (h : Tread s t o r p m d d' l c') : Steps s t r.length d d' l c' := by
  rcases h with h | ⟨e, l16, _, ⟨_, h, _⟩ | ⟨z, y, _, a, h⟩⟩
  · exact .inl ⟨h.1, h.2.1⟩
  · exact .inr ⟨e, t, _, _, _, h, .inl ⟨rfl, by rw [List.length_drop]; omega⟩⟩
  · exact .inr ⟨e, _, _, _, _, h, .inr ⟨by have := List.drop_eq_nil_iff.1 z; omega, a, rfl, rfl, rfl⟩⟩
/-- what `ring` of the firmware's model must keep to; code/Crossing.lean has it from nano's `box_safe` -/
def Boxed (F : Firm) : Prop := ∀ (j n : Nat), j < 4 → ∀ (m m9 : Sys.Mem), F.ring (Sys.PRC j) (Sys.TAB j) m m9 → ∀ (d : Disks) (x : List UInt8), Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) n ⟨m, d, x⟩ ⟨m9, d, x⟩
/-! ## A kind that is not there -/
theorem passes {rest : List Ins} {c : Cpu} (k : Nat) (hk : (c.reg 9).toNat = k) : ∀ (l : List (Nat × Nat)), (∀ q ∈ l, (q.1 < 100) ∧ (q.1 ≠ k)) → (∀ z, Leads T rest { c with cmp := z }) → Leads T (pick l ++ rest) c := by
  intro l; induction l generalizing c with
  | nil => intro _ g; exact g c.cmp
  | cons q l ih =>
    intro hl g; obtain ⟨j, m⟩ := q
    obtain ⟨j1, j2⟩ := hl (j, m) (by simp); dsimp only at j1 j2
    have o : (off j).toNat = j := by unfold off; rw [if_pos (by omega)]; simp; omega
    show Leads T ([.cmpi 9 j, .jcc equal m] ++ (pick l ++ rest)) c
    apply does; simp only [exec]; rw [does_if]
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> replace e : _ := e <;> simp only [equal, holds4] at e
    · exact absurd (by rw [← hk, e, o]) j2
    · exact ih (c := { c with cmp := some (c.reg 9, off j) }) hk (fun q hq => hl q (List.mem_cons_of_mem _ hq)) fun z => g z
theorem does_other {r : List UInt8} {p : Nat} (h : At r p c) (k : ∀ q ∈ Code.kinds, q.1 ≠ nat4 r 12) : Leads (fun l c1 => (l = behind Code.stop) ∧ (Own c.mem c1.mem)) (behind Code.loop) c := by
  refine reads h (fun _ _ e => .now ⟨rfl, fun i _ => by rw [e]⟩) fun c1 lr g => ?_
  have small : ∀ q ∈ Code.kinds, q.1 < 100 := by decide
  refine passes _ g.k _ (fun q hq => ⟨small q hq, k q hq⟩) fun z => ?_
  rw [show (behind Code.loop).drop (readCode.tail.length + (pick Code.kinds).length) = [.jmp Code.stop] ++ (behind Code.loop).drop (readCode.tail.length + (pick Code.kinds).length + 1) by decide +kernel]
  apply does; walk []; exact ⟨by decide +kernel, .now ⟨rfl, g.own⟩⟩
/-! ## One step -/
theorem field_nat (r : List UInt8) (j : Nat) (hj : j < 4) : Sys.field (r.take 16) 0 j = nat4 r (4 * j) := by
  have g : ∀ (i : Nat), i < 16 → (r.take 16).getD i 0 = r.getD i 0 := fun i hi => by simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt hi]
  unfold Sys.field nat4; dsimp only; rw [Nat.mul_zero, Nat.zero_add, g _ (by omega), g _ (by omega), g _ (by omega), g _ (by omega), Nat.add_zero]
/-- the numbers of the base that `Home` speaks of are as before -/
theorem Home.own {m m' : Mem} (h : Home m) (o : Own m m') : Home m' := h.keep fun a ha => by
  rw [num_DEV] at ha; unfold Own at o; nums at ha o; exact o a (by omega)
/-- the record is done, and `sys` does not run: the next one -/
theorem Head.next {s t : Sys.State} {o r : List UInt8} {p : Nat} {d' : Disks} {c' : Cpu} (h : Head s d c t o r p) (l : 16 ≤ r.length) (A : At (r.drop 16) (p + 16) c') (H : Home c'.mem)
    (g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d', t.next⟩) (rg : Known (nat4 r 12) (nat4 r 0) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d', t.next⟩) : Head s d' c' t (o ++ r.take 16) (r.drop 16) (p + 16) :=
  have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
  ⟨h.rounds, by rw [h.whole, List.append_assoc, List.take_append_drop], by rw [List.length_append, lc]; have := h.even; omega,
    .snoc h.tale lc (by rw [field_nat r 3 (by decide), field_nat r 0 (by decide), field_nat r 1 (by decide), field_nat r 2 (by decide)]; exact g) (by rw [field_nat r 3 (by decide), field_nat r 0 (by decide)]; exact rg), A, H, by rw [List.length_append, lc, h.place]; omega, h.back, h.ours⟩
/-- page tables that are right have no marks -/
theorem right_clean {m : Sys.Mem} {j : Nat} (hj : j < 4) (R : Sys.Right m j) (i : Nat) (hi : i < 16384) : m (Sys.TAB j + i) &&& kept i = m (Sys.TAB j + i) := by
  obtain ⟨r1, r2, r3, _⟩ := R; have n := Sys.n8_lt m (Sys.CEL + 56)
  have sm : (Sys.pl (Sys.real m) (Sys.n8 m (Sys.CEL + 56)) j).Small := by simp only [Sys.pl, Box.Places.Small, Sys.MEM, Sys.TAB]; omega
  rw [r3 i hi, Sys.tb_eq]; rw [Sys.tb_eq] at r2; exact tables_clean _ sm ((Box.box_checked _ sm).1.1 r2) i hi
/-- record 9 leaves the page tables as they are -/
theorem ring_tables {m m9 : Sys.Mem} {j n : Nat} {d : Disks} {x : List UInt8} (hj : j < 4) (R : Sys.Right m j) (g : Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) n ⟨m, d, x⟩ ⟨m9, d, x⟩) (i : Nat) (hi : i < 16384) : m9 (Sys.TAB j + i) = m (Sys.TAB j + i) := by
  rcases g with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, g⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  exact g j hj rfl R _ (by unfold Sys.TAB Sys.PRC; omega) (by unfold Sys.TAB Sys.MEM; omega)
/-- .. and the cell 14 -/
theorem ring_cell {m m9 : Sys.Mem} {j n : Nat} {d : Disks} {x : List UInt8} (hj : j < 4) (R : Sys.Right m j) (g : Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) n ⟨m, d, x⟩ ⟨m9, d, x⟩) : Sys.n8 m9 (Sys.CEL + 112) = Sys.n8 m (Sys.CEL + 112) := by
  rcases g with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, g⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  exact Sys.n8_same fun i a b => g j hj rfl R _ (by unfold Sys.CEL Sys.PRC at *; omega) (by unfold Sys.CEL Sys.MEM at *; omega)
/-- nor do the two notes about the clock -/
theorem ring_marks {m m9 : Sys.Mem} {j n : Nat} {d : Disks} {x : List UInt8} (hj : j < 4) (R : Sys.Right m j) (g : Sys.Obey 9 (Sys.PRC j) (Sys.TAB j) n ⟨m, d, x⟩ ⟨m9, d, x⟩) (i : Nat) (hi : Sys.Mark i) : m9 i = m i := by
  rcases g with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, g⟩ | ⟨e, _⟩
  all_goals first | (exfalso; revert e; decide) | skip
  exact g j hj rfl R _ (by unfold Sys.Mark Sys.CEL at hi; unfold Sys.PRC; omega) (by unfold Sys.Mark Sys.CEL at hi; unfold Sys.MEM; omega)
theorem ring_step [S : Scope] [Z : Hist] {s t : Sys.State} {o r : List UInt8} {p j : Nat} (box : Boxed F) (h : Head s d c t o r p) (l16 : 16 ≤ r.length) (k : nat4 r 12 = 9) (hj : j < 4) (ea : nat4 r 0 = Sys.PRC j) (eb : nat4 r 4 = Sys.TAB j) (R : Sys.Right (view c.mem) j) (fit : S.ring (Sys.PRC j) (Sys.TAB j) (view c.mem)) :
    Flow (Tread s t o r p c.mem d) d (behind Code.loop) c := by
  have ow : Code.OWN = 33554432 := rfl
  refine (does_ring (d := d) h.at' h.home k (by rw [ea, ow]; unfold Sys.PRC; omega) (by rw [eb, ow]; unfold Sys.TAB; omega) ?_ (by rw [ea, eb]; exact fit)).mono ?_
  · intro m9 q i hi; rw [ea, eb] at q; have g := box j 0 hj _ _ q d []; rw [eb, ring_tables hj R g i hi]; exact right_clean hj R i hi
  · rintro _ d' l c' (e | ⟨e, A', H', rfl, q⟩)
    · exact .inl ⟨⟨.inl e.1, e.2.2.1.speaks⟩, e.2.1, .inl (.inl e.2.2.2)⟩
    · have g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d', t.next⟩ ⟨view c'.mem, d', t.next⟩ := by rw [ea, eb] at q; rw [k, ea, eb]; exact box j _ hj _ _ q _ _
      exact .inr ⟨e, l16, ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩, .inl ⟨fun e => by omega, h.next l16 A' H' g ⟨fun _ => ⟨j, hj, ea, R, by rw [ea, eb] at q; exact q, ring_cell hj R (by rw [ea, eb] at q; exact box j 0 hj _ _ q d' [])⟩, fun e => by omega⟩, g⟩⟩
/-- `orders`, for the numbers that the base reads -/
theorem Head.orders {s t : Sys.State} {o r : List UInt8} {p : Nat} (h : Head s d c t o r p) (b : Sys.Start s) (l16 : 16 ≤ r.length) : (nat4 r 12 = 11 → nat4 r 8 % 8 = 0) ∧ (nat4 r 12 = 13 → (0x8000 ≤ nat4 r 4) ∧ (nat4 r 4 + nat4 r 8 ≤ 0xA000)) ∧ (nat4 r 12 = 3 → nat4 r 0 = 0 → r.drop 16 = []) ∧
    (nat4 r 12 = 9 → ∃ (j : Nat), (j < 4) ∧ (nat4 r 0 = Sys.PRC j) ∧ (nat4 r 4 = Sys.TAB j) ∧ (Sys.Right (view c.mem) j)) := by
  have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
  have w : Sys.m t.next = o ++ (r.take 16 ++ r.drop 16) := by rw [h.whole, List.take_append_drop]
  have A := Sys.always h.rounds b
  have q := Sys.orders b.2.2.2 (show Sys.Real s = Sys.n8 s.mem 0x1300018 from rfl) b.2.2.1 A w h.even lc h.done
  rw [field_nat r 3 (by decide), field_nat r 0 (by decide), field_nat r 1 (by decide), field_nat r 2 (by decide)] at q; exact q
theorem Head.even' {s t : Sys.State} {o r : List UInt8} {p : Nat} (h : Head s d c t o r p) : r.length % 16 = 0 := by
  obtain ⟨l, e, _⟩ := Sys.m_made t.next; have := congrArg List.length (e.symm.trans h.whole); rw [Sys.records_length, List.length_append] at this; have := h.even; omega
/-- `sys` runs: the round is over -/
theorem Head.turn {s t : Sys.State} {o r : List UInt8} {p : Nat} {c' : Cpu} {y : List UInt8} (h : Head s d c t o r p) (b : Sys.Start s) (l16 : 16 ≤ r.length) (n9 : nat4 r 12 ≠ 9 ∧ nat4 r 12 ≠ 4) (e : r.drop 16 = []) (g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨view c.mem, d, t.next⟩ ⟨view c'.mem, d, y⟩)
    (A : At (Sys.m y) Code.REC c') (H : Home c'.mem) : (Sys.Round t ⟨view c'.mem, d, y⟩) ∧ (Head s d c' ⟨view c'.mem, d, y⟩ [] (Sys.m y) Code.REC) := by
  have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
  have er : r.take 16 = r := List.take_of_length_le (List.drop_eq_nil_iff.1 e)
  have x : Sys.Sprung.Tale Known (o ++ r.take 16) t ⟨view c'.mem, d, y⟩ :=
    .snoc h.tale lc (by rw [field_nat r 3 (by decide), field_nat r 0 (by decide), field_nat r 1 (by decide), field_nat r 2 (by decide)]; exact g) (by rw [field_nat r 3 (by decide)]; exact ⟨fun e => absurd e n9.1, fun e => absurd e n9.2⟩)
  rw [er, ← h.whole] at x
  obtain ⟨_, _, _, _, G⟩ := (Sys.always h.rounds b).good
  exact ⟨x.exec, .more h.rounds x.exec, (List.nil_append _).symm, rfl, .nil _, A, H, rfl, Sys.Sprung.sprung G (fun i v u hi q => by obtain ⟨_, _, _, _, _, k⟩ := q.1 rfl; exact k) x, Sys.Sprung.settled_on b.2.2.2 rfl b.2.2.1 (Sys.always h.rounds b) (fun a v u q => q.2 rfl) h.ours x⟩
theorem no_kind (k : Nat) (h : ¬ ((k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9) ∨ (k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16))) : ∀ q ∈ Code.kinds, q.1 ≠ k := by
  intro q hq e; subst e; exact h (by revert q; decide)
/-- record 3 with a 0 gives `sys` another input: it does not leave each input as it is -/
theorem not_here {m m' : Sys.Mem} {b n : Nat} (g : ∀ (d : Nat → Nat → List UInt8) (x : List UInt8), Sys.Obey 3 0 b n ⟨m, d, x⟩ ⟨m', d, x⟩) : False := by
  have k : ∀ (x : List UInt8), x = Sys.slice m 0 b := fun x => by
    rcases g (fun _ _ => []) x with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, _, g2⟩ | ⟨_, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    all_goals first | exact g2 | (exfalso; revert e; decide)
  have := (k []).trans (k [0]).symm; cases this
/-- **one record**: from the head of the loop to the head of the loop, or the machine stops, and why; and what is done is some records more of the rounds of `sys` -/
theorem tread [S : Scope] [Z : Hist] {s t : Sys.State} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (h : Head s d c t o r p) (may : (nat4 r 12 = 4 ∨ nat4 r 12 = 15) → S.may (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) (put : nat4 r 12 = 6 → S.put (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) (nine : ∀ (j : Nat), j < 4 → nat4 r 12 = 9 → Sys.Right (view c.mem) j → S.ring (Sys.PRC j) (Sys.TAB j) (view c.mem)) : Flow (Tread s t o r p c.mem d) d (behind Code.loop) c := by
  have A := h.at'; have H := h.home
  -- nothing left: the machine stops
  have len := h.even'
  rcases Classical.em (r = []) with e | ne
  · subst e; exact .code (does_other A (by decide)) fun l c1 u => .now (.inl ⟨⟨.inl u.1, (H.own u.2).speaks⟩, rfl, .inl (.inl (by decide))⟩)
  have l16 : 16 ≤ r.length := by have := List.length_pos_iff.2 ne; omega
  have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
  obtain ⟨o11, o13, o3, o9⟩ := h.orders b l16
  have asked : ∀ [Z : Hist] (d' : Disks) (l : List Ins) (c' : Cpu), Asked r p c.mem d d' l c' → nat4 r 12 ≠ 3 → nat4 r 12 ≠ 9 → (nat4 r 12 = 5 → Z.press (Sys.n8 (view c'.mem) (Sys.CEL + 16))) → ((nat4 r 12 = 12 → Z.key (Sys.n8 (view c'.mem) (Sys.CEL + 16))) ∧ (nat4 r 12 = 12 → nat4 r 0 ≠ 0 → Z.rest)) → Tread s t o r p c.mem d d' l c' := fun d' l c' u n3 n9 n5 n12 => by
    rcases u with u | u | ⟨u, A', H', g, w, si, dk, z5⟩
    · exact .inl ⟨⟨.inl u.1, u.2.2.1.speaks⟩, u.2.1, .inr (.inr (.inl u.2.2.2))⟩
    · exact .inl ⟨⟨.inr u.1, u.2.2.1.speaks⟩, u.2.1, .inr (.inr (.inr (.inl u.2.2.2)))⟩
    · exact .inr ⟨u, l16, ⟨si, z5, fun e => (w e).1, fun e => (w e).2 _ _, n5, n12⟩, .inl ⟨fun e => n3 e.1, h.next l16 A' H' (g _) ⟨fun e => absurd e n9, dk⟩, g _⟩⟩
  generalize hk : nat4 r 12 = k at *
  rcases Classical.em (k = 1 ∨ k = 2 ∨ k = 11) with q | q
  · refine .code (does_record A (by rw [hk]; rcases q with q | q | q <;> simp [q]; exact o11 q)) fun l c1 u => .now ?_
    rcases u with u | ⟨u, A', O', g⟩
    · exact .inl ⟨⟨.inl u.1, (H.own u.2.1).speaks⟩, rfl, .inl u.2.2⟩
    · exact .inr ⟨u, l16, ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩, .inl ⟨fun e => by omega, h.next l16 A' (H.own O') (g _ _) ⟨fun e => by omega, fun e => by omega⟩, g _ _⟩⟩
  -- `sys` runs: a round is over
  rcases Classical.em (k = 3) with q3 | q3
  · refine .code (does_these A (.inr (.inr (.inl (hk.trans q3))))) fun l c1 u => .now ?_
    rcases u with (u | ⟨u, A', O', g⟩) | u | ⟨u, a0, A', O', g⟩
    · exact .inl ⟨⟨.inl u.1, (H.own u.2.1).speaks⟩, rfl, .inl u.2.2⟩
    · exact .inr ⟨u, l16, ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩, .inl ⟨fun e => by rw [e.1, e.2] at g; exact not_here g, h.next l16 A' (H.own O') (g _ _) ⟨fun e => by omega, fun e => by omega⟩, g _ _⟩⟩
    · exact .inl ⟨⟨.inl u.1, (H.own u.2.1).speaks⟩, rfl, .inr (.inl u.2.2)⟩
    · obtain ⟨x, y⟩ := h.turn b l16 ⟨by omega, by omega⟩ (o3 q3 a0) (g d t.next) A' (H.own O')
      exact .inr ⟨u, l16, ⟨fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega, fun e => by omega⟩, .inr ⟨o3 q3 a0, _, g d t.next, x, y⟩⟩
  rcases Classical.em (k = 4 ∨ k = 15 ∨ k = 6) with q4 | q4
  · exact (does_disk A H (by rw [hk]; exact q4) (by rw [hk]; exact may) (by rw [hk]; exact put)).mono fun d' l c' u => asked d' l c' u (by omega) (by omega) (fun e => by omega) ⟨fun e => by omega, fun e => by omega⟩
  rcases Classical.em (k = 5 ∨ k = 12 ∨ k = 8 ∨ k = 10) with q5 | q5
  · exact (does_keys A H (by rw [hk]; exact q5)).mono fun d' l c' u => asked d' l c' u.1 (by omega) (by omega) (fun e => (u.2 l16).1 (hk.trans e)) ⟨fun e => (u.2 l16).2.1 (hk.trans e), fun e => (u.2 l16).2.2 (hk.trans e)⟩
  rcases Classical.em (k = 14) with q14 | q14
  · exact (does_flush A H (hk.trans q14)).mono fun d' l c' u => asked d' l c' u (by omega) (by omega) (fun e => by omega) ⟨fun e => by omega, fun e => by omega⟩
  rcases Classical.em (k = 13) with q13 | q13
  · exact (does_boss A H (hk.trans q13) (o13 q13).1 (o13 q13).2).mono fun d' l c' u => asked d' l c' u (by omega) (by omega) (fun e => by omega) ⟨fun e => by omega, fun e => by omega⟩
  rcases Classical.em (k = 16) with q16 | q16
  · exact (does_wipe A H (hk.trans q16)).mono fun d' l c' u => asked d' l c' u.1 (by omega) (by omega) (fun e => by omega) ⟨fun e => by omega, fun e => by omega⟩
  rcases Classical.em (k = 9) with q9 | q9
  · obtain ⟨j, hj, ea, eb, R⟩ := o9 q9; exact ring_step box h l16 (hk.trans q9) hj ea eb R (nine j hj q9 R)
  · exact .code (does_other A (by rw [hk]; exact no_kind k (by omega))) fun l c1 u => .now (.inl ⟨⟨.inl u.1, (H.own u.2).speaks⟩, rfl, .inr (.inr (.inr (.inr (by rw [hk]; exact no_kind k (by omega)))))⟩)
/-- the same without the reason -/
theorem step [S : Scope] {s t : Sys.State} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (box : Boxed F) (h : Head s d c t o r p) (may : (nat4 r 12 = 4 ∨ nat4 r 12 = 15) → S.may (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) (put : nat4 r 12 = 6 → S.put (nat4 r 0) (nat4 r 4 + 4294967296 * nat4 r 8)) (nine : ∀ (j : Nat), j < 4 → nat4 r 12 = 9 → Sys.Right (view c.mem) j → S.ring (Sys.PRC j) (Sys.TAB j) (view c.mem)) : Flows (Steps s t r.length d) d (behind Code.loop) c :=
  (tread b box h may put nine).flows fun _ _ _ u => u.steps
/-! ## Each record takes a step -/
theorem nxt_long {x o : List UInt8} {f a n : UInt64} : 64 ≤ (Sys.nxt x f a n o).length := by
  unfold Sys.nxt Sys.run Sys.cp Sys.ce Sys.pk; simp only [Sys.rcd_eq, List.length_append, Sys.enc_length]; omega
theorem prompt_long {x o : List UInt8} : 64 ≤ (Sys.prompt x o).length := by delta Sys.prompt; exact nxt_long
/-- an output of `sys` has more than one record, or it stops the machine -/
theorem sys_long {b s : Sys.State} (B : Sys.Start b) (r : Sys.Rounds b s) : (64 ≤ (Sys.m s.next).length) ∨ (∃ (o : List UInt8), Sys.m s.next = Sys.halt s.next o) := by
  obtain ⟨l1, l4, _⟩ := Sys.Keyed.long B r
  rcases Classical.em (Sys.phase s = 3) with f | f
  · rw [Sys.m_3 (l4.trans f)]; unfold Sys.key; dsimp only; repeat' split
    all_goals first | with_reducible exact .inl nxt_long | with_reducible exact .inl prompt_long | with_reducible exact .inr ⟨_, rfl⟩
  · rcases Sys.Keyed.m_ends l1 (.inl (by rw [l4]; exact f)) with ⟨o, e⟩ | ⟨f', a, n, o, _, _, _, e⟩ | ⟨o, e⟩
    · rw [e]; exact .inl prompt_long
    · rw [e]; exact .inl nxt_long
    · exact .inr ⟨o, e⟩
theorem ld_nat {m m' : Mem} {a x y : Nat} (e : m' = m) (hx : ld8 m a = UInt64.ofNat x) (hy : ld8 m' a = UInt64.ofNat y) (lx : x < 2 ^ 64) (ly : y < 2 ^ 64) : x = y := by
  rw [e, hx] at hy; have := congrArg UInt64.toNat hy; simp at this; omega
/-- with the same memory it cannot be one record later -/
theorem moves {s t : Sys.State} {d d' : Disks} {c c' : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (H : Head s d c t o r p) (A : Ahead s t r.length d' c') (e : c'.mem = c.mem) : False := by
  obtain ⟨t', o', r', p', H', w⟩ := A; have a := H.at'; have a' := H'.at'
  have h := a.hi; have h' := a'.hi; nums at h h'
  have ep := ld_nat e a.ptr a'.ptr (by omega) (by omega); have es := ld_nat e a.stop a'.stop (by omega) (by omega)
  subst ep; have el : r.length = r'.length := by omega
  rcases w with ⟨_, w⟩ | ⟨n16, R, _, e', _⟩
  · omega
  · have er : r' = r := by rw [← a'.recs, ← a.recs, e, el]
    rcases sys_long b H'.rounds with l | ⟨q, l⟩
    · rw [← e', ← el] at l; omega
    · rw [← e', er] at l; have E := H.whole
      unfold Sys.halt at l; rw [Sys.rcd_eq] at l; rw [l] at E
      have ex : Sys.Exec (Sys.m t.next) t t' := R
      rw [E, ← List.append_assoc] at ex; obtain ⟨_, _, g⟩ := Sys.exec_snoc ex
      obtain ⟨k, _⟩ := Sys.field_enc 7 0 0 0; rw [k] at g; simp [Sys.Obey] at g
/-- **one record later**: `c`, `c'`: the processor at the head of the loop, before and after it. One record fewer is left; or it was the last one, and a new round begins at the first place. And the memory is not the same. So the place where one stands already is never `one record later` (`Later.moved`) -/
def Later (c c' : Cpu) : Prop := (c'.mem ≠ c.mem) ∧ (∃ (r r' : List UInt8) (p p' : Nat), (At r p c) ∧ (At r' p' c') ∧ ((r'.length + 16 = r.length) ∨ ((r.length = 16) ∧ (p' = Code.REC))))
theorem Later.moved {c : Cpu} : ¬ Later c c := fun h => h.1 rfl
theorem Head.later {s t : Sys.State} {d d' : Disks} {c c' : Cpu} {o r : List UInt8} {p : Nat} (b : Sys.Start s) (H : Head s d c t o r p) (A : Ahead s t r.length d' c') : Later c c' := by
  refine ⟨fun e => moves b H A e, ?_⟩; obtain ⟨t', o', r', p', H', w⟩ := A
  exact ⟨r, r', p, p', H.at', H'.at', w.imp And.right fun w => ⟨w.1, w.2.2.2.2⟩⟩
/-! ## All steps -/
/-- `I` holds for the disks now and after each of the next `n` records, and when the machine stops. `Later`: a record has been done each time; without this word it would be true of a machine that does nothing -/
def Safe [Progs] [Firm] (I : Disks → Prop) : Nat → Disks → List Ins → Cpu → Prop
  | 0, d, _, _ => I d
  | n + 1, d, l, c => (I d) ∧ (Flows (fun d' l' c' => ((Over l' c') ∧ (I d')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ (Safe I n d' l' c'))) d l c)
/-- what may have become of the disks `d0`: each block is as it was, or its disk itself allows to write it -/
def Kept (d0 d : Disks) : Prop := ∀ (e b : Nat), (d e b = d0 e b) ∨ (Sys.Allowed (d0 e 0) (d0 e 1) b)
theorem Between.kept {s : Sys.State} (b : Sys.Start s) (h : Between s d c) : Kept s.disk d := by
  obtain ⟨t, o, r, p, h⟩ := h
  exact fun e q => Sys.never_part h.rounds b ⟨o, r, h.whole, h.even, h.done⟩ e q
theorem safe_between {s : Sys.State} (b : Sys.Start s) (box : Boxed F) (n : Nat) : ∀ (d : Disks) (c : Cpu), Between s d c → Safe (Kept s.disk) n d (behind Code.loop) c := by
  induction n with
  | zero => intro d c h; exact h.kept b
  | succ n ih =>
    intro d c h; refine ⟨h.kept b, ?_⟩; have h0 := h; obtain ⟨t, o, r, p, h⟩ := h
    refine (step b box h (fun _ => trivial) (fun _ => trivial) fun _ _ _ _ => trivial).mono ?_
    rintro d' l c' (⟨o, rfl⟩ | ⟨rfl, h'⟩)
    · exact .inl ⟨o, h0.kept b⟩
    · exact .inr ⟨rfl, h.later b h', ih _ _ h'.between⟩
theorem first_nat : (nat4 firstRecord 12 = 3) ∧ (nat4 firstRecord 0 = 0) ∧ (nat4 firstRecord 4 = 512) ∧ (firstRecord.drop 16 = []) := by decide +kernel
/-! ## The rights that were typed -/
/-- the machine stands between two rounds of `sys`; the next one begins in `t` -/
def Turn (s t : Sys.State) (d : Disks) (c : Cpu) : Prop := Head s d c t [] (Sys.m t.next) Code.REC
/-- the prompt is back: the round that begins waits for a key, and the line is empty. (So the moment at which Enter is pressed is no such prompt.) -/
def Prompt (s : Sys.State) (d : Disks) (c : Cpu) : Prop := ∃ (t : Sys.State), (Turn s t d c) ∧ (Sys.Waits t)
/-- **the prompt is not back in the middle of a round, nor at the head of one that is none**: where the machine stands, its memory says which round it is in, and where in it -/
theorem Head.no_prompt {s t : Sys.State} {d d' : Disks} {c c' : Cpu} {o r : List UInt8} {p : Nat} (H : Head s d c t o r p) (e : c'.mem = c.mem) (n : (o ≠ []) ∨ ¬ Sys.Waits t) : ¬ Prompt s d' c' := by
  rintro ⟨t', H', w⟩; have rn : Code.REC < 2 ^ 32 := by decide +kernel
  have a := H.at'.hi; have a' := H'.at'.hi; have l := H.at'.lo
  have ep := ld_nat e H.at'.ptr H'.at'.ptr (by omega) (by omega)
  have o0 : o = [] := List.eq_nil_of_length_eq_zero (by have := H.place; omega)
  have same : ∀ {t : Sys.State} {d : Disks} {c : Cpu} {r : List UInt8} {p : Nat}, Head s d c t [] r p → t.mem = view c.mem := fun H => by
    have x := H.done; generalize eo : ([] : List UInt8) = o at x; generalize ez : (⟨view _, _, _⟩ : Sys.State) = z at x
    cases x with
    | nil => rw [← ez]
    | snoc _ l _ => have := congrArg List.length eo; rw [List.length_append, l] at this; simp at this
  subst o0; refine n.elim (fun h => h rfl) fun h => h ?_
  have m := same H; have m' := same H'; rw [e, ← m] at m'
  unfold Sys.Waits Sys.phase at *; rw [m'] at w; exact w
/-- `I` holds for the disks now and after each of the next `n` records, up to the prompt or to a stop, and also there -/
def Till [Progs] [Firm] (s : Sys.State) (I : Disks → Prop) : Nat → Disks → List Ins → Cpu → Prop
  | 0, d, _, _ => I d
  | n + 1, d, l, c => (I d) ∧ (Flows (fun d' l' c' => ((Over l' c') ∧ (I d')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ ((I d') ∧ (Prompt s d' c') ∨ (Till s I n d' l' c')))) d l c)
/-- since `d0`, only blocks have changed that the rights `K` allow to write, and only on a disk that has our mark -/
def Within (b0 : Disks) (K : Sandbox.Rights) (d0 d : Disks) : Prop := ∀ (e q : Nat), (d e q = d0 e q) ∨ ((Sys.Ours (b0 e 0)) ∧ (Sandbox.may K.write q))
theorem within_part {s t u : Sys.State} (b : Sys.Start s) (r : Sys.Rounds s t) (f : Sys.phase t = 17) (h : Sys.Through t u) {o r' : List UInt8} {p : Nat} (H : Head s d c u o r' p) : Within s.disk (Sys.typed t.next) t.disk d := fun e q => by
  rcases Sys.typed_writes b r f h (F := fun _ _ => False) (Sys.dark_part ⟨o, r', H.whole, H.even, H.done⟩) e q with k | k | ⟨_, k, _⟩
  · exact .inl k
  · exact .inr k
  · exact k.elim
theorem till_part {s t : Sys.State} (b : Sys.Start s) (box : Boxed F) (r : Sys.Rounds s t) (f : Sys.phase t = 17) (n : Nat) :
    ∀ (d : Disks) (c : Cpu) (u : Sys.State) (o r' : List UInt8) (p : Nat), Sys.Through t u → Sys.phase u ≠ 3 → Head s d c u o r' p → Till s (Within s.disk (Sys.typed t.next) t.disk) n d (behind Code.loop) c := by
  induction n with
  | zero => intro d c u o r' p h _ H; exact within_part b r f h H
  | succ n ih =>
    intro d c u o r' p h f3 H; refine ⟨within_part b r f h H, (step b box H (fun _ => trivial) (fun _ => trivial) fun _ _ _ _ => trivial).mono ?_⟩
    rintro d' l c' (⟨o, rfl⟩ | ⟨rfl, u', o2, r2, p2, H', e⟩)
    · exact .inl ⟨o, within_part b r f h H⟩
    · refine .inr ⟨rfl, H.later b ⟨u', o2, r2, p2, H', e⟩, ?_⟩; rcases e with ⟨rfl, _⟩ | ⟨_, x, rfl, rfl, rfl⟩
      · exact .inr (ih _ _ _ _ _ _ h f3 H')
      · have h' : Sys.Through t u' := .more h f3 x
        rcases Classical.em (Sys.phase u' = 3) with g | g
        · exact .inl ⟨within_part b r f h' H', u', H', Sys.round_waits b (Sys.through_rounds r h) (.inl f3) x g⟩
        · exact .inr (ih _ _ _ _ _ _ h' g H')
/-- in the rounds in which no process asks, no block changes -/
theorem quiet_at {s t : Sys.State} {m : Sys.Mem} {x : List UInt8} (b : Sys.Start s) (R : Sys.Rounds s t) (P : Sys.Part t ⟨m, d, x⟩) (f : Sys.phase t ≠ 8 ∧ Sys.phase t ≠ 12) : d = t.disk := by
  funext e q
  cases Sys.always R b with
  | begins G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | first d G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | tables d i _ G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | gates d G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | search d G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | mark d G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | limits d G => exact Sys.part_disk G P e q (.inr (Sys.no_may q))
  | runs d L G => exact Sys.part_quiet G f P e q
theorem quiet {s t : Sys.State} (b : Sys.Start s) {o r : List UInt8} {p : Nat} (H : Head s d c t o r p) (f : Sys.phase t ≠ 8 ∧ Sys.phase t ≠ 12) : d = t.disk := quiet_at b H.rounds ⟨o, r, H.whole, H.even, H.done⟩ f
/-- **what holds at the head of the loop**, `s`: the state from which `sys` started.
The disks have only changed where they themselves allow it. If a round begins in which the typed rights are given (state 17; `Sys.typed t.next` are these rights), then from now on, record after record up to the prompt, or to a stop, only blocks change that these rights allow, on a disk of ours. And in a round in which no process asks (all states but 8 and 12), no block changes, so also not between the prompt and state 17. -/
structure Rule [Progs] [Firm] (s : Sys.State) (d : Disks) (c : Cpu) : Prop where
  kept : Kept s.disk d
  typed : ∀ (t : Sys.State), Turn s t d c → Sys.phase t = 17 → ∀ (n : Nat), Till s (Within s.disk (Sys.typed t.next) d) n d (behind Code.loop) c
  quiet : ∀ (t : Sys.State) (o o' : List UInt8) (p : Nat), Head s d c t o o' p → (Sys.phase t ≠ 8) ∧ (Sys.phase t ≠ 12) → d = t.disk
theorem between_rule {s : Sys.State} (b : Sys.Start s) (box : Boxed F) (h : Between s d c) : Rule s d c := by
  refine ⟨h.kept b, fun t H f n => ?_, fun t o o' p H f => quiet b H f⟩
  have e : d = t.disk := quiet b H (by omega)
  have q := till_part b box H.rounds f n d c t [] _ _ .none (by omega) H
  rw [← e] at q; exact q
/-- at the head of the loop after each of the next `n` records stands `Between`, and `Rule` holds; or the machine has stopped, and `Kept` holds -/
def Each [Progs] [Firm] (s : Sys.State) : Nat → Disks → List Ins → Cpu → Prop
  | 0, _, _, _ => True
  | n + 1, d, l, c => Flows (fun d' l' c' => ((Over l' c') ∧ (Kept s.disk d')) ∨ ((l' = behind Code.loop) ∧ (Later c c') ∧ (Between s d' c') ∧ (Rule s d' c') ∧ (Each s n d' l' c'))) d l c
theorem each_between {s : Sys.State} (b : Sys.Start s) (box : Boxed F) (n : Nat) : ∀ (d : Disks) (c : Cpu), Between s d c → Each s n d (behind Code.loop) c := by
  induction n with
  | zero => intro d c _; trivial
  | succ n ih =>
    intro d c h; have h0 := h; obtain ⟨t, o, r, p, h⟩ := h; refine (step b box h (fun _ => trivial) (fun _ => trivial) fun _ _ _ _ => trivial).mono ?_
    rintro d' l c' (⟨o, rfl⟩ | ⟨rfl, h'⟩)
    · exact .inl ⟨o, h0.kept b⟩
    · exact .inr ⟨rfl, h.later b h', h'.between, between_rule b box h'.between, ih _ _ h'.between⟩
theorem run_mem {m m' : Sys.Mem} {x y : List UInt8} {b n : Nat} (g : Sys.Obey 3 0 b n ⟨m, d, x⟩ ⟨m', d, y⟩) : (m' = m) ∧ (y = slice m 0 b) := by
  rcases g with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, _, _, g1, g2⟩ | ⟨_, e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
  all_goals first | exact ⟨g1, g2⟩ | (exfalso; revert e; decide)
end Sand
namespace Sand
open Base Asm
open _root_.Code (Ins below atLeast equal unequal)
variable [P : Progs] [B : Boots] {d : Disks} {c : Cpu}
/-- the first record is one, too -/
theorem first_later {m0 : Mem} (h : Ready m0 c) {c' : Cpu} (A : At (Sys.m (slice (view c.mem) 0 512)) Code.REC c') : Later c c' := by
  refine ⟨fun e => ?_, firstRecord, _, _, _, h.at', A, .inr ⟨rfl, rfl⟩⟩
  have a := h.at'.hi; have a' := A.hi; have rn : Code.REC < 2 ^ 32 := by decide +kernel
  have es := ld_nat e h.at'.stop A.stop (by omega) (by omega)
  have e0 : Sys.m (slice (view c.mem) 0 512) = firstRecord := by rw [← A.recs, ← h.at'.recs, e, show (Sys.m (slice (view c.mem) 0 512)).length = firstRecord.length by omega]
  have L : firstRecord.length = 16 := rfl
  rcases sys_long (ready_start h (fun _ _ => [])) (.none _) with l | ⟨q, l⟩
  · rw [show Sys.m _ = _ from e0, L] at l; omega
  · rw [show Sys.m _ = _ from e0] at l; unfold Sys.halt at l; rw [Sys.rcd_eq] at l
    have n := congrArg List.length l; rw [List.length_append, Sys.enc_length, L] at n
    rw [List.eq_nil_of_length_eq_zero (by omega : q.length = 0), List.nil_append] at l; exact absurd l (by decide +kernel)
/-- the first record, and why the machine may stop there: the program for `sys` gives up on its first input -/
theorem first_why {m0 : Mem} (h : Ready m0 c) : Leads (fun l c' => ((Over l c') ∧ (Order c'.mem 0 512) ∧ (P.poor 0 (slice (view c'.mem) 0 512))) ∨ ((l = behind Code.loop) ∧ (Turn ⟨view c.mem, d, slice (view c.mem) 0 512⟩ ⟨view c.mem, d, slice (view c.mem) 0 512⟩ d c'))) (behind Code.loop) c := by
  obtain ⟨k, a, b, e⟩ := first_nat
  have some' : Sys.m (slice (view c.mem) 0 512) ≠ [] := by
    rcases sys_long (ready_start h (fun _ _ => [])) (.none _) with l | ⟨q, l⟩
    · intro e; dsimp only at l; rw [e] at l; simp at l
    · dsimp only at l; rw [l]; unfold Sys.halt; rw [Sys.rcd_eq]; intro e; have := congrArg List.length e; rw [List.length_append, Sys.enc_length] at this; simp at this
  refine (does_these h.at' (.inr (.inr (.inl k)))).mono fun l c' u => ?_
  rcases u with (u | ⟨u, A, O, g⟩) | ⟨u, O, ⟨_, f⟩, v, w⟩ | ⟨u, _, A, O, g⟩
  · have o := u.2.2; unfold Odd at o; rw [k, a, b] at o; have l : firstRecord.length = 16 := rfl; omega
  · have g := g d []; rw [k, a, b] at g; have := congrArg List.length (run_mem g).2; rw [slice_len] at this; exact absurd this (by decide)
  · rw [a, b] at f w; rw [v]; rcases f with f | f
    · exact .inl ⟨⟨.inl u, (h.home.own O).speaks⟩, w, f⟩
    · rw [P.sys] at f; exact absurd f some'
  · have g := g d []; rw [k, a, b] at g; obtain ⟨g1, _⟩ := run_mem g; rw [b] at A
    refine .inr ⟨u, .none _, (List.nil_append _).symm, rfl, ?_, A, h.home.own O, rfl, fun e => absurd ((Sys.start_phase (ready_start h (fun _ _ => []))).symm.trans e) (by decide), fun e => ?_⟩
    · rw [g1]; exact .nil _
    · have p := Sys.start_phase (ready_start h d); rcases e with e | e
      · exact absurd (p.symm.trans e) (by decide)
      · exact absurd (.inl p) e
/-- the first record: `sys` runs for the first time -/
theorem first_turn {m0 : Mem} (h : Ready m0 c) : Leads (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (Later c c') ∧ (Turn ⟨view c.mem, d, slice (view c.mem) 0 512⟩ ⟨view c.mem, d, slice (view c.mem) 0 512⟩ d c'))) (behind Code.loop) c := by
  obtain ⟨k, a, b, e⟩ := first_nat
  refine (does_these h.at' (.inr (.inr (.inl k)))).mono fun l c' u => ?_
  rcases u with (u | ⟨u, A, O, g⟩) | u | ⟨u, _, A, O, g⟩
  · exact .inl ⟨.inl u.1, (h.home.own u.2.1).speaks⟩
  · have g := g d []; rw [k, a, b] at g; have := congrArg List.length (run_mem g).2; rw [slice_len] at this; exact absurd this (by decide)
  · exact .inl ⟨.inl u.1, (h.home.own u.2.1).speaks⟩
  · have g := g d []; rw [k, a, b] at g; obtain ⟨g1, _⟩ := run_mem g; rw [b] at A
    refine .inr ⟨u, first_later h A, .none _, (List.nil_append _).symm, rfl, ?_, A, h.home.own O, rfl, fun e => absurd ((Sys.start_phase (ready_start h (fun _ _ => []))).symm.trans e) (by decide), fun e => ?_⟩
    · rw [g1]; exact .nil _
    · have p := Sys.start_phase (ready_start h d); rcases e with e | e
      · exact absurd (p.symm.trans e) (by decide)
      · exact absurd (.inl p) e
/-- the same, less -/
theorem first_step {m0 : Mem} (h : Ready m0 c) : Leads (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (Later c c') ∧ (Between ⟨view c.mem, d, slice (view c.mem) 0 512⟩ d c'))) (behind Code.loop) c :=
  (first_turn (d := d) h).mono fun _ _ u => u.imp id fun u => ⟨u.1, u.2.1, _, _, _, _, u.2.2⟩
theorem Begins.mono [A : Answers] {T T' : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (h : Begins T l c) (w : ∀ (l : List Ins) (c : Cpu), T l c → T' l c) : Begins T' l c := by
  induction h with
  | now h => exact .now (w _ _ h)
  | code L _ ih => exact .code L ih
  | call g g' p a _ ih => exact .call g g' p a ih
  | clock g g' p _ ih => exact .clock g g' p ih
theorem Begins.code' [A : Answers] {T U : List Ins → Cpu → Prop} {l : List Ins} {c : Cpu} (h : Begins U l c) (w : ∀ (l : List Ins) (c : Cpu), U l c → Begins T l c) : Begins T l c := by
  induction h with
  | now h => exact w _ _ h
  | code L _ ih => exact .code L ih
  | call g g' p a _ ih => exact .call g g' p a ih
  | clock g g' p _ ih => exact .clock g g' p ih
/-- the same, if one does not want to know why -/
theorem began {c : Cpu} (add : c.reg 12 = B.add) (boot : c.reg 6 = B.boot) (gate : c.reg 14 = B.gate) (system : c.reg 13 = B.system) (copy : c.reg 7 = B.copy)
    (name : slice c.mem Code.BLOCKS 16 = BLOCK_GUID) (tab : ∀ (k : Nat), k < 6 → ld8 c.mem (Code.TABLE + 8 * k) = P.at' k) :
    Begins (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (Ready c.mem c'))) prog c := by
  refine .code' (began_why add boot gate system copy name tab) fun l c' u => ?_
  rcases u with ⟨n, rfl, w⟩ | u
  · exact .code w.2.2 fun _ _ o => .now (.inl o)
  · exact .now (.inr u)
theorem safe_ready {m0 : Mem} (h : Ready m0 c) (box : Boxed (Boots.firm)) (n : Nat) : Safe (Kept d) n d (behind Code.loop) c := by
  cases n with
  | zero => exact fun _ _ => .inl rfl
  | succ n =>
    refine ⟨fun _ _ => .inl rfl, .code (first_step (d := d) h) fun l c' u => ?_⟩
    rcases u with u | ⟨rfl, k, u⟩
    · exact .now (.inl ⟨u, fun _ _ => .inl rfl⟩)
    · exact .now (.inr ⟨rfl, k, safe_between (ready_start h d) box n _ _ u⟩)
/-- **The machine, from the first instruction of the base on**: it stops before it has come to its loop, or it comes to the head of the loop, and then, over any number of records, whatever keys, programs and processes do: each block of each disk is as it was at the start, or the disk itself allows to write it (`Sys.Allowed`: its first block says `SANDBOX DISK`, its table of limits in block 1 allows the block, and the block lies behind partition 1). -/
theorem machine_never (add : c.reg 12 = B.add) (boot : c.reg 6 = B.boot) (gate : c.reg 14 = B.gate) (system : c.reg 13 = B.system) (copy : c.reg 7 = B.copy)
    (name : slice c.mem Code.BLOCKS 16 = BLOCK_GUID) (tab : ∀ (k : Nat), k < 6 → ld8 c.mem (Code.TABLE + 8 * k) = P.at' k) (box : Boxed (Boots.firm)) (d : Disks) (n : Nat) :
    Begins (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (Safe (Kept d) n d l c'))) prog c :=
  (began add boot gate system copy name tab).mono fun l c' u => by
    rcases u with u | ⟨rfl, u⟩
    · exact .inl u
    · exact .inr ⟨rfl, safe_ready u box n⟩
/-- **The first promise, for the machine**: from the first instruction of the base on it stops, or comes to the head of its loop, goes over the first record, and then after each record `Rule` holds: what the limits allow, and from the moment at which rights are typed up to the next prompt only what these rights allow -/
theorem machine_typed (add : c.reg 12 = B.add) (boot : c.reg 6 = B.boot) (gate : c.reg 14 = B.gate) (system : c.reg 13 = B.system) (copy : c.reg 7 = B.copy)
    (name : slice c.mem Code.BLOCKS 16 = BLOCK_GUID) (tab : ∀ (k : Nat), k < 6 → ld8 c.mem (Code.TABLE + 8 * k) = P.at' k) (box : Boxed (Boots.firm)) (d : Disks) (n : Nat) :
    Begins (fun l c' => (Over l c') ∨ ((l = behind Code.loop) ∧ (∃ (s : Sys.State), (Sys.Start s) ∧ (s.disk = d) ∧ (Rule s d c') ∧ (Each s n d l c')))) prog c := by
  refine .code' (began add boot gate system copy name tab) fun l c' u => ?_
  rcases u with u | ⟨rfl, u⟩
  · exact .now (.inl u)
  · refine .code (first_step (d := d) u) fun l c2 v => .now ?_
    rcases v with v | ⟨rfl, _, v⟩
    · exact .inl v
    · have b := ready_start u d
      exact .inr ⟨rfl, _, b, rfl, between_rule b box v, each_between b box n _ _ v⟩
end Sand
