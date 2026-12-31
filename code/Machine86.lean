-- SPDX-License-Identifier: GPL-2.0-only
import Ended86
import March
import Moment
import Lone
/-! # The machine code of the base, `sys`, ring 3 and a command on files, in one theorem
`joined` (Joined86.lean) speaks of records that keep to `Obeys`. Here they are done by the machine code of the base: that each kind keeps to it, or the machine stops, is what `does_record`, `does_these`, `does_keys`, `does_disk`, `does_flush`, `does_boss`, `does_wipe` (proofs/) and `does_ring9` (Crossing.lean) say. So what is left to believe of the records is what the firmware does (`Sand.Reply` in proofs/Disks.lean) and what ring.S and the processor do (`Means`). -/
set_option autoImplicit false
namespace Joined
open Proven.Top X86K
open Box.X64 (Fetch Choice Means does_ring9 Crossed)
open Files (Order Cmd Stop)
open Base (nat4)
section
variable [P : Sand.Progs] [F : Sand.Firm] {fetch : Fetch} {e : Nat}
/-- what the record `r`, which comes next, tells disk `e`; nothing, if there is none -/
def way (e : Nat) (r : List UInt8) (m : Sys.Mem) : List Order := if r.length < 16 then [] else Sys.order e (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨m, fun _ _ => [], []⟩
theorem way_eq {r : List UInt8} (l16 : 16 ≤ r.length) (m : Sys.Mem) (d : Sand.Disks) (x : List UInt8) : way e r m = Sys.order e (Sys.field (r.take 16) 0 3) (Sys.field (r.take 16) 0 0) (Sys.field (r.take 16) 0 1) (Sys.field (r.take 16) 0 2) ⟨m, d, x⟩ := by
  rw [way, if_neg (by omega), Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)]; unfold Sys.order; dsimp only
/-- the machine is at the head of the loop, and the record that it does next tells the disk `w` -/
def Coming (e : Nat) (c : Asm.Cpu) (w : List Order) : Prop := ∃ (r : List UInt8) (p : Nat), (Sand.At r p c) ∧ (w = way e r (Sand.view c.mem))
/-- there is one such `w` -/
theorem coming_one {c : Asm.Cpu} {w w' : List Order} (h : Coming e c w) (h' : Coming e c w') : w = w' := by
  obtain ⟨r, p, A, rfl⟩ := h; obtain ⟨r', p', A', rfl⟩ := h'
  have a1 := congrArg UInt64.toNat (A.ptr.symm.trans A'.ptr); have a2 := congrArg UInt64.toNat (A.stop.symm.trans A'.stop)
  have b2 := A.hi; have b4 := A'.hi; have rn : Sand.Code.REC < 2 ^ 32 := by decide +kernel
  generalize Sand.Code.REC = R at b2 b4 rn
  simp only [UInt64.toNat_ofNat'] at a1 a2
  have e1 : p = p' := by omega
  have e2 : r.length = r'.length := by omega
  have e3 := A'.recs; rw [← e1, ← e2, A.recs] at e3; rw [e3]
/-- **`c'` is one record later than `c`**: both stand before a record, the memory is another one, and in `c'` one record less is to come in this round, or the next round begins -/
def Later (c c' : Asm.Cpu) : Prop := (c'.mem ≠ c.mem) ∧ (∃ (r r' : List UInt8) (p p' : Nat), (Sand.At r p c) ∧ (Sand.At r' p' c') ∧ ((r'.length + 16 = r.length) ∨ ((r.length = 16) ∧ (p' = Sand.Code.REC))))
/-- **a power cut at any moment of the next `n` records**, each of them the machine code of the base (`Flows`), as long as the command runs, up to `End` (before and after a record) or until the machine stops. `Later`: this record is really done; without it `Flows` could end where it begins. `L`: what disk `e` has been told until now. `I` holds of it, and also with the order of the record under way -/
def Cuts (I : List Order → Prop) (e : Nat) (End : Sand.Disks → Asm.Cpu → Sand.Disks → Asm.Cpu → Prop) : Nat → List Order → Sand.Disks → List Code.Ins → Asm.Cpu → Prop
  | 0, L, _, _, _ => I L
  | n + 1, L, d, l, c => (I L) ∧ (∃ (w : List Order), (Coming e c w) ∧ (I (L ++ w)) ∧
      (Sand.Flows (fun d' l' c' => (Sand.Over l' c') ∨ ((l' = Sand.behind Sand.Code.loop) ∧ (Later c c') ∧ ((End d c d' c') ∨ (Cuts I e End n (L ++ w) d' l' c')))) d l c))
/-! ## One record -/
omit P F in
/-- a number in the memory of `sys`, as the base and as `sys` read it -/
theorem cell_view (m : Nat → UInt8) (a : Nat) : Sys.n8 (Sand.view m) a = (Asm.ld8 m (Sand.Code.W + a)).toNat := by
  unfold Sand.view; generalize Sand.Code.W = W0
  have l : ∀ (b : Nat), Base.slice m b 8 = [m b, m (b + 1), m (b + 2), m (b + 3), m (b + 4), m (b + 5), m (b + 6), m (b + 7)] := fun b => rfl
  have b0 := (m (W0 + a)).toNat_lt; have b1 := (m (W0 + a + 1)).toNat_lt; have b2 := (m (W0 + a + 2)).toNat_lt; have b3 := (m (W0 + a + 3)).toNat_lt; have b4 := (m (W0 + a + 4)).toNat_lt; have b5 := (m (W0 + a + 5)).toNat_lt; have b6 := (m (W0 + a + 6)).toNat_lt; have b7 := (m (W0 + a + 7)).toNat_lt
  unfold Asm.ld8; rw [l, UInt64.toNat_ofNat']; unfold Sys.n8 Base.nat8 Base.nat4; simp only [List.getD_cons_zero, List.getD_cons_succ, ← Nat.add_assoc, Nat.reducePow]; omega
omit P F in
theorem ctx_one {i j : Nat} (h : Sys.PRC i = Sys.PRC j) : i = j := by unfold Sys.PRC at h; omega
/-- the machine has stopped in this record, and the disks are as before it; or the record is done: the next one, and `Obeys`; or `sys` has run, and its records come next -/
def Went (fetch : Fetch) (r : List UInt8) (p : Nat) (m : Nat → UInt8) (d : Sand.Disks) (x : List UInt8) (d' : Sand.Disks) (l : List Code.Ins) (c' : Asm.Cpu) : Prop := ((Sand.Over l c') ∧ (d' = d)) ∨ ((l = Sand.behind Sand.Code.loop) ∧ (Sand.Home c'.mem) ∧
  (((Sand.At (r.drop 16) (p + 16) c') ∧ (Sys.Obeys (Nine fetch) (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨Sand.view m, d, x⟩ ⟨Sand.view c'.mem, d', x⟩)) ∨
    ((r.drop 16 = []) ∧ (∃ (y : List UInt8), (Sand.At (Sys.m y) Sand.Code.REC c') ∧ (Sys.Obeys (Nine fetch) (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨Sand.view m, d, x⟩ ⟨Sand.view c'.mem, d', y⟩)))))
/-- `Obey` is all that is wanted, but of the records 6 and 9 -/
theorem plainly {k a b c : Nat} {s t : Sys.State} (h : Sys.Obey k a b c s t) (h6 : k ≠ 6) (h9 : k ≠ 9) : Sys.Obeys (Nine fetch) k a b c s t := ⟨h, fun z => absurd z h6, fun z => absurd z h9, fun z => absurd z h6⟩
/-- a run in ring 3 comes to `stop`, or it does not -/
theorem obeys_split {stop : UInt64} {k a b c : Nat} {s t : Sys.State} (h : Sys.Obeys (Nine fetch) k a b c s t) : (Sys.Obeys (Nine' fetch stop) k a b c s t) ∨
    ((k = 9) ∧ (a = Sys.PRC 0) ∧ (∃ c n z q, (Crossed 0 fetch c n z q s t) ∧ (Comes (Sys.real s.mem + Sys.TAB 0) fetch c stop n z))) := by
  obtain ⟨h1, h6, h9, h7⟩ := h
  by_cases k9 : k = 9 ∧ a = Sys.PRC 0
  · obtain ⟨c, n, z, q, X⟩ := h9 k9.1 k9.2
    by_cases e : Comes (Sys.real s.mem + Sys.TAB 0) fetch c stop n z
    · exact .inr ⟨k9.1, k9.2, c, n, z, q, X, e⟩
    · exact .inl ⟨h1, h6, fun _ _ => ⟨c, n, z, q, X, e⟩, h7⟩
  · exact .inl ⟨h1, h6, fun a b => absurd ⟨a, b⟩ k9, h7⟩
theorem went {d : Sand.Disks} {c : Asm.Cpu} {r : List UInt8} {p : Nat} {x : List UInt8} (means : Means F fetch) (A : Sand.At r p c) (H : Sand.Home c.mem) (l16 : 16 ≤ r.length)
    (rely : (nat4 r 12 = 11 → nat4 r 8 % 8 = 0) ∧ (nat4 r 12 = 13 → (0x8000 ≤ nat4 r 4) ∧ (nat4 r 4 + nat4 r 8 ≤ 0xA000)) ∧ (nat4 r 12 = 3 → nat4 r 0 = 0 → r.drop 16 = []) ∧
      (nat4 r 12 = 9 → ∃ (j : Nat), (j < 4) ∧ (nat4 r 0 = Sys.PRC j) ∧ (nat4 r 4 = Sys.TAB j) ∧ (Sys.Right (Sand.view c.mem) j))) :
    Sand.Flows (Went fetch r p c.mem d x) d (Sand.behind Sand.Code.loop) c := by
  obtain ⟨o11, o13, o3, o9⟩ := rely
  have asked : nat4 r 12 ≠ 9 → ∀ (d' : Sand.Disks) (l : List Code.Ins) (c' : Asm.Cpu), Sand.Asked r p c.mem d d' l c' → Went fetch r p c.mem d x d' l c' := fun n9 d' l c' u => by
    rcases u with u | u | ⟨u, A', H', g, g6⟩
    · exact .inl ⟨⟨.inl u.1, u.2.2.speaks⟩, u.2.1⟩
    · exact .inl ⟨⟨.inr u.1, u.2.2.speaks⟩, u.2.1⟩
    · refine .inr ⟨u, H', .inl ⟨A', g _, fun z y => ?_, fun z => absurd z n9, fun z => (g6 z).2 _ _⟩⟩
      refine ((g6 z).1 ?_).trans ?_
      · have y : Sys.n8 (Sand.view c'.mem) (Sys.CEL + 24) = 0 := y
        rw [cell_view] at y; exact UInt64.toNat_inj.1 y
      · unfold Base.slice Sys.slice Sand.view; simp only [Sys.BLK, Nat.add_assoc]
  generalize hk : nat4 r 12 = k at *
  rcases Classical.em (k = 1 ∨ k = 2 ∨ k = 11) with q | q
  · refine .code (Sand.does_record A (by rw [hk]; rcases q with q | q | q <;> simp [q]; exact o11 q)) fun l c1 u => .now ?_
    rcases u with u | ⟨u, A', O', g⟩
    · exact .inl ⟨⟨.inl u.1, (H.own u.2).speaks⟩, rfl⟩
    · exact .inr ⟨u, H.own O', .inl ⟨A', plainly (g _ _) (by omega) (by omega)⟩⟩
  rcases Classical.em (k = 3) with q3 | q3
  · refine .code (Sand.does_these A (.inr (.inr (.inl (hk.trans q3))))) fun l c1 u => .now ?_
    rcases u with (u | ⟨u, A', O', g⟩) | ⟨u, a0, A', O', g⟩
    · exact .inl ⟨⟨.inl u.1, (H.own u.2).speaks⟩, rfl⟩
    · exact .inr ⟨u, H.own O', .inl ⟨A', plainly (g _ _) (by omega) (by omega)⟩⟩
    · exact .inr ⟨u, H.own O', .inr ⟨o3 q3 a0, _, A', plainly (g d x) (by omega) (by omega)⟩⟩
  rcases Classical.em (k = 4 ∨ k = 15 ∨ k = 6) with q4 | q4
  · exact (Sand.does_disk A H (by rw [hk]; exact q4) (fun _ => trivial) (fun _ => trivial)).mono (asked (by omega))
  rcases Classical.em (k = 5 ∨ k = 12 ∨ k = 8 ∨ k = 10) with q5 | q5
  · exact (Sand.does_keys A H (by rw [hk]; exact q5)).mono (asked (by omega))
  rcases Classical.em (k = 14) with q14 | q14
  · exact (Sand.does_flush A H (hk.trans q14)).mono (asked (by omega))
  rcases Classical.em (k = 13) with q13 | q13
  · exact (Sand.does_boss A H (hk.trans q13) (o13 q13).1 (o13 q13).2).mono (asked (by omega))
  rcases Classical.em (k = 16) with q16 | q16
  · exact (Sand.does_wipe A H (hk.trans q16)).mono fun d' l c' u => asked (by omega) d' l c' u.1
  rcases Classical.em (k = 9) with q9 | q9
  · obtain ⟨j, hj, ea, eb, R⟩ := o9 q9
    refine (does_ring9 means hj A H (hk.trans q9) ea eb R).mono ?_
    rintro d' l c' (u | ⟨u, A', H', rfl, ⟨f, n, z, q, w⟩, g⟩)
    · exact .inl ⟨⟨.inl u.1, u.2.2.speaks⟩, u.2.1⟩
    · refine .inr ⟨u, H', .inl ⟨A', by rw [ea, eb, hk, q9]; exact g _, fun z => by omega, fun _ a0 => ?_, fun z => by omega⟩⟩
      obtain rfl := ctx_one (ea.symm.trans a0); exact ⟨f, n, z, q, w _⟩
  · exact .code (Sand.does_other A (by rw [hk]; exact Sand.no_kind k (by omega))) fun l c1 u => .now (.inl ⟨⟨.inl u.1, (H.own u.2).speaks⟩, rfl⟩)
/-! ## All of them -/
variable {b : Sys.State} {X : Sys.Mem → Prop} {L0 Kr : Sandbox.Rights} {D : Nat → Nat → List UInt8}
/-- the base is at the head of its loop, a round of `sys` begins, and `t` is the state of the machine: its memory, its disks, and what `sys` gets in this round -/
structure Fits (t : Sys.State) (d : Sand.Disks) (c : Asm.Cpu) : Prop where
  mem : t.mem = Sand.view c.mem
  disk : t.disk = d
  at' : Sand.At (Sys.m t.next) Sand.Code.REC c
  home : Sand.Home c.mem
/-- the head of the loop while the command runs: `L` are the orders of the rounds since `b` and of the records `o` of this one -/
structure Mid (fetch : Fetch) (stop : UInt64) (X : Sys.Mem → Prop) (L0 Kr : Sandbox.Rights) (D : Nat → Nat → List UInt8) (e : Nat) (b : Sys.State) (L : List Order) (d : Sand.Disks) (c : Asm.Cpu) (t : Sys.State) (o r : List UInt8) (p : Nat) (l l' : List Order) : Prop where
  line : Line (Nine' fetch stop) e b t l
  running : Running t
  runs : Sys.Runs X L0 Kr D e t
  log : Sys.Log (Nine' fetch stop) e o t ⟨Sand.view c.mem, d, t.next⟩ l'
  all : L = l ++ l'
  whole : Sys.m t.next = o ++ r
  even : o.length % 16 = 0
  at' : Sand.At r p c
  home : Sand.Home c.mem
  pos : p = Sand.Code.REC + o.length
/-- an output of `sys` has more than one record, or it stops the machine -/
theorem long_round {E : Sys.Mem → Prop} {Z : Prop} {L : Sandbox.Rights} {D : Nat → Nat → List UInt8} {d : Nat} {s : Sys.State} (G : Sys.Good E Z L D d s) (f : Sys.phase s ≠ 3) : (64 ≤ (Sys.m s.next).length) ∨ (∃ (o : List UInt8), Sys.m s.next = Sys.halt s.next o) := by
  rcases Sys.Keyed.m_ends (x := s.next) (by rw [Sys.cell G 1 (by decide)]; exact G.inv.long) (.inl (by rw [Sys.cell G 4 (by decide)]; exact f)) with ⟨o, e⟩ | ⟨f', a, n, o, _, _, e⟩ | ⟨o, e⟩
  · rw [e]; exact .inl Sand.prompt_long
  · rw [e]; exact .inl Sand.nxt_long
  · exact .inr ⟨o, e⟩
theorem ptr_same {r r' : List UInt8} {p p' : Nat} {c c' : Asm.Cpu} (a : Sand.At r p c) (a' : Sand.At r' p' c') (e : c'.mem = c.mem) : p = p' := by
  have rn : Sand.Code.REC < 2 ^ 32 := by decide +kernel
  have h := a.hi; have h' := a'.hi
  exact Sand.ld_nat e a.ptr a'.ptr (by omega) (by omega)
/-- the record that was done is behind: in the same round .. -/
theorem later_in {r : List UInt8} {p : Nat} {c c' : Asm.Cpu} (a : Sand.At r p c) (l16 : 16 ≤ r.length) (a' : Sand.At (r.drop 16) (p + 16) c') : Later c c' :=
  ⟨fun e => by have := ptr_same a a' e; omega, r, r.drop 16, p, p + 16, a, a', .inl (by rw [List.length_drop]; omega)⟩
/-- .. or in the one before -/
theorem later_next {stop : UInt64} {L : List Order} {d : Sand.Disks} {c c' : Asm.Cpu} {t s' : Sys.State} {o r y : List UInt8} {p : Nat} {l l' : List Order} (M : Mid fetch stop X L0 Kr D e b L d c t o r p l l') (l16 : r.length = 16) (g : Sys.Obey (nat4 r 12) (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨Sand.view c.mem, d, t.next⟩ s') (a' : Sand.At (Sys.m y) Sand.Code.REC c') : Later c c' := by
  refine ⟨fun e => ?_, r, _, p, _, M.at', a', .inr ⟨l16, rfl⟩⟩
  have q := ptr_same M.at' a' e; have w := M.pos
  have o0 : o = [] := List.eq_nil_of_length_eq_zero (by omega)
  have W := M.whole; rw [o0, List.nil_append] at W
  rcases long_round M.runs.1 (by have := M.running; unfold Running at this; omega) with h | ⟨o', h⟩
  · rw [W] at h; omega
  · rw [W] at h; unfold Sys.halt at h; rw [Sys.rcd_eq] at h
    have o1 : o' = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length h; rw [List.length_append, Sys.enc_length] at this; omega)
    rw [o1, List.nil_append] at h
    have k : nat4 r 12 = 7 := by rw [h]; decide +kernel
    rw [k] at g; simp [Sys.Obey] at g
theorem Mid.rely {stop : UInt64} (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) {L : List Order} {d : Sand.Disks} {c : Asm.Cpu} {t : Sys.State} {o r : List UInt8} {p : Nat} {l l' : List Order} (h : Mid fetch stop X L0 Kr D e b L d c t o r p l l') (l16 : 16 ≤ r.length) :
    (nat4 r 12 = 11 → nat4 r 8 % 8 = 0) ∧ (nat4 r 12 = 13 → (0x8000 ≤ nat4 r 4) ∧ (nat4 r 4 + nat4 r 8 ≤ 0xA000)) ∧ (nat4 r 12 = 3 → nat4 r 0 = 0 → r.drop 16 = []) ∧
      (nat4 r 12 = 9 → ∃ (j : Nat), (j < 4) ∧ (nat4 r 0 = Sys.PRC j) ∧ (nat4 r 4 = Sys.TAB j) ∧ (Sys.Right (Sand.view c.mem) j)) := by
  have G := h.runs.1
  have q := Sys.orders_of (by rw [Sys.cell G 14 (by decide)]; exact G.inv.who) (fun _ => hX _ G.inv.more) (show Sys.m t.next = o ++ (r.take 16 ++ r.drop 16) by rw [h.whole, List.take_append_drop]) h.even (by rw [List.length_take]; omega) (Sys.log_exec h.log)
  rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)] at q; exact q
/-- **the record that the machine has just done was a run of the process in ring 3, and in this run it has come to `stop`**. `d`, `c`: the machine before the record; `d'`, `c'`: behind it -/
def Passed (fetch : Fetch) (stop : UInt64) (d : Sand.Disks) (c : Asm.Cpu) (d' : Sand.Disks) (c' : Asm.Cpu) : Prop := (∃ (r : List UInt8) (p : Nat), (Sand.At r p c) ∧ (nat4 r 12 = 9) ∧ (nat4 r 0 = Sys.PRC 0)) ∧
  (∃ (x y : List UInt8) (c0 : Nat → Choice) (n : Nat) (z q : Box.X64.Sys), (Crossed 0 fetch c0 n z q ⟨Sand.view c.mem, d, x⟩ ⟨Sand.view c'.mem, d', y⟩) ∧ (Comes (Sys.real (Sand.view c.mem) + Sys.TAB 0) fetch c0 stop n z))
/-- **the disk is as the process says at its end**: `d`, `c`: the machine before the record in which it comes to `stop`; `d'`, `c'`: behind it; `d0`: disk `e` when the command began. Whatever run of the process leads from the one to the other and first comes to `stop` as `y`: what register 8 is in `y` tells what is true on the disk (`Finished`) -/
def Settled (fetch : Fetch) (stop : UInt64) (e : Nat) (d0 : Nat → List UInt8) (p : Sandbox.Space) (cmd : Cmd) (words : List _root_.Text) (d : Sand.Disks) (c : Asm.Cpu) (d' : Sand.Disks) (c' : Asm.Cpu) : Prop :=
  ∀ (x x' : List UInt8) (c0 : Nat → Choice) (n : Nat) (z q y : Box.X64.Sys), Crossed 0 fetch c0 n z q ⟨Sand.view c.mem, d, x⟩ ⟨Sand.view c'.mem, d', x'⟩ → Reaches (Sys.real (Sand.view c.mem) + Sys.TAB 0) fetch c0 stop y n z → Finished d0 (d' e) p cmd words (rg y.cpu 8)
/-- the command is over, the round that begins is none of it; or its process has come to the end of rounds.lean, and `S` holds -/
def Ended' (fetch : Fetch) (stop : UInt64) (S : Sand.Disks → Asm.Cpu → Sand.Disks → Asm.Cpu → Prop) (d : Sand.Disks) (c : Asm.Cpu) (d' : Sand.Disks) (c' : Asm.Cpu) : Prop := (∃ (t : Sys.State), (Fits t d' c') ∧ ¬ (Running t)) ∨ ((Passed fetch stop d c d' c') ∧ (S d c d' c'))
variable {I : List Order → Prop}
/-- **`Cuts` does not end where it begins**: the place at which the record begins is none of those that it asks for behind the record -/
theorem cuts_moves (Q : Prop) (c : Asm.Cpu) : ¬ ((Sand.Over (Sand.behind Sand.Code.loop) c) ∨ ((Sand.behind Sand.Code.loop = Sand.behind Sand.Code.loop) ∧ (Later c c) ∧ Q)) := by
  rintro (h | ⟨_, h, _⟩)
  · exact absurd h.1 (by decide +kernel)
  · exact h.1 rfl
theorem cuts {stop : UInt64} {S : Sand.Disks → Asm.Cpu → Sand.Disks → Asm.Cpu → Prop} (means : Means F fetch) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (good : ∀ (t : Sys.State) (l l' : List Order), Line (Nine' fetch stop) e b t l → Running t → Sys.Cut (Nine' fetch stop) e (Sys.m t.next) t l' → I (l ++ l'))
    (last : ∀ (t : Sys.State) (l l' : List Order) (o r y : List UInt8) (d d' : Sand.Disks) (c c' : Asm.Cpu), Line (Nine' fetch stop) e b t l → Running t → Sys.m t.next = o ++ (r.take 16 ++ r.drop 16) → 16 ≤ r.length → nat4 r 12 = 9 → Sys.Log (Nine' fetch stop) e o t ⟨Sand.view c.mem, d, t.next⟩ l' →
      Sys.Obey 9 (nat4 r 0) (nat4 r 4) (nat4 r 8) ⟨Sand.view c.mem, d, t.next⟩ ⟨Sand.view c'.mem, d', y⟩ → S d c d' c') (n : Nat) :
    ∀ (L : List Order) (d : Sand.Disks) (c : Asm.Cpu) (t : Sys.State) (o r : List UInt8) (p : Nat) (l l' : List Order), Mid fetch stop X L0 Kr D e b L d c t o r p l l' → Cuts I e (Ended' fetch stop S) n L d (Sand.behind Sand.Code.loop) c := by
  induction n with
  | zero => intro L d c t o r p l l' M; rw [M.all]; exact good t l l' M.line M.running (.inl ⟨o, r, _, M.whole.symm, M.log⟩)
  | succ n ih =>
    intro L d c t o r p l l' M
    have now := good t l l' M.line M.running (.inl ⟨o, r, _, M.whole.symm, M.log⟩)
    refine ⟨by rw [M.all]; exact now, way e r (Sand.view c.mem), ⟨r, p, M.at', rfl⟩, ?_, ?_⟩
    all_goals rcases Classical.em (r.length < 16) with sh | l16
    · rw [way, if_pos sh, List.append_nil, M.all]; exact now
    · have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
      rw [M.all, List.append_assoc]; refine good t l _ M.line M.running (.inr ⟨o, r.take 16, r.drop 16, _, l', by rw [List.append_assoc, List.take_append_drop]; exact M.whole.symm, lc, M.log, ?_⟩)
      exact congrArg (l' ++ ·) (way_eq (Nat.le_of_not_lt l16) _ _ _)
    · have even' : r.length % 16 = 0 := by
        obtain ⟨l, h, _⟩ := Sys.m_made t.next; have := congrArg List.length (h.symm.trans M.whole); rw [Sys.records_length, List.length_append] at this; have := M.even; omega
      have r0 : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst r0; exact .code (Sand.does_other M.at' (by decide)) fun l c1 u => .now (.inl ⟨.inl u.1, (M.home.own u.2).speaks⟩)
    · have l16 : 16 ≤ r.length := by omega
      have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
      refine (went (x := t.next) means M.at' M.home l16 (M.rely hX l16)).mono ?_
      have wy : way e r (Sand.view c.mem) = Sys.order e (Sys.field (r.take 16) 0 3) (Sys.field (r.take 16) 0 0) (Sys.field (r.take 16) 0 1) (Sys.field (r.take 16) 0 2) ⟨Sand.view c.mem, d, t.next⟩ := way_eq l16 _ _ _
      rintro d' l1 c' (u | ⟨rfl, H', ⟨A', g⟩ | ⟨e0, y, A', g⟩⟩)
      · exact .inl u.1
      · have ob := g.1
        have lt := later_in M.at' l16 A'
        rcases obeys_split (stop := stop) g with g | ⟨k9, a9, c0, n0, z, q, X, C⟩
        rotate_left
        · exact .inr ⟨rfl, lt, .inl (.inr ⟨⟨⟨r, p, M.at', k9, a9⟩, _, _, c0, n0, z, q, X, C⟩, last t l l' o r _ d d' c c' M.line M.running (by rw [List.take_append_drop]; exact M.whole) l16 k9 M.log (by rw [← k9]; exact ob)⟩)⟩
        have lg := Sys.Log.snoc M.log lc (by rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)]; exact g); rw [← wy] at lg
        exact .inr ⟨rfl, lt, .inr (ih _ _ _ t (o ++ r.take 16) (r.drop 16) (p + 16) l _ ⟨M.line, M.running, M.runs, lg, by rw [M.all, List.append_assoc], by rw [M.whole, List.append_assoc, List.take_append_drop], by rw [List.length_append, lc]; have := M.even; omega, A', H', by rw [List.length_append, lc]; have := M.pos; omega⟩)⟩
      · have ob := g.1
        have lt := later_next M (by have := congrArg List.length e0; rw [List.length_drop, List.length_nil] at this; omega) ob A'
        rcases obeys_split (stop := stop) g with g | ⟨k9, a9, c0, n0, z, q, X, C⟩
        rotate_left
        · exact .inr ⟨rfl, lt, .inl (.inr ⟨⟨⟨r, p, M.at', k9, a9⟩, _, _, c0, n0, z, q, X, C⟩, last t l l' o r _ d d' c c' M.line M.running (by rw [List.take_append_drop]; exact M.whole) l16 k9 M.log (by rw [← k9]; exact ob)⟩)⟩
        have lg := Sys.Log.snoc M.log lc (by rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide)]; exact g); rw [← wy] at lg
        have hw : o ++ r.take 16 = Sys.m t.next := by have := M.whole; rw [← List.take_append_drop 16 r, e0, List.append_nil] at this; exact this.symm
        rw [hw] at lg
        have L' := Line.round M.line M.running lg
        have R' := Sys.runs_on hX M.runs (by have := M.running; unfold Running Sys.phase at this; unfold Sys.running; omega) _ (Sys.log_exec lg)
        refine .inr ⟨rfl, lt, ?_⟩
        rcases Classical.em (Running ⟨Sand.view c'.mem, d', y⟩) with g' | g'
        · exact .inr (ih _ _ _ _ [] _ _ _ [] ⟨L', g', R', .nil _, by rw [M.all, List.append_assoc, List.append_nil], (List.nil_append _).symm, rfl, A', H', rfl⟩)
        · exact .inl (.inl ⟨⟨Sand.view c'.mem, d', y⟩, ⟨rfl, rfl, A', H'⟩, g'⟩)
/-- **A command on files on the machine code of the base, and the power is cut at any moment.** As `joined`, but no record is assumed any more: the machine is at the head of the base's loop (`Fits`), and does record after record, any number `n` of them, with the machine code of the base, as long as the command runs. At each head of the loop, and also in the middle of each record: whatever a cut leaves of the orders until then, the one under way included, the partition has the old tree, or the one after the operation that was typed, and all else on the disk is as it was. It ends with the record in which the process comes to the end of the piece rounds.lean (`Passed`), and this record is still in it; then what register 8 says is true on the disk (`Settled`): for 0 the tree is the one after the operation; or when the command is over, or the machine has stopped.
Still to believe: the firmware (`Sand.Reply`), ring.S and the processor (`Means`, `Reads`, `Ints`), the disk (`Stop`), and that the machine comes to such a state (`now`, `handed`, `begins`). The programs of nano are functions here (`Progs`). A machine that meets all of it together: `whole_some` -/
theorem machine_files {p : Sandbox.Space} {comp : Proven.Top.Alloc.CompiledA} {E : Carry.Env} {cmd : Cmd} {words : List _root_.Text} {K : X86KState} {c : Asm.Cpu}
    (means : Means F fetch) (he : e < 4294967296) (small : p.first + p.count ≤ 2 ^ 64) (range : p.count < 2 ^ 32) (hX : ∀ (m : Sys.Mem), X m → ∀ (j : Nat), j < 4 → Sys.Right m j) (now : Now X L0 Kr D e p b)
    (reads : Flat.Reads fetch K.code) (ints : Ints fetch) (handed : Carry.Handed E comp (b.disk e) p cmd words K) (begins : Begins fetch E.stop K b) (none' : K.code E.stop = none) (fits : Fits b b.disk c) (n : Nat) :
    Cuts (fun L => ∀ (d' : Nat → List UInt8), Stop (b.disk e) L d' → Kept (b.disk e) d' p cmd words) e (Ended' fetch E.stop (Settled fetch E.stop e (b.disk e) p cmd words)) n [] b.disk (Sand.behind Sand.Code.loop) c := by
  refine cuts means hX (fun t l l' ln rn ct d' st => ?_) (fun t l l' o r y d d' c c' ln rn wh l16 k9 lg ob => ?_) n _ _ _ b [] _ _ [] [] ⟨.start, now.phase, now.runs, ?_, rfl, (List.nil_append _).symm, rfl, fits.at', fits.home, rfl⟩
  · exact joined he small range hX now reads ints handed begins ln (.inl ⟨by unfold Running at rn; omega, ct⟩) st
  · intro x x' c0 m z q w X R
    have lc : (r.take 16).length = 16 := by rw [List.length_take]; omega
    have ny : y = t.next := by simp only [Sys.Obey, reduceCtorEq, Nat.reduceEqDiff, false_and, false_or, or_false, or_self, true_and] at ob; exact ob.2.1
    subst ny
    have g : Sys.Obeys (Ends fetch E.stop (rg w.cpu 8)) (Sys.field (r.take 16) 0 3) (Sys.field (r.take 16) 0 0) (Sys.field (r.take 16) 0 1) (Sys.field (r.take 16) 0 2) ⟨Sand.view c.mem, d, t.next⟩ ⟨Sand.view c'.mem, d', t.next⟩ := by
      rw [Sand.field_nat r 3 (by decide), Sand.field_nat r 0 (by decide), Sand.field_nat r 1 (by decide), Sand.field_nat r 2 (by decide), k9]
      exact ⟨ob, fun k => by omega, fun _ _ => ⟨c0, m, z, q, w, ⟨X.cpu, X.pc, X.before, X.steps, X.after, X.cpu', X.pc', X.asks, X.beyond, X.disk, rfl⟩, R, rfl⟩, fun k => by omega⟩
    obtain ⟨t', lg', dt, p8⟩ := Sys.round_on wh lc (by rw [Sand.field_nat r 3 (by decide)]; exact k9) lg g
    have F := joined_ends he small range hX now reads ints handed begins none' ln rn lg' p8
    rw [dt] at F; exact F
  · have : (⟨Sand.view c.mem, b.disk, b.next⟩ : Sys.State) = b := by rw [← fits.mem]
    rw [this]; exact .nil _
end
end Joined
