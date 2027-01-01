-- SPDX-License-Identifier: GPL-2.0-only
import Loaded86
/-! # The firmware may also say yes
`gate_met` (Met86.lean) gives an answer to every question, but nearly always an error. If an answer "it is done" contradicted `Gate`, all that comes behind one would be proved for no reason: the base stops when it gets no memory or no disks. Here, for each kind of question, is an answer that says 0 and brings what was asked for: `gate_reads`, `gate_rooms`, `gate_devs`, `gate_opens`, `gate_places` (HandleProtocol for other protocols, with any place), `gate_events` and `gate_keys` (any event, any key), `gate_says` (all other functions, with any number in rax); a write that succeeds is `gate_writes` (Met86.lean), a copy is in `gate_met`. `enter_any`: around.S may come back with every memory that `ring` allows. That there is a firmware for which this holds: `small_apart`. -/
set_option autoImplicit false
namespace Sand.Bytes
open Proven.Top X86K Asm JT
open _root_.Code (Ins)
section
variable [P : Progs] [B : Boots]
/-- the functions that are called by one name each -/
def kinds (j : Nat) : UInt64 := [B.copy, B.fn 40, B.fn 96, B.fn 152, B.fn 248, B.fn 256, B.fn 312, B.fn 360, B.w8 (B.text + 48), B.w8 (B.text + 8), B.w8 (B.text + 40), B.w8 (B.keys + 8), B.boss + 8].getD j 0
/-- of errors nothing is said: each may come -/
def Errs (B : Boots) : Prop := (B.sick) ∧ (∀ (i : Nat), B.gone i)
/-- **a firmware whose functions are different ones**, and which gives two disks two names -/
structure Apart (B : Boots) : Prop where
  one : ∀ (i j : Nat), i < 13 → j < 13 → kinds (B := B) i = kinds (B := B) j → i = j
  read : ∀ (i j : Nat), j < 13 → B.w8 (B.block i + 24) ≠ kinds (B := B) j
  write : ∀ (i j : Nat), j < 13 → B.w8 (B.block i + 32) ≠ kinds (B := B) j
  both : ∀ (i j : Nat), B.w8 (B.block i + 24) ≠ B.w8 (B.block j + 32)
  forward : ∀ (n : Nat), n < 256 → (∀ (j : Nat), j < 13 → kinds (B := B) j ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800) ∧ (∀ (i : Nat), B.w8 (B.block i + 24) ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800)
  this : ∀ (i j : Nat), i < B.devs → j < B.devs → B.block i = B.block j → i = j
  names : ∀ (i j : Nat), i < B.devs → j < B.devs → B.w8 (B.list + UInt64.ofNat (8 * i)) = B.w8 (B.list + UInt64.ofNat (8 * j)) → i = j
  few : B.devs < 18446744073709551616
  ill : Errs B
/-- an answer keeps to `Gate` if it keeps to the lines about the function that was called; here are the lines that say what is brought -/
theorem gate_from (ill : Errs B) {s s' : X86KState} {d : Disks} (K : Comes s s') (ns : ¬ Flushing (cpuOf s)) (no : ∀ j ∈ [0, 4, 5, 7, 8, 9, 10, 12], (cpuOf s).reg 0 ≠ kinds (B := B) j) (fw : ∀ (n : Nat), n < 256 → (cpuOf s).reg 0 ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800) (wr : ∀ (i : Nat), (cpuOf s).reg 0 ≠ B.w8 (B.block i + 32))
    (rd : ∀ (i : Nat) (q : UInt64), Calls i q (cpuOf s) → (cpuOf s).reg 0 = B.w8 (B.block i + 24) → (∀ (a : Nat), (a < Code.BUF ∨ Code.BUF + 512 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a) ∧ ((cpuOf s').reg 0 = 0 → ∀ (j : Nat), j < 512 → (cpuOf s').mem (Code.BUF + j) = (d i q.toNat).getD j 0))
    (hd : ∀ (x : Nat), (cpuOf s).reg 0 = B.fn 152 → (cpuOf s).reg 8 = UInt64.ofNat x + B.add → Sand.Room x 8 → ∀ (a : Nat), (a < x ∨ x + 8 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a)
    (wt : (cpuOf s).reg 0 = B.fn 96 → ∀ (a : Nat), (a < Code.V + 96 ∨ Code.V + 104 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a)
    (st : (cpuOf s).reg 0 = B.w8 (B.keys + 8) → ∀ (a : Nat), (a < Code.V + 104 ∨ Code.V + 108 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a)
    (rm : (cpuOf s).reg 0 = B.fn 40 → (∀ (a : Nat), (a < Code.V + 144 ∨ Code.V + 152 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a) ∧ ((cpuOf s').reg 0 = 0 → ld8 (cpuOf s').mem (Code.V + 144) = B.room))
    (dv : (cpuOf s).reg 0 = B.fn 312 → (∀ (a : Nat), (a < Code.V + 136 ∨ Code.V + 152 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a) ∧ ((cpuOf s').reg 0 = 0 → (B.devs < 18446744073709551616) ∧ (ld8 (cpuOf s').mem (Code.V + 136) = UInt64.ofNat B.devs) ∧ (ld8 (cpuOf s').mem (Code.V + 144) = B.list)))
    (op : ∀ (i : Nat), i < B.devs → (cpuOf s).reg 0 = B.fn 152 → (cpuOf s).reg 1 = B.w8 (B.list + UInt64.ofNat (8 * i)) → (cpuOf s).reg 8 = UInt64.ofNat (Code.V + 160) + B.add → (∀ (a : Nat), (a < Code.V + 160 ∨ Code.V + 168 ≤ a) → (cpuOf s').mem a = (cpuOf s).mem a) ∧ ((cpuOf s').reg 0 = 0 → ld8 (cpuOf s').mem (Code.V + 160) = B.block i)) :
    Gate ⟨s, d⟩ ⟨s', d⟩ := by
  refine ⟨K, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => ill.1, fun _ _ => ill.1, fun i _ _ _ => ill.2 i.toNat⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩
  · exact fun i q c e => ⟨rfl, rd i q c e⟩
  · exact fun i _ _ e => absurd e (wr i)
  · exact fun x e e8 r => ⟨rfl, hd x e e8 r⟩
  · exact fun _ _ e => absurd e (no 0 (by simp))
  · exact fun _ _ _ e => absurd e (no 0 (by simp))
  · exact fun e _ => ⟨rfl, wt e⟩
  · exact fun e _ _ => ⟨rfl, st e⟩
  · exact fun e => absurd e (no 9 (by simp))
  · exact fun e => absurd e (no 10 (by simp))
  · exact fun n l e1 e2 => absurd ⟨(n, l), e1, e2⟩ ns
  · exact fun n hn e => absurd e (fw n hn)
  · exact fun _ _ _ e => absurd e (no 0 (by simp))
  · exact fun _ _ e => absurd e (no 0 (by simp))
  · exact fun e => absurd e (no 5 (by simp))
  · exact fun e => absurd e (no 8 (by simp))
  · exact fun e => absurd e (no 7 (by simp))
  · exact fun e => absurd e (no 0 (by simp))
  · exact fun e => absurd e (no 12 (by simp))
  · exact fun e => absurd e (no 4 (by simp))
  · exact fun e _ _ _ _ _ => ⟨fun a h _ => (rm e).1 a h, (rm e).2⟩
  · exact fun e _ _ _ _ _ _ => dv e
  · exact fun i hi e e1 _ _ e8 => op i hi e e1 e8
  · exact fun x e e8 r => hd x e e8 r
theorem kept_off {m m' : Mem} {x n : Nat} {l : List UInt8} (e : m' = Base.write m x l) (h : l.length = n) (a : Nat) (o : a < x ∨ x + n ≤ a) : m' a = m a := by rw [e]; unfold Base.write; rw [if_neg (by omega)]
/-- **ReadBlocks: it is done, and the block is there** -/
theorem gate_reads (H : Apart B) {s : X86KState} (R : Room s) (d : Disks) {i : Nat} {q : UInt64} (c : Calls i q (cpuOf s)) (e : (cpuOf s).reg 0 = (Boots.firm (B := B)).read i) (ns : ¬ Flushing (cpuOf s)) :
    ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (∀ (j : Nat), j < 512 → (cpuOf s').mem (Code.BUF + j) = (d i q.toNat).getD j 0) := by
  have ln : ((List.range 512).map fun j => (d i q.toNat).getD j 0).length = 512 := by simp
  obtain ⟨s', k1, k2, k3⟩ := window_met R Code.BUF ((List.range 512).map fun j => (d i q.toNat).getD j 0) 0 (by decide) (by rw [ln]; decide)
  have at' : ∀ (j : Nat), j < 512 → (cpuOf s').mem (Code.BUF + j) = (d i q.toNat).getD j 0 := fun j hj => by
    show memOf s' _ = _; rw [k3]; unfold Base.write; rw [ln, if_pos (by omega), Nat.add_sub_cancel_left]; simp [List.getD_eq_getElem?_getD, hj]
  have e : (cpuOf s).reg 0 = B.w8 (B.block i + 24) := e
  have no : ∀ {A : Prop} (j : Nat), j < 13 → (cpuOf s).reg 0 = kinds (B := B) j → A := fun j hj x => absurd (e.symm.trans x) (H.read i j hj)
  refine ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) x) (fun n hn x => (H.forward n hn).2 i (e.symm.trans x)) (fun j x => H.both i j (e.symm.trans x)) (fun i' q' c' _ => ?_) (fun _ x => no 3 (by decide) x) (fun x => no 2 (by decide) x) (fun x => no 11 (by decide) x) (fun x => no 1 (by decide) x) (fun x => no 6 (by decide) x) (fun _ _ x => no 3 (by decide) x), k2, at'⟩
  obtain ⟨_, _, h3, h4, _, h6, _⟩ := c; obtain ⟨_, _, h3', h4', _, h6', _⟩ := c'
  obtain rfl : i' = i := H.this _ _ h3' h3 (h4'.symm.trans h4); obtain rfl : q' = q := h6'.symm.trans h6
  exact ⟨kept_off k3 ln, fun _ => at'⟩
section
variable (H : Apart B) {s : X86KState} (R : Room s) (d : Disks) (ns : ¬ Flushing (cpuOf s))
include H R ns
/-- what a call of function `k` leaves out -/
theorem kind_no {k : Nat} (hk : k < 13) (e : (cpuOf s).reg 0 = kinds (B := B) k) : (∀ {A : Prop} (j : Nat), j < 13 → j ≠ k → (cpuOf s).reg 0 = kinds (B := B) j → A) ∧ (∀ (n : Nat), n < 256 → (cpuOf s).reg 0 ≠ B.boss + UInt64.ofNat (4 * n) + 0x5800) ∧ (∀ (i : Nat), (cpuOf s).reg 0 ≠ B.w8 (B.block i + 32)) ∧ (∀ (i : Nat), (cpuOf s).reg 0 ≠ B.w8 (B.block i + 24)) :=
  ⟨fun j hj n x => absurd (H.one k j hk hj (e.symm.trans x)) (Ne.symm n), fun n hn x => (H.forward n hn).1 k hk (e.symm.trans x), fun i x => H.write i k hk (x.symm.trans e), fun i x => H.read i k hk (x.symm.trans e)⟩
/-- **AllocatePages: here is the memory** -/
theorem gate_rooms (e : (cpuOf s).reg 0 = B.fn 40) : ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (ld8 (cpuOf s').mem (Code.V + 144) = B.room) := by
  obtain ⟨s', k1, k2, k3⟩ := window_met R (Code.V + 144) (Base.word B.room) 0 (by decide) (by rw [Base.word_len]; decide)
  have at' : ld8 (cpuOf s').mem (Code.V + 144) = B.room := by show ld8 (memOf s') _ = _; rw [k3]; exact ld_same _ _ _
  obtain ⟨no, fw, wr, rd⟩ := kind_no H R ns (k := 1) (by decide) e
  exact ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) (by simp at hj; omega) x) fw wr (fun i _ _ x => absurd x (rd i)) (fun _ x => no 3 (by decide) (by decide) x) (fun x => no 2 (by decide) (by decide) x) (fun x => no 11 (by decide) (by decide) x) (fun _ => ⟨kept_off k3 (Base.word_len _), fun _ => at'⟩) (fun x => no 6 (by decide) (by decide) x) (fun _ _ x => no 3 (by decide) (by decide) x), k2, at'⟩
/-- **LocateHandleBuffer: so many disks, and their names stand there** -/
theorem gate_devs (e : (cpuOf s).reg 0 = B.fn 312) : ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (ld8 (cpuOf s').mem (Code.V + 136) = UInt64.ofNat B.devs) ∧ (ld8 (cpuOf s').mem (Code.V + 144) = B.list) := by
  have l1 := Base.word_len (UInt64.ofNat B.devs); have l2 := Base.word_len B.list
  have ln : (Base.word (UInt64.ofNat B.devs) ++ Base.word B.list).length = 16 := by rw [List.length_append, l1, l2]
  obtain ⟨s', k1, k2, k3⟩ := window_met R (Code.V + 136) (Base.word (UInt64.ofNat B.devs) ++ Base.word B.list) 0 (by decide) (by rw [ln]; decide)
  have a1 : ld8 (cpuOf s').mem (Code.V + 136) = UInt64.ofNat B.devs := by
    refine (ld_congr (m := Base.write (memOf s) (Code.V + 136) (Base.word (UInt64.ofNat B.devs))) fun j h1 h2 => ?_).trans (ld_same _ _ _)
    show memOf s' j = _; rw [k3]; unfold Base.write; rw [ln, l1, if_pos (by omega), if_pos (by omega)]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show j - (Code.V + 136) < _ by rw [l1]; omega)]
  have a2 : ld8 (cpuOf s').mem (Code.V + 144) = B.list := by
    refine (ld_congr (m := Base.write (memOf s) (Code.V + 144) (Base.word B.list)) fun j h1 h2 => ?_).trans (ld_same _ _ _)
    show memOf s' j = _; rw [k3]; unfold Base.write; rw [ln, l2, if_pos (by omega), if_pos (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [l1]; omega), l1, show j - (Code.V + 136) - 8 = j - (Code.V + 144) by omega]
  obtain ⟨no, fw, wr, rd⟩ := kind_no H R ns (k := 6) (by decide) e
  exact ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) (by simp at hj; omega) x) fw wr (fun i _ _ x => absurd x (rd i)) (fun _ x => no 3 (by decide) (by decide) x) (fun x => no 2 (by decide) (by decide) x) (fun x => no 11 (by decide) (by decide) x) (fun x => no 1 (by decide) (by decide) x) (fun _ => ⟨kept_off k3 ln, fun _ => ⟨H.few, a1, a2⟩⟩) (fun _ _ x => no 3 (by decide) (by decide) x), k2, a1, a2⟩
/-- 8 bytes of our window are one place, whatever leads to it -/
theorem real_place {x y : Nat} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (e : (cpuOf s).reg 8 = UInt64.ofNat x + B.add) (e' : (cpuOf s).reg 8 = UInt64.ofNat y + B.add) : x = y := real_one (by omega) (by omega) (e.symm.trans e')
/-- **HandleProtocol for the disks: this is disk `i`** -/
theorem gate_opens {i : Nat} (hi : i < B.devs) (e : (cpuOf s).reg 0 = B.fn 152) (e1 : (cpuOf s).reg 1 = B.w8 (B.list + UInt64.ofNat (8 * i))) (e8 : (cpuOf s).reg 8 = UInt64.ofNat (Code.V + 160) + B.add) :
    ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (ld8 (cpuOf s').mem (Code.V + 160) = B.block i) := by
  obtain ⟨s', k1, k2, k3⟩ := window_met R (Code.V + 160) (Base.word (B.block i)) 0 (by decide) (by rw [Base.word_len]; decide)
  have at' : ld8 (cpuOf s').mem (Code.V + 160) = B.block i := by show ld8 (memOf s') _ = _; rw [k3]; exact ld_same _ _ _
  obtain ⟨no, fw, wr, rd⟩ := kind_no H R ns (k := 3) (by decide) e
  refine ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) (by simp at hj; omega) x) fw wr (fun i _ _ x => absurd x (rd i)) (fun x _ e' r => ?_) (fun x => no 2 (by decide) (by decide) x) (fun x => no 11 (by decide) (by decide) x) (fun x => no 1 (by decide) (by decide) x) (fun x => no 6 (by decide) (by decide) x) (fun j hj _ e1' _ => ?_), k2, at'⟩
  · unfold Sand.Room at r; nums at r; have := real_place H R ns (x := x) (y := Code.V + 160) (by omega) (by decide) e' e8; nums at this; omega
  · obtain rfl : j = i := H.names _ _ hj hi (e1'.symm.trans e1); exact ⟨kept_off k3 (Base.word_len _), fun _ => at'⟩
/-- **HandleProtocol for another protocol: it is at `v`**, any place -/
theorem gate_places (v : UInt64) {x : Nat} (r : Sand.Room x 8) (e : (cpuOf s).reg 0 = B.fn 152) (e8 : (cpuOf s).reg 8 = UInt64.ofNat x + B.add) :
    ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (ld8 (cpuOf s').mem x = v) := by
  have r0 := r; unfold Sand.Room at r0; nums at r0
  obtain ⟨s', k1, k2, k3⟩ := window_met R x (Base.word v) 0 (by nums; omega) (by rw [Base.word_len]; nums; omega)
  have at' : ld8 (cpuOf s').mem x = v := by show ld8 (memOf s') _ = _; rw [k3]; exact ld_same _ _ _
  obtain ⟨no, fw, wr, rd⟩ := kind_no H R ns (k := 3) (by decide) e
  refine ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) (by simp at hj; omega) x) fw wr (fun i _ _ x => absurd x (rd i)) (fun y _ e' r' => ?_) (fun x => no 2 (by decide) (by decide) x) (fun x => no 11 (by decide) (by decide) x) (fun x => no 1 (by decide) (by decide) x) (fun x => no 6 (by decide) (by decide) x) (fun j _ _ _ e' => ?_), k2, at'⟩
  · unfold Sand.Room at r'; nums at r'; obtain rfl := real_place H R ns (x := y) (y := x) (by omega) (by omega) e' e8; exact kept_off k3 (Base.word_len _)
  · have := real_place H R ns (x := x) (y := Code.V + 160) (by omega) (by decide) e8 e'; nums at this; omega
/-- **WaitForEvent: event `v` has come**, any number -/
theorem gate_events (v : UInt64) (e : (cpuOf s).reg 0 = B.fn 96) : ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (ld8 (cpuOf s').mem (Code.V + 96) = v) := by
  obtain ⟨s', k1, k2, k3⟩ := window_met R (Code.V + 96) (Base.word v) 0 (by decide) (by rw [Base.word_len]; decide)
  obtain ⟨no, fw, wr, rd⟩ := kind_no H R ns (k := 2) (by decide) e
  exact ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) (by simp at hj; omega) x) fw wr (fun i _ _ x => absurd x (rd i)) (fun _ x => no 3 (by decide) (by decide) x) (fun _ => kept_off k3 (Base.word_len _)) (fun x => no 11 (by decide) (by decide) x) (fun x => no 1 (by decide) (by decide) x) (fun x => no 6 (by decide) (by decide) x) (fun _ _ x => no 3 (by decide) (by decide) x), k2, by show ld8 (memOf s') _ = _; rw [k3]; exact ld_same _ _ _⟩
/-- **ReadKeyStroke: this key**, any 4 bytes -/
theorem gate_keys (k : List UInt8) (l : k.length = 4) (e : (cpuOf s).reg 0 = B.w8 (B.keys + 8)) : ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = 0) ∧ (Base.slice (cpuOf s').mem (Code.V + 104) 4 = k) := by
  obtain ⟨s', k1, k2, k3⟩ := window_met R (Code.V + 104) k 0 (by decide) (by rw [l]; decide)
  obtain ⟨no, fw, wr, rd⟩ := kind_no H R ns (k := 11) (by decide) e
  exact ⟨s', gate_from H.ill k1 ns (fun j hj x => no j (by simp at hj; omega) (by simp at hj; omega) x) fw wr (fun i _ _ x => absurd x (rd i)) (fun _ x => no 3 (by decide) (by decide) x) (fun x => no 2 (by decide) (by decide) x) (fun _ => kept_off k3 l) (fun x => no 1 (by decide) (by decide) x) (fun x => no 6 (by decide) (by decide) x) (fun _ _ x => no 3 (by decide) (by decide) x), k2, by show Base.slice (memOf s') _ _ = _; rw [k3, ← l]; exact Base.slice_write _ _ _⟩
end
/-- **all other functions may say any number `z`** and leave our memory alone; also what record 14 calls, if it is none of these -/
theorem gate_says (ill : Errs B) {s : X86KState} (R : Room s) (d : Disks) (z : UInt64) (no : ∀ j ∈ [0, 1, 3, 6], (cpuOf s).reg 0 ≠ kinds (B := B) j) (rd : ∀ (i : Nat), (cpuOf s).reg 0 ≠ B.w8 (B.block i + 24)) (wr : ∀ (i : Nat), (cpuOf s).reg 0 ≠ B.w8 (B.block i + 32)) :
    ∃ (s' : X86KState), (Gate ⟨s, d⟩ ⟨s', d⟩) ∧ ((cpuOf s').reg 0 = z) ∧ ((cpuOf s').mem = (cpuOf s).mem) := by
  obtain ⟨s', h1, h2, h3⟩ := window_met R Code.REC [] z (Nat.le_refl _) (by decide)
  have m : (cpuOf s').mem = (cpuOf s).mem := by show memOf s' = memOf s; rw [h3]; exact write_nil _ _
  refine ⟨s', ⟨h1, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => ill.1, fun _ _ => ill.1, fun i _ _ _ => ill.2 i.toNat⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => rfl⟩, h2, m⟩
  · exact fun i _ _ e => absurd e (rd i)
  · exact fun i _ _ e => absurd e (wr i)
  · exact fun _ e => absurd e (no 3 (by simp))
  · exact fun _ _ e => absurd e (no 0 (by simp))
  · exact fun _ _ _ e => absurd e (no 0 (by simp))
  · exact fun _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ => ⟨rfl, m⟩
  · exact fun _ _ => ⟨rfl, m⟩
  · exact fun _ _ _ _ _ => ⟨rfl, fun _ _ => by rw [m]⟩
  · exact fun _ _ _ => ⟨rfl, m⟩
  · exact fun _ _ _ e => absurd e (no 0 (by simp))
  · exact fun _ _ e => absurd e (no 0 (by simp))
  · exact fun _ _ _ _ _ => m
  · exact fun _ _ => m
  · exact fun _ _ _ _ _ _ => by rw [m]
  · exact fun _ _ _ _ => m
  · exact fun _ => m
  · exact fun _ _ => m
  · exact fun e => absurd e (no 1 (by simp))
  · exact fun e => absurd e (no 6 (by simp))
  · exact fun _ _ e => absurd e (no 3 (by simp))
  · exact fun _ e => absurd e (no 3 (by simp))
/-- **around.S may come back with any memory `m9` that `ring` allows**, if it is as before outside of the 288 MiB of `sys`. That a processor makes such an `m9` is not said here (`Example86.lean` follows one program) -/
theorem enter_any {s : X86KState} (R : Room s) {a b : Nat} {m9 : Sys.Mem} (q : Question a b (cpuOf s)) (h : B.ring a b (view (memOf s)) m9) (same : ∀ (i : Nat), 0x12000000 ≤ i → m9 i = view (memOf s) i) :
    ∃ (s' : X86KState), (Enter s s') ∧ (view (memOf s') = m9) := by
  have ln : (Base.slice m9 0 0x12000000).length = 0x12000000 := Base.slice_len _ _ _
  obtain ⟨s', k1, _, k3⟩ := window_met R Code.W (Base.slice m9 0 0x12000000) 0 (by decide) (by rw [ln]; decide)
  have v : view (memOf s') = m9 := by
    funext i; unfold view; rw [k3]; unfold Base.write; rw [ln]; by_cases x : i < 0x12000000
    · rw [if_pos (by omega), Nat.add_sub_cancel_left]; unfold Base.slice; simp [List.getD_eq_getElem?_getD, x]
    · rw [if_neg (by omega)]; exact (same i (by omega)).symm
  refine ⟨s', ⟨k1, fun a' b' q' => ⟨m9, ?_⟩⟩, v⟩
  obtain ⟨q1, q2, q3, q4⟩ := q; obtain ⟨p1, p2, p3, p4⟩ := q'
  have ow : Code.OWN = 0x2000000 := rfl; rw [ow] at q3 q4 p3 p4
  have ea := num_one (by rw [num_W]; omega) (by rw [num_W]; omega) (p1.symm.trans q1); have eb := real_one (B := B) (by rw [num_W]; omega) (by rw [num_W]; omega) (p2.symm.trans q2)
  obtain rfl : a' = a := by omega
  obtain rfl : b' = b := by omega
  have v' : ∀ i, view (cpuOf s').mem i = m9 i := fun i => congrFun v i
  exact ⟨h, fun x hx => by show memOf s' x = memOf s x; rw [k3]; unfold Base.write; rw [if_neg (by omega)], fun i _ => v' i, fun i _ => by rw [v']⟩
end
/-- **there is such a firmware**: the one of Loaded86.lean, from which all these runs begin -/
theorem small_apart : Apart small := by
  have k : ∀ (i : Nat), i < 13 → ∀ (j : Nat), j < 13 → kinds (B := small) i = kinds (B := small) j → i = j := by decide +kernel
  have t : ∀ (i : Nat), i < 2 → ∀ (j : Nat), j < 2 → small.block i = small.block j → i = j := by decide +kernel
  have u : ∀ (i : Nat), i < 2 → ∀ (j : Nat), j < 2 → small.w8 (small.list + UInt64.ofNat (8 * i)) = small.w8 (small.list + UInt64.ofNat (8 * j)) → i = j := by decide +kernel
  refine ⟨fun i j hi hj => k i hi j hj, fun i => ?_, fun i => ?_, fun i j => ?_, fun n hn => ⟨?_, fun i => ?_⟩, fun i j hi hj => t i hi j hj, fun i j hi hj => u i hi j hj, by decide, trivial, fun _ => trivial⟩
  · exact small_block (fun _ b => ∀ (j : Nat), j < 13 → small.w8 (b + 24) ≠ kinds (B := small) j) (by decide +kernel) (fun _ _ => by decide +kernel) i
  · exact small_block (fun _ b => ∀ (j : Nat), j < 13 → small.w8 (b + 32) ≠ kinds (B := small) j) (by decide +kernel) (fun _ _ => by decide +kernel) i
  · have h : ∀ (i : Nat), small.w8 (small.block i + 24) = 0x39000 := small_block (fun _ b => small.w8 (b + 24) = 0x39000) (by decide +kernel) (fun _ _ => by decide +kernel)
    rw [h i]; exact small_block (fun _ b => (0x39000 : UInt64) ≠ small.w8 (b + 32)) (by decide +kernel) (fun _ _ => by decide +kernel) j
  · revert n; decide +kernel
  · have h : ∀ (i : Nat), small.w8 (small.block i + 24) = 0x39000 := small_block (fun _ b => small.w8 (b + 24) = 0x39000) (by decide +kernel) (fun _ _ => by decide +kernel)
    rw [h i]; revert n; decide +kernel
end Sand.Bytes
