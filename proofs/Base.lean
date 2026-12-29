-- SPDX-License-Identifier: GPL-2.0-only
import ProgramDrive
/-! # The base: what start/base.h does with the records of nano/drive.lean, as Lean definitions. That the C does this is an assumption, until assembly takes its place that is proved to do it. -/
namespace Base
/-- the memory of the base: 32 MiB, a byte at each place -/
abbrev Mem := Nat → UInt8
def size : Nat := 33554432
def slice (w : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => w (a + i)
def write (w : Mem) (a : Nat) (l : List UInt8) : Mem := fun i => if a ≤ i ∧ i < a + l.length then l.getD (i - a) 0 else w i
/-- what lies outside: the programs, which give an output or give up; the devices, which give the bytes from a sector on, or fail -/
structure Outside where
  program : Nat → List UInt8 → Option (List UInt8)
  fetch : Nat → Nat → Nat → Option (List UInt8)
/-- the memory, and what was drawn: the newest first: bytes in a line, the first line, the bytes -/
structure State where
  mem : Mem
  drawn : List (Nat × Nat × List UInt8)
inductive Next where | go (s : State) | again (s : State) (records : List UInt8) | key (s : State) | stop
def OUT : Nat := 0x200000
def CELLS : Nat := 0x1200000
def SEC : Nat := 0x1320000
def eight (n : Nat) : List UInt8 := (List.range 8).map fun i => (n / 256 ^ i).toUInt8
def cell (w : Mem) (i n : Nat) : Mem := write w (CELLS + 8 * i) (eight n)
def nat4 (l : List UInt8) (i : Nat) : Nat := (l.getD i 0).toNat + 256 * (l.getD (i + 1) 0).toNat + 65536 * (l.getD (i + 2) 0).toNat + 16777216 * (l.getD (i + 3) 0).toNat
/-- one record -/
def obey (O : Outside) (s : State) (r : List UInt8) : Next :=
  let a := nat4 r 0; let b := nat4 r 4; let c := nat4 r 8; let k := nat4 r 12
  if k = 1 then if a + c ≤ size ∧ b + c ≤ size then .go { s with mem := write s.mem b (slice s.mem a c) } else .stop
  else if k = 2 then if a + 8 ≤ size then .go { s with mem := write s.mem a ((r.drop 4).take 8) } else .stop
  else if k = 3 then
    if b ≤ 1048576 then
      if a = 15 then match O.program 15 (slice s.mem 0 b) with | some (x :: l) => .again s (x :: l) | _ => .stop
      else match O.program a (slice s.mem 0 b) with
        | none => .go { s with mem := cell (cell s.mem 0 1) 1 0 }
        | some l => .go { s with mem := cell (cell (write s.mem OUT l) 0 0) 1 l.length }
    else .stop
  else if k = 4 then
    if c ≤ 65536 then match O.fetch a b c with
      | none => .go { s with mem := cell s.mem 2 (nat4 (slice s.mem (CELLS + 16) 4) 0 + 1) }
      | some l => .go { s with mem := write s.mem SEC l }
    else .stop
  else if k = 5 then .key s
  else if k % 256 = 6 ∧ a + c * (k / 256) ≤ size then .go { s with drawn := (k / 256, b, slice s.mem a (c * (k / 256))) :: s.drawn }
  else .stop
/-- record after record. Where it ends: it waits for a key, with these records still to come; or it stops -/
def obeys (O : Outside) : Nat → State → List UInt8 → Option (State × List UInt8)
  | 0, _, _ => none
  | n + 1, s, r => match obey O s (r.take 16) with
    | .go s => obeys O n s (r.drop 16)
    | .again s r => obeys O n s r
    | .key s => some (s, r.drop 16)
    | .stop => none

theorem slice_len (w : Mem) (a n : Nat) : (slice w a n).length = n := by simp [slice]
theorem slice_get (w : Mem) (a n i : Nat) (h : i < n) : (slice w a n).getD i 0 = w (a + i) := by
  simp [slice, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
/-- what was written is there -/
theorem slice_write (w : Mem) (a : Nat) (l : List UInt8) : slice (write w a l) a l.length = l := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 h2; simp [slice, write, h2]
/-- what lies elsewhere stays as it was -/
theorem slice_other (w : Mem) (a b n : Nat) (l : List UInt8) (h : b + n ≤ a ∨ a + l.length ≤ b) : slice (write w a l) b n = slice w b n := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 _; simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, write]; rw [if_neg (by omega)]
/-- a piece of what was written -/
theorem slice_part (w : Mem) (a i n : Nat) (l : List UInt8) (h : i + n ≤ l.length) : slice (write w a l) (a + i) n = (l.drop i).take n := by
  apply List.ext_getElem (by simp [slice]; omega)
  intro j h1 _; simp only [slice, List.length_map, List.length_range] at h1
  simp only [slice, List.getElem_map, List.getElem_range, write, List.getElem_take, List.getElem_drop]
  rw [if_pos (by omega), List.getD_eq_getElem?_getD, show a + i + j - a = i + j by omega, List.getElem?_eq_getElem (by omega)]; rfl
/-! ## The records of `drive` -/
theorem byte_nat (a : UInt64) (k : UInt64) (hk : k.toNat < 64) : (a >>> k).toUInt8.toNat = a.toNat / 2 ^ k.toNat % 256 := by
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]
theorem w4_eq (x : List UInt8) (a : UInt64) (o : List UInt8) : Drive.w4 x a o = o ++ [a.toUInt8, (a >>> 8).toUInt8, (a >>> 16).toUInt8, (a >>> 24).toUInt8] := by simp [Drive.w4, put]
def four (a : UInt64) : List UInt8 := [a.toUInt8, (a >>> 8).toUInt8, (a >>> 16).toUInt8, (a >>> 24).toUInt8]
theorem four_nat (a : UInt64) (l r : List UInt8) (i : Nat) (hi : l.length = i) : nat4 (l ++ four a ++ r) i = a.toNat % 4294967296 := by
  subst hi
  have g : ∀ j, (l ++ four a ++ r).getD (l.length + j) 0 = (four a ++ r).getD j 0 := by
    intro j; rw [List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
  have g0 := g 0; rw [Nat.add_zero] at g0
  unfold nat4; rw [g0, g 1, g 2, g 3]
  simp only [four, List.cons_append, List.nil_append, List.getD_cons_zero, List.getD_cons_succ, Nat.zero_add]
  rw [byte_nat a 8 (by decide), byte_nat a 16 (by decide), byte_nat a 24 (by decide), UInt64.toNat_toUInt8]; simp only [UInt64.reduceToNat, Nat.reducePow]; omega
/-- the four numbers of a record -/
def rcd (k a b c : UInt64) : List UInt8 := four a ++ four b ++ four c ++ four k
theorem rcd_eq (x : List UInt8) (k a b c : UInt64) (o : List UInt8) : Drive.rcd x k a b c o = o ++ rcd k a b c := by simp [Drive.rcd, w4_eq, rcd, four]
theorem rcd_nat (k a b c : UInt64) : nat4 (rcd k a b c) 0 = a.toNat % 4294967296 ∧ nat4 (rcd k a b c) 4 = b.toNat % 4294967296 ∧ nat4 (rcd k a b c) 8 = c.toNat % 4294967296 ∧ nat4 (rcd k a b c) 12 = k.toNat % 4294967296 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := four_nat a [] (four b ++ four c ++ four k) 0 rfl; simpa [rcd] using this
  · have := four_nat b (four a) (four c ++ four k) 4 rfl; simpa [rcd] using this
  · have := four_nat c (four a ++ four b) (four k) 8 rfl; simpa [rcd] using this
  · have := four_nat k (four a ++ four b ++ four c) [] 12 rfl; simpa [rcd] using this
end Base
