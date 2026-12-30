-- SPDX-License-Identifier: GPL-2.0-only
import ProgramDrive
import Many
/-! # The base: what it does with the records of nano/drive.lean, as Lean definitions. That the machine code of start/base.lean does this is proved in Turns.lean and code/. -/
namespace Base
/-- the memory of the base: 32 MiB, a byte at each place -/
abbrev Mem := Nat → UInt8
def size : Nat := 33554432
def slice (w : Mem) (a n : Nat) : List UInt8 := (List.range n).map fun i => w (a + i)
def write (w : Mem) (a : Nat) (l : List UInt8) : Mem := fun i => if a ≤ i ∧ i < a + l.length then l.getD (i - a) 0 else w i
/-- what lies outside: the programs, which give an output or give up; the devices, which give the bytes from a sector on, or fail; how many devices there are; the screen: the bytes of a line, and how many lines -/
structure Outside where
  program : Nat → List UInt8 → Option (List UInt8)
  fetch : Nat → Nat → Nat → Option (List UInt8)
  (devs wide high : Nat)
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
def nat8 (l : List UInt8) : Nat := nat4 l 0 + 4294967296 * nat4 l 4
/-- one record -/
def obey (O : Outside) (s : State) (r : List UInt8) : Next :=
  let a := nat4 r 0; let b := nat4 r 4; let c := nat4 r 8; let k := nat4 r 12
  if r.length < 16 then .stop
  else if k = 1 then if (a + c ≤ size ∧ b + c ≤ size) ∧ (a + c ≤ b ∨ b + c ≤ a) then .go { s with mem := write s.mem b (slice s.mem a c) } else .stop
  else if k = 2 then if a + 8 ≤ size then .go { s with mem := write s.mem a ((r.drop 4).take 8) } else .stop
  else if k = 3 then
    if b ≤ 1048576 ∧ a < MANY then
      if a = 15 then match O.program 15 (slice s.mem 0 b) with | some (x :: l) => .again s (x :: l) | _ => .stop
      else match O.program a (slice s.mem 0 b) with
        | none => .go { s with mem := cell (cell s.mem 0 1) 1 0 }
        | some l => .go { s with mem := cell (cell (write s.mem OUT l) 0 0) 1 l.length }
    else .stop
  else if k = 4 then
    if c ≤ 65536 ∧ a < O.devs then match O.fetch a b c with
      | none => .go { s with mem := cell s.mem 2 ((nat8 (slice s.mem (CELLS + 16) 8) + 1) % 2 ^ 64) }
      | some l => .go { s with mem := write s.mem SEC l }
    else .stop
  else if k = 5 then .key s
  else if k % 256 = 6 ∧ (a + c * (k / 256) ≤ size ∧ k / 256 ≤ O.wide ∧ b + c ≤ O.high) then .go { s with drawn := (k / 256, b, slice s.mem a (c * (k / 256))) :: s.drawn }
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
theorem write_off (w : Mem) (a : Nat) (l : List UInt8) (i : Nat) (h : ¬(a ≤ i ∧ i < a + l.length)) : write w a l i = w i := by rw [write, if_neg h]
theorem slice_congr {w w' : Mem} {a n : Nat} (h : ∀ i, a ≤ i → i < a + n → w' i = w i) : slice w' a n = slice w a n := by
  unfold slice; exact List.map_congr_left fun i hi => h _ (by omega) (by have := List.mem_range.1 hi; omega)
theorem slice_append (w : Mem) (a n m : Nat) : slice w a (n + m) = slice w a n ++ slice w (a + n) m := by
  apply List.ext_getElem (by simp [slice])
  intro i h1 h2; simp only [slice, List.getElem_map, List.getElem_range]
  by_cases q : i < n
  · rw [List.getElem_append_left (by simpa using q)]; simp
  · rw [List.getElem_append_right (by simp; omega)]; simp; congr 1; omega
theorem nat4_lt (v : List UInt8) (i : Nat) : nat4 v i < 2 ^ 32 := by
  have h1 := (v.getD i 0).toNat_lt; have h2 := (v.getD (i + 1) 0).toNat_lt; have h3 := (v.getD (i + 2) 0).toNat_lt; have h4 := (v.getD (i + 3) 0).toNat_lt
  unfold nat4; omega
theorem slice_take (w : Mem) (a n i : Nat) (h : i ≤ n) : (slice w a n).take i = slice w a i := by
  apply List.ext_getElem (by simp [slice]; omega)
  intro j h1 h2; simp [slice]
theorem slice_drop (w : Mem) (a n i : Nat) (h : i ≤ n) : (slice w a n).drop i = slice w (a + i) (n - i) := by
  apply List.ext_getElem (by simp [slice])
  intro j h1 h2; simp [slice, Nat.add_assoc]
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
/-! ## Running records -/
theorem rcd_len (k a b c : UInt64) : (rcd k a b c).length = 16 := rfl
theorem take_rcd (k a b c : UInt64) (r : List UInt8) : (rcd k a b c ++ r).take 16 = rcd k a b c ∧ (rcd k a b c ++ r).drop 16 = r := ⟨List.take_left' (rcd_len ..), List.drop_left' (rcd_len ..)⟩
/-- the number that a record holds: its last 4 bytes -/
abbrev low (a : UInt64) : Nat := a.toNat % 4294967296
/-- **where a run from here leads**: to the first wait for a key, `some`, after `n` records; or `none`: it never waits, because it stops or goes on for ever. What is proved with it holds for both. So the same proofs say what is on the screen at a wait, and that the wait comes -/
def Comes (O : Outside) (n : Int) (s : State) (r : List UInt8) : Option (State × List UInt8) → Prop
  | some o => ∃ k : Nat, n = k ∧ obeys O k s r = some o
  | none => ∀ k, obeys O k s r = none
theorem Comes.next {O n s r s' r' out} (h : Comes O n s r out) (e : ∀ k, obeys O (k + 1) s r = obeys O k s' r') : Comes O (n - 1) s' r' out := by
  cases out with
  | none => exact fun k => by rw [← e]; exact h _
  | some o =>
    obtain ⟨k, rfl, h⟩ := h; cases k with
    | zero => simp [obeys] at h
    | succ k => exact ⟨k, by omega, by rw [← e]; exact h⟩
theorem Comes.pos {O n s r o} (h : Comes O n s r (some o)) : 0 < n := by obtain ⟨k, rfl, h⟩ := h; cases k with | zero => simp [obeys] at h | succ k => omega
theorem Comes.stops {O n s r out} (h : Comes O n s r out) (e : obey O s (r.take 16) = .stop) : out = none := by
  cases out with
  | none => rfl
  | some o => obtain ⟨k, rfl, h⟩ := h; cases k <;> simp [obeys, e] at h
theorem Comes.waits {O n s s' r out} (h : Comes O n s r out) (e : obey O s (r.take 16) = .key s') : out = some (s', r.drop 16) := by
  cases out with
  | none => have := h 1; simp [obeys, e] at this
  | some o => obtain ⟨k, rfl, h⟩ := h; cases k <;> simp [obeys, e] at h; rw [h]
theorem run_cp {O n s a b c r out} (h1 : low a + low c ≤ size) (h2 : low b + low c ≤ size) (h3 : low a + low c ≤ low b ∨ low b + low c ≤ low a) (h : Comes O n s (rcd 1 a b c ++ r) out) :
    Comes O (n - 1) { s with mem := write s.mem (low b) (slice s.mem (low a) (low c)) } r out := by
  obtain ⟨n1, n2, n3, n4⟩ := rcd_nat 1 a b c
  refine h.next fun k => ?_
  rw [obeys, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n3, n4, if_neg (by rw [rcd_len]; decide), if_pos (by decide), if_pos ⟨⟨h1, h2⟩, h3⟩]
/-- the 8 bytes of a number, the low one first -/
def word (a : UInt64) : List UInt8 := four a ++ four (a >>> 32)
theorem word_len (a : UInt64) : (word a).length = 8 := rfl
/-- eight bytes of a number -/
theorem word_bytes (x : UInt64) (n : Nat) (h : x.toNat = n) : word x = [n.toUInt8, (n / 256).toUInt8, (n / 65536).toUInt8, (n / 16777216).toUInt8, (n / 4294967296).toUInt8, (n / 1099511627776).toUInt8, (n / 281474976710656).toUInt8, (n / 72057594037927936).toUInt8] := by
  subst h
  have t : ∀ m : Nat, m.toUInt8.toNat = m % 256 := fun m => by simp [Nat.toUInt8]
  have h32 : ∀ k : UInt64, k.toNat < 32 → ((x >>> 32) >>> k).toUInt8.toNat = x.toNat / 4294967296 / 2 ^ k.toNat % 256 := by
    intro k hk; rw [byte_nat _ k (by omega), UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  have b1 := byte_nat x 8 (by decide); have b2 := byte_nat x 16 (by decide); have b3 := byte_nat x 24 (by decide)
  have b5 := h32 8 (by decide); have b6 := h32 16 (by decide); have b7 := h32 24 (by decide)
  have b0 : x.toUInt8.toNat = x.toNat % 256 := by simp
  have b4 : (x >>> 32).toUInt8.toNat = x.toNat / 4294967296 % 256 := by rw [byte_nat x 32 (by decide)]; rfl
  unfold word four; simp only [List.cons_append, List.nil_append]
  simp only [UInt64.reduceToNat, Nat.reducePow] at b1 b2 b3 b5 b6 b7
  simp only [List.cons.injEq, and_true]
  exact ⟨UInt8.toNat_inj.1 (b0.trans (t _).symm), UInt8.toNat_inj.1 (b1.trans (t _).symm), UInt8.toNat_inj.1 (b2.trans (t _).symm), UInt8.toNat_inj.1 (b3.trans (t _).symm), UInt8.toNat_inj.1 (b4.trans (t _).symm),
    UInt8.toNat_inj.1 (by rw [b5, t, Nat.div_div_eq_div_mul]), UInt8.toNat_inj.1 (by rw [b6, t, Nat.div_div_eq_div_mul]), UInt8.toNat_inj.1 (by rw [b7, t, Nat.div_div_eq_div_mul])⟩
theorem run_pk {O n s a v r out} (h1 : low a + 8 ≤ size) (h : Comes O n s (rcd 2 a v (v >>> 32) ++ r) out) :
    Comes O (n - 1) { s with mem := write s.mem (low a) (word v) } r out := by
  obtain ⟨n1, _, _, n4⟩ := rcd_nat 2 a v (v >>> 32)
  refine h.next fun k => ?_
  rw [obeys, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n4, if_neg (by rw [rcd_len]; decide), if_neg (by decide), if_pos (by decide), show ((rcd 2 a v (v >>> 32)).drop 4).take 8 = word v from rfl, if_pos h1]
/-- the next answer of `drive` -/
theorem run_drive {O n s b r l out} (h1 : low b ≤ 1048576) (p : O.program 15 (slice s.mem 0 (low b)) = some l) (hl : l ≠ []) (h : Comes O n s (rcd 3 15 b 0 ++ r) out) : Comes O (n - 1) s l out := by
  obtain ⟨n1, n2, _, n4⟩ := rcd_nat 3 15 b 0
  refine h.next fun k => ?_
  rw [obeys, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n4, if_neg (by rw [rcd_len]; decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos ⟨h1, by decide⟩, if_pos (by decide), p]; cases l with | nil => exact absurd rfl hl | cons x l => rfl
/-- what a program leaves: the cells 0, it gave up, and 1, how long its output is; and the output -/
def after (w : Mem) : Option (List UInt8) → Mem | none => cell (cell w 0 1) 1 0 | some l => cell (cell (write w OUT l) 0 0) 1 l.length
theorem run_run {O n s a b r out} (ha : low a ≠ 15) (h23 : low a < MANY) (h1 : low b ≤ 1048576) (h : Comes O n s (rcd 3 a b 0 ++ r) out) :
    Comes O (n - 1) { s with mem := after s.mem (O.program (low a) (slice s.mem 0 (low b))) } r out := by
  obtain ⟨n1, n2, _, n4⟩ := rcd_nat 3 a b 0
  refine h.next fun k => ?_
  rw [obeys, (take_rcd ..).1, (take_rcd ..).2, obey, n1, n2, n4, if_neg (by rw [rcd_len]; decide), if_neg (by decide), if_neg (by decide), if_pos (by decide), if_pos ⟨h1, h23⟩, if_neg ha]; cases p : O.program (low a) (slice s.mem 0 (low b)) <;> rfl
theorem run_key {O n s r out} (h : Comes O n s (rcd 5 0 0 0 ++ r) out) : out = some (s, r) := by
  have := h.waits (s' := s) (by rw [(take_rcd ..).1]; simp [obey, rcd_nat, rcd_len]); rw [this, (take_rcd ..).2]
theorem run_halt {O n s r out} (h : Comes O n s (rcd 7 0 0 0 ++ r) out) : out = none := h.stops (by rw [(take_rcd ..).1]; simp [obey, rcd_nat, rcd_len])
theorem word_nat (a : UInt64) : nat8 (word a) = a.toNat := by
  have h0 := four_nat a [] (four (a >>> 32)) 0 rfl; have h4 := four_nat (a >>> 32) (four a) [] 4 rfl
  simp only [List.nil_append, List.append_nil] at h0 h4
  unfold nat8 word; rw [h0, h4, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; have := a.toNat_lt; simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]; omega
/-! ## The cells -/
abbrev Cells := Nat → UInt64
def Cells.bytes (c : Cells) : List UInt8 := (List.range 48).flatMap fun i => word (c i)
def set (c : Cells) (i : Nat) (v : UInt64) : Cells := fun j => if j = i then v else c j
/-- the memory holds these cells -/
def Holds (w : Mem) (c : Cells) : Prop := ∀ i < 48, slice w (CELLS + 8 * i) 8 = word (c i)
theorem Holds.set {w c} (h : Holds w c) (i : Nat) (v : UInt64) : Holds (write w (CELLS + 8 * i) (word v)) (set c i v) := by
  intro j hj; unfold Base.set; split
  · rename_i e; subst e; have := slice_write w (CELLS + 8 * j) (word v); rwa [word_len] at this
  · rw [slice_other _ _ _ _ _ (by rw [word_len]; omega)]; exact h j hj
theorem Holds.other {w c} (h : Holds w c) (a : Nat) (l : List UInt8) (ha : CELLS + 384 ≤ a ∨ a + l.length ≤ CELLS) : Holds (write w a l) c := fun j hj => by
  rw [slice_other _ _ _ _ _ (by omega)]; exact h j hj
theorem eight_eq (n : Nat) (h : n < 2 ^ 64) : eight n = word (UInt64.ofNat n) := by
  have w : (UInt64.ofNat n).toNat = n := by simp; omega
  have b : ∀ k : UInt64, k.toNat < 32 → ((UInt64.ofNat n) >>> k).toUInt8 = (n / 2 ^ k.toNat).toUInt8 ∧ ((UInt64.ofNat n >>> 32) >>> k).toUInt8 = (n / 2 ^ (32 + k.toNat)).toUInt8 := by
    intro k hk; constructor <;> apply UInt8.toNat_inj.1
    · rw [byte_nat _ k (by omega), w]; simp [Nat.toUInt8]
    · rw [byte_nat _ k (by omega), UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, w, Nat.div_div_eq_div_mul, show (32 : UInt64).toNat % 64 = 32 from rfl, ← Nat.pow_add]; simp [Nat.toUInt8]
  have b0 := b 0 (by decide); have b1 := b 8 (by decide); have b2 := b 16 (by decide); have b3 := b 24 (by decide)
  simp only [UInt64.shiftRight_zero] at b0
  simp only [word, four, b0.1, b0.2, b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, eight]; rfl
/-- what the base does when the key `k` comes: it goes to cell 3, and the records go on -/
def pressedKey (s : State) (k : UInt64) : State := { s with mem := write s.mem (CELLS + 24) (word k) }
end Base
