-- SPDX-License-Identifier: GPL-2.0-only
import NanoBytes
/-! # nano = Lean, 2: the numbers in the input, and the writes to the table -/
namespace Files
open Fat (At le Vol ok)
/-! ## Numbers in bytes -/
theorem num_le4 (b : List UInt8) (n : Nat) : ∀ i, num n (le b i n) = (List.range n).map fun j => b.getD (i + j) 0 := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i; rw [num, le, List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
    · apply UInt8.toNat_inj.1; simp
    · rw [show ((b.getD i 0).toNat + 256 * le b (i + 1) n) / 256 = le b (i + 1) n by have := (b.getD i 0).toNat_lt; omega, ih]; congr 1; funext j; simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1]
/-- a list of `4 * k` bytes is given by its `k` numbers -/
theorem by_nums (k : Nat) : ∀ (b : List UInt8) (f : Nat → Nat), b.length = 4 * k → (∀ j < k, le b (4 * j) 4 = f j) → (List.range k).flatMap (fun j => num 4 (f j)) = b := by
  induction k with
  | zero => intro b f l _; simp at l; simp [l]
  | succ k ih =>
    intro b f l h; rw [List.range_succ, List.flatMap_append]
    have a := ih (b.take (4 * k)) f (by rw [List.length_take, l]; omega) fun j hj => by
      rw [← h j (by omega)]; exact le_same _ _ fun i i1 i2 => by simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt (by omega)]
    rw [a, List.flatMap_singleton, ← h k (by omega), num_le4]; conv => rhs; rw [← List.take_append_drop (4 * k) b]
    congr 1; exact by_bytes (by simp [l]; omega) fun j hj => by simp [List.getD_eq_getElem?_getD]
/-! ## The input of nano -/
/-- number `i` of the state -/
def nr (x : List UInt8) (i : UInt64) : Nat := (Change.g x i).toNat
theorem nr_lt (x i) : nr x i < 2 ^ 32 := by unfold nr Change.g; rw [show Change.l4 = Fat.l4 from rfl, Fat.l4_nat, Fat.l2_nat, Fat.l2_nat]; have a := Fat.rd_lt x; have := a (4 * i); have := a (4 * i + 1); have := a (4 * i + 2); have := a (4 * i + 2 + 1); omega
/-- what the state says of the volume, and the table behind the state -/
structure View (x : List UInt8) (n : Nat) (D : Disk) (V : Vol) : Prop where
  fits : Fits n D V
  small : x.length < 2 ^ 21
  n32 : n < 2 ^ 32
  top : V.top ≤ 65536
  per : nr x 4 = V.per
  tab : nr x 5 = V.table
  copies : nr x 6 = le (D 0) 16 1
  two : le (D 0) 16 1 ≤ 2
  long : nr x 7 = le (D 0) 36 4
  data : nr x 8 = V.data
  below : nr x 9 = V.top
  have' : nr x 11 = (V.top + 127) / 128
  table : At x (Change.tAB x).toNat ((List.range' V.table ((V.top + 127) / 128)).flatMap D)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
theorem flat_blocks {D : Disk} (h : Full D) (k : Nat) : ∀ a, ((List.range' a k).flatMap D).length = 512 * k ∧ ∀ i < k, (((List.range' a k).flatMap D).drop (512 * i)).take 512 = D (a + i) := by
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a; obtain ⟨l, q⟩ := ih (a + 1)
    refine ⟨by rw [List.range'_succ, List.flatMap_cons, List.length_append, l, h]; omega, fun i hi => ?_⟩
    rw [List.range'_succ, List.flatMap_cons]; cases i with
    | zero => rw [Nat.mul_zero, List.drop_zero, List.take_left' (h a)]; rfl
    | succ i =>
      rw [show 512 * (i + 1) = (D a).length + 512 * i by rw [h]; omega, ← List.drop_drop, List.drop_left' rfl, q i (by omega)]; congr 1; omega
namespace View
variable (W : View x n D V)
include W
theorem sector {t : Nat} (h : t < (V.top + 127) / 128) : At x ((Change.tAB x).toNat + 512 * t) (D (V.table + t)) := by
  obtain ⟨l, q⟩ := flat_blocks W.fits.full ((V.top + 127) / 128) V.table
  have := W.table.sub (512 * t) 512 (by rw [l]; omega); rw [q t h] at this; exact this
theorem addr {c : UInt64} (h : c.toNat < 128 * ((V.top + 127) / 128)) : (Change.tAB x + 4 * c).toNat = (Change.tAB x).toNat + 512 * (c.toNat / 128) + 4 * (c.toNat % 128) ∧ (Change.tAB x).toNat < 2 ^ 21 := by
  have := (W.sector (t := c.toNat / 128) (by omega)).1; rw [W.fits.full] at this; have := W.small; have := W.top
  refine ⟨?_, by omega⟩; rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
/-- the number of cluster `c` in the table, all 32 bits -/
theorem entry {c : UInt64} (h : c.toNat < 128 * ((V.top + 127) / 128)) : (Change.l4 x (Change.tAB x + 4 * c)).toNat = le (D (V.table + c.toNat / 128)) (c.toNat % 128 * 4) 4 := by
  obtain ⟨a, b⟩ := W.addr h
  have s := W.sector (t := c.toNat / 128) (by omega)
  have p : (Change.tAB x + 512 * (c / 128)).toNat = (Change.tAB x).toNat + 512 * (c.toNat / 128) := by have := W.top; rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div]; simp only [UInt64.reduceToNat]; omega
  have q : (4 * (c % 128)).toNat = 4 * (c.toNat % 128) := by rw [UInt64.toNat_mul, UInt64.toNat_mod]; simp only [UInt64.reduceToNat]; omega
  have e : Change.tAB x + 4 * c = Change.tAB x + 512 * (c / 128) + 4 * (c % 128) := by apply UInt64.toNat_inj.1; rw [a, UInt64.toNat_add, p, q]; have := W.top; omega
  rw [← p] at s; have := s.l4 (by have := W.small; omega) (4 * (c % 128)) (by rw [q, W.fits.full]; omega)
  rw [e, show Change.l4 = Fat.l4 from rfl, this, q, Nat.mul_comm 4]
theorem nx {c : UInt64} (h : c.toNat < V.top) : (Change.nx x (Change.tAB x) c).toNat = Fat.after D V c.toNat := by
  unfold Change.nx Fat.after; rw [Fat.and28, W.entry (by omega)]
theorem table_end : V.table + (V.top + 127) / 128 ≤ V.table + le (D 0) 16 1 * le (D 0) 36 4 := by
  have := W.fits.top; have a := Nat.pos_of_ne_zero W.fits.copies; have := Nat.mul_le_mul_right (le (D 0) 36 4) a; omega
end View
/-! ## A buffer with a word for each cluster -/
/-- number `i` of a buffer -/
def nb (b : List UInt64) (i : Nat) : Nat := (b.getD i 0).toNat
structure Words (x : List UInt8) (V : Vol) (b : List UInt64) (w : Nat → Nat) : Prop where
  long : 64 + V.top ≤ b.length
  same : ∀ i : UInt64, i.toNat < 64 → i ≠ 44 → i ≠ 45 → i ≠ 46 → bget b i = Change.g x i
  word : ∀ c < V.top, nb b (64 + c) = w c
theorem Words.get {b w} (h : Words x V b w) {c : UInt64} (k : c.toNat < V.top) (t : V.top ≤ 65536) : (bget b (64 + c)).toNat = w c.toNat := by
  have : (64 + c).toNat = 64 + c.toNat := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  rw [← h.word _ k]; unfold bget nb; rw [this]
/-! ## The table -/
/-- the number of a cluster in the table of `E`, with the new numbers -/
def newer (E : Disk) (V : Vol) (new : List (Nat × Nat)) (c : Nat) : Nat :=
  let v := le (E (V.table + c / 128)) (c % 128 * 4) 4
  match new.find? (·.1 = c) with | some (_, a) => v / 2 ^ 28 * 2 ^ 28 + a | none => v
theorem fold_num (l : List (Nat × Nat)) : ∀ (b : List UInt8) (t j : Nat), b.length = 512 → j < 128 → (∀ y ∈ l, y.1 / 128 = t ∧ y.2 < 2 ^ 28) → (l.map (·.1)).Nodup →
    le (l.foldl (fun b (c, a) => patch b (c % 128 * 4) (num 4 (le b (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a))) b) (j * 4) 4 =
      match l.find? (·.1 = 128 * t + j) with | some (_, a) => le b (j * 4) 4 / 2 ^ 28 * 2 ^ 28 + a | none => le b (j * 4) 4 := by
  induction l with
  | nil => intro b t j _ _ _ _; rfl
  | cons y l ih =>
    intro b t j h hj k s; rw [List.map_cons, List.nodup_cons] at s; rw [List.foldl_cons]
    have pl : (patch b (y.1 % 128 * 4) (num 4 (le b (y.1 % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + y.2))).length = 512 := by rw [patch_len (by rw [num_len]; omega)]; exact h
    rw [ih _ t j pl hj (fun z m => k z (by simp [m])) s.2]
    obtain ⟨k1, k2⟩ := k y (by simp)
    by_cases e : y.1 = 128 * t + j
    · have n : l.find? (·.1 = 128 * t + j) = none := List.find?_eq_none.2 fun z m => by simp only [decide_eq_true_eq]; exact fun q => s.1 (List.mem_map.2 ⟨z, m, q.trans e.symm⟩)
      rw [n, List.find?_cons_of_pos (by simpa using e)]; simp only []
      have : y.1 % 128 = j := by omega
      rw [this, le_patch (by omega), Nat.mod_eq_of_lt]; have := Fat.le_lt b 4 (j * 4); omega
    · rw [List.find?_cons_of_neg (by simpa using e), le_other (by rw [num_len]; omega) (by rw [num_len]; omega)]
/-- sector `t` of the table with the new numbers -/
def turned (E : Disk) (V : Vol) (new : List (Nat × Nat)) (t : Nat) : List UInt8 :=
  (new.filter (·.1 / 128 == t)).foldl (fun b (c, a) => patch b (c % 128 * 4) (num 4 (le b (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a))) (E (V.table + t))
theorem turned_num {E : Disk} (hE : Full E) {new : List (Nat × Nat)} (z : ∀ y ∈ new, y.2 < 2 ^ 28) (s : (new.map (·.1)).Nodup) (t j : Nat) (hj : j < 128) : le (turned E V new t) (4 * j) 4 = newer E V new (128 * t + j) := by
  unfold turned newer; rw [Nat.mul_comm 4, fold_num _ _ t j (hE _) hj (fun y m => by have := List.mem_filter.1 m; exact ⟨by simpa using this.2, z y this.1⟩) (s.sublist ((List.filter_sublist).map _))]
  have e : (new.filter (·.1 / 128 == t)).find? (·.1 = 128 * t + j) = new.find? (·.1 = 128 * t + j) := by
    rw [List.find?_filter]; congr 1; funext y; by_cases q : y.1 = 128 * t + j
    · simp [q]; omega
    · simp [q]
  rw [e, show (128 * t + j) / 128 = t by omega, show (128 * t + j) % 128 = j by omega]
theorem turned_len {E : Disk} (hE : Full E) (new : List (Nat × Nat)) (t : Nat) : (turned E V new t).length = 512 := fold_len _ _ (hE _)
theorem table_eq {E : Disk} (h0 : E 0 = D 0) (new : List (Nat × Nat)) : table E V new = (List.range (le (D 0) 16 1)).flatMap fun k => ((List.range (V.top / 128 + 1)).filter fun t => new.any (·.1 / 128 == t)).map fun t => (V.table + k * le (D 0) 36 4 + t, turned E V new t) := by
  unfold table; dsimp only; rw [h0]; congr 1; funext k; rw [List.map_map]; rfl
/-- does nano change the number of this cluster now -/
def Hit (m : UInt64) (w : UInt64) : Prop := (m &&& 7 = 5 ∧ w = 1) ∨ (w = 2 ∧ (m = 4 ∨ m &&& 7 = 6))
theorem hit_eq (n : Nat) : ∀ (c w : UInt64) (b : Buf), Change.hit n c w b = 1 ↔ ∃ j < n, Hit (Change.word (c + .ofNat j) b) w := by
  induction n with
  | zero => intro c w b; simp [Change.hit]
  | succ n ih =>
    intro c w b; unfold Change.hit
    have s : ∀ j, c + 1 + UInt64.ofNat j = c + .ofNat (j + 1) := fun j => by rw [UInt64.add_assoc]; congr 1; apply UInt64.toNat_inj.1; simp; omega
    split
    · rename_i h; simp only [true_iff]; refine ⟨0, by omega, ?_⟩; simpa [Hit] using h
    · rename_i h; rw [ih]; constructor
      · rintro ⟨j, a, q⟩; exact ⟨j + 1, by omega, by rw [← s]; exact q⟩
      · rintro ⟨j, a, q⟩; cases j with
        | zero => exact absurd (by simpa [Hit] using q) h
        | succ j => exact ⟨j, by omega, by rw [s]; exact q⟩
/-- the orders for sectors of the table: which numbers change, and to what -/
structure Fresh (x : List UInt8) (D E : Disk) (V : Vol) (new : List (Nat × Nat)) (b : Buf) (w : UInt64) : Prop where
  full : Full E
  zero : E 0 = D 0
  keys : (new.map (·.1)).Nodup
  below : ∀ y ∈ new, y.1 < V.top ∧ y.2 < 2 ^ 28
  hit : ∀ c : UInt64, c.toNat < 128 * ((V.top + 127) / 128) → (Hit (Change.word c b) w ↔ ∃ a, (c.toNat, a) ∈ new)
  num : ∀ c : UInt64, c.toNat < 128 * ((V.top + 127) / 128) → (Change.num (Change.l4 x (Change.tAB x + 4 * c)) (Change.word c b) w).toNat = newer E V new c.toNat
variable {data : List UInt8} {E : Disk} {new : List (Nat × Nat)} {b : Buf} {w : UInt64}
theorem tnum_eq (W : View x n D V) (R : Fresh x D E V new b w) {t : UInt64} (h : t.toNat < (V.top + 127) / 128) (o : List UInt8) : Change.tnum 128 x (Change.tAB x) (128 * t) w b o = o ++ turned E V new t.toNat := by
  have := W.top
  rw [loop (f := fun n i o => Change.tnum n x (Change.tAB x) i w b o) (h := fun c => num 4 (Change.num (Change.l4 x (Change.tAB x + 4 * c)) (Change.word c b) w).toNat) (fun _ _ => rfl) (fun n i o => by simp only [Change.tnum]; rw [w4_num])]
  congr 1; rw [← by_nums 128 (turned E V new t.toNat) (fun j => newer E V new (128 * t.toNat + j)) (turned_len R.full _ _) fun j hj => turned_num R.full (fun y m => (R.below y m).2) R.keys _ _ hj]
  rw [← List.map_id (List.range 128), List.flatMap_map, List.flatMap_map]; refine flatMap_same _ _ _ fun j hj => ?_
  simp only [List.mem_range, id] at *
  have e : (128 * t + UInt64.ofNat j).toNat = 128 * t.toNat + j := by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat, UInt64.toNat_ofNat']; omega
  rw [R.num _ (by rw [e]; omega), e]
theorem tsec_says (W : View x n D V) (R : Fresh x D E V new b w) (hb : (bget b 11).toNat = (V.top + 127) / 128) {s : UInt64} (hs : s.toNat + (V.top + 127) / 128 ≤ 2 ^ 32) (k : Nat) : ∀ (t : UInt64) (o : List UInt8), t.toNat ≤ (V.top + 127) / 128 → (V.top + 127) / 128 ≤ t.toNat + k →
    Says D data o (Change.tsec k x (Change.tAB x) s t w b o) (wr (((List.range' t.toNat ((V.top + 127) / 128 - t.toNat)).filter fun t => new.any (·.1 / 128 == t)).map fun t => (s.toNat + t, turned E V new t))) := by
  have tp := W.top
  induction k with
  | zero => intro t o a c; rw [show (V.top + 127) / 128 - t.toNat = 0 by omega]; exact .refl o
  | succ k ih =>
    intro t o a c; unfold Change.tsec
    by_cases h : t.toNat < (V.top + 127) / 128
    · rw [if_pos (by rw [Fat.lt', hb]; exact h)]
      have t1 : (t + 1).toNat = t.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have r : List.range' t.toNat ((V.top + 127) / 128 - t.toNat) = t.toNat :: List.range' (t + 1).toNat ((V.top + 127) / 128 - (t + 1).toNat) := by
        rw [t1, show (V.top + 127) / 128 - t.toNat = ((V.top + 127) / 128 - (t.toNat + 1)) + 1 by omega, List.range'_succ]
      have q : (Change.hit 128 (128 * t) w b == 1) = new.any (·.1 / 128 == t.toNat) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, hit_eq, List.any_eq_true]
        have e : ∀ j < 128, (128 * t + UInt64.ofNat j).toNat = 128 * t.toNat + j := fun j hj => by rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat, UInt64.toNat_ofNat']; omega
        constructor
        · rintro ⟨j, j1, j2⟩; obtain ⟨a, m⟩ := (R.hit _ (by rw [e j j1]; omega)).1 j2; rw [e j j1] at m; exact ⟨_, m, by simp; omega⟩
        · rintro ⟨y, m, j2⟩; have j2 : y.1 / 128 = t.toNat := by simpa using j2
          refine ⟨y.1 % 128, by omega, (R.hit _ (by rw [e _ (by omega)]; omega)).2 ⟨y.2, ?_⟩⟩
          rw [e _ (by omega), show 128 * t.toNat + y.1 % 128 = y.1 by omega]; exact m
      rw [q, r, List.filter_cons]; split
      · rename_i g
        have st : (s + t).toNat = s.toNat + t.toNat := by rw [UInt64.toNat_add]; omega
        rw [tnum_eq W R h, rcd_num, List.append_assoc]
        have w1 := Says.write (D := D) (data := data) (o := o) (s := (s + t).toNat) (by rw [st]; omega) (turned_len (V := V) R.full new t.toNat)
        have := w1.trans (ih (t + 1) _ (by omega) (by omega)); rw [st] at this; rw [List.map_cons]; simpa [four, wr, st] using this
      · exact ih (t + 1) o (by omega) (by omega)
    · rw [if_neg (by rw [Fat.lt', hb]; exact h), show (V.top + 127) / 128 - t.toNat = 0 by omega]; exact .refl o
/-- **nano writes the table as Lean does** -/
theorem table_says (W : View x n D V) (R : Fresh x D E V new b w) {ws} (B : Words x V b ws) (o : List UInt8) : Says D data o (Change.table x (Change.tAB x) w b o) (wr (table E V new)) := by
  have f := W.fits; have tp := W.top; have n32 := W.n32
  have g : ∀ i : UInt64, i.toNat < 64 → i ≠ 44 → i ≠ 45 → i ≠ 46 → (bget b i).toNat = nr x i := fun i a b c d => by rw [B.same i a b c d]; rfl
  have b11 : (bget b 11).toNat = (V.top + 127) / 128 := by rw [g 11 (by decide) (by decide) (by decide) (by decide), W.have']
  have b5 : (bget b 5).toNat = V.table := by rw [g 5 (by decide) (by decide) (by decide) (by decide), W.tab]
  have b6 : (bget b 6).toNat = le (D 0) 16 1 := by rw [g 6 (by decide) (by decide) (by decide) (by decide), W.copies]
  have b7 : (bget b 7).toNat = le (D 0) 36 4 := by rw [g 7 (by decide) (by decide) (by decide) (by decide), W.long]
  have two := W.two; have one := f.copies; have dt := f.data; have rm := f.room; have lg := f.top
  have same : ((List.range (V.top / 128 + 1)).filter fun t => new.any (·.1 / 128 == t)) = (List.range' 0 ((V.top + 127) / 128)).filter fun t => new.any (·.1 / 128 == t) := by
    rw [← List.range_eq_range']; by_cases e : V.top % 128 = 0
    · rw [show (V.top + 127) / 128 = V.top / 128 by omega, List.range_succ, List.filter_append, List.filter_cons_of_neg, List.filter_nil, List.append_nil]
      simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and]; intro y m q; have := (R.below y m).1; omega
    · rw [show (V.top + 127) / 128 = V.top / 128 + 1 by omega]
  have T := fun (s : UInt64) h o => tsec_says (data := data) W R b11 (s := s) h 512 0 o (by simp) (by simp; omega)
  simp only [UInt64.reduceToNat, Nat.sub_zero] at T
  rw [table_eq R.zero, same]; unfold Change.table; dsimp only
  by_cases c : le (D 0) 16 1 = 2
  · rw [if_pos (by rw [Fat.eq', b6, c]; rfl), c]; rw [c] at dt
    have e : (bget b 5 + bget b 7).toNat = V.table + le (D 0) 36 4 := by rw [UInt64.toNat_add, b5, b7]; omega
    have := (T (bget b 5) (by rw [b5]; omega) o).trans (T (bget b 5 + bget b 7) (by rw [e]; omega) _)
    rw [e, b5] at this
    simpa [List.range_succ, wr] using this
  · have c : le (D 0) 16 1 = 1 := by omega
    rw [if_neg (by rw [Fat.eq', b6, c]; decide), c]; rw [c] at dt
    have := T (bget b 5) (by rw [b5]; omega) o; rw [b5] at this; simpa [List.range_succ, wr] using this
end Files
