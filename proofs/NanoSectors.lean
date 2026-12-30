-- SPDX-License-Identifier: GPL-2.0-only
import NanoTable
import InPlace
/-! # nano = Lean, 3: the sectors that were read last, and what is written to them -/
namespace Files
open Fat (At le Vol ok first)
/-- the four sectors behind the table: of the entry, one more of the directory, the one with the count of free clusters, and again one of the directory -/
structure Four (x : List UInt8) (D : Disk) (V : Vol) : Prop where
  one : At x (Change.ans x).toNat (D (nr x 19))
  two : At x (Change.ans x + 512).toNat (D (nr x 34))
  three : At x (Change.ans x + 1024).toNat (D (nr x 41))
  four' : At x (Change.ans x + 1536).toNat (D (nr x 54))
  count : nr x 41 = if le (D 0) 48 2 < V.table then le (D 0) 48 2 else 0
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
theorem at_len {l : List UInt8} {p : Nat} (h : At x p l) : p + l.length ≤ x.length := h.1
theorem one_if (c : Prop) [Decidable c] : (if c then (1 : UInt64) else 0) = 1 ↔ c := by split <;> simp_all
theorem u64_nat (a b : UInt64) : a = b ↔ a.toNat = b.toNat := UInt64.toNat_inj.symm
/-- 512 bytes, one by one, from a function of the place -/
theorem bytes512 {f : Nat → UInt64 → List UInt8 → List UInt8} {h : UInt64 → UInt8} (z : ∀ i o, f 0 i o = o) (s : ∀ n i o, f (n + 1) i o = f n (i + 1) (o ++ [h i])) {b : List UInt8} (l : b.length = 512) (o : List UInt8)
    (e : ∀ i : UInt64, i.toNat < 512 → h i = b.getD i.toNat 0) : f 512 0 o = o ++ b := by
  rw [loop (h := fun i => [h i]) z s, flat_one]; congr 1
  refine by_bytes l fun j hj => ?_
  have q : (0 + UInt64.ofNat j).toNat = j := by simp; omega
  rw [e _ (by rw [q]; exact hj), q]
/-! ## The count of free clusters -/
theorem known_eq (W : View x n D V) (F : Four x D V) : Change.known x (Change.ans x + 1024) = 1 ↔ (0 < le (D 0) 48 2 ∧ le (D 0) 48 2 < V.table ∧ le (D (le (D 0) 48 2)) 0 4 = 0x41615252 ∧ le (D (le (D 0) 48 2)) 484 4 = 0x61417272 ∧ le (D (le (D 0) 48 2)) 508 4 = 0xAA550000 ∧ le (D (le (D 0) 48 2)) 488 8 ≠ 2 ^ 64 - 1) := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have L := fun (i : UInt64) (h : i.toNat + 4 ≤ 512) => F.three.l4 hx i (by rw [W.fits.full]; exact h)
  have z := L 0 (by decide); rw [UInt64.add_zero] at z
  have a := L 484 (by decide); have b := L 508 (by decide); have c := L 488 (by decide); have d := L 492 (by decide)
  rw [show Fat.l4 = Change.l4 from rfl] at *; simp only [UInt64.reduceToNat] at z a b c d
  have e8 : ∀ s, le (D s) 488 8 = le (D s) 488 4 + 2 ^ 32 * le (D s) 492 4 := fun s => by simp only [le, Nat.reduceAdd]; omega
  have b1 := Fat.le_lt (D (nr x 41)) 4 488; have b2 := Fat.le_lt (D (nr x 41)) 4 492
  have g : nr x 41 = (Change.g x 41).toNat := rfl
  unfold Change.known; rw [one_if]
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq, u64_nat, z, a, b, c, d, UInt64.reduceToNat]
  rw [← g]; simp only [e8]
  have ct := F.count; split at ct
  · rename_i h; rw [ct] at b1 b2 ⊢; omega
  · rename_i h; rw [ct]; omega
theorem unknown_none (W : View x n D V) (F : Four x D V) : unknown D V = [] ↔ ¬ Change.known x (Change.ans x + 1024) = 1 := by
  rw [known_eq W F]; unfold unknown; dsimp only; split
  · rename_i h; simp [h]
  · rename_i h; simp only [true_iff]; exact h
/-- **nano forgets the count as Lean does** -/
theorem count_says (W : View x n D V) (F : Four x D V) (o : List UInt8) : Says D data o (Change.count x (Change.ans x + 1024) o) (wr (unknown D V)) := by
  have k := known_eq W F; have hx : x.length < 2 ^ 42 := by have := W.small; omega
  unfold Change.count; by_cases h : Change.known x (Change.ans x + 1024) = 1
  · have q := k.1 h; have c : (Change.g x 41).toNat = le (D 0) 48 2 := by have := F.count; rw [if_pos q.2.1] at this; exact this
    rw [if_pos (by simpa using h)]; unfold unknown; dsimp only; rw [if_pos q]
    have pl : (patch (D (le (D 0) 48 2)) 488 (List.replicate 8 255)).length = 512 := by rw [patch_len (by rw [W.fits.full]; simp), W.fits.full]
    rw [bytes512 (f := fun n i o => Change.ffs n x (Change.ans x + 1024) i o) (h := fun i => (if 488 ≤ i && i < 496 then (255 : UInt64) else rd x (Change.ans x + 1024 + i)).toUInt8) (fun _ _ => rfl) (fun _ _ _ => rfl) pl _ fun i hi => ?_]
    · rw [rcd_num, List.append_assoc, c]; exact Says.write (by have := Fat.le_lt (D 0) 2 48; omega) pl
    · have t := F.three; rw [show nr x 41 = le (D 0) 48 2 from c] at t
      by_cases r : 488 ≤ i.toNat ∧ i.toNat < 496
      · rw [if_pos (by simp [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; omega)]
        have := patch_in (b := D (le (D 0) 48 2)) (new := List.replicate 8 255) (i := 488) (j := i.toNat - 488) (by rw [W.fits.full]; simp) (by simp; omega)
        rw [show i.toNat = 488 + (i.toNat - 488) by omega, this, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
      · rw [if_neg (by simp [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; omega), patch_get (by rw [W.fits.full]; simp) (by simp; omega)]
        exact at_byte t hx i (by rw [W.fits.full]; exact hi)
  · rw [if_neg (by simpa using h), (unknown_none W F).2 h]; exact .refl o
/-! ## A sector without some entries -/
theorem kills_get : ∀ (ps : List Slot) (b : List UInt8) (j : Nat), b.length = 512 → (∀ p ∈ ps, p.at' < 16) → j < 512 → (kills ps b).getD j 0 = if ∃ p ∈ ps, 32 * p.at' = j then 0xE5 else b.getD j 0
  | [], b, j, _, _, _ => by simp [kills]
  | p :: ps, b, j, h, k, hj => by
    have p16 := k p (by simp)
    rw [show kills (p :: ps) b = kills ps (patch b (32 * p.at') [0xE5]) from rfl, kills_get ps _ j (by rw [patch_len (by simp; omega)]; exact h) (fun q m => k q (by simp [m])) hj]
    by_cases a : ∃ q ∈ ps, 32 * q.at' = j
    · rw [if_pos a, if_pos (by obtain ⟨q, m, e⟩ := a; exact ⟨q, by simp [m], e⟩)]
    · rw [if_neg a]; by_cases e : 32 * p.at' = j
      · rw [if_pos ⟨p, by simp, e⟩]; subst e; have := patch_in (b := b) (new := [0xE5]) (i := 32 * p.at') (j := 0) (by simp; omega) (by simp); simpa using this
      · rw [if_neg (by rintro ⟨q, m, f⟩; rcases List.mem_cons.1 m with r | r
                       · subst r; exact e f
                       · exact a ⟨q, r, f⟩), patch_get (by simp; omega) (by simp; omega)]
theorem and31 (i : UInt64) : (i &&& 31).toNat = i.toNat % 32 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod i.toNat 5
/-- what `cut` makes: the entries `l .. e - 1` are deleted, and entry `e` gets a name -/
theorem cut_eq (hx : x.length < 2 ^ 42) {b : List UInt8} (hb : b.length = 512) {p l e m : UInt64} (h : At x p.toNat b) {c : List UInt8} (hc : c.length = 512) (o : List UInt8)
    (k : ∀ j < 512, c.getD j 0 = if j % 32 = 0 ∧ l.toNat ≤ j / 32 ∧ j / 32 < e.toNat then 0xE5 else if m ≠ 0 ∧ j / 32 = e.toNat ∧ j % 32 < 11 then (rd x (m + .ofNat (j % 32))).toUInt8 else b.getD j 0) :
    Change.cut 512 x p 0 l e m o = o ++ c := by
  refine bytes512 (f := fun n i o => Change.cut n x p i l e m o) (h := fun i => if i &&& 31 == 0 && l ≤ i / 32 && i / 32 < e then (0xE5 : UInt64).toUInt8 else if m != 0 && i / 32 == e && i &&& 31 < 11 then (rd x (m + (i &&& 31))).toUInt8 else (rd x (p + i)).toUInt8) (fun _ _ => rfl) (fun n i o => ?_) hc o fun i hi => ?_
  · conv => lhs; unfold Change.cut
    dsimp only; split
    · rfl
    · split <;> rfl
  · rw [k _ hi, at_byte h hx i (by rw [hb]; exact hi), show (0xE5 : UInt64).toUInt8 = 0xE5 from rfl]
    have q : UInt64.ofNat (i.toNat % 32) = i &&& 31 := by rw [u64_nat, and31]; simp; omega
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, u64_nat, and31, UInt64.toNat_div, UInt64.reduceToNat, q, and_assoc, ne_eq]
/-! ## Where the pieces of a long name are -/
/-- the places of a sector in front of place `k`, the nearest first -/
def back (s k : Nat) : List (Nat × Nat) := ((List.range k).map fun i => (s, i)).reverse
theorem back_len (s k) : (back s k).length = k := by simp [back]
theorem back_take (s k h : Nat) (q : Nat × Nat) : q ∈ (back s k).take h ↔ q.1 = s ∧ k - h ≤ q.2 ∧ q.2 < k := by
  unfold back; rw [← List.map_reverse, ← List.map_take, List.mem_map]
  have r : ∀ i, i ∈ (List.range k).reverse.take h ↔ k - h ≤ i ∧ i < k := fun i => by
    rw [List.take_reverse, List.mem_reverse, List.length_range, List.mem_iff_getElem?]; simp only [List.getElem?_drop, List.getElem?_range']
    constructor
    · rintro ⟨j, e⟩; have := List.getElem?_eq_some_iff.1 e; obtain ⟨a, b⟩ := this; simp at a b; omega
    · rintro ⟨a, b⟩; exact ⟨i - (k - h), by rw [List.getElem?_eq_getElem (by simp; omega)]; simp; omega⟩
  constructor
  · rintro ⟨i, a, rfl⟩; exact ⟨rfl, (r i).1 a⟩
  · obtain ⟨a, b⟩ := q; rintro ⟨rfl, c⟩; exact ⟨b, (r b).2 c, rfl⟩
/-- the sectors of a directory -/
def secs (V : Vol) (mine : List Nat) : List Nat := mine.flatMap fun c => List.range' (first V c) V.per
/-- the place of an entry: sector, number in it, how many sectors of the directory are in front, and which are the last two of them -/
structure Spots (X : List (Nat × Nat)) (p : Nat × Nat) (h u1 u2 : Nat) : Prop where
  back' : ∃ R, X.reverse = back p.1 p.2 ++ R ∧ (h ≤ p.2 ∨ ∃ R', R = back u1 16 ++ R' ∧ u1 ≠ p.1 ∧ (h ≤ p.2 + 16 ∨ ∃ R'', R' = back u2 16 ++ R'' ∧ u2 ≠ p.1 ∧ u2 ≠ u1))
theorem dups_same (a : Nat) (l : List Nat) : ∀ k, (List.replicate k a ++ l).eraseDups.filter (· ≠ a) = (l.filter (· ≠ a)).eraseDups
  | 0 => by
    rw [List.replicate_zero, List.nil_append]; generalize e : l.length = m
    induction m using Nat.strongRecOn generalizing l with
    | _ m ih => cases l with
      | nil => simp
      | cons b l =>
        rw [List.eraseDups_cons]; by_cases q : b = a
        · subst q; rw [List.filter_cons_of_neg (by simp), List.filter_cons_of_neg (by simp)]
          have s : (l.filter fun c => !c == b) = l.filter (· ≠ b) := by congr 1
          rw [s, List.filter_eq_self.2]; intro c m; have := List.mem_filter.1 (List.mem_eraseDups.1 m); exact this.2
        · rw [List.filter_cons_of_pos (by simpa using q), List.filter_cons_of_pos (by simpa using q), List.eraseDups_cons, ih (l.filter fun c => !c == b).length (by subst e; have := List.length_filter_le (fun c => !c == b) l; simp; omega) _ rfl]
          rw [List.filter_filter, List.filter_filter]; congr 3; funext c; rw [Bool.and_comm]
  | k + 1 => by
    rw [List.replicate_succ, List.cons_append, List.eraseDups_cons, List.filter_cons_of_neg (by simp)]
    have s : ((List.replicate k a ++ l).filter fun c => !c == a) = l.filter (· ≠ a) := by rw [List.filter_append]; simp; congr 1
    rw [s, List.filter_eq_self.2]; intro c m; exact (List.mem_filter.1 (List.mem_eraseDups.1 m)).2
theorem back_sectors (s k h : Nat) : ((back s k).take h).map (·.1) = List.replicate (min h k) s := by
  rw [List.eq_replicate_iff]; refine ⟨by simp [back_len], fun b m => ?_⟩
  obtain ⟨q, m', rfl⟩ := List.mem_map.1 m; exact ((back_take _ _ _ _).1 m').1
/-- a sector in which the entries `l .. e - 1` are deleted -/
def dead (b : List UInt8) (l e : Nat) : List UInt8 := (List.range 512).map fun j => if j % 32 = 0 ∧ l ≤ j / 32 ∧ j / 32 < e then 0xE5 else b.getD j 0
theorem kills_when {ps : List Slot} {b : List UInt8} {l e : Nat} (h : b.length = 512) (e16 : e ≤ 16) (k : ∀ a, (∃ q ∈ ps, q.at' = a) ↔ l ≤ a ∧ a < e) (j : Nat) (hj : j < 512) :
    (kills ps b).getD j 0 = if j % 32 = 0 ∧ l ≤ j / 32 ∧ j / 32 < e then 0xE5 else b.getD j 0 := by
  rw [kills_get ps b j h (fun q m => by have := (k q.at').1 ⟨q, m, rfl⟩; omega) hj]
  have : (∃ p ∈ ps, 32 * p.at' = j) ↔ j % 32 = 0 ∧ l ≤ j / 32 ∧ j / 32 < e := by
    rw [← k]; constructor
    · rintro ⟨q, m, e⟩; exact ⟨by omega, q, m, by omega⟩
    · rintro ⟨a, q, m, e⟩; exact ⟨q, m, by omega⟩
  simp only [this]
theorem kills_dead {ps : List Slot} {b : List UInt8} {l e : Nat} (h : b.length = 512) (e16 : e ≤ 16) (k : ∀ a, (∃ q ∈ ps, q.at' = a) ↔ l ≤ a ∧ a < e) : kills ps b = dead b l e :=
  (by_bytes (kills_len _ _ h fun q m => by have := (k q.at').1 ⟨q, m, rfl⟩; omega) fun j hj => (kills_when h e16 k j hj).symm).symm
def slotOf (D : Disk) (q : Nat × Nat) : Slot := ⟨q.1, q.2, row D q⟩
theorem slot_filter (D : Disk) (Q : List (Nat × Nat)) (s a : Nat) : (∃ q ∈ (Q.map (slotOf D)).filter (·.sector = s), q.at' = a) ↔ (s, a) ∈ Q := by
  simp only [List.mem_filter, List.mem_map, decide_eq_true_eq]; constructor
  · rintro ⟨_, ⟨⟨q, m, rfl⟩, rfl⟩, rfl⟩; exact m
  · intro m; exact ⟨_, ⟨⟨_, m, rfl⟩, rfl⟩, rfl⟩
/-- the pieces of a long name stand in the sector of their entry and in at most two sectors before it -/
theorem Spots.sectors {X p h u1 u2} (S : Spots X p h u1 u2) (hD : Full D) (h20 : h ≤ 20) :
    (∀ a, (∃ q ∈ ((X.reverse.take h).map (slotOf D)).filter (·.sector = p.1), q.at' = a) ↔ p.2 - h ≤ a ∧ a < p.2) ∧
    others D p.1 ((X.reverse.take h).map (slotOf D)) = (if p.2 < h then [(u1, dead (D u1) (16 - (h - p.2)) 16)] else []) ++ (if p.2 + 16 < h then [(u2, dead (D u2) (16 - (h - p.2 - 16)) 16)] else []) := by
  obtain ⟨s, k⟩ := p; dsimp only
  have mp : ∀ Q : List (Nat × Nat), ((Q.map (slotOf D)).map (·.sector)) = Q.map (·.1) := fun Q => by rw [List.map_map]; rfl
  obtain ⟨R, e, c⟩ := S.back'; dsimp only at e c
  rcases c with c | ⟨R', e1, n1, c⟩
  · have q : X.reverse.take h = (back s k).take h := by rw [e, List.take_append_of_le_length (by rw [back_len]; exact c)]
    rw [q]; refine ⟨fun a => by rw [slot_filter, back_take]; simp, ?_⟩
    rw [if_neg (by omega), if_neg (by omega)]; unfold others
    rw [mp, back_sectors, ← List.append_nil (List.replicate _ _), dups_same]; rfl
  · by_cases c' : h ≤ k + 16
    · by_cases z : h ≤ k
      · have q : X.reverse.take h = (back s k).take h := by rw [e, List.take_append_of_le_length (by rw [back_len]; exact z)]
        rw [q]; refine ⟨fun a => by rw [slot_filter, back_take]; simp, ?_⟩
        rw [if_neg (by omega), if_neg (by omega)]; unfold others
        rw [mp, back_sectors, ← List.append_nil (List.replicate _ _), dups_same]; rfl
      · have q : X.reverse.take h = (back s k).take h ++ (back u1 16).take (h - k) := by rw [e, e1, List.take_append, back_len, List.take_append_of_le_length (by rw [back_len]; omega)]
        rw [q]; refine ⟨fun a => by rw [slot_filter, List.mem_append, back_take, back_take]; simp only [true_and]; constructor
                                    · rintro (r | r)
                                      · exact r
                                      · exact absurd r.1.symm n1
                                    · exact .inl, ?_⟩
        rw [if_pos (by omega), if_neg (by omega), List.append_nil]; unfold others
        rw [mp, List.map_append (f := fun q : Nat × Nat => q.1), back_sectors, back_sectors, dups_same, List.filter_eq_self.2 (by intro b m; rw [List.eq_of_mem_replicate m]; simpa using n1)]
        obtain ⟨g, hg⟩ : ∃ g, min (h - k) 16 = g + 1 := ⟨min (h - k) 16 - 1, by omega⟩
        rw [hg, List.replicate_succ, List.eraseDups_cons, List.filter_eq_nil_iff.2 (by intro b m; rw [List.eq_of_mem_replicate m]; simp), List.eraseDups_nil, List.map_cons, List.map_nil]
        congr 2; exact kills_dead (hD _) (by omega) fun a => by
          rw [slot_filter, List.mem_append, back_take, back_take]; simp only [true_and]; constructor
          · rintro (r | r)
            · exact absurd r.1 n1
            · exact r
          · exact .inr
    · obtain ⟨R'', e2, n2, n3⟩ := c.resolve_left c'
      · have q : X.reverse.take h = (back s k).take h ++ ((back u1 16).take 16 ++ (back u2 16).take (h - k - 16)) := by
          rw [e, e1, e2, List.take_append, back_len, List.take_append, back_len, List.take_append_of_le_length (by rw [back_len]; omega), List.take_of_length_le (l := back u1 16) (by rw [back_len]; omega), List.take_of_length_le (l := back u1 16) (by rw [back_len]; omega)]
        rw [q]; refine ⟨fun a => by rw [slot_filter, List.mem_append, List.mem_append, back_take, back_take, back_take]; simp only [true_and]; constructor
                                    · rintro (r | r | r)
                                      · exact r
                                      · exact absurd r.1.symm n1
                                      · exact absurd r.1.symm n2
                                    · exact .inl, ?_⟩
        rw [if_pos (by omega), if_pos (by omega)]; unfold others
        rw [mp, List.map_append (f := fun q : Nat × Nat => q.1), List.map_append (f := fun q : Nat × Nat => q.1), back_sectors, back_sectors, back_sectors, dups_same, List.filter_eq_self.2 (by
          intro b m; rcases List.mem_append.1 m with m | m
          · rw [List.eq_of_mem_replicate m]; simpa using n1
          · rw [List.eq_of_mem_replicate m]; simpa using n2)]
        obtain ⟨g, hg⟩ : ∃ g, min (h - k - 16) 16 = g + 1 := ⟨min (h - k - 16) 16 - 1, by omega⟩
        rw [hg, show min 16 16 = 15 + 1 from rfl, List.replicate_succ, List.cons_append, List.eraseDups_cons, List.filter_append, List.filter_eq_nil_iff.2 (by intro b m; rw [List.eq_of_mem_replicate m]; simp), List.nil_append, List.filter_eq_self.2 (by intro b m; rw [List.eq_of_mem_replicate m]; simpa using n3), List.replicate_succ, List.eraseDups_cons, List.filter_eq_nil_iff.2 (by intro b m; rw [List.eq_of_mem_replicate m]; simp), List.eraseDups_nil, List.map_cons, List.map_cons, List.map_nil]
        have t1 := kills_dead (b := D u1) (l := 16 - (h - k)) (e := 16) (ps := ((((back s k).take h ++ ((back u1 16).take 16 ++ (back u2 16).take (h - k - 16)))).map (slotOf D)).filter (·.sector = u1)) (hD _) (by omega) fun a => by
          rw [slot_filter, List.mem_append, List.mem_append, back_take, back_take, back_take]; simp only [true_and]; constructor
          · rintro (r | r | r)
            · exact absurd r.1 n1
            · omega
            · exact absurd r.1.symm n3
          · intro r; exact .inr (.inl (by omega))
        have t2 := kills_dead (b := D u2) (l := 16 - (h - k - 16)) (e := 16) (ps := ((((back s k).take h ++ ((back u1 16).take 16 ++ (back u2 16).take (h - k - 16)))).map (slotOf D)).filter (·.sector = u2)) (hD _) (by omega) fun a => by
          rw [slot_filter, List.mem_append, List.mem_append, back_take, back_take, back_take]; simp only [true_and]; constructor
          · rintro (r | r | r)
            · exact absurd r.1 n2
            · exact absurd r.1 n3
            · exact r
          · intro r; exact .inr (.inr r)
        rw [t1, t2]; rfl
end Files
