-- SPDX-License-Identifier: GPL-2.0-only
import NanoPut
import Grown
/-! # nano = Lean, 7: the content of write, append and mkdir; the sector with the new entry -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
theorem op_ne {k : UInt64} (h : nr x 47 ≠ k.toNat) : (Change.g x 47 == k) = false := by rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, u64_nat]; exact h
theorem op_is {k : UInt64} (h : nr x 47 = k.toNat) : (Change.g x 47 == k) = true := by rw [beq_iff_eq, u64_nat]; exact h
theorem t_small {per j i : Nat} (p : per ≤ 128) (hj : j < 65536) (hi : i < per) : 512 * (j * per + i) < 2 ^ 32 := by
  have : (j + 1) * per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) p
  rw [Nat.succ_mul j] at this; omega
/-! ## write -/
theorem write_right (W : View x n D V) (per : V.per ≤ 128) (op : nr x 47 = 0) {c j : Nat} (hj : j < 65536) (hc : ok V c) (h : UInt64) : Right1 x D V data data c j h := by
  intro i hi s k t o h1 h2 h3
  have := W.fits.end' c hc; have := W.n32
  unfold oneOf; rw [op_ne (k := 4) (by rw [op]; decide), op_ne (k := 1) (by rw [op]; decide)]; simp only [Bool.false_and, Bool.false_eq_true, if_false]
  rw [rcd_num, ← h1]; unfold piece; rw [← h3]
  exact ⟨_, rfl, tells_text (by rw [h1]; omega) (by rw [h3]; exact t_small per hj hi), by simp [num_len]⟩
/-! ## append: the old content, then the new one -/
theorem block_byte (hD : Full D) (S : List Nat) : ∀ q r, r < 512 → (S.flatMap D).getD (512 * q + r) 0 = match S[q]? with | some s => (D s).getD r 0 | none => 0 := by
  induction S with
  | nil => intro q r _; simp
  | cons s S ih =>
    intro q r hr; rw [List.flatMap_cons, get_app, hD]; cases q with
    | zero => rw [if_pos (by omega)]; simp
    | succ q => rw [if_neg (by omega), show 512 * (q + 1) + r - 512 = 512 * q + r by omega, ih q r hr]; simp
theorem secs_get {V : Vol} (cs : List Nat) : ∀ j i c, cs[j]? = some c → i < V.per → (cs.flatMap fun c => List.range' (first V c) V.per)[j * V.per + i]? = some (first V c + i) := by
  induction cs with
  | nil => intro j i c h; simp at h
  | cons d cs ih =>
    intro j i c h hi; rw [List.flatMap_cons]; cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rw [List.getElem?_append_left (by simp; omega), Nat.zero_mul, Nat.zero_add, List.getElem?_range' (by omega)]; simp
    | succ j =>
      rw [Nat.succ_mul j, List.getElem?_append_right (by simp; omega), List.length_range', show j * V.per + V.per + i - V.per = j * V.per + i by omega]
      exact ih j i c (by simpa using h) hi
theorem flat_two (D : Disk) (V : Vol) (cs : List Nat) : cs.flatMap (Fat.bytes D V) = (cs.flatMap fun c => List.range' (first V c) V.per).flatMap D := by
  rw [List.flatMap_assoc]; rfl
theorem chained_next : ∀ {l : List Nat} {c j d e}, Chained D V c l → l[j]? = some d → l[j + 1]? = some e → Fat.after D V d = e
  | a :: b :: l, c, 0, d, e, h, h1, h2 => by
    obtain ⟨rfl, _, r⟩ := h; simp at h1 h2; subst h1; subst h2; exact r.1.symm
  | a :: l, c, j + 1, d, e, h, h1, h2 => by obtain ⟨rfl, _, r⟩ := h; exact chained_next r (by simpa using h1) (by simpa using h2)
theorem chained_ok : ∀ {l : List Nat} {c}, Chained D V c l → ∀ a ∈ l, ok V a
  | b :: l, c, h, a, m => by
    obtain ⟨rfl, o, r⟩ := h; rcases List.mem_cons.1 m with e | m
    · exact e ▸ o
    · exact chained_ok r a m
/-- `h` is cluster number `j` of the old file, as long as there are old bytes -/
def OldAt (x : List UInt8) (V : Vol) (old : List Nat) (j : Nat) (h : UInt64) : Prop := 512 * (j * V.per) < nr x 22 → old[j]? = some h.toNat
/-- the old bytes and the new ones -/
def joined (x : List UInt8) (D : Disk) (V : Vol) (old : List Nat) (data : List UInt8) : List UInt8 := (old.flatMap (Fat.bytes D V)).take (nr x 22) ++ data
theorem joined_get (hD : Full D) {old : List Nat} (sz : nr x 22 ≤ old.length * V.per * 512) (data : List UInt8) {j i r c : Nat} (hj : old[j]? = some c) (hi : i < V.per) (hr : r < 512) :
    512 * (j * V.per + i) + r < nr x 22 → (joined x D V old data).getD (512 * (j * V.per + i) + r) 0 = (D (first V c + i)).getD r 0 := by
  intro h; have l : (old.flatMap (Fat.bytes D V)).length = old.length * V.per * 512 := by rw [flat_two, flat_len hD, flat_range]
  unfold joined; rw [get_app, List.length_take, l, if_pos (by omega), get_take, if_pos h, flat_two, block_byte hD _ _ _ hr, secs_get _ _ _ _ hj hi]
theorem joined_new (hD : Full D) {old : List Nat} (sz : nr x 22 ≤ old.length * V.per * 512) (data : List UInt8) {k : Nat} (h : nr x 22 ≤ k) : (joined x D V old data).getD k 0 = data.getD (k - nr x 22) 0 := by
  have l : (old.flatMap (Fat.bytes D V)).length = old.length * V.per * 512 := by rw [flat_two, flat_len hD, flat_range]
  unfold joined; rw [get_app, List.length_take, l, if_neg (by omega), Nat.min_eq_left sz]
theorem append_right (hV : Fat.vol (D 0) = some V) (W : View x n D V) (per : V.per ≤ 128) (op : nr x 47 = 1) {old : List Nat} (ok' : ∀ c ∈ old, ok V c ∧ Fat.after D V c ≠ 0) (sz : nr x 22 ≤ old.length * V.per * 512) {c j : Nat} (hj : j < 65536) (hc : ok V c) (free : Fat.after D V c = 0) {h : UInt64} (I : OldAt x V old j h) : Right1 x D V data (joined x D V old data) c j h := by
  intro i hi s k t o h1 h2 h3
  have e1 := W.fits.end' c hc; have n32 := W.n32; have hD := W.fits.full; have ts := t_small per hj hi
  have g22 : (Change.g x 22).toNat = nr x 22 := rfl; have l22 := nr_lt x 22
  unfold oneOf; rw [op_ne (k := 4) (by rw [op]; decide), op_is (k := 1) (by rw [op]; decide)]; simp only [Bool.true_and, Bool.false_eq_true, if_false, if_true, decide_eq_true_eq]
  by_cases q : t.toNat < nr x 22
  · rw [if_pos (by rw [Fat.lt']; exact q)]
    have ho := I (by omega); have ⟨oh, use⟩ := ok' _ (List.mem_of_getElem? ho); have e2 := W.fits.end' _ oh
    have cp : (h.toNat - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by have := oh.2; have := W.top; omega) per
    have fs : (Change.g x 8 + (h - 2) * Change.g x 4 + (Change.g x 4 - k)).toNat = first V h.toNat + i := by
      have g4 : (Change.g x 4).toNat = V.per := W.per
      have g8 : (Change.g x 8).toNat = V.data := W.data
      have h2' : (h - 2).toNat = h.toNat - 2 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact oh.1)]; rfl
      have kk : (Change.g x 4 - k).toNat = i := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, g4]; omega), g4]; omega
      unfold first at e2 ⊢; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h2', g4, g8, kk]; omega
    have cn : (if Change.g x 22 - t < 512 then Change.g x 22 - t else 512).toNat = min 512 (nr x 22 - t.toNat) := by
      have s1 : (Change.g x 22 - t).toNat = nr x 22 - t.toNat := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, g22]; omega)
      split
      · rename_i a; rw [Fat.lt', s1] at a; have a : nr x 22 - t.toNat < 512 := a; rw [s1]; omega
      · rename_i a; rw [Fat.lt', s1] at a; have a : ¬ nr x 22 - t.toNat < 512 := a; rw [show (512 : UInt64).toNat = 512 from rfl]; omega
    have eq : piece (joined x D V old data) (j * V.per + i) = cutTo 512 ((D (first V h.toNat + i)).take (min 512 (nr x 22 - t.toNat)) ++ data) := by
      refine same_bytes (piece_len _ _) (cutTo_len _ _) fun r hr => ?_
      rw [piece_get _ _ _ hr, cutTo_get _ _ _ hr, get_app, List.length_take, hD, h3]
      by_cases z : 512 * (j * V.per + i) + r < nr x 22
      · rw [joined_get hD sz data ho hi hr z, if_pos (by omega), get_take, if_pos (by omega)]
      · rw [joined_new hD sz data (by omega), if_neg (by omega)]; congr 1; omega
    rw [eq, w4_num, w4_num, w4_num, w4_num, fs, cn, h1, List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_assoc (num 4 _), ← List.append_assoc (num 4 _ ++ num 4 _)]
    exact ⟨_, rfl, tells_both (by omega) (by omega) (by omega) ⟨V, h.toNat, hV, oh, use, by omega, by omega⟩ (.inr ⟨V, c, hV, hc, free, by omega, by omega⟩), by simp [num_len]⟩
  · rw [if_neg (by rw [Fat.lt']; exact q)]
    have s1 : (t - Change.g x 22).toNat = t.toNat - nr x 22 := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, g22]; omega)
    have eq : piece (joined x D V old data) (j * V.per + i) = cutTo 512 (data.drop (t.toNat - nr x 22)) := by
      refine same_bytes (piece_len _ _) (cutTo_len _ _) fun r hr => ?_
      rw [piece_get _ _ _ hr, cutTo_get _ _ _ hr, get_drop, joined_new hD sz data (by omega)]; congr 1; omega
    rw [rcd_num, eq, s1, h1]; exact ⟨_, rfl, tells_text (by omega) (by omega), by simp [num_len]⟩
theorem append_next (W : View x n D V) (per : V.per ≤ 128) (op : nr x 47 = 1) {old : List Nat} (ch : old ≠ [] → Chained D V (nr x 21) old) (sz : nr x 22 ≤ old.length * V.per * 512) {j : Nat} (hj : j < 65536) {h : UInt64} (I : OldAt x V old j h) {t : UInt64} (ht : t.toNat = 512 * (j * V.per)) :
    OldAt x V old (j + 1) (nextOld x t h) := by
  intro q; have pos := W.fits.per; have ts := t_small per hj pos
  have g4 : (Change.g x 4).toNat = V.per := W.per
  rw [Nat.succ_mul j] at q
  have e : (t + 512 * Change.g x 4).toNat = 512 * (j * V.per) + 512 * V.per := by rw [UInt64.toNat_add, UInt64.toNat_mul, g4, ht]; simp only [UInt64.reduceToNat]; omega
  unfold nextOld; rw [op_is (k := 1) (by rw [op]; decide), Bool.true_and, if_pos (by rw [decide_eq_true_eq, Fat.lt', e]; show _ < nr x 22; omega)]
  have h1 := I (by omega)
  have jl : j + 1 < old.length := by
    apply Classical.byContradiction; intro r; have := Nat.mul_le_mul_right V.per (show old.length ≤ j + 1 by omega); rw [Nat.succ_mul j] at this; omega
  have ne : old ≠ [] := by rintro rfl; simp at jl
  have hn := List.getElem?_eq_getElem jl
  rw [W.nx (chained_ok (ch ne) _ (List.mem_of_getElem? h1)).2, chained_next (ch ne) h1 hn]; exact hn
/-! ## mkdir: `.` and `..` -/
/-- the 32 bytes of `.` or `..` before the cluster is put in -/
def dotted (k : Nat) : List UInt8 := dots.getD k [] ++ [0x10, 0, 0, 0, 0, 0x21, 0, 0x21, 0, 0, 0, 0, 0, 0x21, 0, 0, 0, 0, 0, 0, 0]
theorem dotted_get : ∀ i : Fin 64, i.val % 32 < 20 ∨ (22 ≤ i.val % 32 ∧ i.val % 32 < 26) →
    (if i.val % 32 = 0 ∨ i.val = 33 then 46 else if i.val % 32 < 11 then 32 else if i.val % 32 = 11 then 16 else if i.val % 32 = 16 ∨ i.val % 32 = 18 ∨ i.val % 32 = 24 then 0x21 else 0 : UInt8) = (dotted (i.val / 32)).getD (i.val % 32) 0 := by decide
theorem dots_get (c u i : UInt64) (h : i.toNat < 64) : (Change.dots i c u).toUInt8 = (points (dotted (i.toNat / 32)) (if i.toNat < 32 then c else u).toNat 0).getD (i.toNat % 32) 0 := by
  have dl : (dotted (i.toNat / 32)).length = 32 := by rcases (show i.toNat / 32 = 0 ∨ i.toNat / 32 = 1 by omega) with e | e <;> rw [e] <;> rfl
  rw [points_get dl]; unfold Change.dots; dsimp only
  rw [if_neg (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]
  have ai : (if i < 32 then c else u) = if i.toNat < 32 then c else u := by simp only [Fat.lt', UInt64.reduceToNat]
  rw [ai]; generalize (if i.toNat < 32 then c else u) = a
  obtain ⟨c1, c2, c3, c4⟩ := shr_byte a
  have f : ∀ k : UInt64, (i &&& 31 == k) = decide (i.toNat % 32 = k.toNat) := fun k => by rw [Fat.eq', and31]
  have f' : (i == 33) = decide (i.toNat = 33) := Fat.eq' _ _
  have g : (i &&& 31 < 11) = (i.toNat % 32 < 11) := by rw [Fat.lt', and31]; rfl
  simp only [f, f', g, UInt64.reduceToNat]
  have T := dotted_get ⟨i.toNat, h⟩; dsimp only at T
  by_cases a1 : i.toNat % 32 = 20
  · rw [a1]; simp only [show ¬ i.toNat = 33 by omega, decide_false, decide_true, Bool.or_false, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff, if_true, if_false, Bool.false_eq_true, and_true, true_and, Nat.sub_self, c2]; simp
  by_cases a2 : i.toNat % 32 = 21
  · rw [a2]; simp only [show ¬ i.toNat = 33 by omega, decide_false, decide_true, Bool.or_false, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff, if_true, if_false, Bool.false_eq_true, and_true, true_and, Nat.reduceSub, c3]; simp [Nat.div_div_eq_div_mul]
  by_cases a3 : i.toNat % 32 = 26
  · rw [a3]; simp only [show ¬ i.toNat = 33 by omega, decide_false, decide_true, Bool.or_false, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff, if_true, if_false, Bool.false_eq_true, and_true, true_and, and_false, Nat.sub_self, c4]
  by_cases a4 : i.toNat % 32 = 27
  · rw [a4]; simp only [show ¬ i.toNat = 33 by omega, decide_false, decide_true, Bool.or_false, Nat.reduceEqDiff, Nat.reduceLT, Nat.reduceLeDiff, if_true, if_false, Bool.false_eq_true, and_true, true_and, and_false, Nat.reduceSub, c1]
  by_cases a5 : 28 ≤ i.toNat % 32
  · rw [if_neg (by omega : ¬ (20 ≤ i.toNat % 32 ∧ i.toNat % 32 < 22)), if_neg (by omega : ¬ (26 ≤ i.toNat % 32 ∧ i.toNat % 32 < 28)), if_pos (by omega : 28 ≤ i.toNat % 32 ∧ i.toNat % 32 < 32), Nat.zero_div]
    simp only [show ¬ i.toNat = 33 by omega, show ¬ i.toNat % 32 = 0 by omega, show ¬ i.toNat % 32 < 11 by omega, show ¬ i.toNat % 32 = 11 by omega, show ¬ i.toNat % 32 = 16 by omega, show ¬ i.toNat % 32 = 18 by omega, show ¬ i.toNat % 32 = 24 by omega, a1, a2, a3, a4, decide_false, Bool.or_false, if_false, Bool.false_eq_true]; rfl
  rw [if_neg (by omega : ¬ (20 ≤ i.toNat % 32 ∧ i.toNat % 32 < 22)), if_neg (by omega : ¬ (26 ≤ i.toNat % 32 ∧ i.toNat % 32 < 28)), if_neg (by omega : ¬ (28 ≤ i.toNat % 32 ∧ i.toNat % 32 < 32)), ← T (by omega)]
  simp only [a1, a2, a3, a4, decide_false, if_false, Bool.false_eq_true, Bool.or_eq_true, decide_eq_true_eq, or_assoc]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl
/-- the content of a new directory -/
def dotsOf (c u : Nat) : List UInt8 := fresh (dots.getD 0 []) 0x10 c 0 ++ fresh (dots.getD 1 []) 0x10 u 0
theorem dotsOf_get (c u : UInt64) (i : UInt64) : (Change.dots i c u).toUInt8 = (dotsOf c.toNat u.toNat).getD i.toNat 0 := by
  have l0 : (fresh (dots.getD 0 []) 0x10 c.toNat 0).length = 32 := points_len (e := dotted 0) rfl _ _
  have l1 : (fresh (dots.getD 1 []) 0x10 u.toNat 0).length = 32 := points_len (e := dotted 1) rfl _ _
  unfold dotsOf; by_cases h : i.toNat < 64
  · rw [dots_get c u i h, get_app, l0]; by_cases q : i.toNat < 32
    · rw [if_pos q, if_pos q, show i.toNat / 32 = 0 by omega, Nat.mod_eq_of_lt q]; rfl
    · rw [if_neg q, if_neg q, show i.toNat / 32 = 1 by omega, show i.toNat % 32 = i.toNat - 32 by omega]; rfl
  · rw [get_out (by rw [List.length_append, l0, l1]; omega)]; unfold Change.dots; dsimp only; rw [if_pos (by rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega)]; rfl
theorem mkdir_right (W : View x n D V) (per : V.per ≤ 128) (op : nr x 47 = 4) {c j : Nat} (hj : j < 65536) (hc : ok V c) (h : UInt64) : Right1 x D V data (dotsOf c (nr x 57)) c j h := by
  intro i hi s k t o h1 h2 h3
  have e1 := W.fits.end' c hc; have n32 := W.n32; have ts := t_small per hj hi; have pos := W.fits.per
  have g4 : (Change.g x 4).toNat = V.per := W.per
  have g8 : (Change.g x 8).toNat = V.data := W.data
  have cl : ((s - Change.g x 8) / Change.g x 4 + 2).toNat = c := by
    have a : (s - Change.g x 8).toNat = (c - 2) * V.per + i := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, g8, h1]; unfold first; omega), g8, h1]; unfold first; omega
    have tp := W.top; have := hc.1; have := hc.2
    rw [UInt64.toNat_add, UInt64.toNat_div, a, g4, Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hi]; simp only [UInt64.reduceToNat]; omega
  unfold oneOf; rw [op_is (k := 4) (by rw [op]; decide)]; simp only [if_true]
  rw [loop (f := fun n i o => Change.dsec n i ((s - Change.g x 8) / Change.g x 4 + 2) (Change.g x 57) o) (h := fun i => [(Change.dots i ((s - Change.g x 8) / Change.g x 4 + 2) (Change.g x 57)).toUInt8]) (fun _ _ => rfl) (fun _ _ _ => rfl), flat_one, by_bytes (piece_len (dotsOf c (nr x 57)) (j * V.per + i)) fun r hr => ?_]
  · rw [← h1]; exact .sector (by omega) (piece_len _ _)
  · rw [dotsOf_get, piece_get _ _ _ hr, cl]; congr 1
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', h3]; omega
/-! ## A sector with the new entry -/
/-- 512 bytes `b` with the entry `e` at byte `a` and a zero at byte `z` -/
theorem sect_eq (hx : x.length < 2 ^ 42) (tp : V.top ≤ 65536) (W9 : (Change.g x 9).toNat = V.top) {b : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V b w m e) {p a z : UInt64} {base c : List UInt8} (hb : base.length = 512) (hc : c.length = 512)
    (hp : (p = 0 ∧ base = List.replicate 512 0) ∨ (p ≠ 0 ∧ At x p.toNat base)) (o : List UInt8) (a32 : a.toNat < 1000)
    (k : ∀ j < 512, c.getD j 0 = if a.toNat ≤ j ∧ j < a.toNat + 32 then e.getD (j - a.toNat) 0 else if j = z.toNat then 0 else base.getD j 0) : Change.sect 512 x p 0 a z b o = o ++ c := by
  have b9 : (bget b 9).toNat = V.top := by rw [E.words.same 9 (by decide) (by decide) (by decide) (by decide)]; exact W9
  refine bytes512 (f := fun n i o => Change.sect n x p i a z b o) (h := fun i => if a ≤ i && i < a + 32 then (bget b (64 + bget b 9 + (i - a))).toUInt8 else if i == z || p == 0 then (0 : UInt64).toUInt8 else (rd x (p + i)).toUInt8) (fun _ _ => rfl) (fun n i o => ?_) hc o fun i hi => ?_
  · conv => lhs; unfold Change.sect
    split
    · rfl
    · split <;> rfl
  · have a1 : (a + 32).toNat = a.toNat + 32 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    rw [k _ hi]; simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, a1]
    by_cases q : a.toNat ≤ i.toNat ∧ i.toNat < a.toNat + 32
    · rw [if_pos q, if_pos q, ← E.bytes _ (by omega)]; unfold bget; congr 2
      have s1 : (i - a).toNat = i.toNat - a.toNat := UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact q.1)
      have b9' : (List.getD b (UInt64.toNat 9) 0).toNat = V.top := b9
      rw [UInt64.toNat_add, UInt64.toNat_add, s1, b9']; simp only [UInt64.reduceToNat]; omega
    · rw [if_neg q, if_neg q]; rcases hp with ⟨p0, bz⟩ | ⟨p1, ha⟩
      · rw [if_pos (.inr p0), bz, get_zeros, ite_self]; rfl
      · by_cases r : i = z
        · rw [if_pos (.inl r), if_pos (by rw [r])]; rfl
        · rw [if_neg (by simp [r, p1]), if_neg (by rw [← u64_nat]; exact r)]; exact at_byte ha hx i (by rw [hb]; exact hi)
/-- the new cluster of a directory: the entry, and else zeros -/
theorem empty_says (W : View x n D V) {b : Buf} {w : Nat → Nat} {m : Nat} {e : List UInt8} (E : Entry x V b w m e) {s : UInt64} (hs : s.toNat + V.per < 2 ^ 32) (k' : UInt64) (hk : k'.toNat = V.per) (per : V.per ≤ 128) (o : List UInt8) :
    Says D data o (Change.empty 128 x s k' 0 b o) (wr ((List.range' s.toNat V.per).map fun q => (q, if q = s.toNat then patch (List.replicate 512 0) 0 e else List.replicate 512 0))) := by
  have hx : x.length < 2 ^ 42 := by have := W.small; omega
  have zl : (List.replicate 512 (0 : UInt8)).length = 512 := by simp
  have pl : (patch (List.replicate 512 0) 0 e).length = 512 := by rw [patch_len (by rw [E.len]; simp)]; exact zl
  have one := fun (o : List UInt8) => sect_eq hx W.top W.below E (p := 0) (a := 0) (z := 999) zl pl (.inl ⟨rfl, rfl⟩) o (by decide) fun j hj => by
    simp only [UInt64.reduceToNat, Nat.zero_le, Nat.zero_add, true_and, Nat.sub_zero, get_zeros, ite_self]
    by_cases q : j < 32
    · rw [if_pos q]; have := patch_in (b := List.replicate 512 0) (new := e) (i := 0) (j := j) (by rw [E.len]; simp) (by rw [E.len]; exact q); rwa [Nat.zero_add] at this
    · rw [if_neg q, patch_get (by rw [E.len]; simp) (by rw [E.len]; omega), get_zeros]
  have more := fun (o : List UInt8) => sect_eq hx W.top W.below E (p := 0) (a := 999) (z := 999) zl zl (.inl ⟨rfl, rfl⟩) o (by decide) fun j hj => by
    simp only [UInt64.reduceToNat, get_zeros, ite_self]; rw [if_neg (by omega)]
  have rest : ∀ (n i : Nat) (s' k : UInt64) (o : List UInt8), 0 < i → i ≤ V.per → V.per ≤ i + n → s'.toNat = s.toNat + i → k.toNat = V.per - i →
      Says D data o (Change.empty n x s' k 999 b o) (wr ((List.range' (s.toNat + i) (V.per - i)).map fun q => (q, if q = s.toNat then patch (List.replicate 512 0) 0 e else List.replicate 512 0))) := by
    intro n; induction n with
    | zero => intro i s' k o _ _ h _ _; rw [show V.per - i = 0 by omega]; exact .refl _
    | succ n ih =>
      intro i s' k o i0 ip h h1 h2; unfold Change.empty; by_cases q : i = V.per
      · rw [if_pos (by rw [beq_iff_eq, u64_nat, h2]; simp only [UInt64.reduceToNat]; omega), show V.per - i = 0 by omega]; exact .refl _
      · rw [if_neg (by rw [beq_iff_eq, u64_nat, h2]; simp only [UInt64.reduceToNat]; omega), show V.per - i = (V.per - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons, if_neg (by omega), more]
        have := ih (i + 1) (s' + 1) (k - 1) (Change.rcd o 2 s' 0 ++ List.replicate 512 0) (by omega) (by omega) (by omega) (by rw [UInt64.toNat_add, h1]; simp only [UInt64.reduceToNat]; omega)
          (by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h2]; simp only [UInt64.reduceToNat]; omega), h2]; simp only [UInt64.reduceToNat]; omega)
        rw [← h1]; rw [← Nat.add_assoc, ← h1] at this
        exact (Says.sector (by omega) zl).trans this
  have pos := W.fits.per
  rw [show V.per = (V.per - 1) + 1 by omega, List.range'_succ, List.map_cons, if_pos rfl]
  rw [show (128 : Nat) = 127 + 1 from rfl]; unfold Change.empty; rw [if_neg (by rw [beq_iff_eq, u64_nat, hk]; simp only [UInt64.reduceToNat]; omega), one]
  exact (Says.sector (by omega) pl).trans (rest 127 1 (s + 1) (k' - 1) _ (by omega) (by omega) (by omega) (by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega) (by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hk]; simp only [UInt64.reduceToNat]; omega), hk]; rfl))
end Files
