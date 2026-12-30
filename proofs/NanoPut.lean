-- SPDX-License-Identifier: GPL-2.0-only
import NanoTake
/-! # nano = Lean, 6: the content, and sectors with a new entry -/
namespace Files
open Fat (At le Vol ok first)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
theorem get_app (a b : List UInt8) (j : Nat) : (a ++ b).getD j 0 = if j < a.length then a.getD j 0 else b.getD (j - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl
theorem get_drop (a : List UInt8) (t j : Nat) : (a.drop t).getD j 0 = a.getD (t + j) 0 := by simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem get_take (a : List UInt8) (t j : Nat) : (a.take t).getD j 0 = if j < t then a.getD j 0 else 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take]; split <;> rfl
theorem get_out {a : List UInt8} {j : Nat} (h : a.length ≤ j) : a.getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl
theorem get_zeros (k j : Nat) : (List.replicate k (0 : UInt8)).getD j 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
theorem same_bytes {a b : List UInt8} {k : Nat} (ha : a.length = k) (hb : b.length = k) (h : ∀ j < k, a.getD j 0 = b.getD j 0) : a = b := by rw [← by_bytes (f := fun j => a.getD j 0) ha fun _ _ => rfl, by_bytes hb h]
theorem cutTo_len (k : Nat) (b : List UInt8) : (cutTo k b).length = k := by simp [cutTo]; omega
theorem cutTo_get (k : Nat) (b : List UInt8) (j : Nat) (h : j < k) : (cutTo k b).getD j 0 = b.getD j 0 := by
  unfold cutTo; rw [get_app, List.length_take, get_take, get_zeros]; split
  · rfl
  · rw [get_out (by omega)]
/-- sector `i` of a content -/
def piece (full : List UInt8) (i : Nat) : List UInt8 := cutTo 512 (full.drop (512 * i))
theorem piece_len (full i) : (piece full i).length = 512 := cutTo_len _ _
theorem piece_get (full : List UInt8) (i j : Nat) (h : j < 512) : (piece full i).getD j 0 = full.getD (512 * i + j) 0 := by unfold piece; rw [cutTo_get _ _ _ h, get_drop]
theorem sectors_map (k : Nat) : ∀ data : List UInt8, sectors data k = (List.range k).map (piece data) := by
  induction k with
  | zero => intro d; rfl
  | succ k ih =>
    intro d; rw [sectors, ih, List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
    apply List.map_congr_left; intro i _; simp only [Function.comp, piece, List.drop_drop]; congr 2; omega
/-- the content from sector `q` on, cluster by cluster -/
def con (V : Vol) (full : List UInt8) (q : Nat) : List Nat → Writes
  | [] => []
  | c :: cs => ((List.range V.per).map fun i => (first V c + i, piece full (q + i))) ++ con V full (q + V.per) cs
theorem content_con (V : Vol) (full : List UInt8) (cs : List Nat) : content V cs full = con V full 0 cs := by
  have g : ∀ (cs : List Nat) (q : Nat), (cs.flatMap fun c => List.range' (first V c) V.per).zip ((List.range' q (cs.length * V.per)).map (piece full)) = con V full q cs := by
    intro cs; induction cs with
    | nil => intro q; rfl
    | cons c cs ih =>
      intro q; rw [List.flatMap_cons, List.length_cons, Nat.succ_mul, Nat.add_comm, ← List.range'_append_1, List.map_append, List.zip_append (by simp), ih, con]; congr 1
      apply List.ext_getElem (by simp); intro i h1 h2; simp
  have := g cs 0; rw [← List.range_eq_range'] at this; rw [← this]; unfold content; rw [sectors_map]
/-! ## One sector of the content -/
/-- what `part` does for one sector -/
def oneOf (x : List UInt8) (s k t h : UInt64) (o : List UInt8) : List UInt8 :=
  if Change.g x 47 == 4 then Change.dsec 512 t ((s - Change.g x 8) / Change.g x 4 + 2) (Change.g x 57) (Change.rcd o 2 s 0) else
  if Change.g x 47 == 1 && t < Change.g x 22 then
    Change.w4 (Change.w4 (Change.w4 (Change.w4 o s) (Change.g x 8 + (h - 2) * Change.g x 4 + (Change.g x 4 - k))) (if Change.g x 22 - t < 512 then Change.g x 22 - t else 512)) 6
  else Change.rcd o 3 s (if Change.g x 47 == 1 then t - Change.g x 22 else t)
theorem part_step (n : Nat) (x : List UInt8) (s k t h : UInt64) (o : List UInt8) : Change.part (n + 1) x s k t h o = if k == 0 then o else Change.part n x (s + 1) (k - 1) (t + 512) h (oneOf x s k t h o) := by
  rw [Change.part]; unfold oneOf; split
  · rfl
  · split
    · rfl
    · split <;> rfl
/-- for the clusters of the new content, number `j` of them is written right while `h` is what `I j h` says -/
def Right1 (x : List UInt8) (D : Disk) (V : Vol) (data full : List UInt8) (c j : Nat) (h : UInt64) : Prop :=
  ∀ i < V.per, ∀ (s k t : UInt64) (o : List UInt8), s.toNat = first V c + i → k.toNat = V.per - i → t.toNat = 512 * (j * V.per + i) → Says D data o (oneOf x s k t h o) [.write (first V c + i) (piece full (j * V.per + i))]
theorem part_says {full : List UInt8} {c j : Nat} {h : UInt64} (per : V.per ≤ 128) (R : Right1 x D V data full c j h) (hs : first V c + V.per < 2 ^ 32) (hj : (j + 1) * V.per * 512 < 2 ^ 40) (n : Nat) : ∀ (i : Nat) (s k t : UInt64) (o : List UInt8), i ≤ V.per → V.per ≤ i + n → s.toNat = first V c + i → k.toNat = V.per - i → t.toNat = 512 * (j * V.per + i) →
    Says D data o (Change.part n x s k t h o) (wr ((List.range' i (V.per - i)).map fun i => (first V c + i, piece full (j * V.per + i)))) := by
  induction n with
  | zero => intro i s k t o a b _ _ _; rw [show V.per - i = 0 by omega]; exact .refl _
  | succ n ih =>
    intro i s k t o a b h1 h2 h3; rw [part_step]; by_cases e : i = V.per
    · rw [if_pos (by rw [beq_iff_eq, u64_nat, h2]; simp only [UInt64.reduceToNat]; omega), show V.per - i = 0 by omega]; exact .refl _
    · rw [if_neg (by rw [beq_iff_eq, u64_nat, h2]; simp only [UInt64.reduceToNat]; omega), show V.per - i = (V.per - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]
      rw [Nat.succ_mul j] at hj
      have := ih (i + 1) (s + 1) (k - 1) (t + 512) (oneOf x s k t h o) (by omega) (by omega) (by rw [UInt64.toNat_add, h1]; simp only [UInt64.reduceToNat]; omega)
        (by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h2]; simp only [UInt64.reduceToNat]; omega), h2]; simp only [UInt64.reduceToNat]; omega) (by rw [UInt64.toNat_add, h3]; simp only [UInt64.reduceToNat]; omega)
      exact (R i (by omega) s k t o h1 h2 h3).trans this
/-- the cluster of the old file that belongs to the next cluster of the new one -/
def nextOld (x : List UInt8) (t h : UInt64) : UInt64 := if Change.g x 47 == 1 && t + 512 * Change.g x 4 < Change.g x 22 then Change.nx x (Change.tAB x) h else h
/-- **the content is written as Lean does.** `I j h`: `h` is right for cluster number `j` -/
theorem text_says (W : View x n D V) (per : V.per ≤ 128) {full : List UInt8} {b : Buf} {w : Nat → Nat} (B : Words x V b w) (cs : List Nat) (I : Nat → UInt64 → Prop) (few : cs.length ≤ 65536)
    (R : ∀ j c h, cs[j]? = some c → I j h → Right1 x D V data full c j h ∧ ∀ t : UInt64, t.toNat = 512 * (j * V.per) → I (j + 1) (nextOld x t h))
    (S : ∀ c < V.top, (w c % 8 = 5 ∧ c ≠ nb b 45) ↔ c ∈ cs) (k : Nat) : ∀ (c t h : UInt64) (j : Nat) (rem : List Nat) (o : List UInt8), V.top ≤ c.toNat + k → 2 ≤ c.toNat → cs = cs.take j ++ rem → j ≤ cs.length → t.toNat = 512 * (j * V.per) → rem = (List.range' c.toNat (V.top - c.toNat)).filter (· ∈ cs) → I j h →
      Says D data o (Change.text k x (Change.tAB x) c t h b o) (wr (con V full (j * V.per) rem)) := by
  have tp := W.top; have F := W.fits
  induction k with
  | zero => intro c t h j rem o a _ _ _ _ r _; rw [r, show V.top - c.toNat = 0 by omega]; exact .refl _
  | succ k ih =>
    intro c t h j rem o a c2 e jl ht r hI; unfold Change.text
    have b9 : (bget b 9).toNat = V.top := by rw [B.same 9 (by decide) (by decide) (by decide) (by decide)]; exact W.below
    have b4 : bget b 4 = Change.g x 4 := B.same 4 (by decide) (by decide) (by decide) (by decide)
    have b8 : bget b 8 = Change.g x 8 := B.same 8 (by decide) (by decide) (by decide) (by decide)
    have g4 : (Change.g x 4).toNat = V.per := W.per
    have g8 : (Change.g x 8).toNat = V.data := W.data
    by_cases ct : c.toNat < V.top
    · rw [if_pos (by rw [Fat.lt', b9]; exact ct)]
      have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      have rg : List.range' c.toNat (V.top - c.toNat) = c.toNat :: List.range' (c + 1).toNat (V.top - (c + 1).toNat) := by rw [c1, show V.top - c.toNat = (V.top - (c.toNat + 1)) + 1 by omega, List.range'_succ]
      have cond : (bget b (64 + c) &&& 7 == 5 && c != bget b 45) = decide (c.toNat ∈ cs) := by
        rw [Bool.eq_iff_iff, decide_eq_true_iff, ← S _ ct]; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, u64_nat, and7, B.get ct tp, UInt64.reduceToNat]; rfl
      rw [cond, r, rg, List.filter_cons]
      by_cases q : c.toNat ∈ cs
      · have dq : decide (c.toNat ∈ cs) = true := by simpa using q
        rw [if_pos dq, if_pos dq]; dsimp only
        rw [r, rg, List.filter_cons, if_pos (by simpa using q)] at e
        have at_j : cs[j]? = some c.toNat := by rw [e, List.getElem?_append_right (by rw [List.length_take]; omega), List.length_take, Nat.min_eq_left jl, Nat.sub_self]; rfl
        have jn : j < cs.length := (List.getElem?_eq_some_iff.1 at_j).1
        obtain ⟨R1, R2⟩ := R j _ h at_j hI
        have en := F.end' c.toNat ⟨c2, ct⟩; have n32 := W.n32
        have jp : (j + 1) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
        have cp : (c.toNat - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
        have c2' : (c - 2).toNat = c.toNat - 2 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact c2)]; rfl
        have fs : (bget b 8 + (c - 2) * bget b 4).toNat = first V c.toNat := by
          unfold first at en ⊢; rw [b8, b4, UInt64.toNat_add, UInt64.toNat_mul, c2', g4, g8]; omega
        have P := part_says (o := o) per R1 (by omega) (by omega) 128 0 (bget b 8 + (c - 2) * bget b 4) (bget b 4) t (Nat.zero_le _) (by omega) (by rw [fs]; rfl) (by rw [b4]; exact g4) (by rw [ht, Nat.add_zero])
        rw [Nat.sub_zero, ← List.range_eq_range'] at P
        rw [con, wr_append]
        refine P.trans ?_
        rw [Nat.succ_mul j] at jp
        have t1 : (t + 512 * bget b 4).toNat = 512 * ((j + 1) * V.per) := by rw [UInt64.toNat_add, UInt64.toNat_mul, b4, g4, ht, Nat.succ_mul j]; simp only [UInt64.reduceToNat]; omega
        have := ih (c + 1) (t + 512 * bget b 4) (nextOld x t h) (j + 1) _ (Change.part 128 x (bget b 8 + (c - 2) * bget b 4) (bget b 4) t h o) (by omega) (by omega) (by
          rw [List.take_succ, at_j, List.append_assoc]; exact e) (by omega) t1 rfl (R2 t ht)
        rw [Nat.succ_mul j] at this; exact this
      · have dq : ¬ decide (c.toNat ∈ cs) = true := by simpa using q
        rw [if_neg dq, if_neg dq]
        exact ih (c + 1) t h j _ o (by omega) (by omega) (by rw [r, rg, List.filter_cons, if_neg (by simpa using q)] at e; exact e) jl ht rfl hI
    · rw [if_neg (by rw [Fat.lt', b9]; exact ct), r, show V.top - c.toNat = 0 by omega]; exact .refl _
theorem filter_sub {l l' : List Nat} (h : l'.Sublist l) (s : l.Nodup) : l.filter (· ∈ l') = l' := by
  induction h with
  | slnil => rfl
  | @cons l1 l2 a h ih =>
    rw [List.nodup_cons] at s; rw [List.filter_cons_of_neg (by simpa using fun m => s.1 (h.subset m))]; exact ih s.2
  | @cons_cons l1 l2 a h ih =>
    rw [List.nodup_cons] at s; rw [List.filter_cons_of_pos (by simp)]; congr 1
    conv => rhs; rw [← ih s.2]
    apply List.filter_congr; intro b m; have : b ≠ a := fun e => s.1 (e ▸ m); simp [this]
end Files
