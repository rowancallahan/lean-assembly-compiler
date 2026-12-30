-- SPDX-License-Identifier: GPL-2.0-only
import Stretched
/-! # New files and new directories. -/
namespace Files
open Fat
attribute [local irreducible] Dir.all Fat.find run
/-! ## The entry -/
/-- `fresh` before cluster and size -/
def blank (a : Name) (mark : UInt8) : List UInt8 := a ++ [mark, 0, 0, 0, 0, 0x21, 0, 0x21, 0, 0, 0, 0, 0, 0x21, 0, 0, 0, 0, 0, 0, 0]
theorem fresh_kind {a : Name} (l : a.length = 11) (m : UInt8) (c z : Nat) (hc : c < 2 ^ 32) (hz : z < 2 ^ 32) : (fresh a m c z).length = 32 ∧ (fresh a m c z).take 11 = a ∧ (fresh a m c z).getD 0 0 = a.getD 0 0 ∧ (fresh a m c z).getD 11 0 = m ∧
    cluster (fresh a m c z) = c ∧ le (fresh a m c z) 28 4 = z := by
  have bl : (blank a m).length = 32 := by simp [blank, l]
  have e : fresh a m c z = points (blank a m) c z := rfl
  rw [e]; refine ⟨points_len bl c z, ?_, ?_, ?_, points_cluster bl z hc, points_size bl c hz⟩
  · rw [take_same fun j k => points_at bl c z (by omega)]; unfold blank; exact List.take_left' l
  · rw [points_getD bl c z (by omega)]; unfold blank; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
  · rw [points_getD bl c z (by omega)]; unfold blank; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), l]; rfl
theorem fresh_counts {a : Name} (f : fineB a = true) {m : UInt8} (hm : m &&& 8 = 0) (c z : Nat) (hc : c < 2 ^ 32) (hz : z < 2 ^ 32) : live (fresh a m c z) = true ∧ counts (fresh a m c z) = true := by
  obtain ⟨_, k1, k2, k3, _, _⟩ := fresh_kind (fine_len f) m c z hc hz; have ff := fine_first f
  constructor
  · unfold live; rw [k2]; simpa using ff.1
  · refine counts_of ?_ (by rw [k1]; exact fine_dots f)
    unfold Dir.listed; rw [k2, k3]; simpa using ⟨ff.2, hm⟩
theorem headD_lt {V : Vol} (ht : V.top ≤ 65536) {cs : List Nat} (k : ∀ c ∈ cs, ok V c) : cs.headD 0 < 65536 := by
  cases cs with
  | nil => simp
  | cons c r => have := (k c (by simp)).2; simp only [List.headD_cons]; omega
section
variable {n : Nat} {D : Disk} {V : Vol} (F : Fits n D V) (ht : V.top ≤ 65536)
include F ht
/-- **A new file** -/
theorem file_prepared {a : Name} (f : fineB a = true) {cs : List Nat} (s : cs.Nodup) (k : ∀ c ∈ cs, ok V c) {data : List UInt8} (len : cs.length = clusters V data.length) (z : data.length < 2 ^ 32) :
    Prepared D V a (fresh a 0x20 (cs.headD 0) data.length) cs data (some (.file data)) := by
  intro g new h1 h2 h3 h4 h5 h6
  obtain ⟨-, C1, C2⟩ := filled F ht s k (by rw [len]; exact clusters_enough F.per _) (G := D) h1 h2 h3 h4 h5 h6
  generalize carry D g = G at *
  have hc : cs.headD 0 < 2 ^ 32 := by have := headD_lt ht k; omega
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := fresh_kind (fine_len f) 0x20 (cs.headD 0) data.length hc z
  obtain ⟨c1, c2⟩ := fresh_counts f (m := 0x20) (by decide) (cs.headD 0) data.length hc z
  generalize fresh a 0x20 (cs.headD 0) data.length = e at *
  have nd : ¬ isDir e := by unfold isDir; rw [k3]; decide
  have oe : own G V e = some cs := by
    unfold own; rw [if_neg nd, k4, k5]; split
    · rename_i q; have : cs = [] := List.length_eq_zero_iff.1 (by rw [len, q, clusters_none F.per]); subst this; simp
    · rename_i q; have ne : cs ≠ [] := fun g => q (clusters_zero F.per (by rw [← len, g]; rfl))
      have := C1 ne; rw [len] at this; exact this
  refine ⟨k0, k1, c1, c2, ⟨[cs], [], [], by simp [oe], ?_, by simp⟩, fun D' K => ⟨?_, fun b r => ?_⟩⟩
  · unfold subs; rw [List.filter_cons_of_neg (by simpa using nd)]; exact .nil
  · unfold what; rw [if_neg nd, if_pos rfl, body_same oe K, body_of oe, k5, C2]
  · unfold what; rw [if_neg nd, if_neg (by simp)]
/-- **A new directory** with the entries `.` and `..` -/
theorem dir_prepared {a : Name} (f : fineB a = true) {c : Nat} (k : ok V c) (up : Nat) :
    Prepared D V a (fresh a 0x10 c 0) [c] (fresh (dots.getD 0 []) 0x10 c 0 ++ fresh (dots.getD 1 []) 0x10 up 0) (some .dir) := by
  intro g new h1 h2 h3 h4 h5 h6
  have ks : ∀ d ∈ [c], ok V d := by simpa using k
  have dl0 : (fresh (dots.getD 0 []) 0x10 c 0).length = 32 := fresh_len (by decide) _ _ _
  have dl1 : (fresh (dots.getD 1 []) 0x10 up 0).length = 32 := fresh_len (by decide) _ _ _
  have dl : (fresh (dots.getD 0 []) 0x10 c 0 ++ fresh (dots.getD 1 []) 0x10 up 0).length = 64 := by rw [List.length_append, dl0, dl1]
  have pp := F.per
  obtain ⟨A, -, -⟩ := filled F ht (by simp : [c].Nodup) ks (by rw [dl]; simp; omega) (G := D) h1 h2 h3 h4 h5 h6
  have ac := A (c, 0x0FFFFFFF) (h3 (by simp [links])) (show 0x0FFFFFFF < 2 ^ 28 by decide); dsimp only at ac
  -- the first sector
  have sec : carry D g (first V c) = fresh (dots.getD 0 []) 0x10 c 0 ++ fresh (dots.getD 1 []) 0x10 up 0 ++ List.replicate 448 0 := by
    have hit : (first V c, fresh (dots.getD 0 []) 0x10 c 0 ++ fresh (dots.getD 1 []) 0x10 up 0 ++ List.replicate 448 0) ∈ content V [c] (fresh (dots.getD 0 []) 0x10 c 0 ++ fresh (dots.getD 1 []) 0x10 up 0) := by
      unfold content; rw [List.flatMap_singleton, List.length_singleton, Nat.one_mul, show V.per = V.per - 1 + 1 by omega, List.range'_succ, sectors, List.zip_cons_cons, dl, List.take_of_length_le (by omega)]; simp
    have := filled_sector F ks (G := D) h1 h4 h6 (c := c) (by simp) (Nat.le_refl _) (by omega) ⟨_, hit⟩
    unfold content at this hit
    exact zip_fst _ _ (sectors_single F [c] (by simp) ks) _ _ _ this hit
  generalize carry D g = G at *
  have hc : c < 2 ^ 32 := by have := k.2; omega
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := fresh_kind (fine_len f) 0x10 c 0 hc (by decide)
  obtain ⟨c1, c2⟩ := fresh_counts f (m := 0x10) (by decide) c 0 hc (by decide)
  generalize fresh a 0x10 c 0 = e at *
  have dd : isDir e := by unfold isDir; rw [k3]; decide
  have r : Files.run G V 4096 c = some [c] := by unfold Files.run; rw [if_pos k, ac, if_pos (by decide)]
  have t0 : (fresh (dots.getD 0 []) 0x10 c 0).take 11 = dots.getD 0 [] ∧ (fresh (dots.getD 0 []) 0x10 c 0).getD 0 0 = (dots.getD 0 []).getD 0 0 := by
    have := fresh_kind (a := dots.getD 0 []) (by decide) 0x10 c 0 hc (by decide); exact ⟨this.2.1, this.2.2.1⟩
  have t1 : (fresh (dots.getD 1 []) 0x10 up 0).take 11 = dots.getD 1 [] ∧ (fresh (dots.getD 1 []) 0x10 up 0).getD 0 0 = (dots.getD 1 []).getD 0 0 := by
    have bl : (blank (dots.getD 1 []) 0x10).length = 32 := by decide
    have e : fresh (dots.getD 1 []) 0x10 up 0 = points (blank (dots.getD 1 []) 0x10) up 0 := rfl
    rw [e]; exact ⟨by rw [take_same fun j k => points_at bl up 0 (by omega)]; decide, by rw [points_getD bl up 0 (by omega)]; decide⟩
  generalize fresh (dots.getD 0 []) 0x10 c 0 = e0 at *; generalize fresh (dots.getD 1 []) 0x10 up 0 = e1 at *
  have none' : (ends G V [c]).filter counts = [] := by
    have pg : ∃ Z, places V [c] = (first V c, 0) :: (first V c, 1) :: (first V c, 2) :: Z := by
      have : V.per = V.per - 1 + 1 := by omega
      unfold places; rw [List.flatMap_singleton, this, List.range'_succ, List.flatMap_cons]; exact ⟨_, rfl⟩
    obtain ⟨Z, pg⟩ := pg
    have w0 : row G (first V c, 0) = e0 := by unfold row; dsimp only; rw [sec]; unfold ent; rw [Nat.mul_zero, List.drop_zero, List.append_assoc]; exact List.take_left' dl0
    have w1 : row G (first V c, 1) = e1 := by unfold row; dsimp only; rw [sec]; unfold ent; rw [Nat.mul_one, List.append_assoc, List.drop_left' dl0]; exact List.take_left' dl1
    have w2 : live (row G (first V c, 2)) = false := by
      have : row G (first V c, 2) = (List.replicate 448 (0 : UInt8)).take 32 := by unfold row; dsimp only; rw [sec]; unfold ent; rw [show 32 * 2 = 64 from rfl, List.drop_left' dl]
      rw [this]; decide +kernel
    have l0 : live e0 = true := by unfold live; rw [t0.2]; decide
    have l1 : live e1 = true := by unfold live; rw [t1.2]; decide
    have n0 : counts e0 = false := by unfold counts; rw [t0.1]; simp [dots]
    have n1 : counts e1 = false := by unfold counts; rw [t1.1]; simp [dots]
    unfold ends; rw [pg, List.map_cons, List.map_cons, List.map_cons, w0, w1, List.takeWhile_cons, if_pos l0, List.takeWhile_cons, if_pos l1, List.takeWhile_cons, if_neg (by simp [w2])]
    simp [n0, n1]
  have al := all_rows _ _ _ r
  have K : Kin G V [c] [c] [c] := by simpa using Kin.cons (files := []) r al (by rw [none']; rfl) (by rw [none']; exact .nil) .nil
  refine ⟨k0, k1, c1, c2, ⟨[[]], [c], [c], by simp [own, dd], ?_, by simp⟩, fun D' Kp => ⟨?_, fun b q => ?_⟩⟩
  · unfold subs; rw [List.filter_cons_of_pos (by simpa using dd)]; simpa [k4] using K
  · unfold what; rw [if_pos dd]; rfl
  · unfold what; rw [if_pos dd, k4, look_same _ K Kp, look_cons al, none']; rfl
end
section
variable {n : Nat} {D : Disk} {V : Vol} {d : Path} {t : Nat} {mine l : List Nat} {a : Name}
/-- **A new name in the directory in view** -/
theorem Here.make (H : Here n D V d t mine l) (f : fineB a = true) (free : those a ((ends D V mine).filter counts) = []) {mark : UInt8} (hm : mark &&& 8 = 0) {size k : Nat} (hz : size < 2 ^ 32) {data : Nat → List UInt8} {N : Option Node}
    (P : ∀ cs : List Nat, cs.length = k → cs.Nodup → (∀ c ∈ cs, ok V c) → Prepared D V a (fresh a mark (cs.headD 0) size) cs (data (cs.headD 0)) N ∧ (data (cs.headD 0)).length ≤ cs.length * V.per * 512)
    {gs : List Writes} (h : Files.make D V mine a mark size k data = .ok gs) : Safe n D V gs (put (Files.tree D) (d ++ [a]) N) := by
  have fr : ∀ j, ∀ c ∈ spare D V j, ok V c ∧ c ∉ l := fun j c m => ⟨spare_ok m, fun q => (H.busy c q).2 (spare_free m)⟩
  have ln : ∀ j, ¬ (spare D V j).length < j → (spare D V j).length = j := fun j q => by
    have : (spare D V j).length ≤ j := by unfold spare; exact List.length_take_le _ _
    omega
  have sg := spare_single D V
  unfold Files.make at h; dsimp only at h
  cases hr : room a (slots D V mine) with
  | some x =>
    simp only [hr, Option.isNone_some, Bool.false_eq_true, if_false] at h; split at h
    · cases h
    · rename_i q; have q := ln _ q
      have hc : (spare D V k).headD 0 < 2 ^ 32 := by have := headD_lt H.top fun c m => (fr k c m).1; omega
      exact H.enter (fine_dots f) free (P _ q (sg k) fun c m => (fr k c m).1).1 (fresh_len (fine_len f) _ _ _) (fresh_counts f hm _ _ hc hz).1 (sg k) (fr k) (by rw [hr]; rfl) h
  | none =>
    simp only [hr, Option.isNone_none, if_true] at h; split at h
    · cases h
    · rename_i q; have q := ln _ q; have sk := sg (k + 1); have fk := fr (k + 1)
      generalize spare D V (k + 1) = new at *
      cases new with
      | nil => simp at q
      | cons g cs =>
        simp only [List.drop_succ_cons, List.drop_zero] at h
        have fc := fun c m => (fk c (List.mem_cons_of_mem g m))
        obtain ⟨p1, p2⟩ := P cs (by simpa using q) (List.nodup_cons.1 sk).2 fun c m => (fc c m).1
        exact H.stretch (fine_dots f) free p1 (fresh_len (fine_len f) _ _ _) p2 sk fk hr h
end
end Files
