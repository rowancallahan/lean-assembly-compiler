-- SPDX-License-Identifier: GPL-2.0-only
import NanoMake
/-! # nano = Lean, 11: append into the last cluster -/
namespace Files
open Fat (At le Vol ok first cluster isDir)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol} {data : List UInt8}
theorem need_nat (W : View x n D V) (per : V.per ≤ 128) {z : UInt64} (hz : z.toNat < 2 ^ 40) : (Change.need z (Change.g x 4)).toNat = clusters V z.toNat := by
  have g4 : (Change.g x 4).toNat = V.per := W.per; have pos := W.fits.per
  have m : (Change.g x 4 * 512).toNat = V.per * 512 := by rw [UInt64.toNat_mul, g4]; simp only [UInt64.reduceToNat]; omega
  unfold Change.need clusters
  rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, m]; simp only [UInt64.reduceToNat]; omega), UInt64.toNat_add, m]
  congr 1; simp only [UInt64.reduceToNat]; omega
theorem last_of (W : View x n D V) (k : Nat) : ∀ (l : List Nat) (c : UInt64), l ≠ [] → l.length ≤ k + 1 → Chained D V c.toNat l → l.getLast? = some (Change.end' k x (Change.tAB x) c).toNat := by
  have tp := W.top
  induction k with
  | zero =>
    intro l c ne h ch; cases l with
    | nil => exact absurd rfl ne
    | cons d l => obtain ⟨rfl, _, _⟩ := ch; have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
                  subst this; rfl
  | succ k ih =>
    intro l c ne h ch; unfold Change.end'; cases l with
    | nil => exact absurd rfl ne
    | cons d l =>
      obtain ⟨rfl, o, r⟩ := ch; rw [← W.nx o.2] at r; cases l with
      | nil => rw [if_neg (by rw [Fat.lt']; have : 0x0FFFFFF8 ≤ _ := r; simp only [UInt64.reduceToNat]; omega)]; rfl
      | cons e l =>
        have o' := chained_ok r e (by simp); have re := r.1
        rw [if_pos (by rw [Fat.lt', ← re]; have := o'.2; simp only [UInt64.reduceToNat]; omega), List.getLast?_cons_cons]; exact ih _ _ (by simp) (by simpa using h) r
theorem piece_drop (full : List UInt8) (k i : Nat) : piece (full.drop (512 * k)) i = piece full (k + i) := by unfold piece; rw [List.drop_drop, Nat.mul_add]
/-- the sectors behind the old end; `j` the last cluster of the old file, number `q - 1` of them -/
theorem tail_says (hV : Fat.vol (D 0) = some V) (W : View x n D V) (per : V.per ≤ 128) {old : List Nat} (sz : nr x 22 ≤ old.length * V.per * 512) {j c : Nat} (hj : old[j]? = some c) (hc : ok V c) (lo : j * V.per ≤ nr x 22 / 512) (hi : (nr x 22 + nr x 2 + 511) / 512 ≤ (j + 1) * V.per) (jl : j < 65536) (use : Fat.after D V c ≠ 0) (k : Nat) :
    ∀ (i : Nat) (s t : UInt64) (o : List UInt8), nr x 22 / 512 ≤ i → i ≤ (nr x 22 + nr x 2 + 511) / 512 → (nr x 22 + nr x 2 + 511) / 512 ≤ i + k → s.toNat = first V c + (i - j * V.per) → t.toNat = 512 * i →
      Says D data o (Change.tail k x s t o) (wr ((List.range' i ((nr x 22 + nr x 2 + 511) / 512 - i)).map fun i => (first V c + (i - j * V.per), piece (joined x D V old data) i))) := by
  have g22 : (Change.g x 22).toNat = nr x 22 := rfl; have g2 : (Change.g x 2).toNat = nr x 2 := rfl
  have l22 := nr_lt x 22; have l2 := nr_lt x 2; have hD := W.fits.full; have en := W.fits.end' c hc; have n32 := W.n32
  have total : (Change.g x 22 + Change.g x 2).toNat = nr x 22 + nr x 2 := by rw [UInt64.toNat_add, g22, g2]; omega
  rw [Nat.succ_mul j] at hi
  have jp : j * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
  induction k with
  | zero => intro i s t o _ a b _ _; rw [show (nr x 22 + nr x 2 + 511) / 512 - i = 0 by omega]; exact .refl _
  | succ k ih =>
    intro i s t o a0 a b hs ht; unfold Change.tail
    by_cases q : 512 * i < nr x 22 + nr x 2
    · rw [if_pos (by rw [Fat.lt', total, ht]; exact q), show (nr x 22 + nr x 2 + 511) / 512 - i = ((nr x 22 + nr x 2 + 511) / 512 - (i + 1)) + 1 by omega, List.range'_succ, List.map_cons]
      have next := fun o => ih (i + 1) (s + 1) (t + 512) o (by omega) (by omega) (by omega) (by rw [UInt64.toNat_add, hs]; simp only [UInt64.reduceToNat]; omega) (by rw [UInt64.toNat_add, ht]; simp only [UInt64.reduceToNat]; omega)
      by_cases r : 512 * i < nr x 22
      · rw [if_pos (by rw [Fat.lt', ht]; exact r)]
        have cn : (Change.g x 22 - t).toNat = nr x 22 - 512 * i := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, g22]; omega), g22, ht]
        have eq : piece (joined x D V old data) i = cutTo 512 ((D (first V c + (i - j * V.per))).take (nr x 22 - 512 * i) ++ data) := by
          refine same_bytes (piece_len _ _) (cutTo_len _ _) fun r hr => ?_
          rw [piece_get _ _ _ hr, cutTo_get _ _ _ hr, get_app, List.length_take, hD]
          by_cases z : 512 * i + r < nr x 22
          · have := joined_get hD sz data hj (i := i - j * V.per) (by omega) hr (by omega)
            rw [show j * V.per + (i - j * V.per) = i by omega] at this
            rw [this, if_pos (by omega), get_take, if_pos (by omega)]
          · rw [joined_new hD sz data (by omega), if_neg (by omega)]; congr 1; omega
        refine Says.trans (os := [.write (first V c + (i - j * V.per)) (piece (joined x D V old data) i)]) ?_ (next _)
        rw [eq, w4_num, w4_num, w4_num, w4_num, cn, hs, List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_assoc (num 4 _), ← List.append_assoc (num 4 _ ++ num 4 _)]
        exact ⟨_, rfl, tells_both (by omega) (by omega) (by omega) ⟨V, c, hV, hc, use, by omega, by omega⟩ (.inl rfl), by simp [num_len]⟩
      · rw [if_neg (by rw [Fat.lt', ht]; exact r)]
        have s1 : (t - Change.g x 22).toNat = 512 * i - nr x 22 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, g22]; omega), g22, ht]
        have eq : piece (joined x D V old data) i = cutTo 512 (data.drop (512 * i - nr x 22)) := by
          refine same_bytes (piece_len _ _) (cutTo_len _ _) fun r hr => ?_
          rw [piece_get _ _ _ hr, cutTo_get _ _ _ hr, get_drop, joined_new hD sz data (by omega)]; congr 1; omega
        refine Says.trans (os := [.write (first V c + (i - j * V.per)) (piece (joined x D V old data) i)]) ?_ (next _)
        rw [rcd_num, eq, s1, hs]; exact ⟨_, rfl, tells_text (by omega) (by omega), by simp [num_len]⟩
    · rw [if_neg (by rw [Fat.lt', total, ht]; exact q), show (nr x 22 + nr x 2 + 511) / 512 - i = 0 by omega]; exact .refl _
attribute [local irreducible] Change.cut Change.zeros Change.old Change.table Change.count Change.known Change.nums Change.rcd Change.tAB Change.ans Change.w4 Change.take Change.text Change.sect Change.empty Change.ebytes Change.end' Change.tail Change.need
/-- **append, and the new bytes fit into the last cluster** -/
theorem fits_says (hV : Fat.vol (D 0) = some V) (W : View x n D V) (F : Four x D V) (per : V.per ≤ 128) (a0 : Change.ans x ≠ 0) (h16 : nr x 20 < 16) (z2 : nr x 2 = data.length)
    {s : Slot} (hs : (s.sector, s.at') = (nr x 19, nr x 20)) (he : s.e = row D (nr x 19, nr x 20)) (h21 : nr x 21 = cluster s.e) (h22 : nr x 22 = le s.e 28 4)
    {old : List Nat} (ch : old ≠ [] → Chained D V (nr x 21) old) (once : old.Nodup) (busy : ∀ c ∈ old, Fat.after D V c ≠ 0) (len : old.length = clusters V (nr x 22)) (same : clusters V (nr x 22 + nr x 2) = old.length) (small : nr x 22 + nr x 2 < 2 ^ 32) :
    Tell D data (Change.fits x (Change.tAB x) (Change.zeros 65536 (Change.g x 9) (Change.nums 64 x 0 bnew)))
      (.ok [if data = [] then [] else (List.range' (first V (old.getLastD 0) + (nr x 22 / 512 - (old.length - 1) * V.per)) (((joined x D V old data).length + 511) / 512 - nr x 22 / 512)).zip (sectors ((joined x D V old data).drop (512 * (nr x 22 / 512))) (((joined x D V old data).length + 511) / 512 - nr x 22 / 512)),
        [(s.sector, patch (D s.sector) (32 * s.at') (points s.e (cluster s.e) (joined x D V old data).length))]]) := by
  have hD := W.fits.full; have pos := W.fits.per; have tp := W.top
  have g22 : (Change.g x 22).toNat = nr x 22 := rfl; have g2 : (Change.g x 2).toNat = nr x 2 := rfl; have g21 : (Change.g x 21).toNat = nr x 21 := rfl
  have g4 : (Change.g x 4).toNat = V.per := W.per
  have g8 : (Change.g x 8).toNat = V.data := W.data
  have sz : nr x 22 ≤ old.length * V.per * 512 := by rw [len]; exact clusters_enough pos _
  have total : (Change.g x 22 + Change.g x 2).toNat = nr x 22 + nr x 2 := by rw [UInt64.toNat_add, g22, g2]; omega
  have jl : (joined x D V old data).length = nr x 22 + nr x 2 := by
    unfold joined; rw [List.length_append, List.length_take, flat_two, flat_len hD, flat_range, z2]; omega
  have E := old_entry W F h16 (Took.zero W) (Change.g x 21) (Change.g x 22 + Change.g x 2)
  rw [total, ← jl, g21, h21, ← he] at E
  unfold Change.fits; dsimp only
  generalize Change.ebytes 32 x 0 _ 0 _ _ _ = c at E ⊢
  have h1 : s.sector = nr x 19 := congrArg Prod.fst hs; have h2 : s.at' = nr x 20 := congrArg Prod.snd hs
  have fin : ∀ {o : List UInt8} {g : List Order}, Says D data (Change.w4 [] 0) o g → Says D data (Change.w4 [] 0) (Change.rcd (Change.sect 512 x (Change.ans x) 0 (32 * Change.g x 20) 999 c (Change.rcd o 2 (Change.g x 19) 0)) 4 0 0) (g ++ (wr [(s.sector, patch (D s.sector) (32 * s.at') (points s.e (cluster s.e) (joined x D V old data).length))] ++ [.flush])) := fun {o g} h => by
    have se := entry_sector W F a0 h16 E (Change.rcd o 2 (Change.g x 19) 0)
    rw [se.2, h1, h2]; exact h.trans ((Says.sector (nr_lt x 19) se.1).trans (.flush _))
  refine ⟨_, rfl, ?_⟩
  rw [orders_cons, orders_cons, show orders [] = [] from rfl, List.append_nil, if_neg (by simp : ¬ [(s.sector, _)] = ([] : Writes))]
  refine fin ?_
  by_cases em : data = []
  · rw [if_pos em, if_pos rfl, if_pos (by rw [beq_iff_eq, u64_nat, g2, z2, em]; rfl)]; exact .refl _
  have d0 : 0 < nr x 2 := by rw [z2]; exact List.length_pos_iff.2 em
  have enough := clusters_enough pos (nr x 22 + nr x 2); rw [same] at enough
  have ne : old ≠ [] := by rintro rfl; rw [List.length_nil, Nat.zero_mul, Nat.zero_mul] at enough; omega
  have ol := List.length_pos_iff.2 ne
  have okl := chained_ok (ch ne)
  have ol2 := Fat.below 65536 old once fun a m => by have := (okl a m).2; omega
  have ls := last_of W 65536 old (Change.g x 21) ne (by omega) (ch ne)
  have hj : old[old.length - 1]? = some (Change.end' 65536 x (Change.tAB x) (Change.g x 21)).toNat := by rw [← List.getLast?_eq_getElem?]; exact ls
  have oc := okl _ (List.mem_of_getElem? hj)
  have ld : old.getLastD 0 = (Change.end' 65536 x (Change.tAB x) (Change.g x 21)).toNat := by rw [List.getLastD_eq_getLast?, ls]; rfl
  have lo : (old.length - 1) * V.per ≤ nr x 22 / 512 := by
    have : (old.length - 1) * (V.per * 512) ≤ nr x 22 := by
      have a := Nat.div_mul_le_self (nr x 22 + V.per * 512 - 1) (V.per * 512); unfold clusters at len; rw [← len] at a
      have : (old.length - 1) * (V.per * 512) + V.per * 512 = old.length * (V.per * 512) := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    rw [← Nat.mul_assoc] at this; omega
  have hi : (nr x 22 + nr x 2 + 511) / 512 ≤ (old.length - 1 + 1) * V.per := by rw [show old.length - 1 + 1 = old.length by omega]; omega
  have nd : (Change.need (Change.g x 22) (Change.g x 4)).toNat = old.length := by rw [need_nat W per (by rw [g22]; omega), g22, len]
  generalize Change.end' 65536 x (Change.tAB x) (Change.g x 21) = c' at hj oc ld ⊢
  have en := W.fits.end' _ oc; have n32 := W.n32
  have cp : (c'.toNat - 2) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by have := oc.2; omega) per
  have jp : (old.length - 1) * V.per ≤ 65536 * 128 := Nat.mul_le_mul (by omega) per
  have tt : (Change.g x 22 / 512 * 512).toNat = 512 * (nr x 22 / 512) := by rw [UInt64.toNat_mul, UInt64.toNat_div, g22]; simp only [UInt64.reduceToNat]; omega
  have st : (Change.g x 8 + (c' - 2) * Change.g x 4 + (Change.g x 22 / 512 * 512 - (Change.need (Change.g x 22) (Change.g x 4) - 1) * (Change.g x 4 * 512)) / 512).toNat = first V c'.toNat + (nr x 22 / 512 - (old.length - 1) * V.per) := by
    have c2 : (c' - 2).toNat = c'.toNat - 2 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact oc.1)]; rfl
    have n1 : (Change.need (Change.g x 22) (Change.g x 4) - 1).toNat = old.length - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, nd]; exact ol), nd]; rfl
    have m : (Change.g x 4 * 512).toNat = V.per * 512 := by rw [UInt64.toNat_mul, g4]; simp only [UInt64.reduceToNat]; omega
    have m2 : ((Change.need (Change.g x 22) (Change.g x 4) - 1) * (Change.g x 4 * 512)).toNat = (old.length - 1) * V.per * 512 := by rw [UInt64.toNat_mul, n1, m, ← Nat.mul_assoc]; omega
    have m3 : (Change.g x 22 / 512 * 512 - (Change.need (Change.g x 22) (Change.g x 4) - 1) * (Change.g x 4 * 512)).toNat = 512 * (nr x 22 / 512) - (old.length - 1) * V.per * 512 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, m2, tt]; omega), tt, m2]
    unfold first at en ⊢; rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, m3, c2, g4, g8]; simp only [UInt64.reduceToNat]; omega
  have TS := tail_says (data := data) hV W per sz hj oc lo hi (by omega) (busy _ (List.mem_of_getElem? hj)) 128 (nr x 22 / 512) _ (Change.g x 22 / 512 * 512) (Change.w4 [] 0) (Nat.le_refl _) (by omega) (by
    rw [show old.length - 1 + 1 = old.length by omega] at hi
    have : (old.length - 1) * V.per + V.per = old.length * V.per := by rw [← Nat.succ_mul]; congr 1; omega
    omega) st tt
  have z0 : ¬ (Change.g x 2 == 0) = true := by rw [beq_iff_eq, u64_nat, g2]; simp only [UInt64.reduceToNat]; omega
  rw [if_neg em, if_neg z0, jl, ld]
  have zip : (List.range' (first V c'.toNat + (nr x 22 / 512 - (old.length - 1) * V.per)) ((nr x 22 + nr x 2 + 511) / 512 - nr x 22 / 512)).zip (sectors ((joined x D V old data).drop (512 * (nr x 22 / 512))) ((nr x 22 + nr x 2 + 511) / 512 - nr x 22 / 512)) =
      (List.range' (nr x 22 / 512) ((nr x 22 + nr x 2 + 511) / 512 - nr x 22 / 512)).map fun i => (first V c'.toNat + (i - (old.length - 1) * V.per), piece (joined x D V old data) i) := by
    rw [sectors_map]; apply List.ext_getElem (by simp); intro i a1 a2; simp only [List.getElem_zip, List.getElem_range', List.getElem_map, List.getElem_range, piece_drop, Prod.mk.injEq]; exact ⟨by omega, by congr 1; omega⟩
  rw [zip, if_neg fun h => by have := congrArg List.length h; simp only [List.length_map, List.length_range', List.length_nil] at this; omega]
  exact TS.trans (.flush _)
end Files
