-- SPDX-License-Identifier: GPL-2.0-only
import Start
/-! # The start, second part: every device is looked at, and the volumes are written down for `path` -/
namespace Base
open Volumes (Volume)
/-- the same entries, while only these cells and places changed -/
theorem Scanned.move {O S devs w0 k k' w c w' c'} (h : Scanned O S devs w0 k w c) (e : upTo O devs k' = upTo O devs k) (hw : ∀ i, INFO + 26 ≤ i → i < SEC ∨ SEC + 65536 ≤ i → w' i = w i) (hc : ∀ i, i ∉ [0, 1, 2, 4, 25, 43, 44] → c' i = c i) : Scanned O S devs w0 k' w' c' := by
  have sl : ∀ a n, INFO + 26 ≤ a → a + n ≤ SEC ∨ SEC + 65536 ≤ a → slice w' a n = slice w a n := fun a n h1 h2 => slice_congr fun i i1 i2 => hw i (by omega) (by omega)
  refine ⟨by rw [hc 5 (by decide)]; exact h.cols, by rw [hc 6 (by decide)]; exact h.rows, by rw [hc 7 (by decide)]; exact h.long, by rw [hc 9 (by decide)]; exact h.cmd, by rw [e, hc 31 (by decide)]; exact h.heads, by rw [hc 33 (by decide)]; exact h.w1, by rw [hc 34 (by decide)]; exact h.h1,
    by rw [hc 36 (by decide)]; exact h.red, by rw [hc 37 (by decide)]; exact h.dark, by rw [e, hc 39 (by decide)]; exact h.vols, by rw [hc 42 (by decide)]; exact h.many, fun i i1 i2 i3 => (hw i i1 (by simp only [HED, SEC] at *; omega)).trans (h.same i i1 i2 i3), ?_, ?_, ?_, ?_⟩
  · rw [sl _ _ (by simp only [INFO, ST]; omega) (.inr (by simp only [SEC, ST]; omega))]; exact h.state
  · rw [e, sl _ _ (by simp only [INFO, HED]; omega) (.inl (by simp only [SEC, HED]; omega))]; exact h.head
  · rw [e]; intro j hj; rw [sl _ _ (by simp only [INFO, MAP]; omega) (.inl (by simp only [SEC, MAP]; omega))]; exact h.map j hj
  · rw [e]; intro i i1 i2; rw [hw i (by simp only [INFO, MAP] at *; omega) (.inl (by simp only [SEC, MAP] at *; omega))]; exact h.free i i1 i2
theorem upTo_succ (O : Outside) (devs : List Device) (k : Nat) (h : k < devs.length) : upTo O devs (k + 1) = upTo O devs k ++ (volumeOf O k devs[k]).toList := by
  unfold upTo
  have e : devs.zipIdx[k]? = some (devs[k], k) := by simp [List.getElem?_zipIdx, List.getElem?_eq_getElem h]
  rw [List.take_succ, e, List.filterMap_append]; cases hv : volumeOf O k devs[k] <;> simp [hv]
/-- a new entry is written down: `a`, `b` the two pieces of what `path` gets to know, and where the volume is, if it can be read -/
theorem entry_ok {O S devs w0 k w c} (h : Scanned O S devs w0 k w c) (hk : k < devs.length) (e : Volume × UInt64 × UInt64) (hv : volumeOf O k devs[k] = some e) (w' : Mem) (c' : Cells) (hc : ∀ i, i ∉ [0, 1, 2, 4, 25, 43, 44, 31, 39] → c' i = c i)
    (h39 : (c' 39).toNat = min 255 ((upTo O devs k).length + 1)) (h31 : (c' 31).toNat = 1 + 15 * min 254 ((upTo O devs k).length + 1))
    (hw : ∀ i, INFO + 26 ≤ i → i < HED ∨ SEC + 65536 ≤ i → w' i = w i) (h0 : slice w' HED 1 = [(min 255 ((upTo O devs k).length + 1)).toUInt8])
    (old : ∀ i, HED + 1 ≤ i ∧ i < HED + (1 + 15 * min 254 (upTo O devs k).length) ∨ MAP ≤ i ∧ i < MAP + 16 * min 254 (upTo O devs k).length ∨ MAP + 16 * min 254 ((upTo O devs k).length + 1) ≤ i ∧ i < MAP + 4064 → w' i = w i)
    (new : (upTo O devs k).length < 254 → slice w' (HED + (1 + 15 * (upTo O devs k).length)) 15 = Path.info e.1 ∧ slice w' (MAP + 16 * (upTo O devs k).length) 16 = word e.2.1 ++ word e.2.2) : Scanned O S devs w0 (k + 1) w' c' := by
  have eq : upTo O devs (k + 1) = upTo O devs k ++ [e] := by rw [upTo_succ _ _ _ hk, hv]; rfl
  have ll : (upTo O devs (k + 1)).length = (upTo O devs k).length + 1 := by rw [eq]; simp
  have H := h.head; have F := h.free; have MP := h.map
  refine ⟨by rw [hc 5 (by decide)]; exact h.cols, by rw [hc 6 (by decide)]; exact h.rows, by rw [hc 7 (by decide)]; exact h.long, by rw [hc 9 (by decide)]; exact h.cmd, by rw [ll]; exact h31, by rw [hc 33 (by decide)]; exact h.w1, by rw [hc 34 (by decide)]; exact h.h1,
    by rw [hc 36 (by decide)]; exact h.red, by rw [hc 37 (by decide)]; exact h.dark, by rw [ll]; exact h39, by rw [hc 42 (by decide)]; exact h.many, fun i i1 i2 i3 => (hw i i1 i2).trans (h.same i i1 i2 i3), ?_, ?_, ?_, ?_⟩
  · rw [slice_congr (w := w) fun i i1 _ => hw i (by simp only [INFO, ST] at *; omega) (.inr (by simp only [SEC, ST] at *; omega))]; exact h.state
  all_goals rw [ll]
  all_goals try rw [eq]
  all_goals generalize upTo O devs k = E at *
  · rw [slice_append] at H
    have H2 := (List.append_inj (s₁ := slice w HED 1) (s₂ := [(min 255 E.length).toUInt8]) H (by rw [slice_len]; rfl)).2
    have o1 : slice w' (HED + 1) (15 * min 254 E.length) = (E.take 254).flatMap fun e => Path.info e.1 := by rw [slice_congr (w := w) fun i i1 i2 => old i (.inl (by omega))]; exact H2
    rw [slice_append, h0]
    by_cases q : E.length < 254
    · rw [show 15 * min 254 (E.length + 1) = 15 * min 254 E.length + 15 by omega, slice_append, o1, show HED + 1 + 15 * min 254 E.length = HED + (1 + 15 * E.length) by omega, (new q).1, List.take_of_length_le (l := E) (by omega), List.take_of_length_le (by simp; omega), List.flatMap_append]; simp
    · rw [show min 254 (E.length + 1) = min 254 E.length by omega, o1, List.take_append_of_le_length (by omega)]; rfl
  · intro j hj
    by_cases q : j < E.length
    · rw [slice_congr (w := w) fun i i1 i2 => old i (.inr (.inl (by omega))), List.getD_eq_getElem?_getD, List.getElem?_append_left q, ← List.getD_eq_getElem?_getD]; exact MP j (by omega)
    · have : j = E.length := by omega
      subst this; rw [(new (by omega)).2, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · intro i i1 i2; rw [old i (.inr (.inr ⟨i1, i2⟩))]; exact F i (by omega) i2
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
/-- what `path` gets to know of a volume that can be read -/
theorem info_words (z a : UInt64) (b : List UInt8) (hb : b.length = 512) (hz : z.toNat ≤ 65536) (ha : a.toNat < 2 ^ 32) (l : UInt64) (hl : l = (b.getD 32 0).toUInt64 + (b.getD 33 0).toUInt64 * 256 + (b.getD 34 0).toUInt64 * 65536 + (b.getD 35 0).toUInt64 * 16777216) (sec : Nat → List UInt8) (hs : sec 0 = b) :
    word (1 + z * 256 + a % 16777216 * 1099511627776) ++ (word (a / 16777216 + (b.getD 11 0).toUInt64 * 256 + (b.getD 12 0).toUInt64 * 65536 + l * 16777216)).take 7 = Path.info ⟨sec, true, z.toNat, a.toNat⟩ := by
  have n1 : (1 + z * 256 + a % 16777216 * 1099511627776).toNat = 1 + z.toNat * 256 + a.toNat % 16777216 * 1099511627776 := by simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_mod, UInt64.reduceToNat]; omega
  have b11 := (b.getD 11 0).toNat_lt; have b12 := (b.getD 12 0).toNat_lt; have b32 := (b.getD 32 0).toNat_lt; have b33 := (b.getD 33 0).toNat_lt; have b34 := (b.getD 34 0).toNat_lt; have b35 := (b.getD 35 0).toNat_lt
  have n2 : (a / 16777216 + (b.getD 11 0).toUInt64 * 256 + (b.getD 12 0).toUInt64 * 65536 + l * 16777216).toNat = a.toNat / 16777216 + (b.getD 11 0).toNat * 256 + (b.getD 12 0).toNat * 65536 + ((b.getD 32 0).toNat + (b.getD 33 0).toNat * 256 + (b.getD 34 0).toNat * 65536 + (b.getD 35 0).toNat * 16777216) * 16777216 := by
    rw [hl]; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
  have pick : ∀ i, i < 512 → b[i]? = some (b.getD i 0) := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have t1 : (b.drop 11).take 2 = [b.getD 11 0, b.getD 12 0] := by
    apply List.ext_getElem?; intro i
    rcases (by omega : i = 0 ∨ i = 1 ∨ 2 ≤ i) with rfl | rfl | h
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, pick _ (by omega)]; rfl
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, pick _ (by omega)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  have t2 : (b.drop 32).take 4 = [b.getD 32 0, b.getD 33 0, b.getD 34 0, b.getD 35 0] := by
    apply List.ext_getElem?; intro i
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i) with rfl | rfl | rfl | rfl | h
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, pick _ (by omega)]; rfl
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, pick _ (by omega)]; rfl
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, pick _ (by omega)]; rfl
    · rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, pick _ (by omega)]; rfl
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  rw [word_bytes _ _ n1, word_bytes _ _ n2]
  unfold Path.info Path.four; dsimp only; rw [hs, t1, t2]
  have u : ∀ (m : Nat) (c : UInt8), m % 256 = c.toNat → m.toUInt8 = c := fun m c h => UInt8.toNat_inj.1 (by simp [Nat.toUInt8]; exact h)
  have uu : ∀ (m k : Nat), m % 256 = k % 256 → m.toUInt8 = k.toUInt8 := fun m k h => UInt8.toNat_inj.1 (by simp [Nat.toUInt8]; exact h)
  generalize z.toNat = Z at *; generalize a.toNat = A at *
  simp only [if_true, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append]
  rw [u _ 1 (by show _ = 1; omega)]
  congr 1; congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact uu _ _ (by omega)
  congr 1
  · exact u _ _ (by omega)
  congr 1
  · exact u _ _ (by omega)
  congr 1
  · exact u _ _ (by omega)
  congr 1
  · exact u _ _ (by omega)
  congr 1
  · exact u _ _ (by omega)
  congr 1
  exact u _ _ (by omega)
theorem like_eq (c : Cells) (v : List UInt8) : (Drive.like (seen c v) == 0) = !likeFat v := by
  have r : ∀ (p : UInt64) (i : Nat) (k : UInt8), p.toNat = 384 + i → (rd (seen c v) p == k.toUInt64) = decide (v.getD i 0 = k) := fun p i k h => by rw [rd_view c v p i h, Path.same8]
  unfold Drive.like likeFat; dsimp only
  rw [show (0x55 : UInt64) = (0x55 : UInt8).toUInt64 from rfl, show (0xAA : UInt64) = (0xAA : UInt8).toUInt64 from rfl, show (2 : UInt64) = (2 : UInt8).toUInt64 from rfl, show (4 : UInt64) = (4 : UInt8).toUInt64 from rfl, show (8 : UInt64) = (8 : UInt8).toUInt64 from rfl, show (16 : UInt64) = (16 : UInt8).toUInt64 from rfl, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl]
  rw [r 894 510 _ rfl, r 895 511 _ rfl, r 395 11 _ rfl, r 396 12 _ rfl, r 396 12 _ rfl, r 396 12 _ rfl, r 396 12 _ rfl, r 401 17 _ rfl, r 402 18 _ rfl, r 406 22 _ rfl, r 407 23 _ rfl, bne, r 400 16 _ rfl]
  generalize v.getD 510 0 = a; generalize v.getD 511 0 = b; generalize v.getD 11 0 = d; generalize v.getD 12 0 = e; generalize v.getD 16 0 = f; generalize v.getD 17 0 = g; generalize v.getD 18 0 = h; generalize v.getD 22 0 = i; generalize v.getD 23 0 = j
  have m : (decide (e = 2) || decide (e = 4) || decide (e = 8) || decide (e = 16)) = decide (e ∈ [2, 4, 8, 16]) := by simp [Bool.or_assoc]
  rw [m]
  split
  · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at q
    rw [decide_eq_true (by obtain ⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩ := q; exact ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩)]; rfl
  · rename_i q; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at q
    rw [decide_eq_false (by rintro ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩; exact q ⟨⟨⟨⟨⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩, q6⟩, q7⟩, q8⟩, q9⟩)]; rfl
/-- the entry of a volume is written, and the next device is looked at -/
theorem volume_ok {O S devs w0 k n s c v out} (R : Ours O) (hk : k < devs.length) (hk4 : devs.length ≤ 4000) (Sc : Scanned O S devs w0 k s.mem c) (hr : Goes O n out s c v) (h4 : c 4 = 3) (h25 : c 25 = UInt64.ofNat k) (h43 : (c 43).toNat = devs[k].bytes) (h44 : (c 44).toNat = count devs[k].last)
    (hl : (devs[k].sector 0).length = 512) (there : devs[k].there = true) (h2 : if 512 ≤ devs[k].bytes ∧ devs[k].bytes ≤ 65536 ∧ (O.fetch k 0 devs[k].bytes).isSome then c 2 = 0 ∧ v = devs[k].sector 0 else c 2 ≠ 0) :
    ∃ m ≤ n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Scanned O S devs w0 (k + 1) s2.mem c2 ∧ Comes O m s2 (Drive.dev x (UInt64.ofNat (k + 1)) (c2 42) (c2 7) []) out := by
  obtain ⟨H, hr⟩ := hr
  rw [m_volume _ _ h4] at hr; unfold Drive.volume at hr; dsimp only at hr
  rw [like_eq, g_seen _ _ 25 (by decide), g_seen _ _ 39 (by decide), g_seen _ _ 44 (by decide), g_seen _ _ 31 (by decide), g_seen _ _ 2 (by decide), g_seen _ _ 42 (by decide), g_seen _ _ 7 (by decide), g_seen _ _ 43 (by decide)] at hr
  simp only [show UInt64.toNat 25 = 25 from rfl, show UInt64.toNat 39 = 39 from rfl, show UInt64.toNat 44 = 44 from rfl, show UInt64.toNat 31 = 31 from rfl, show UInt64.toNat 2 = 2 from rfl, show UInt64.toNat 42 = 42 from rfl, show UInt64.toNat 7 = 7 from rfl, show UInt64.toNat 43 = 43 from rfl, h25] at hr
  have k1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by simp
  rw [k1] at hr
  have ve : volumeOf O k devs[k] = if 512 ≤ devs[k].bytes ∧ devs[k].bytes ≤ 65536 ∧ (O.fetch k 0 devs[k].bytes).isSome then (if likeFat (devs[k].sector 0) then some (⟨devs[k].sector, true, devs[k].bytes, count devs[k].last⟩, UInt64.ofNat k, tablesEnd (devs[k].sector 0)) else none) else some (unread, 0, 0) := by
    unfold volumeOf; rw [if_neg (by rw [there]; decide)]
  split at hr
  · rename_i q
    -- it can be read, and is no volume
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at q
    split at h2
    · rename_i z; rw [if_pos z, ← h2.2, q.2] at ve
      have e : upTo O devs (k + 1) = upTo O devs k := by rw [upTo_succ _ _ _ hk, ve]; exact List.append_nil _
      exact ⟨n, Int.le_refl _, s, c, _, rfl, H, Sc.move e (fun _ _ _ => rfl) fun _ _ => rfl, hr⟩
    · exact absurd q.1 h2
  rename_i q
  have EN := entry_ok Sc hk
  have h39 := Sc.vols; have h31 := Sc.heads; have c42 : c 42 = c 42 := rfl
  have cEL_eq : ∀ x, Drive.cEL x = 0x1200000 := fun _ => rfl
  rw [hED_eq, mAP_eq, cEL_eq, ce_0, cp_b] at hr
  have Ln : (Drive.least (seen c v) (c 39 + 1) 255).toNat = min 255 ((upTo O devs k).length + 1) := by
    rw [least_nat, UInt64.toNat_add, h39, show UInt64.toNat 1 = 1 from rfl, show UInt64.toNat 255 = 255 from rfl]; omega
  generalize Drive.least (seen c v) (c 39 + 1) 255 = l at hr Ln
  have wl := word_len
  have lC : low (0x1200000 + 312) = CELLS + 312 := rfl
  have lH : low 0x1312000 = HED := rfl
  have l1 : low 1 = 1 := rfl
  have one : slice (write s.mem (CELLS + 312) (word l)) (CELLS + 312) 1 = [(min 255 ((upTo O devs k).length + 1)).toUInt8] := by
    have := slice_part s.mem (CELLS + 312) 0 1 (word l) (by rw [wl]; decide); rw [Nat.add_zero] at this; rw [this, word_bytes l _ Ln]; rfl
  generalize hE : upTo O devs k = E at *
  have A2 : effect O (s.mem, c) [.ce 39 l, .cp (0x1200000 + 312) 0x1312000 1] = (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8], set c 39 l) := by
    show effect O (write s.mem (CELLS + 312) (word l), set c 39 l) [.cp (0x1200000 + 312) 0x1312000 1] = _
    simp only [effect, Act.on, lC, lH, l1, one]
  have A3 : ∀ L, effect O (s.mem, c) (.ce 39 l :: .cp (0x1200000 + 312) 0x1312000 1 :: L) = effect O (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8], set c 39 l) L := fun L => by
    have : ∀ (a b : Act), effect O (s.mem, c) (a :: b :: L) = effect O (effect O (s.mem, c) [a, b]) L := fun a b => rfl
    rw [this, A2]
  have F3 : ∀ L, allFine O (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8], set c 39 l) L → allFine O (s.mem, c) (.ce 39 l :: .cp (0x1200000 + 312) 0x1312000 1 :: L) := fun L hL =>
    ⟨⟨by show UInt64.toNat 39 < 48; decide, trivial⟩, ⟨.inl (by rw [lH]; decide), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); decide⟩, by
      have := A2; rw [effect, effect, effect] at this; rw [this]; exact hL⟩
  have big : (253 < c 39) = (253 < (c 39).toNat) := by rw [lt64]; rfl
  split at hr
  · rename_i b
    rw [big, h39] at b
    rw [dev_app] at hr
    obtain ⟨H1, m, hm, g⟩ := run_more (d := s.drawn) R.short _ _ H (F3 [] trivial) hr
    rw [A3] at H1 g
    obtain ⟨e, he⟩ : ∃ e, volumeOf O k devs[k] = some e := by
      rw [ve]; split
      · rename_i z; rw [if_pos z] at h2
        have : likeFat (devs[k].sector 0) = true := by rw [h2.1, h2.2] at q; simpa using q
        rw [if_pos this]; exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
    have W : ∀ i, INFO + 26 ≤ i → i ≠ HED → write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8] i = s.mem i := fun i i1 i2 => by
      rw [write_off _ _ _ _ (by simp; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS, INFO] at *; omega)]
    have hd := slice_write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8]
    generalize write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8] = w2 at *
    refine ⟨m, by omega, ⟨w2, s.drawn⟩, set c 39 l, seen c v, rfl, H1, EN e he _ _ (fun i hi => set_other _ _ _ _ fun z => hi (by rw [z]; decide)) (by rw [set_same]; exact Ln) (by rw [set_other _ _ _ _ (by decide), h31]; omega)
      (fun i i1 i2 => W i i1 (by simp only [HED, SEC] at *; omega)) hd (fun i hi => W i (by simp only [INFO, HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega)) (fun z => by omega), g⟩
  rename_i b
  rw [big, h39] at b
  have m9 : min 254 E.length = E.length := by omega
  rw [m9] at h31
  have hn : (0x1312000 + c 31).toNat = HED + (1 + 15 * E.length) := by rw [UInt64.toNat_add, h31, show UInt64.toNat 0x1312000 = 19996672 by decide]; simp only [HED]; omega
  have hn8 : (0x1312000 + c 31 + 8).toNat = HED + (1 + 15 * E.length) + 8 := by rw [UInt64.toNat_add, hn, show UInt64.toNat 8 = 8 from rfl]; simp only [HED]; omega
  have lh : low (0x1312000 + c 31) = HED + (1 + 15 * E.length) := by rw [low_of _ (by rw [hn]; simp only [HED]; omega), hn]
  have lh8 : low (0x1312000 + c 31 + 8) = HED + (1 + 15 * E.length) + 8 := by rw [low_of _ (by rw [hn8]; simp only [HED]; omega), hn8]
  have h15 : (c 31 + 15).toNat = 1 + 15 * min 254 (E.length + 1) := by rw [UInt64.toNat_add, h31, show UInt64.toNat 15 = 15 from rfl]; omega
  rw [dev_app] at hr
  split at h2
  · rename_i z
    obtain ⟨c20, vs⟩ := h2
    rw [if_pos z] at ve
    have lk : likeFat v = true := by rw [c20] at q; simpa using q
    rw [if_pos (by rw [← vs]; exact lk)] at ve
    have r8 : ∀ (p : UInt64) (i : Nat), p.toNat = 384 + i → rd (seen c v) p = ((devs[k].sector 0).getD i 0).toUInt64 := fun p i h => by rw [rd_view c v p i h, vs]
    have L4 : ∀ (p : UInt64) (i : Nat), p.toNat = 384 + i → i < 1000 → Drive.l4 (seen c v) p = ((devs[k].sector 0).getD i 0).toUInt64 + ((devs[k].sector 0).getD (i + 1) 0).toUInt64 * 256 + ((devs[k].sector 0).getD (i + 2) 0).toUInt64 * 65536 + ((devs[k].sector 0).getD (i + 3) 0).toUInt64 * 16777216 := fun p i h hi => by
      unfold Drive.l4; rw [r8 p i h, r8 (p + 1) (i + 1) (by rw [UInt64.toNat_add, h, show UInt64.toNat 1 = 1 from rfl]; omega), r8 (p + 2) (i + 2) (by rw [UInt64.toNat_add, h, show UInt64.toNat 2 = 2 from rfl]; omega), r8 (p + 3) (i + 3) (by rw [UInt64.toNat_add, h, show UInt64.toNat 3 = 3 from rfl]; omega)]
    have IW := info_words (c 43) (c 44) (devs[k].sector 0) hl (by rw [h43]; exact z.2.1) (by rw [h44]; unfold count; split <;> omega) _ rfl devs[k].sector rfl
    rw [if_pos (show (c 2 == 0) = true by rw [c20]; rfl), r8 398 14 rfl, r8 399 15 rfl, r8 400 16 rfl, r8 395 11 rfl, r8 396 12 rfl, L4 420 36 rfl (by omega), L4 416 32 rfl (by omega), show ((devs[k].sector 0).getD 14 0).toUInt64 + ((devs[k].sector 0).getD 15 0).toUInt64 * 256 + ((devs[k].sector 0).getD 16 0).toUInt64 * (((devs[k].sector 0).getD 36 0).toUInt64 + ((devs[k].sector 0).getD (36 + 1) 0).toUInt64 * 256 + ((devs[k].sector 0).getD (36 + 2) 0).toUInt64 * 65536 + ((devs[k].sector 0).getD (36 + 3) 0).toUInt64 * 16777216) = tablesEnd (devs[k].sector 0) from rfl] at hr
    generalize 1 + c 43 * 256 + c 44 % 16777216 * 1099511627776 = W1 at hr IW
    generalize hW2 : c 44 / 16777216 + ((devs[k].sector 0).getD 11 0).toUInt64 * 256 + ((devs[k].sector 0).getD 12 0).toUInt64 * 65536 + (((devs[k].sector 0).getD 32 0).toUInt64 + ((devs[k].sector 0).getD (32 + 1) 0).toUInt64 * 256 + ((devs[k].sector 0).getD (32 + 2) 0).toUInt64 * 65536 + ((devs[k].sector 0).getD (32 + 3) 0).toUInt64 * 16777216) * 16777216 = W2 at hr IW
    rw [h43, h44] at IW
    generalize tablesEnd (devs[k].sector 0) = te at *
    rw [pk_b, pk_b, pk_b, pk_b, ce_b] at hr
    simp only [List.cons_append, nil_app'] at hr
    have h9 : (c 39).toNat = E.length := by omega
    have hm : (0x1314000 + 16 * c 39).toNat = MAP + 16 * E.length := by rw [UInt64.toNat_add, UInt64.toNat_mul, h9, show UInt64.toNat 0x1314000 = 20004864 by decide, show UInt64.toNat 16 = 16 from rfl]; simp only [MAP]; omega
    have hm8 : (0x1314000 + 16 * c 39 + 8).toNat = MAP + 16 * E.length + 8 := by rw [UInt64.toNat_add, hm, show UInt64.toNat 8 = 8 from rfl]; simp only [MAP]; omega
    have lm : low (0x1314000 + 16 * c 39) = MAP + 16 * E.length := by rw [low_of _ (by rw [hm]; simp only [MAP]; omega), hm]
    have lm8 : low (0x1314000 + 16 * c 39 + 8) = MAP + 16 * E.length + 8 := by rw [low_of _ (by rw [hm8]; simp only [MAP]; omega), hm8]
    have FF : allFine O (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8], set c 39 l) [.pk (0x1312000 + c 31) W1, .pk (0x1312000 + c 31 + 8) W2, .pk (0x1314000 + 16 * c 39) (UInt64.ofNat k), .pk (0x1314000 + 16 * c 39 + 8) te, .ce 31 (c 31 + 15)] :=
      ⟨⟨.inl (by rw [lh]; simp only [CELLS, HED]; omega), by show low _ + 8 ≤ _; rw [lh]; simp only [HED, size] at *; omega⟩, ⟨.inl (by rw [lh8]; simp only [CELLS, HED]; omega), by show low _ + 8 ≤ _; rw [lh8]; simp only [HED, size] at *; omega⟩, ⟨.inl (by rw [lm]; simp only [CELLS, MAP]; omega), by show low _ + 8 ≤ _; rw [lm]; simp only [MAP, size] at *; omega⟩, ⟨.inl (by rw [lm8]; simp only [CELLS, MAP]; omega), by show low _ + 8 ≤ _; rw [lm8]; simp only [MAP, size] at *; omega⟩, ⟨by show UInt64.toNat 31 < 48; decide, trivial⟩, trivial⟩
    obtain ⟨H1, m, hm', g⟩ := run_more (d := s.drawn) R.short _ _ H (F3 _ FF) hr
    generalize hw1 : write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8] = w1 at *
    have hd : slice w1 HED 1 = [(min 255 (E.length + 1)).toUInt8] := by rw [← hw1]; exact slice_write ..
    have ef : effect O (w1, set c 39 l) [.pk (0x1312000 + c 31) W1, .pk (0x1312000 + c 31 + 8) W2, .pk (0x1314000 + 16 * c 39) (UInt64.ofNat k), .pk (0x1314000 + 16 * c 39 + 8) te, .ce 31 (c 31 + 15)] =
        (write (write (write (write (write w1 (HED + (1 + 15 * E.length)) (word W1)) (HED + (1 + 15 * E.length) + 8) (word W2)) (MAP + 16 * E.length) (word (UInt64.ofNat k))) (MAP + 16 * E.length + 8) (word te)) (CELLS + 248) (word (c 31 + 15)), set (set c 39 l) 31 (c 31 + 15)) := by simp only [effect, Act.on, lh, lh8, lm, lm8]; rfl
    rw [A3, ef] at H1 g; dsimp only at H1 g
    have W : ∀ i, INFO + 26 ≤ i → i ≠ HED → i < HED + (1 + 15 * E.length) ∨ HED + (1 + 15 * E.length) + 16 ≤ i → i < MAP + 16 * E.length ∨ MAP + 16 * E.length + 16 ≤ i → write (write (write (write (write w1 (HED + (1 + 15 * E.length)) (word W1)) (HED + (1 + 15 * E.length) + 8) (word W2)) (MAP + 16 * E.length) (word (UInt64.ofNat k))) (MAP + 16 * E.length + 8) (word te)) (CELLS + 248) (word (c 31 + 15)) i = s.mem i := fun i i1 i2 i3 i4 => by
      rw [write_off _ _ _ _ (by rw [wl]; simp only [CELLS, INFO] at *; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), ← hw1, write_off _ _ _ _ (by simp; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS, INFO] at *; omega)]
    have hp1 := slice_write w1 (HED + (1 + 15 * E.length)) (word W1)
    have hp2 := slice_part (write w1 (HED + (1 + 15 * E.length)) (word W1)) (HED + (1 + 15 * E.length) + 8) 0 7 (word W2) (by rw [wl]; decide)
    generalize hw2 : write (write (write (write (write w1 (HED + (1 + 15 * E.length)) (word W1)) (HED + (1 + 15 * E.length) + 8) (word W2)) (MAP + 16 * E.length) (word (UInt64.ofNat k))) (MAP + 16 * E.length + 8) (word te)) (CELLS + 248) (word (c 31 + 15)) = w2 at *
    refine ⟨m, by omega, ⟨w2, s.drawn⟩, set (set c 39 l) 31 (c 31 + 15), seen c v, rfl, H1, EN _ ve _ _ (fun i hi => by rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]) (by rw [set_other _ _ _ _ (by decide), set_same]; exact Ln) (by rw [set_same]; exact h15)
      (fun i i1 i2 => W i i1 (by simp only [HED, SEC] at *; omega) (by simp only [HED, SEC] at *; omega) (by simp only [HED, MAP, SEC] at *; omega)) ?_ (fun i hi => W i (by simp only [INFO, HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega)) (fun _ => ⟨?_, ?_⟩), g⟩
    · rw [← hw2, slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS, HED]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [HED, MAP]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [HED, MAP]; omega)), slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega))]; exact hd
    · rw [← hw2, slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS, HED]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [HED, MAP]; omega)), slice_other _ _ _ _ _ (.inl (by simp only [HED, MAP]; omega)), show 15 = 8 + 7 from rfl, slice_append, slice_other _ _ _ _ _ (.inl (by omega))]
      rw [wl] at hp1; rw [Nat.add_zero] at hp2; rw [hp1, hp2, List.drop_zero]; exact IW
    · rw [← hw2, slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS, MAP]; omega)), show 16 = 8 + 8 from rfl, slice_append, slice_other _ _ _ _ _ (.inl (by omega))]
      have q1 := slice_write (write (write w1 (HED + (1 + 15 * E.length)) (word W1)) (HED + (1 + 15 * E.length) + 8) (word W2)) (MAP + 16 * E.length) (word (UInt64.ofNat k)); rw [wl] at q1
      have q2 := slice_write (write (write (write w1 (HED + (1 + 15 * E.length)) (word W1)) (HED + (1 + 15 * E.length) + 8) (word W2)) (MAP + 16 * E.length) (word (UInt64.ofNat k))) (MAP + 16 * E.length + 8) (word te); rw [wl] at q2
      rw [q1, q2]
  · rename_i z
    rw [if_neg z] at ve
    rw [if_neg (show ¬(c 2 == 0) = true by simpa using h2), pk_b, pk_b, ce_b] at hr
    simp only [List.cons_append, nil_app'] at hr
    have FF : allFine O (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8], set c 39 l) [.pk (0x1312000 + c 31 + 8) 0, .pk (0x1312000 + c 31) 0, .ce 31 (c 31 + 15)] :=
      ⟨⟨.inl (by rw [lh8]; simp only [CELLS, HED]; omega), by show low _ + 8 ≤ _; rw [lh8]; simp only [HED, size] at *; omega⟩, ⟨.inl (by rw [lh]; simp only [CELLS, HED]; omega), by show low _ + 8 ≤ _; rw [lh]; simp only [HED, size] at *; omega⟩, ⟨by show UInt64.toNat 31 < 48; decide, trivial⟩, trivial⟩
    obtain ⟨H1, m, hm, g⟩ := run_more (d := s.drawn) R.short _ _ H (F3 _ FF) hr
    have ef : effect O (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8], set c 39 l) [.pk (0x1312000 + c 31 + 8) 0, .pk (0x1312000 + c 31) 0, .ce 31 (c 31 + 15)] =
        (write (write (write (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8]) (HED + (1 + 15 * E.length) + 8) (word 0)) (HED + (1 + 15 * E.length)) (word 0)) (CELLS + 248) (word (c 31 + 15)), set (set c 39 l) 31 (c 31 + 15)) := by simp only [effect, Act.on, lh, lh8]; rfl
    rw [A3, ef] at H1 g; dsimp only at H1 g
    have W : ∀ i, INFO + 26 ≤ i → i ≠ HED → i < HED + (1 + 15 * E.length) ∨ HED + (1 + 15 * E.length) + 16 ≤ i → write (write (write (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8]) (HED + (1 + 15 * E.length) + 8) (word 0)) (HED + (1 + 15 * E.length)) (word 0)) (CELLS + 248) (word (c 31 + 15)) i = s.mem i := fun i i1 i2 i3 => by
      rw [write_off _ _ _ _ (by rw [wl]; simp only [CELLS, INFO] at *; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by simp; omega), write_off _ _ _ _ (by rw [wl]; simp only [CELLS, INFO] at *; omega)]
    generalize hw2 : write (write (write (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8]) (HED + (1 + 15 * E.length) + 8) (word 0)) (HED + (1 + 15 * E.length)) (word 0)) (CELLS + 248) (word (c 31 + 15)) = w2 at *
    refine ⟨m, by omega, ⟨w2, s.drawn⟩, set (set c 39 l) 31 (c 31 + 15), seen c v, rfl, H1, EN _ ve _ _ (fun i hi => by rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]) (by rw [set_other _ _ _ _ (by decide), set_same]; exact Ln) (by rw [set_same]; exact h15)
      (fun i i1 i2 => W i i1 (by simp only [HED, SEC] at *; omega) (by simp only [HED, SEC] at *; omega)) ?_ (fun i hi => W i (by simp only [INFO, HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega)) (fun _ => ⟨?_, ?_⟩), g⟩
    · rw [← hw2, slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS, HED]; omega)), slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega))]; exact slice_write ..
    · rw [← hw2, slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [CELLS, HED]; omega)), show 15 = 8 + 7 from rfl, slice_append, show slice (write (write (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8]) (HED + (1 + 15 * E.length) + 8) (word 0)) (HED + (1 + 15 * E.length)) (word 0)) (HED + (1 + 15 * E.length)) 8 = word 0 from slice_write _ _ (word 0),
        slice_other _ _ _ _ _ (.inr (by rw [wl]; omega))]
      have := slice_part (write (write s.mem (CELLS + 312) (word l)) HED [(min 255 (E.length + 1)).toUInt8]) (HED + (1 + 15 * E.length) + 8) 0 7 (word 0) (by decide); rw [Nat.add_zero] at this; rw [this]; decide
    · rw [slice_congr (w := s.mem) fun i i1 i2 => W i (by simp only [INFO, MAP] at *; omega) (by simp only [HED, MAP] at *; omega) (by simp only [HED, MAP] at *; omega), zero_slice fun i i1 i2 => Sc.free i (by rw [hE]; omega) (by omega)]; decide
end Base
