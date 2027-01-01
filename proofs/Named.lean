-- SPDX-License-Identifier: GPL-2.0-only
import Found
/-! # What the typed line leaves in the memory: the name of the program as FAT writes it, and its input -/
set_option autoImplicit false
namespace Sys
open Sandbox (Space Rights)
theorem pad_len (n : Nat) (w : List UInt8) : (Sandbox.pad n w).length = n := by simp [Sandbox.pad]
theorem entry_len (w : List UInt8) : (Sandbox.entry w).length = 11 := by simp [Sandbox.entry, pad_len]
theorem letter_up {x : List UInt8} (c : UInt8) (h : Sandbox.letter c) : (letter x c.toUInt64).toNat = (Sandbox.upper c).toNat := by
  have all : ∀ (k : Nat), k < 256 → Sandbox.letter (UInt8.ofNat k) → (letter [] (UInt8.ofNat k).toUInt64).toNat = (Sandbox.upper (UInt8.ofNat k)).toNat := by decide +kernel
  have := all c.toNat c.toNat_lt (by rwa [UInt8.ofNat_toNat]); rwa [UInt8.ofNat_toNat] at this
/-- letter `i` of a piece of the name -/
theorem at_pad {x : List UInt8} {p : UInt64} {u v : List UInt8} (h : Here x p (u ++ v)) (z : ∀ c ∈ u, Sandbox.letter c) (n i : Nat) (hi : i < n) (h8 : i < 8) (hu : u.length ≤ n) :
    (at' x p (p + UInt64.ofNat u.length) (UInt64.ofNat i)).toNat = ((Sandbox.pad n u).getD i 0).toNat := by
  have small := h.len; have lim := h.2.2; rw [List.length_append] at small
  have e1 : (p + UInt64.ofNat i).toNat = p.toNat + i := by rw [UInt64.toNat_add, UInt64.toNat_ofNat']; omega
  have e2 := step_nat h (n := u.length) (by simp)
  have g : (Sandbox.pad n u).getD i 0 = (u.map Sandbox.upper ++ List.replicate n 32).getD i 0 := by
    unfold Sandbox.pad; simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_take_of_lt hi]
  unfold at'; rw [g]; by_cases c : i < u.length
  · rw [if_pos (by rw [UInt64.lt_iff_toNat_lt, e1, e2]; omega)]
    have r : rd x (p + UInt64.ofNat i) = (u[i]).toUInt64 := by
      obtain ⟨d, _, _⟩ := h; unfold rd; rw [e1, List.getD_eq_getElem?_getD, ← List.getElem?_drop, d, List.getElem?_append_left c, List.getElem?_eq_getElem c]; rfl
    rw [r, letter_up _ (z _ (List.getElem_mem c)), List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using c), List.getElem?_map, List.getElem?_eq_getElem c]; rfl
  · rw [if_neg (by rw [UInt64.lt_iff_toNat_lt, e1, e2]; omega), List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using c), List.getElem?_replicate, if_pos (by simp; omega)]; rfl
theorem digits8 {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Nat} (h0 : a0 < 256) (h1 : a1 < 256) (h2 : a2 < 256) (h3 : a3 < 256) (h4 : a4 < 256) (h5 : a5 < 256) (h6 : a6 < 256) (h7 : a7 < 256)
    (g0 : b0 < 256) (g1 : b1 < 256) (g2 : b2 < 256) (g3 : b3 < 256) (g4 : b4 < 256) (g5 : b5 < 256) (g6 : b6 < 256) (g7 : b7 < 256)
    (e : a0 + 256 * a1 + 65536 * a2 + 16777216 * a3 + 4294967296 * (a4 + 256 * a5 + 65536 * a6 + 16777216 * a7) = b0 + 256 * b1 + 65536 * b2 + 16777216 * b3 + 4294967296 * (b4 + 256 * b5 + 65536 * b6 + 16777216 * b7)) :
    (a0 = b0) ∧ (a1 = b1) ∧ (a2 = b2) ∧ (a3 = b3) ∧ (a4 = b4) ∧ (a5 = b5) ∧ (a6 = b6) ∧ (a7 = b7) := by omega
/-- a number of 8 bytes, byte by byte -/
theorem n8_bytes {m : Mem} {a : Nat} (l : List UInt8) (h : n8 m a = (l.getD 0 0).toNat + 256 * (l.getD 1 0).toNat + 65536 * (l.getD 2 0).toNat + 16777216 * (l.getD 3 0).toNat + 4294967296 * ((l.getD 4 0).toNat + 256 * (l.getD 5 0).toNat + 65536 * (l.getD 6 0).toNat + 16777216 * (l.getD 7 0).toNat)) (i : Nat) (hi : i < 8) : m (a + i) = l.getD i 0 := by
  unfold n8 at h
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := digits8 (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) h
  have j : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply UInt8.toNat_inj.1 <;> assumption
/-- the question for `fat`, as numbers: one name, and its 11 letters -/
theorem cells_ask {x : List UInt8} {p : UInt64} {w v : List UInt8} {a b c d f : UInt64} (h : Here x p (w ++ v)) (n : Sandbox.name w) (C : Cells x p w a b c d f) {m : Mem} (hd : n8 m ASK = d.toNat) (hf : n8 m (ASK + 8) = f.toNat) (i : Nat) (hi : i < 12) :
    m (ASK + i) = (1 :: Sandbox.entry w).getD i 0 := by
  obtain ⟨_, _, _, C1, C2⟩ := C
  have hs : w.takeWhile (· ≠ 46) ++ w.dropWhile (· ≠ 46) = w := List.takeWhile_append_dropWhile
  have small := h.len; have lim := h.2.2; rw [List.length_append] at small
  unfold Sandbox.name at n; dsimp only at n; obtain ⟨n1, n2, n3, n4⟩ := n
  obtain ⟨B, eB, R⟩ : ∃ (B : List UInt8), (B = (w.dropWhile (· ≠ 46)).drop 1) ∧ (∀ (i : Nat), i < 3 → (at' x (if p + UInt64.ofNat (w.takeWhile (· ≠ 46)).length < p + UInt64.ofNat w.length then p + UInt64.ofNat (w.takeWhile (· ≠ 46)).length + 1 else p + UInt64.ofNat w.length) (p + UInt64.ofNat w.length) (UInt64.ofNat i)).toNat = ((Sandbox.pad 3 B).getD i 0).toNat) := by
    refine ⟨_, rfl, fun i hi => ?_⟩
    generalize w.takeWhile (· ≠ 46) = A at *; generalize w.dropWhile (· ≠ 46) = q at *
    have ha : Here x p (A ++ (q ++ v)) := by rw [← List.append_assoc, hs]; exact h
    cases q with
    | nil =>
      rw [List.append_nil] at hs; subst hs; rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; omega)]
      have := at_pad (u := []) (Here.skip h) (by simp) 3 i hi (by omega) (by simp); rw [List.length_nil, place_zero] at this; exact this
    | cons c b =>
      subst hs; have hb : Here x (p + UInt64.ofNat A.length + 1) (b ++ v) := (Here.skip ha).next
      have e' : p + UInt64.ofNat (A ++ c :: b).length = p + UInt64.ofNat A.length + 1 + UInt64.ofNat b.length := by
        apply UInt64.toNat_inj.1; simp only [UInt64.toNat_add, UInt64.toNat_ofNat', List.length_append, List.length_cons, UInt64.reduceToNat]; omega
      have lt : p + UInt64.ofNat A.length < p + UInt64.ofNat (A ++ c :: b).length := by
        rw [UInt64.lt_iff_toNat_lt, step_nat ha (by simp), step_nat h (by simp)]; simp
      rw [if_pos lt, e']; exact at_pad hb n4.2.2 3 i hi (by omega) n4.2.1
  have P : ∀ (i : Nat), i < 8 → (at' x p (p + UInt64.ofNat (w.takeWhile (· ≠ 46)).length) (UInt64.ofNat i)).toNat = ((Sandbox.pad 8 (w.takeWhile (· ≠ 46))).getD i 0).toNat := fun i hi =>
    at_pad (v := w.dropWhile (· ≠ 46) ++ v) (by rw [← List.append_assoc, hs]; exact h) n3 8 i hi hi n2
  unfold Sandbox.entry; rw [← eB]
  have l8 := pad_len 8 (w.takeWhile (· ≠ 46)); have l3 := pad_len 3 B
  generalize Sandbox.pad 8 (w.takeWhile (· ≠ 46)) = U at *; generalize Sandbox.pad 3 B = W at *
  generalize p + UInt64.ofNat (w.takeWhile (· ≠ 46)).length = q at *; generalize p + UInt64.ofNat w.length = e at *; generalize (if q < e then q + 1 else e) = t at *
  have P0 : (at' x p q 0).toNat = _ := P 0 (by decide); have P1 : (at' x p q (0 + 1)).toNat = _ := P 1 (by decide); have P2 : (at' x p q (0 + 2)).toNat = _ := P 2 (by decide); have P3 : (at' x p q (0 + 3)).toNat = _ := P 3 (by decide)
  have P4 : (at' x p q 4).toNat = _ := P 4 (by decide); have P5 : (at' x p q 5).toNat = _ := P 5 (by decide); have P6 : (at' x p q 6).toNat = _ := P 6 (by decide); have P7 : (at' x p q 7).toNat = _ := P 7 (by decide)
  have R0 : (at' x t e 0).toNat = _ := R 0 (by decide); have R1 : (at' x t e 1).toNat = _ := R 1 (by decide); have R2 : (at' x t e 2).toNat = _ := R 2 (by decide)
  have b : ∀ (l : List UInt8) (i : Nat), (l.getD i 0).toNat < 256 := fun _ _ => UInt8.toNat_lt _
  have u0 := b U 0; have u1 := b U 1; have u2 := b U 2; have u3 := b U 3; have u4 := b U 4; have u5 := b U 5; have u6 := b U 6; have u7 := b U 7; have w0 := b W 0; have w1 := b W 1; have w2 := b W 2
  have gu : ∀ (k : Nat), k < 8 → (1 :: (U ++ W)).getD (k + 1) 0 = U.getD k 0 := fun k hk => by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]; rw [List.getElem?_append_left (by omega)]
  have gw : ∀ (k : Nat), (1 :: (U ++ W)).getD (k + 9) 0 = W.getD k 0 := fun k => by simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ]; rw [List.getElem?_append_right (by omega), l8, Nat.add_sub_cancel]
  rcases Nat.lt_or_ge i 8 with c | c
  · refine n8_bytes (1 :: (U ++ W)) (hd.trans ?_) i c
    rw [gu 0 (by decide), gu 1 (by decide), gu 2 (by decide), gu 3 (by decide), gu 4 (by decide), gu 5 (by decide), gu 6 (by decide), C1]; unfold four
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, P0, P1, P2, P3, P4, P5, P6, List.getD_cons_zero, UInt8.toNat_one] at *; omega
  · have z : ∀ (k : Nat), 3 ≤ k → W.getD k 0 = 0 := fun k hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    have := n8_bytes (m := m) (a := ASK + 8) ((1 :: (U ++ W)).drop 8) (hf.trans ?_) (i - 8) (by omega)
    · rw [show ASK + 8 + (i - 8) = ASK + i by omega] at this; rw [this]; simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]; congr 2; omega
    · have dr : ∀ (k : Nat), ((1 :: (U ++ W)).drop 8).getD k 0 = (1 :: (U ++ W)).getD (8 + k) 0 := fun k => by simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [dr, dr, dr, dr, dr, dr, dr, dr, show 8 + 0 = 7 + 1 from rfl, gu 7 (by decide), gw 0, gw 1, gw 2, gw 3, gw 4, gw 5, gw 6, z 3 (by decide), z 4 (by decide), z 5 (by decide), z 6 (by decide), C2]
      simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, P7, R0, R1, R2, UInt8.toNat_zero]; omega
/-- **what `sys` knows before it looks for the program** (state 17): `A` is the first block of partition 1, `N` how many it has, `w` the typed name, `ws` the words behind it -/
structure Ready' (A N : Nat) (w : List UInt8) (ws : List (List UInt8)) (m : Mem) : Prop where
  start : n8 m (CEL + 136) = A
  count : n8 m (CEL + 176) = N
  ask : ∀ (i : Nat), i < 12 → m (ASK + i) = (1 :: Sandbox.entry w).getD i 0
  much : n8 m (CEL + 152) = (Sandbox.input ws).length
  room : n8 m (CEL + 144) + (Sandbox.input ws).length ≤ 256
  input : ∀ (i : Nat), i < (Sandbox.input ws).length → m (WRD + n8 m (CEL + 144) + i) = (Sandbox.input ws).getD i 0
theorem name_st {x o : List UInt8} {s : State} {M : Mem} {a b c d f y : UInt64} (h : After o s (fun t => Around M t.mem)) :
    After (nxt x 17 (nEW x) 544 (ce x 22 y (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) f o))))))) s (fun t => (n8 t.mem (CEL + 176) = y.toNat) ∧ (n8 t.mem (CEL + 136) = a.toNat) ∧ (n8 t.mem (CEL + 144) = b.toNat) ∧ (n8 t.mem (CEL + 152) = c.toNat) ∧ (n8 t.mem ASK = d.toNat) ∧ (n8 t.mem (ASK + 8) = f.toNat) ∧ (∀ (i : Nat), i < 256 → t.mem (WRD + i) = M (WRD + i))) := by
  have eN : NEW = 20152320 := rfl
  have eA : ASK = 20971520 := rfl
  have eW : WRD = 20053760 := rfl
  have eC : CEL = 18874368 := rfl
  have a1 : (aSK x + 8).toNat % 4294967296 = 20971528 := by simp only [aSK]; decide
  have a0 : (aSK x).toNat % 4294967296 = 20971520 := by simp only [aSK]; decide
  have c19 : (cEL x + 8 * 19).toNat % 4294967296 = 18874520 := by simp only [cEL]; decide
  have c18 : (cEL x + 8 * 18).toNat % 4294967296 = 18874512 := by simp only [cEL]; decide
  have c17 : (cEL x + 8 * 17).toNat % 4294967296 = 18874504 := by simp only [cEL]; decide
  let W : Mem → Prop := fun m => ∀ (i : Nat), i < 256 → m (WRD + i) = M (WRD + i)
  have h0 : After o s (fun t => W t.mem) := after_mono h fun t q i hi => q _ (by omega)
  have h1 := pk_st (x := x) (a := aSK x + 8) (v := f) (Q := W) (R := fun m => (n8 m (ASK + 8) = f.toNat) ∧ (W m)) h0 fun m m' q e v => by
    rw [a1] at e v; exact ⟨v, fun i hi => (e _ (by omega)).trans (q i hi)⟩
  have h2 := pk_st (x := x) (a := aSK x) (v := d) (Q := fun m => (n8 m (ASK + 8) = f.toNat) ∧ (W m)) (R := fun m => (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) h1 fun m m' ⟨q1, q⟩ e v => by
    rw [a0] at e v; exact ⟨v, (n8_congr fun j hj => e _ (by omega)).trans q1, fun i hi => (e _ (by omega)).trans (q i hi)⟩
  have h3 := pk_st (x := x) (a := cEL x + 8 * 19) (v := c) (Q := fun m => (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) (R := fun m => (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) h2 fun m m' ⟨q1, q2, q⟩ e v => by
    rw [c19] at e v; exact ⟨v, (n8_congr fun j hj => e _ (by omega)).trans q1, (n8_congr fun j hj => e _ (by omega)).trans q2, fun i hi => (e _ (by omega)).trans (q i hi)⟩
  have h4 := pk_st (x := x) (a := cEL x + 8 * 18) (v := b) (Q := fun m => (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) (R := fun m => (n8 m (CEL + 144) = b.toNat) ∧ (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) h3 fun m m' ⟨q0, q1, q2, q⟩ e v => by
    rw [c18] at e v; exact ⟨v, (n8_congr fun j hj => e _ (by omega)).trans q0, (n8_congr fun j hj => e _ (by omega)).trans q1, (n8_congr fun j hj => e _ (by omega)).trans q2, fun i hi => (e _ (by omega)).trans (q i hi)⟩
  have h5 := pk_st (x := x) (a := cEL x + 8 * 17) (v := a) (Q := fun m => (n8 m (CEL + 144) = b.toNat) ∧ (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) (R := fun m => (n8 m (CEL + 136) = a.toNat) ∧ (n8 m (CEL + 144) = b.toNat) ∧ (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) h4 fun m m' ⟨q', q0, q1, q2, q⟩ e v => by
    rw [c17] at e v; exact ⟨v, (n8_congr fun j hj => e _ (by omega)).trans q', (n8_congr fun j hj => e _ (by omega)).trans q0, (n8_congr fun j hj => e _ (by omega)).trans q1, (n8_congr fun j hj => e _ (by omega)).trans q2, fun i hi => (e _ (by omega)).trans (q i hi)⟩
  have c22 : (cEL x + 8 * 22).toNat % 4294967296 = 18874544 := by simp only [cEL]; decide
  have h6 := pk_st (x := x) (a := cEL x + 8 * 22) (v := y) (Q := fun m => (n8 m (CEL + 136) = a.toNat) ∧ (n8 m (CEL + 144) = b.toNat) ∧ (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) (R := fun m => (n8 m (CEL + 176) = y.toNat) ∧ (n8 m (CEL + 136) = a.toNat) ∧ (n8 m (CEL + 144) = b.toNat) ∧ (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) h5 fun m m' ⟨q9, q', q0, q1, q2, q⟩ e v => by
    rw [c22] at e v; exact ⟨v, (n8_congr fun j hj => e _ (by omega)).trans q9, (n8_congr fun j hj => e _ (by omega)).trans q', (n8_congr fun j hj => e _ (by omega)).trans q0, (n8_congr fun j hj => e _ (by omega)).trans q1, (n8_congr fun j hj => e _ (by omega)).trans q2, fun i hi => (e _ (by omega)).trans (q i hi)⟩
  refine after_mono (nxt_st (f := 17) (a := nEW x) (n := 544) (Q := fun m => (n8 m (CEL + 176) = y.toNat) ∧ (n8 m (CEL + 136) = a.toNat) ∧ (n8 m (CEL + 144) = b.toNat) ∧ (n8 m (CEL + 152) = c.toNat) ∧ (n8 m ASK = d.toNat) ∧ (n8 m (ASK + 8) = f.toNat) ∧ (W m)) (by decide) (.inr (by simp only [nEW]; decide)) h6) fun t h => ?_
  obtain ⟨m, ⟨q0, q1, q2, q3, q4, q5, q⟩, _, k, _⟩ := h; simp only [UInt64.reduceToNat, Nat.reduceAdd] at k
  exact ⟨(n8_congr fun j hj => k _ (by omega) (by omega)).trans q0, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q1, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q2, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q3, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q4, (n8_congr fun j hj => k _ (by omega) (by omega)).trans q5, fun i hi => (k _ (by omega) (by omega)).trans (q i hi)⟩
/-- and the cells for `keys:`, number 28 to 39 -/
theorem name_mark {x o : List UInt8} {s : State} {M : Mem} {a b c d f y : UInt64} (w : Nat) (w1 : 28 ≤ w) (w2 : w < 40) (h : After o s (fun t => Around M t.mem)) :
    After (nxt x 17 (nEW x) 544 (ce x 22 y (ce x 17 a (ce x 18 b (ce x 19 c (pk x (aSK x) d (pk x (aSK x + 8) f o))))))) s (fun t => n8 t.mem (CEL + 8 * w) = n8 M (CEL + 8 * w)) := by
  have eN : NEW = 20152320 := rfl
  have eC : CEL = 18874368 := rfl
  have one : ∀ {a v : UInt64} {o : List UInt8}, ((a.toNat % 4294967296) + 8 ≤ CEL + 8 * w ∨ CEL + 8 * w + 8 ≤ a.toNat % 4294967296) → After o s (fun t => n8 t.mem (CEL + 8 * w) = n8 M (CEL + 8 * w)) → After (pk x a v o) s (fun t => n8 t.mem (CEL + 8 * w) = n8 M (CEL + 8 * w)) := fun c h =>
    pk_st (Q := fun m => n8 m (CEL + 8 * w) = n8 M (CEL + 8 * w)) (R := fun m => n8 m (CEL + 8 * w) = n8 M (CEL + 8 * w)) h fun m m' q e _ => (n8_congr fun j hj => e _ (by omega)).trans q
  have h0 : After o s (fun t => n8 t.mem (CEL + 8 * w) = n8 M (CEL + 8 * w)) := after_mono h fun t q => n8_congr fun j hj => q _ (by omega)
  have a22 : (cEL x + 8 * 22).toNat % 4294967296 = CEL + 176 := by simp only [cEL]; decide
  have a17 : (cEL x + 8 * 17).toNat % 4294967296 = CEL + 136 := by simp only [cEL]; decide
  have a18 : (cEL x + 8 * 18).toNat % 4294967296 = CEL + 144 := by simp only [cEL]; decide
  have a19 : (cEL x + 8 * 19).toNat % 4294967296 = CEL + 152 := by simp only [cEL]; decide
  have b0 : (aSK x).toNat % 4294967296 = 20971520 := by simp only [aSK]; decide
  have b1 : (aSK x + 8).toNat % 4294967296 = 20971528 := by simp only [aSK]; decide
  refine after_mono (nxt_st (f := 17) (a := nEW x) (n := 544) (Q := fun m => n8 m (CEL + 8 * w) = n8 M (CEL + 8 * w)) (by decide) (.inr (by simp only [nEW]; decide)) (one (by rw [a22]; omega) (one (by rw [a17]; omega) (one (by rw [a18]; omega) (one (by rw [a19]; omega) (one (by rw [b0]; omega) (one (by rw [b1]; omega) h0))))))) fun t h => ?_
  obtain ⟨m, q, _, k, _⟩ := h; simp only [UInt64.reduceToNat, Nat.reduceAdd] at k
  exact (n8_congr fun j hj => k _ (by omega) (by omega)).trans q
/-- the first block of partition 1, as block 0 of the disk says -/
def begin1 (b : List UInt8) : Nat := (b.getD 454 0).toNat + 256 * (b.getD 455 0).toNat + 65536 * (b.getD 456 0).toNat + 16777216 * (b.getD 457 0).toNat
theorem begin_lt (b : List UInt8) : begin1 b < 4294967296 := by
  unfold begin1; have := (b.getD 454 0).toNat_lt; have := (b.getD 455 0).toNat_lt; have := (b.getD 456 0).toNat_lt; have := (b.getD 457 0).toNat_lt; omega
/-- how many blocks partition 1 has, as block 0 of the disk says -/
def count1 (b : List UInt8) : Nat := (b.getD 458 0).toNat + 256 * (b.getD 459 0).toNat + 65536 * (b.getD 460 0).toNat + 16777216 * (b.getD 461 0).toNat
theorem count_lt (b : List UInt8) : count1 b < 4294967296 := by
  unfold count1; have := (b.getD 458 0).toNat_lt; have := (b.getD 459 0).toNat_lt; have := (b.getD 460 0).toNat_lt; have := (b.getD 461 0).toNat_lt; omega
/-- the words behind the rights are the last ones of the line -/
theorem rights_end (l : Sandbox.Layout) : ∀ (ws : List (List UInt8)) (k k' : Rights) (ws' : List (List UInt8)), Sandbox.rights l ws k = some (k', ws') → ∃ (u : List (List UInt8)), ws = u ++ ws' := by
  intro ws; induction ws with
  | nil => intro k k' ws' h; rw [Sandbox.rights] at h; injection h with h; injection h with _ h; exact ⟨[], h⟩
  | cons w ws ih =>
    intro k k' ws' h; rw [Sandbox.rights] at h; split at h
    · split at h
      · exact absurd h (by simp)
      · split at h
        · obtain ⟨u, e⟩ := ih _ _ _ h; exact ⟨w :: u, by rw [e]; rfl⟩
        · split at h
          · obtain ⟨u, e⟩ := ih _ _ _ h; exact ⟨w :: u, by rw [e]; rfl⟩
          · exact absurd h (by simp)
    · injection h with h; injection h with _ h; exact ⟨[], h⟩
theorem all_end {l : Sandbox.Layout} {ws : List (List UInt8)} {k' : Rights} {ws' : List (List UInt8)} (h : Sandbox.allRights l ws = some (k', ws')) : ∃ (u : List (List UInt8)), ws = u ++ ws' := by
  have f : ∀ (w : List UInt8) (ws : List (List UInt8)), ∃ (u : List (List UInt8)), ws = u ++ (Sandbox.front w ws).2 := fun w ws => by
    unfold Sandbox.front; split
    · rename_i c; cases ws with
      | nil => exact ⟨[], rfl⟩
      | cons y ws => exact ⟨[y], rfl⟩
    · exact ⟨[], rfl⟩
  unfold Sandbox.allRights at h; dsimp only at h
  obtain ⟨a, ea⟩ := f Sandbox.keysWord ws; obtain ⟨b, eb⟩ := f Sandbox.shareWord (Sandbox.front Sandbox.keysWord ws).2; obtain ⟨c, ec⟩ := rights_end _ _ _ _ _ h
  exact ⟨a ++ b ++ c, by rw [ec] at eb; rw [eb] at ea; rw [List.append_assoc, List.append_assoc]; exact ea⟩
/-- **From Enter to state 17**: three rounds after Enter, if the line means that the program `w` runs with the words `ws`, all is there that is needed to look for it -/
theorem typed_all {b s t u v : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (big : n8 s.mem (CEL + 80) + 1 < 18446744073709551616)
    (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) {k : Rights} {w : List UInt8} {ws : List (List UInt8)} (e : Sandbox.line (layoutOf s) (lineOf s) = .runs k w ws) :
    (phase v = 17) ∧ (typed v.next = flat k) ∧ (table v.mem NEW = flat k) ∧ (Sandbox.name w) ∧ (∀ y ∈ ws, 0 ∉ y) ∧ (Ready' (begin1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) (count1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) w ws v.mem) ∧ (n8 v.mem (CEL + 224) = wordOf k) ∧ (∀ (i : Nat), i < 8 → n8 v.mem (CEL + 256 + 8 * i) = n8 u.mem (CEL + 256 + 8 * i)) := by
  have T := typed_line B r f key n0 n2 z big r1 r2 r3; rw [e] at T
  obtain ⟨d, L, q, _, Gu, f6, g10, here, pl, same, short, h1, h13, h2, _⟩ := line_there B r f key n0 n2 z r1 r2
  have Gv := run_stage (fun m h => right_of (D := b.disk) (d := d) B.2.2.2 rfl B.2.2.1 m h.1) Gu v r3
  have tab : k.read.length ≤ 8 → k.write.length ≤ 8 → table v.mem NEW = flat k := fun h1 h2 => by
    have p17 : n8 v.mem (CEL + 32) = 17 := T.1
    have sh : ∀ j, j < 544 → look v.next (512 + j) = v.mem (NEW + j) := by intro j hj; rw [Gv.shown j (by unfold shows; rw [p17]; simp; omega)]; unfold shows; rw [p17]; simp
    have sl : ∀ (n : Nat) (x : List UInt8) (p : UInt64), (spaces n x p).length = n := fun n => by induction n with | zero => intro x p; rfl | succ n ih => intro x p; unfold spaces; rw [List.length_cons, ih]
    have n1 : (l8 v.next 512).toNat ≤ 8 := by have h1 : (flat k).read.length ≤ 8 := h1; rw [← T.2] at h1; unfold typed at h1; rwa [sl] at h1
    have n2 : (l8 v.next 520).toNat ≤ 8 := by have h2 : (flat k).write.length ≤ 8 := h2; rw [← T.2] at h2; unfold typed at h2; rwa [sl] at h2
    obtain ⟨t1, t2⟩ := table_look v.next 512 520 528 656 rfl rfl rfl (by decide) n1 n2
    exact (from_input (fun j hj => (sh j (by omega)).symm) t2).1.trans (t1.symm.trans T.2)
  refine ⟨T.1, T.2, ?_⟩
  have g13 : (g u.next 13).toNat = _ := (cell Gu 13 (by decide)).trans h13
  have R := front_ok (x := u.next) (by rw [g10]; exact big) (s := u) here pl
  rw [← m_6 f6 r3] at R
  rw [← same] at e; unfold Sandbox.meaning at e
  cases er : Sandbox.allRights (layIn u.next) (Sandbox.words (lineOf s) []) with
  | none => rw [er] at e; exact absurd e (by simp)
  | some y =>
    obtain ⟨k', ws'⟩ := y; rw [er] at e R; obtain ⟨o, p, e1, hp, hw', kr, kw, _, ar⟩ := R
    cases ws' with
    | nil => exact absurd e (by simp)
    | cons w' ws' =>
      dsimp only at e; by_cases n : Sandbox.name w'
      case neg => rw [if_neg n] at e; exact absurd e (by simp)
      rw [if_pos n] at e; injection e with e0 e2 e3; subst e0; subst e2; subst e3; refine ⟨tab kr kw, ?_⟩
      obtain ⟨w0, z', wl⟩ := hw' w' (by simp); have hp' := hp; rw [joined_cons] at hp
      have we := wend_at 256 p w' _ hp z' wl
      rcases name_ok hp we wl o with ⟨n', _⟩ | ⟨_, a, b', c, d', f', C, e2⟩
      · exact absurd n n'
      unfold Round at r3; rw [e1, e2] at r3
      obtain ⟨q0, q1, q2, q3, q4, q5, qw⟩ := name_st ar v r3
      have mk := (name_mark 28 (by decide) (by decide) ar v r3).trans (marked_cell _ (by unfold wordOf; split <;> split <;> decide) _)
      have mk' : ∀ (i : Nat), i < 8 → n8 v.mem (CEL + 256 + 8 * i) = n8 u.mem (CEL + 256 + 8 * i) := fun i hi => by
        have h := name_mark (32 + i) (by omega) (by omega) ar v r3
        rw [show CEL + 8 * (32 + i) = CEL + 256 + 8 * i by omega] at h
        exact h.trans (n8_congr fun a ha => if_neg fun q => by omega)
      have C' := C; obtain ⟨C1, C2, C3, _, _⟩ := C'
      have ln := here.len; have lp := hp.len; have lim := hp.2.2; have ll := hp'.len
      have es := step_nat hp (n := w'.length) (by simp)
      have hr : Here u.next (p + UInt64.ofNat w'.length + 1) (joined ws' ++ 0 :: q) := (Here.skip hp).next
      have e1' : (p + UInt64.ofNat w'.length + 1).toNat = p.toNat + w'.length + 1 := by rw [UInt64.toNat_add, es]; simp only [UInt64.reduceToNat]; simp only [List.length_append, List.length_cons] at lp; omega
      have lr := hr.len; rw [e1'] at lr
      simp only [List.length_append, List.length_cons, UInt64.reduceToNat] at ln lp lr ll
      have ld := here.len
      have shorter : (joined (w' :: ws')).length ≤ (joined (Sandbox.words (lineOf s) [])).length := by
        obtain ⟨y, e⟩ := all_end er; rw [e]; unfold joined; rw [List.flatMap_append, List.length_append]; omega
      have jl : (joined (w' :: ws')).length = w'.length + 1 + (joined ws').length := by simp only [joined, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      have x32 : u.next.length < 4294967296 := lim
      have b1 : b'.toNat = p.toNat + w'.length + 1 - 512 := by rw [C2, UInt64.toNat_sub, e1']; simp only [UInt64.reduceToNat]; omega
      have c1 : c.toNat = (joined ws').length := by
        rw [C3, UInt64.toNat_sub, e1', UInt64.toNat_add, g13]; simp only [UInt64.reduceToNat]; omega
      have same' : Sandbox.input ws' = joined ws' := rfl
      refine ⟨n, fun y m => (hw' y (by simp [m])).2.1, ⟨?_, ?_, cells_ask hp n C q4 q5, by rw [q3, c1, same'], by rw [q2, b1, same']; omega, fun i hi => ?_⟩, mk, mk'⟩
      rotate_left
      · have rb : ∀ (y : UInt64) (i : Nat), y.toNat = 768 + i → i < 512 → (rd u.next y).toNat = ((s.disk (n8 s.mem (CEL + 72) % 4294967296) 0).getD i 0).toNat := fun y i e hi => by rw [← h2 i hi, ← e]; unfold rd look; rw [UInt8.toNat_toUInt64]
        have d0 := rb (pt u.next 1 + 12) 458 rfl (by decide); have d1 := rb (pt u.next 1 + 12 + 1) 459 rfl (by decide); have d2 := rb (pt u.next 1 + 12 + 2) 460 rfl (by decide); have d3 := rb (pt u.next 1 + 12 + 3) 461 rfl (by decide)
        have := count_lt (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0); unfold count1 at this ⊢
        rw [q0]; unfold l4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, d0, d1, d2, d3]; omega
      rotate_left
      · have rb : ∀ (y : UInt64) (i : Nat), y.toNat = 768 + i → i < 512 → (rd u.next y).toNat = ((s.disk (n8 s.mem (CEL + 72) % 4294967296) 0).getD i 0).toNat := fun y i e hi => by rw [← h2 i hi, ← e]; unfold rd look; rw [UInt8.toNat_toUInt64]
        have d0 := rb (pt u.next 1 + 8) 454 rfl (by decide); have d1 := rb (pt u.next 1 + 8 + 1) 455 rfl (by decide); have d2 := rb (pt u.next 1 + 8 + 2) 456 rfl (by decide); have d3 := rb (pt u.next 1 + 8 + 3) 457 rfl (by decide)
        have := begin_lt (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0); unfold begin1 at this ⊢
        rw [q1, C1]; unfold l4; simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat, d0, d1, d2, d3]; omega
      · rw [same'] at hi ⊢; rw [q2, b1, Nat.add_assoc, qw _ (by omega), show marked _ u.mem (WRD + (p.toNat + w'.length + 1 - 512 + i)) = u.mem (WRD + (p.toNat + w'.length + 1 - 512 + i)) from if_neg (by have : WRD = 20053760 := rfl; have : CEL = 18874368 := rfl; omega)]
        refine (h1 (p.toNat + w'.length + 1 - 512 + i) (by omega)).symm.trans ?_
        unfold look; rw [show 512 + (p.toNat + w'.length + 1 - 512 + i) = p.toNat + w'.length + 1 + i by omega, List.getD_eq_getElem?_getD, ← List.getElem?_drop, ← e1', hr.1, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
theorem typed_named {b s t u v : State} (B : Start b) (r : Rounds b s) (f : phase s = 3) (key : n8 s.mem (CEL + 16) = 13) (n0 : 0 < n8 s.mem (CEL + 96)) (n2 : n8 s.mem (CEL + 96) ≤ 200) (z : 0 ∉ lineOf s) (big : n8 s.mem (CEL + 80) + 1 < 18446744073709551616)
    (r1 : Round s t) (r2 : Round t u) (r3 : Round u v) {k : Rights} {w : List UInt8} {ws : List (List UInt8)} (e : Sandbox.line (layoutOf s) (lineOf s) = .runs k w ws) :
    (phase v = 17) ∧ (typed v.next = flat k) ∧ (table v.mem NEW = flat k) ∧ (Sandbox.name w) ∧ (∀ y ∈ ws, 0 ∉ y) ∧ (Ready' (begin1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) (count1 (s.disk (n8 s.mem (CEL + 72) % 4294967296) 0)) w ws v.mem) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _⟩ := typed_all B r f key n0 n2 z big r1 r2 r3 e; exact ⟨h1, h2, h3, h4, h5, h6⟩
end Sys
