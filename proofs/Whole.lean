-- SPDX-License-Identifier: GPL-2.0-only
import Devices
/-! # The whole machine: from the first record to any number of keys -/
namespace Base
open Volumes (Volume)
/-- the four bytes of a number, wherever they stand in the view -/
theorem l4_nat4 (c : Cells) (v : List UInt8) (p : UInt64) (i : Nat) (h : p.toNat = 384 + i) (hi : i < 1000000) : (Drive.l4 (seen c v) p).toNat = nat4 v i := by
  have a : ∀ k : UInt64, k.toNat ≤ 3 → (p + k).toNat = 384 + (i + k.toNat) := fun k hk => by rw [UInt64.toNat_add]; omega
  unfold Drive.l4 nat4
  rw [rd_view c v p i h, rd_view c v (p + 1) (i + 1) (a 1 (by decide)), rd_view c v (p + 2) (i + 2) (a 2 (by decide)), rd_view c v (p + 3) (i + 3) (a 3 (by decide))]
  have h1 := (v.getD i 0).toNat_lt; have h2 := (v.getD (i + 1) 0).toNat_lt; have h3 := (v.getD (i + 2) 0).toNat_lt; have h4 := (v.getD (i + 3) 0).toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
theorem nat4_lt (v : List UInt8) (i : Nat) : nat4 v i < 2 ^ 32 := by
  have h1 := (v.getD i 0).toNat_lt; have h2 := (v.getD (i + 1) 0).toNat_lt; have h3 := (v.getD (i + 2) 0).toNat_lt; have h4 := (v.getD (i + 3) 0).toNat_lt
  unfold nat4; omega
/-- one device: what the firmware says of it, and its first sector -/
theorem device_ok {O S devs w0 k n s c x out} (R : Ours O) (B : Booted O S devs w0) (hk : k < devs.length) (Sc : Scanned O S devs w0 k s.mem c) (H : Holds s.mem c) (hr : Comes O n s (Drive.dev x (UInt64.ofNat k) (c 42) (c 7) []) out) :
    ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Scanned O S devs w0 (k + 1) s2.mem c2 ∧ Comes O m s2 (Drive.dev x (UInt64.ofNat (k + 1)) (c2 42) (c2 7) []) out := by
  have few := B.few
  have nk : (UInt64.ofNat k).toNat = k := by simp; omega
  unfold Drive.dev at hr; rw [if_pos (by rw [lt64, nk, Sc.many]; exact hk), nxt_app, ce_0, show Drive.iNF x = 0x1300000 from rfl] at hr
  have ad : (0x1300000 + 32 + 16 * UInt64.ofNat k).toNat = INFO + 32 + 16 * k := by rw [UInt64.toNat_add, UInt64.toNat_mul, nk, show UInt64.toNat (0x1300000 + 32) = 19922976 by decide, show UInt64.toNat 16 = 16 from rfl]; simp only [INFO]; omega
  have wl := word_len
  obtain ⟨m, hm, s1, r1, r2, r3⟩ := run_part (d := s.drawn) R [.ce 25 (UInt64.ofNat k)] H ⟨⟨by show UInt64.toNat 25 < 48; decide, trivial⟩, trivial⟩ x 2 (0x1300000 + 32 + 16 * UInt64.ofNat k) 16 (by rw [ad, show UInt64.toNat 16 = 16 from rfl]; simp only [INFO, size]; omega) (by decide) (.inr (by rw [ad]; simp only [INFO]; omega)) (.inr (.inr (by rw [ad]; simp only [INFO, CELLS]; omega))) hr
  have ef : effect O (s.mem, c) [.ce 25 (UInt64.ofNat k)] = (write s.mem (CELLS + 200) (word (UInt64.ofNat k)), set c 25 (UInt64.ofNat k)) := rfl
  rw [ef] at r1 r2; dsimp only at r1 r2
  have X1 : ∀ i, INFO ≤ i → s1.mem i = s.mem i := fun i i1 => by simp only [INFO] at i1; rw [r2.at i (by omega) (.inr (by simp only [CELLS]; omega)), write_off _ _ _ _ (by rw [wl]; simp only [CELLS]; omega)]
  have vw : slice (write s.mem (CELLS + 200) (word (UInt64.ofNat k))) (0x1300000 + 32 + 16 * UInt64.ofNat k).toNat (UInt64.toNat 16) = le4 (if devs[k].there then 1 else 0) ++ le4 devs[k].bytes ++ word (UInt64.ofNat devs[k].last) := by
    rw [ad, show UInt64.toNat 16 = 16 from rfl, ← B.device k hk]
    exact slice_congr fun i i1 i2 => by rw [write_off _ _ _ _ (by rw [wl]; simp only [INFO, CELLS] at *; omega)]; exact Sc.same i (by omega) (.inl (by simp only [INFO, HED] at *; omega)) (.inl (by simp only [INFO, ST] at *; omega))
  rw [vw] at r1
  obtain ⟨b1, b2, b3⟩ := B.sizes _ (List.getElem_mem hk)
  generalize hc1 : set (set c 25 (UInt64.ofNat k)) 4 2 = c1 at r1
  have cc : ∀ j, j ∉ [25, 4] → c1 j = c j := fun j hj => by rw [← hc1, set_other _ _ _ _ fun z => hj (by rw [z]; decide), set_other _ _ _ _ fun z => hj (by rw [z]; decide)]
  have few1 : ∀ {i}, i ∉ [0, 1, 2, 4, 25, 43, 44] → i ∉ [25, 4] := fun {i} h z => h ((by decide : ∀ j ∈ [25, 4], j ∈ [0, 1, 2, 4, 25, 43, 44]) i z)
  have few2 : ∀ {i}, i ∉ [0, 1, 2, 4, 25, 43, 44] → i ∉ [2, 4, 43, 44] := fun {i} h z => h ((by decide : ∀ j ∈ [2, 4, 43, 44], j ∈ [0, 1, 2, 4, 25, 43, 44]) i z)
  have c25 : c1 25 = UInt64.ofNat k := by rw [← hc1]; simp [set]
  generalize hv : le4 (if devs[k].there then 1 else 0) ++ le4 devs[k].bytes ++ word (UInt64.ofNat devs[k].last) = v at r1
  have v1 : (Drive.l4 (seen c1 v) 384).toNat = if devs[k].there then 1 else 0 := l4_four c1 v 384 0 _ rfl (by omega) (by split <;> omega) fun j hj => by rw [← hv]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have v2 : (Drive.l4 (seen c1 v) 388).toNat = devs[k].bytes := l4_four c1 v 388 4 _ rfl (by omega) b1 fun j hj => by rw [← hv]; rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl
  have v3 : (Drive.l4 (seen c1 v) 392).toNat + 4294967296 * (Drive.l4 (seen c1 v) 396).toNat = devs[k].last := by
    rw [l4_nat4 c1 v 392 8 rfl (by omega), l4_nat4 c1 v 396 12 rfl (by omega), ← hv]
    have := word_nat (UInt64.ofNat devs[k].last); rw [show (UInt64.ofNat devs[k].last).toNat = devs[k].last by simp; omega] at this; exact this
  have v4 : (Drive.l4 (seen c1 v) 392).toNat < 2 ^ 32 := by rw [l4_nat4 c1 v 392 8 rfl (by omega)]; exact nat4_lt ..
  obtain ⟨H1, hr⟩ := r1
  rw [m_device _ _ (by rw [← hc1]; exact set_same ..)] at hr; unfold Drive.device at hr; dsimp only at hr
  rw [g_seen _ _ 25 (by decide), g_seen _ _ 42 (by decide), g_seen _ _ 7 (by decide), show UInt64.toNat 25 = 25 from rfl, show UInt64.toNat 42 = 42 from rfl, show UInt64.toNat 7 = 7 from rfl, c25, show UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) by simp] at hr
  generalize Drive.l4 (seen c1 v) 384 = t at *; generalize Drive.l4 (seen c1 v) 388 = z at *; generalize Drive.l4 (seen c1 v) 392 = lo at *; generalize Drive.l4 (seen c1 v) 396 = hi at *
  split at hr
  · rename_i q
    have no : devs[k].there = false := by
      cases h : devs[k].there with
      | false => rfl
      | true => rw [h] at v1; rw [beq_iff_eq.1 q] at v1; exact absurd v1 (by decide)
    have e : upTo O devs (k + 1) = upTo O devs k := by rw [upTo_succ _ _ _ hk, volumeOf, if_pos no]; exact List.append_nil _
    exact ⟨m, hm, s1, c1, _, r3, H1, Sc.move e (fun i i1 _ => X1 i (by omega)) fun i hi => cc i (few1 hi), hr⟩
  rename_i q
  have yes : devs[k].there = true := by
    cases h : devs[k].there with
    | true => rfl
    | false => rw [h] at v1; exact absurd (UInt64.toNat_inj.1 v1 : t = 0) (by simpa using q)
  have cnt : (if (hi == 0 && lo != 4294967295) = true then lo + 1 else 4294967295).toNat = count devs[k].last := by
    unfold count
    by_cases h : hi.toNat = 0 ∧ lo.toNat ≠ 4294967295
    · rw [if_pos (by rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ← UInt64.toNat_inj, ne_eq, ← UInt64.toNat_inj]; exact h), if_pos (by omega), UInt64.toNat_add, show UInt64.toNat 1 = 1 from rfl]; omega
    · rw [if_neg (by rw [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ← UInt64.toNat_inj, ne_eq, ← UInt64.toNat_inj]; exact h), if_neg (by omega)]; rfl
  generalize (if (hi == 0 && lo != 4294967295) = true then lo + 1 else 4294967295) = a at hr cnt
  rw [show Drive.sEC (seen c1 v) = 0x1320000 from rfl] at hr
  have go : ∀ {m' s3 c3 v3}, m' < m → s3.drawn = s1.drawn → Goes O m' out s3 c3 v3 → c3 4 = 3 → (∀ i, i ∉ [2, 4, 43, 44] → c3 i = c1 i) → (c3 43).toNat = devs[k].bytes → (c3 44).toNat = count devs[k].last → (∀ i, INFO ≤ i → i < SEC ∨ SEC + 65536 ≤ i → s3.mem i = s1.mem i) →
      (if 512 ≤ devs[k].bytes ∧ devs[k].bytes ≤ 65536 ∧ (O.fetch k 0 devs[k].bytes).isSome then c3 2 = 0 ∧ v3 = devs[k].sector 0 else c3 2 ≠ 0) →
      ∃ m < n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Scanned O S devs w0 (k + 1) s2.mem c2 ∧ Comes O m s2 (Drive.dev x (UInt64.ofNat (k + 1)) (c2 42) (c2 7) []) out := by
    intro m' s3 c3 v3 hm' d3 G p3 k3 z3 a3 X3 F
    obtain ⟨m2, hm2, s4, c4, x4, d4, H4, Sc4, g4⟩ := volume_ok R hk few (Sc.move rfl (fun i i1 i2 => (X3 i (by omega) i2).trans (X1 i (by omega))) fun i hi => (k3 i (few2 hi)).trans (cc i (few1 hi))) G p3 (by rw [k3 25 (by decide)]; exact c25) z3 a3 (b3 0) yes F
    exact ⟨m2, by omega, s4, c4, x4, by rw [d4, d3, r3]; rfl, H4, Sc4, g4⟩
  have sS : UInt64.toNat 0x1320000 = SEC := by decide
  have c512 : (512 ≤ z) = (512 ≤ devs[k].bytes) := by rw [UInt64.le_iff_toNat_le, v2]; rfl
  have c64 : (z ≤ 65536) = (devs[k].bytes ≤ 65536) := by rw [UInt64.le_iff_toNat_le, v2, show UInt64.toNat 65536 = 65536 by simp only [UInt64.reduceToNat]]
  have away : ∀ i, INFO ≤ i → i < SEC ∨ SEC + 65536 ≤ i → 2097152 ≤ i ∧ (i < CELLS ∨ CELLS + 384 ≤ i) := fun i i1 _ => by simp only [INFO, CELLS] at *; omega
  split at hr
  · rename_i q2
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, c512, c64] at q2
    rw [nxt_app, ce_0, ce_b, ce_b, load_b] at hr
    simp only [List.cons_append, nil_app'] at hr
    have a1 : low (UInt64.ofNat k) = k := by rw [low_of _ (by omega), nk]
    have a2 : low z = devs[k].bytes := by rw [low_of _ (by omega), v2]
    have a3 : low 0 = 0 := rfl
    obtain ⟨m2, hm2, s3, u1, u2, u3⟩ := run_part (d := s1.drawn) R [.ce 44 a, .ce 43 z, .ce 2 0, .load (UInt64.ofNat k) 0 z] H1 ⟨⟨by show UInt64.toNat 44 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 43 < 48; decide, trivial⟩, ⟨by show UInt64.toNat 2 < 48; decide, trivial⟩, ⟨⟨fun l h => B.long _ _ _ _ h, by rw [B.devs, a1]; exact hk⟩, by show low z ≤ _; rw [a2]; exact q2.2⟩, trivial⟩
      _ 3 0x1320000 512 (by decide) (by decide) (.inr (by decide)) (.inr (.inr (by decide))) hr
    have e2 : effect O (s1.mem, c1) [.ce 44 a, .ce 43 z, .ce 2 0, .load (UInt64.ofNat k) 0 z] = Act.on O (write (write (write s1.mem (CELLS + 352) (word a)) (CELLS + 344) (word z)) (CELLS + 16) (word 0), set (set (set c1 44 a) 43 z) 2 0) (.load (UInt64.ofNat k) 0 z) := rfl
    rw [e2, Act.on, a1, a2, a3] at u1 u2
    cases fr : O.fetch k 0 devs[k].bytes with
    | none =>
      rw [fr] at u1 u2; dsimp only at u1 u2
      refine go hm2 u3 u1 (set_same ..) (fun i hi => ?_) ?_ ?_ (fun i i1 i2 => ?_) ?_
      · rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]
      · rw [← v2]; simp [set]
      · rw [← cnt]; simp [set]
      · have := away i i1 i2; rw [u2.at i this.1 this.2, write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
      · rw [if_neg (by rw [fr]; simp)]; simp [set]
    | some l =>
      rw [fr] at u1 u2; dsimp only at u1 u2
      have ll := B.long _ _ _ _ fr
      have sv : slice (write (write (write (write s1.mem (CELLS + 352) (word a)) (CELLS + 344) (word z)) (CELLS + 16) (word 0)) SEC l) (UInt64.toNat 0x1320000) (UInt64.toNat 512) = devs[k].sector 0 := by
        rw [← B.first k hk l q2.1 fr, sS, ← slice_take _ _ l.length _ (by rw [ll]; exact q2.1), slice_write]; rfl
      refine go hm2 u3 u1 (set_same ..) (fun i hi => ?_) ?_ ?_ (fun i i1 i2 => ?_) ?_
      · rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]
      · rw [← v2]; simp [set]
      · rw [← cnt]; simp [set]
      · have := away i i1 i2; rw [u2.at i this.1 this.2, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
      · rw [if_pos ⟨q2.1, q2.2, by rw [fr]; rfl⟩]; exact ⟨by simp [set], sv⟩
  · rename_i q2
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, c512, c64] at q2
    rw [nxt_app, ce_0, ce_b, ce_b] at hr
    simp only [List.cons_append, nil_app'] at hr
    obtain ⟨m2, hm2, s3, u1, u2, u3⟩ := run_part (d := s1.drawn) R [.ce 44 a, .ce 43 z, .ce 2 1] H1 ⟨⟨by show UInt64.toNat 44 < 48; decide, trivial⟩, ⟨⟨by show UInt64.toNat 43 < 48; decide, trivial⟩, ⟨⟨by show UInt64.toNat 2 < 48; decide, trivial⟩, trivial⟩⟩⟩
      _ 3 0x1320000 512 (by decide) (by decide) (.inr (by decide)) (.inr (.inr (by decide))) hr
    have e2 : effect O (s1.mem, c1) [.ce 44 a, .ce 43 z, .ce 2 1] = (write (write (write s1.mem (CELLS + 352) (word a)) (CELLS + 344) (word z)) (CELLS + 16) (word 1), set (set (set c1 44 a) 43 z) 2 1) := rfl
    rw [e2] at u1 u2; dsimp only at u1 u2
    refine go hm2 u3 u1 (set_same ..) (fun i hi => ?_) ?_ ?_ (fun i i1 i2 => ?_) ?_
    · rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]
    · rw [← v2]; simp [set]
    · rw [← cnt]; simp [set]
    · have := away i i1 i2; rw [u2.at i this.1 this.2, write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by rw [wl]; omega)]
    · rw [if_neg (fun h => q2 ⟨h.1, h.2.1⟩)]; simp [set]
/-- all devices -/
theorem devices_ok {O S devs w0 out} (R : Ours O) (B : Booted O S devs w0) (j : Nat) : ∀ {n k s c x}, k + j = devs.length → Scanned O S devs w0 k s.mem c → Holds s.mem c → Comes O n s (Drive.dev x (UInt64.ofNat k) (c 42) (c 7) []) out →
    ∃ m ≤ n, ∃ s2 c2 x, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Scanned O S devs w0 devs.length s2.mem c2 ∧ Comes O m s2 (Drive.step x 0 (c2 7) []) out := by
  have few := B.few
  induction j with
  | zero =>
    intro n k s c x hk Sc H hr
    have : k = devs.length := by omega
    subst this
    unfold Drive.dev at hr; rw [if_neg (by rw [lt64, Sc.many]; simp; omega)] at hr
    exact ⟨n, Int.le_refl _, s, c, x, rfl, H, Sc, hr⟩
  | succ j ih =>
    intro n k s c x hk Sc H hr
    obtain ⟨m, hm, s2, c2, x2, d2, H2, S2, g⟩ := device_ok R B (by omega) Sc H hr
    obtain ⟨m3, hm3, s3, c3, x3, d3, r⟩ := ih (by omega) S2 H2 g
    exact ⟨m3, by omega, s3, c3, x3, d3.trans d2, r⟩
/-! ## What the start leaves is what the rest needs -/
theorem upTo_all (O : Outside) (devs : List Device) : found O devs = (upTo O devs devs.length).take 255 := by unfold found upTo; rw [List.take_of_length_le (l := devs.zipIdx) (by simp)]
theorem from_device {O devs e} {k : Nat} (h : e ∈ upTo O devs k) : ∃ i, ∃ hi : i < devs.length, volumeOf O i devs[i] = some e := by
  obtain ⟨⟨d, i⟩, h1, h2⟩ := List.mem_filterMap.1 h
  have h3 := List.mem_zipIdx (List.mem_of_mem_take h1)
  exact ⟨i, by omega, by have := h3.2.2; simp only [Nat.sub_zero] at this; rw [← this]; exact h2⟩
theorem count_lt (n : Nat) : count n < 2 ^ 32 := by unfold count; split <;> omega
theorem entry_is {O i d e} (h : volumeOf O i d = some e) : e = (unread, 0, 0) ∨ d.bytes ≤ 65536 ∧ e = (⟨d.sector, true, d.bytes, count d.last⟩, UInt64.ofNat i, tablesEnd (d.sector 0)) := by
  unfold volumeOf at h; split at h
  · cases h
  split at h
  · rename_i q; split at h
    · cases h; exact .inr ⟨q.2.1, rfl⟩
    · cases h
  · cases h; exact .inl rfl
/-- the disks are steady, as the proofs of the reading need it -/
theorem steady {O S devs w0} (B : Booted O S devs w0) : Steady O (machine O devs) := by
  have key : ∀ v < min 254 (machine O devs).vols.length, ∀ D, (machine O devs).vols[v]? = some D → Volumes.refused D = none → low ((machine O devs).dev v) < O.devs ∧ ∀ s n l, O.fetch (low ((machine O devs).dev v)) s (n * 512) = some l → l = (List.range' s n).flatMap D.sector := by
    intro v hv D hD hrf
    unfold machine at hD; dsimp only at hD
    rw [List.getElem?_map] at hD; obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 hD
    have dv : (machine O devs).dev v = e.2.1 := by unfold machine; dsimp only; rw [List.getD_eq_getElem?_getD, h1]; rfl
    rw [upTo_all] at h1; obtain ⟨i, hi, h2⟩ := from_device (List.mem_of_mem_take (List.mem_of_getElem? h1))
    rcases entry_is h2 with rfl | ⟨h, rfl⟩
    · exact absurd hrf (by decide)
    · have b5 : devs[i].bytes = 512 := by
        unfold Volumes.refused at hrf; dsimp only at hrf; rw [if_neg (by decide)] at hrf; split at hrf
        · cases hrf
        · rename_i q; exact Decidable.not_not.1 fun z => q (.inl z)
      have few := B.few
      rw [dv]; dsimp only; rw [show low (UInt64.ofNat i) = i by rw [low_of _ (by simp; omega)]; simp; omega]
      exact ⟨by rw [B.devs]; exact hi, B.same i hi b5⟩
  refine ⟨by unfold machine; dsimp only; rw [List.length_map, upTo_all]; simp; omega, fun D hD => ?_, B.long, fun v hv D hD hrf => (key v hv D hD hrf).1, fun v hv D hD hrf => (key v hv D hD hrf).2⟩
  · unfold machine at hD; dsimp only at hD
    obtain ⟨e, h1, rfl⟩ := List.mem_map.1 hD
    rw [upTo_all] at h1; obtain ⟨i, hi, h2⟩ := from_device (List.mem_of_mem_take h1)
    rcases entry_is h2 with rfl | ⟨h, rfl⟩
    · exact ⟨fun _ => List.length_replicate, by decide, by decide⟩
    · exact ⟨(B.sizes _ (List.getElem_mem hi)).2.2, by show devs[i].bytes < _; omega, count_lt _⟩
theorem heads_small {O devs S w0} (B : Booted O S devs w0) : (heads (machine O devs).vols).length ≤ 4000 := by rw [heads_len _ (steady B).sound]; omega
theorem scanned_rest {O S devs w0 w c d} (B : Booted O S devs w0) (Sc : Scanned O S devs w0 devs.length w c) (dark : ∀ Y X, Y < S.look.high → X < S.look.wide → lit d Y X = some 0) : Rest S.look (machine O devs) d 0 w c := by
  have vl : (machine O devs).vols.length = min 255 (upTo O devs devs.length).length := by unfold machine; dsimp only; rw [List.length_map, upTo_all, List.length_take]
  have m9 : min 254 (machine O devs).vols.length = min 254 (upTo O devs devs.length).length := by omega
  have ft := B.font'
  have fo : slice w (FONT + 2) S.font.length = S.font := by
    have := congrArg (List.drop 2) B.font; rw [slice_drop _ _ _ _ (by omega), show 2 + S.font.length - 2 = S.font.length by omega] at this
    rw [slice_congr (w := w0) fun i i1 i2 => Sc.same i (by simp only [FONT, INFO] at *; omega) (.inr (by simp only [FONT, SEC] at *; omega)) (.inl (by simp only [FONT, ST] at *; omega))]; exact this
  have kept : Kept' S.look d w c := ⟨⟨Sc.cols, Sc.rows, Sc.w1, Sc.h1, Sc.red, fo⟩, fun h => absurd Sc.dark h, fun Y X y x _ => dark Y X y x⟩
  refine ⟨kept, ⟨kept, by rw [m9]; exact Sc.heads, ?_, fun k hk => ?_⟩, Sc.cmd, fun j hj => ⟨0, 0, ⟨?_, ?_⟩, by decide⟩⟩
  · have hh : heads (machine O devs).vols = (min 255 (upTo O devs devs.length).length).toUInt8 :: ((upTo O devs devs.length).take 254).flatMap fun e => Path.info e.1 := by
      unfold heads; rw [vl]; congr 1; unfold machine; dsimp only; rw [upTo_all, ← List.map_take, List.take_take, show min 254 255 = 254 from rfl, List.flatMap_map]
    have hl : (heads (machine O devs).vols).length = 1 + 15 * min 254 (upTo O devs devs.length).length := by rw [heads_len _ (steady B).sound, m9]
    rw [hl, hh]; exact Sc.head
  · rw [m9] at hk; rw [Sc.map k hk]
    have g : (found O devs).getD k (unread, 0, 0) = (upTo O devs devs.length).getD k (unread, 0, 0) := by rw [upTo_all, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos (by omega), ← List.getD_eq_getElem?_getD]
    unfold machine; dsimp only; rw [g]
  all_goals
    rw [zero_slice fun i i1 i2 => (Sc.same i (by simp only [CACHE, INFO] at *; omega) (.inr (by simp only [CACHE, SEC] at *; omega)) (.inr (by simp only [CACHE, ST] at *; omega))).trans (B.zero i (by simp only [CACHE, size] at *; omega) (.inr (by simp only [CACHE, INFO] at *; omega)) (.inr (by simp only [CACHE, FONT] at *; omega)))]; decide
/-- the screen of the specification, as `drive` divides this one -/
def Display.screen (S : Display) : Screen := ⟨S.look.c.toNat, S.look.r.toNat, S.w.toNat, S.h.toNat, fun l x y => (S.font.getD (((l.toNat - 32) * S.h.toNat + y) * S.w.toNat + x) 0).toNat⟩
/-- **byte `X` of line `Y` of the screen when it shows the lines `ls`**: four bytes for each point of `picture`, in the order of this screen; outside the rows it is black -/
def Display.byte (S : Display) (ls : List Line) (Y X : Nat) : UInt8 :=
  if Y < S.screen.rows * S.screen.h ∧ X < (S.screen.cols + 2) * S.screen.w * 4 then
    let c := picture S.screen ls (X / 4) Y
    (if S.order = 0 then [c.1.toUInt8, c.2.1.toUInt8, c.2.2.toUInt8, 0] else [c.2.2.toUInt8, c.2.1.toUInt8, c.1.toUInt8, 0]).getD (X % 4) 0 else 0
theorem byte_ok {O S devs w0} (B : Booted O S devs w0) (K : S.look.Ok) (h1 : 45 ≤ S.look.c.toNat) (ls : List Line) (Y X : Nat) : S.look.full (Step.gridOf S.screen ls) Y X = S.byte ls Y X := by
  unfold Look.full Display.byte
  by_cases q : Y < S.look.r.toNat * S.look.h.toNat ∧ X < S.look.line
  · rw [if_pos q, if_pos (show Y < S.screen.rows * S.screen.h ∧ X < (S.screen.cols + 2) * S.screen.w * 4 from q)]
    have F : Step.FontIs S.font S.screen := ⟨B.font'.1, fun _ _ _ _ _ _ _ => rfl⟩
    have xl : X / 4 < S.look.cells * S.look.w.toNat := by have := q.2; unfold Look.line at this; omega
    have g := Step.flat_get (fun x => S.look.dot (Pixels.cellsPixel S.look.font (Step.gridOf S.screen ls) S.look.cells S.look.w.toNat S.look.h.toNat x Y)) 4 (List.range' 0 (S.look.cells * S.look.w.toNat)) (fun x _ => dot_len _ _) (X / 4) (X % 4) (by simpa using xl) (Nat.mod_lt _ (by decide))
    rw [Nat.div_add_mod] at g; unfold Look.dots; rw [g, List.getElem_range', Nat.zero_add, Nat.one_mul]
    rw [show Pixels.cellsPixel S.look.font (Step.gridOf S.screen ls) S.look.cells S.look.w.toNat S.look.h.toNat (X / 4) Y = picture S.screen ls (X / 4) Y from Step.point_shows F (by show 0 < S.look.c.toNat; omega) K.w K.h ls (X / 4) Y q.1 xl]
    unfold Look.dot; dsimp only; by_cases o : S.order = 0
    · rw [if_pos (show S.look.red = true from decide_eq_true o), if_pos o]
    · rw [if_neg (show ¬S.look.red = true by show ¬decide _ = true; simpa using o), if_neg o]; rfl
  · rw [if_neg q, if_neg (show ¬(Y < S.screen.rows * S.screen.h ∧ X < (S.screen.cols + 2) * S.screen.w * 4) from q)]
/-- **the start leads to the first wait**, if `drive` takes the screen; if not, the machine stops. The wait comes, and the picture is there -/
theorem start_ok {O S devs w0 n out} (R : Ours O) (B : Booted O S devs w0) (h : Comes O n ⟨w0, []⟩ begin1 out) :
    (out = none ∧ ¬Suits S) ∨ S.look.Ok ∧ 45 ≤ S.look.c.toNat ∧ 6 ≤ S.look.r.toNat ∧ ∀ N, 1210 ≤ N → N < 2 ^ 50 → Waits S.look (machine O devs) 0 N n (Step.play (theDisk O (machine O devs)) N S.look.c S.look.r []) out := by
  have T := steady B
  have hv := heads_small B
  obtain ⟨m1, h1, s1, c1, d1, g1, z1, p1, W1⟩ := first_ok R B h
  rcases screen_ok R B g1 z1 p1 W1 d1 with no | ⟨K, k1, k2, m2, h2, s2, c2, x2, sz, dk, H2, S2, e, g2⟩
  · exact .inl no
  refine .inr ⟨K, k1, k2, fun N hN hN' => ?_⟩
  subst e
  obtain ⟨m3, h3, s3, c3, x3, d3, H3, S3, g3⟩ := devices_ok R B devs.length (by omega) S2 H2 g2
  rw [← d3] at dk
  have RS := scanned_rest B S3 dk
  have hz : S.screen.rows * (2 * S.screen.cols + 4) ≤ 60000 := by have := K.grid; unfold Look.row Look.cells at this; show S.look.r.toNat * (2 * S.look.c.toNat + 4) ≤ 60000; omega
  have E : On O S.look := ⟨by rw [B.shown.1]; exact Nat.le_refl _, by rw [B.shown.2]; exact Nat.le_refl _⟩
  have TK := Step.first_takes (theDisk O (machine O devs)) S.screen S.look.c S.look.r rfl rfl k1 K.cols k2 hz
  have LS := Step.loop_shows (theDisk O (machine O devs)) S.screen S.look.c S.look.r rfl rfl k1 K.cols k2 hz [] N hN
  have lz : (Step.start S.look.c S.look.r).length ≤ 100000 := by
    have : S.look.r.toNat * (2 * S.look.c.toNat + 4) ≤ 60000 := hz
    simp only [Step.start, List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
  have eq : Step.m (size4 (UInt64.toNat 0) ++ slice s3.mem EV (UInt64.toNat 0) ++ slice s3.mem ST (c3 7).toNat) = Step.call [] (Step.start S.look.c S.look.r) := by rw [S3.long, S3.state, Step.call]; exact congrArg Step.m (congrArg (· ++ _) (List.append_nil _))
  obtain ⟨m4, h4, s4, c4, v4, g4, A, d4⟩ := run_call (d := s3.drawn) R (rest_calm K hv) [] H3 trivial x3 0 (c3 7) (by rw [S3.long]; show 4 + 0 + _ ≤ _; omega) (by show (Step.m (size4 (UInt64.toNat 0) ++ slice s3.mem EV (UInt64.toNat 0) ++ slice s3.mem ST (c3 7).toNat)).length ≤ _; rw [eq]; exact (TK 0).output) RS g3
  have d4 : s4.drawn = s3.drawn := d4
  have A : Answered (Rest S.look (machine O devs) s4.drawn 0) s4 c4 v4 (Step.call [] (Step.start S.look.c S.look.r)) := by rw [d4, ← eq]; exact A
  have z : UInt64.toNat 0 = 0 := rfl
  obtain ⟨w, e, cmd', l1, l2, X⟩ := until_key E K R T hv N TK A g4 (.inl (by omega)) LS.1 (by
    show Grid S.look (Step.payload (Step.play _ N _ _ [])); rw [LS.2]; exact ⟨by rw [Step.grid_len]; rfl, Step.grid_letters S.screen (by show 0 < S.look.c.toNat; omega) _⟩)
  exact ⟨w, e, cmd', l1, by omega, X⟩
/-- **The whole machine.** `Ours`: the programs in the memory do what their Lean text says, or give up. `Booted`: the firmware and the disks do what is assumed of them. Then: whenever the machine waits for a key, after the keys `ks`, every byte of the screen is the one of the specification: the picture of the session with the keys `events ks`, on the disk `theDisk`, which is the one of Volumes.lean for the volumes `machine O devs`.
    With each key goes how many records it may take; all together fewer than 2^55. That each wait comes says `always_waits`. -/
theorem whole {O S devs w0 n out} (R : Ours O) (B : Booted O S devs w0) (ks : List (UInt64 × Nat)) (hn : total n ks < 2 ^ 55) (hr : runs O n (⟨w0, []⟩, begin1) ks = some out) :
    ∀ Y X, Y < S.high → X < 4 * S.step → lit out.1.drawn Y X = some (S.byte (shown S.screen (theDisk O (machine O devs)) (events (ks.map (·.1)))) Y X) := by
  obtain ⟨out1, h1⟩ : ∃ out1, obeys O n ⟨w0, []⟩ begin1 = some out1 := by
    cases ks with
    | nil => exact ⟨out, hr⟩
    | cons k ks => obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.1 hr; exact ⟨a, ha⟩
  have st : ∀ o, obeys O n ⟨w0, []⟩ begin1 = some o → _ := fun o h => (start_ok (out := some o) R B ⟨n, rfl, h⟩).resolve_left fun z => by cases z.1
  obtain ⟨K, k1, k2, -⟩ := st out1 h1
  have hz : S.screen.rows * (2 * S.screen.cols + 4) ≤ 60000 := by have := K.grid; unfold Look.row Look.cells at this; show S.look.r.toNat * (2 * S.look.c.toNat + 4) ≤ 60000; omega
  obtain ⟨N, hN, hN'⟩ : ∃ N, 1210 ≤ N ∧ N < 2 ^ 11 := ⟨1210, Nat.le_refl _, by decide⟩
  obtain ⟨cmd, W⟩ := keys_ok ⟨by rw [B.shown.1]; exact Nat.le_refl _, by rw [B.shown.2]; exact Nat.le_refl _⟩ K R (steady B) (heads_small B) S.screen rfl rfl k1 k2 hN ks (b := (⟨w0, []⟩, begin1)) (done := []) (cmd := 0) (fun o h => by
    obtain ⟨-, -, -, X⟩ := st o h
    obtain ⟨w, e, cmd', -, l, X⟩ := X N hN (by omega)
    cases e; exact ⟨cmd', by have : UInt64.toNat 0 = 0 := rfl; omega, X⟩) (by show 0 + _ < _; omega) hr
  intro Y X y1 x1
  rw [W.right Y X y1 x1, List.nil_append, (Step.loop_shows (theDisk O (machine O devs)) S.screen S.look.c S.look.r rfl rfl k1 K.cols k2 hz _ N hN).2, byte_ok B K k1]
/-- **It goes on.** `Ours` and `Booted` as in `whole`, and a screen that `drive` takes (`Suits`). Then for all keys, fewer than 2 ^ 44, each wait for a key comes: from the start the machine gets to the first one, and after each key to the next one. So it never stops, and no disk and no key makes it go round for ever. What is on the screen there says `whole` -/
theorem always_waits {O S devs w0} (R : Ours O) (B : Booted O S devs w0) (U : Suits S) (ks : List UInt64) (hk : ks.length < 2 ^ 44) :
    ∃ n ks' out, ks'.map (·.1) = ks ∧ runs O n (⟨w0, []⟩, begin1) ks' = some out := by
  have st : ∀ n out, Comes O n ⟨w0, []⟩ begin1 out → _ := fun n out h => (start_ok R B h).resolve_left fun z => z.2 U
  have K : S.look.Ok ∧ 45 ≤ S.look.c.toNat ∧ 6 ≤ S.look.r.toNat := by
    by_cases q : ∃ n a, obeys O n ⟨w0, []⟩ begin1 = some a
    · obtain ⟨n, a, q⟩ := q; have := st n (some a) ⟨n, rfl, q⟩; exact ⟨this.1, this.2.1, this.2.2.1⟩
    · have := st 0 none fun n => Option.eq_none_iff_forall_ne_some.2 fun a z => q ⟨n, a, z⟩; exact ⟨this.1, this.2.1, this.2.2.1⟩
  obtain ⟨K, k1, k2⟩ := K
  obtain ⟨N, hN, hN'⟩ : ∃ N, 1210 ≤ N ∧ N < 2 ^ 11 := ⟨1210, Nat.le_refl _, by decide⟩
  refine keys_go ⟨by rw [B.shown.1]; exact Nat.le_refl _, by rw [B.shown.2]; exact Nat.le_refl _⟩ K R (steady B) (heads_small B) S.screen rfl rfl k1 k2 hN ks (b := (⟨w0, []⟩, begin1)) (done := []) (cmd := 0) (fun n out h => ?_) (by
    have : UInt64.toNat 0 = 0 := rfl; have := Nat.mul_le_mul (show N ≤ 2 ^ 11 by omega) (show ks.length + 1 ≤ 2 ^ 44 by omega)
    have h : N * (ks.length + 1) < 2 ^ 55 := Nat.lt_of_le_of_ne this fun z => by have := Nat.mul_lt_mul_of_lt_of_le hN' (show ks.length + 1 ≤ 2 ^ 44 by omega) (by decide); omega
    omega)
  obtain ⟨w, e, cmd', l, -, X⟩ := (st n out h).2.2.2 N hN (by omega)
  exact ⟨w, e, cmd', l, X⟩
end Base
