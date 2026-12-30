-- SPDX-License-Identifier: GPL-2.0-only
import Below
/-! # `find` in `drive`: its records, from one directory to the next -/
namespace Base
open Volumes (Volume)
open Tree (enc question Path one_ok)
def TOD : Nat := 0x1A00000
def TXT : Nat := 0x1800000
theorem m_dirs (c : Cells) (v : List UInt8) (h : c 4 = 18) : Drive.m (seen c v) = (let k := Drive.upto (len' (seen c v)) (seen c v) 10 384 640 - 384; Drive.look (seen c v) k 2 500000 (Drive.tXT (seen c v)) (Drive.cp (seen c v) (Drive.tOD (seen c v)) (Drive.pTH (seen c v)) k [])) := by phase h
theorem m_part (c : Cells) (v : List UInt8) (h : c 4 = 19) : Drive.m (seen c v) = Drive.part (seen c v) [] := by phase h
theorem upto_same : Drive.upto = Path.upto := by
  funext n; induction n with
  | zero => rfl
  | succ n ih => funext x c i e; rw [Drive.upto, Path.upto, ih]
theorem seen_seg (c : Cells) (v : List UInt8) (h : v.length < 2 ^ 31) (e : UInt64) (he : e.toNat = 384 + v.length) : Seg (seen c v) 384 e v := by
  have l := seen_len c v
  refine ⟨by omega, ?_, by rw [he]; rfl, by omega⟩
  rw [show UInt64.toNat 384 = 384 from rfl, List.drop_eq_nil_of_le (i := e.toNat) (by omega), List.append_nil, seen, List.drop_append, bytes_len, List.drop_eq_nil_of_le (by rw [bytes_len]; omega)]; rfl
/-- only the input, the output and these cells have changed -/
def Near (w : Mem) (c : Cells) (w' : Mem) (c' : Cells) : Prop := (∀ i, 4194304 ≤ i → i < CELLS ∨ CELLS + 384 ≤ i → w' i = w i) ∧ ∀ i, i ∉ [0, 1, 4, 30] → c' i = c i
theorem Near.trans {a b c d e f} (h : Near a b c d) (h' : Near c d e f) : Near a b e f := ⟨fun i h1 h2 => (h'.1 i h1 h2).trans (h.1 i h1 h2), fun i hi => (h'.2 i hi).trans (h.2 i hi)⟩
theorem Near.off {w c w' c'} (h : Near w c w' c') (t : Nat) : Off t w c w' c' := ⟨fun i h1 h2 _ _ _ _ _ => h.1 i h1 h2, fun i hi => h.2 i (by revert i; decide)⟩
theorem Near.piece {w c w' c'} (h : Near w c w' c') (a n : Nat) (ha : CELLS + 384 ≤ a) : slice w' a n = slice w a n := slice_congr fun i i1 i2 => h.1 i (by simp only [CELLS] at ha; omega) (.inr (by omega))
/-- what `drive` does with the text `b` of a directory, when `n` bytes of paths are to come -/
def goOn (x : List UInt8) (c : Cells) (n k : Nat) : List UInt8 :=
  let a := c 28 + UInt64.ofNat k
  let q := Drive.ce x 28 a (Drive.cp x (0x200000 + UInt64.ofNat n + 1) (0x1500000 + 1 + c 28) (UInt64.ofNat k) (Drive.cp x 0x200000 0x1A00000 (UInt64.ofNat n) []))
  if n = 0 then (if c 32 < a then Drive.tell x 1 q else Drive.came x a q) else Drive.dirs x (UInt64.ofNat n) (Drive.ce x 26 (c 26 - 1) (Drive.ce x 27 (c 27 - Drive.least x (UInt64.ofNat k) (c 27)) q))
theorem behind (x : UInt64) (a b : Nat) (h : x.toNat = a + 1 + b) (h2 : a + 1 + b < 2 ^ 40) : x - UInt64.ofNat a - 1 = UInt64.ofNat b := by
  have na : (UInt64.ofNat a).toNat = a := by simp; omega
  have e : (x - UInt64.ofNat a).toNat = 1 + b := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), na]; omega
  exact UInt64.toNat_inj.1 (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [e]; show 1 ≤ 1 + b; omega)), e, show UInt64.toNat 1 = 1 from rfl]; simp; omega)
/-- the 0 behind the list of paths is looked for, piece by piece -/
theorem part_ok {O out} (R : Ours O) (a b : List UInt8) (h0 : 0 ∉ a) (hl : a.length + 1 + b.length ≤ 2097152) (f : Nat) : ∀ {n s c v} (j : Nat), a.length ≤ j + f → Goes O n out s c v → c 4 = 19 → c 0 = 0 → (c 1).toNat = a.length + 1 + b.length →
    slice s.mem OUT (a.length + 1 + b.length) = a ++ 0 :: b → (c 30).toNat = j → j ≤ a.length → v = slice s.mem (OUT + j) 60000 →
    ∃ m ≤ n, ∃ s2 c2 v2, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Near s.mem c s2.mem c2 ∧ slice s2.mem OUT (a.length + 1 + b.length) = a ++ 0 :: b ∧ Comes O m s2 (goOn (seen c2 v2) c2 a.length b.length) out := by
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro n s c v j hf ⟨H, hr⟩ h4 hc0 h1 ho h30 hj hv
    have vl : v.length = 60000 := by rw [hv, slice_len]
    have S := seen_seg c v (by omega) 60384 (by rw [vl]; rfl)
    have fu : v.length ≤ len' (seen c v) := by rw [len', seen_len]; omega
    obtain ⟨u1, u2⟩ := Path.upto_eq 0 v _ _ _ _ S fu
    rw [show (0 : UInt8).toUInt64 = 0 from rfl, ← upto_same] at u1 u2
    rw [m_part _ _ h4] at hr; unfold Drive.part at hr; dsimp only at hr
    generalize hi : Drive.upto (len' (seen c v)) (seen c v) 0 384 60384 = i at hr u1 u2
    have i1 := u1.le; have i2 := u2.le
    rw [show UInt64.toNat 384 = 384 from rfl] at i1; rw [show UInt64.toNat 60384 = 60384 by decide] at i2
    have lt := (List.takeWhile_sublist (l := v) (· != 0)).length_le
    -- the piece holds what is left of the list, and the 0 perhaps
    have vd : ∀ q < 60000, j + q < a.length + 1 + b.length → v[q]? = (a ++ 0 :: b)[j + q]? := fun q h1 h2 => by
      rw [hv, slice_get? _ _ _ _ h1, ← ho, slice_get? _ _ _ _ h2, Nat.add_assoc]
    have n0 : ∀ q (h : q < a.length), a[q] ≠ 0 := fun q h z => h0 (by rw [← z]; exact List.getElem_mem h)
    rw [g_seen _ _ 0 (by decide), g_seen _ _ 1 (by decide), g_seen _ _ 30 (by decide), g_seen _ _ 28 (by decide), g_seen _ _ 32 (by decide), g_seen _ _ 27 (by decide), g_seen _ _ 26 (by decide)] at hr
    simp only [show UInt64.toNat 0 = 0 from rfl, show UInt64.toNat 1 = 1 from rfl, show UInt64.toNat 30 = 30 from rfl, show UInt64.toNat 28 = 28 from rfl, show UInt64.toNat 32 = 32 from rfl, show UInt64.toNat 27 = 27 from rfl, show UInt64.toNat 26 = 26 from rfl, hc0] at hr
    have i3 : (i - 384).toNat = (v.takeWhile (· != 0)).length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [show UInt64.toNat 384 = 384 from rfl]; omega)), show UInt64.toNat 384 = 384 from rfl]; omega
    have i4 : (c 30 + (i - 384)).toNat = j + (v.takeWhile (· != 0)).length := by rw [UInt64.toNat_add, h30, i3]; omega
    by_cases z : a.length - j < 60000
    · have e : v.takeWhile (· != 0) = a.drop j := by
        have e1 : v = a.drop j ++ 0 :: v.drop (a.length - j + 1) := by
          apply List.ext_getElem?; intro q; have ld : (a.drop j).length = a.length - j := List.length_drop
          by_cases q1 : q < a.length - j
          · rw [vd q (by omega) (by omega), List.getElem?_append_left (by omega), List.getElem?_append_left (by omega), List.getElem?_drop]
          · rw [List.getElem?_append_right (by omega), List.length_drop]
            by_cases q2 : q = a.length - j
            · rw [vd q (by omega) (by omega), List.getElem?_append_right (by omega), show j + q - a.length = 0 by omega, show q - (a.length - j) = 0 by omega]; rfl
            · obtain ⟨r, hr⟩ : ∃ r, q - (a.length - j) = r + 1 := ⟨q - (a.length - j) - 1, by omega⟩
              rw [hr, List.getElem?_cons_succ, List.getElem?_drop]; congr 1; omega
        rw [e1, List.takeWhile_append_of_pos, List.takeWhile_cons, if_neg (by decide), List.append_nil]
        intro q hq; simp only [bne_iff_ne]; rintro rfl; exact h0 (List.mem_of_mem_drop hq)
      rw [e, List.length_drop] at i4 i1
      have nn : c 30 + (i - 384) = UInt64.ofNat a.length := UInt64.toNat_inj.1 (by rw [i4]; simp; omega)
      have na : (UInt64.ofNat a.length).toNat = a.length := by simp; omega
      have k1 := behind (c 1) a.length b.length h1 (by omega)
      rw [nn, k1, if_neg (by simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq, UInt64.le_iff_toNat_le]; rw [h1, na]; omega),
        if_neg (by rw [beq_iff_eq]; intro q; rw [q, show UInt64.toNat 60384 = 60384 by decide] at i1; omega)] at hr
      refine ⟨n, Int.le_refl _, s, c, v, rfl, H, ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, ho, ?_⟩
      unfold goOn; dsimp only
      rw [show (UInt64.ofNat a.length == 0) = decide (a.length = 0) by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, na]; rfl] at hr
      simp only [decide_eq_true_eq, oUT_eq, eVE_eq, tOD_eq] at hr; exact hr
    · have e : v.takeWhile (· != 0) = v := by
        rw [← List.append_nil v, List.takeWhile_append_of_pos, List.takeWhile_nil]; intro q hq
        obtain ⟨r, r1, r2⟩ := List.getElem_of_mem hq
        have w := vd r (by omega) (by omega); rw [List.getElem?_eq_getElem r1, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega), Option.some.injEq, r2] at w
        simp only [bne_iff_ne]; rw [w]; exact n0 _ (by omega)
      rw [e, vl] at i4 i1
      have ie : i = 60384 := UInt64.toNat_inj.1 (by rw [← i1.1]; rfl)
      rw [if_neg (by simp only [bne_self_eq_false, Bool.false_or, decide_eq_true_eq, UInt64.le_iff_toNat_le]; rw [h1, i4]; omega), if_pos (by rw [ie]; rfl), nxt_app, oUT_eq, ce_0] at hr
      have ad : (0x200000 + (c 30 + (i - 384))).toNat = OUT + (j + 60000) := by rw [UInt64.toNat_add, i4, show UInt64.toNat 0x200000 = 2097152 by decide]; simp only [OUT]; omega
      have z6 : UInt64.toNat 60000 = 60000 := by simp only [UInt64.reduceToNat]
      have p0 : (0x200000 + (c 30 + (i - 384))).toNat + UInt64.toNat 60000 ≤ size := by rw [ad, z6]; simp only [OUT, size]; omega
      have p2 : 2097152 ≤ (0x200000 + (c 30 + (i - 384))).toNat := by rw [ad]; simp only [OUT]; omega
      have p3 : (0x200000 + (c 30 + (i - 384))).toNat + UInt64.toNat 60000 ≤ CELLS := by simp only [OUT, CELLS] at ad ⊢; omega
      obtain ⟨m, hm, s2, r1, r2, r3⟩ := run_part (d := s.drawn) R [.ce 30 (c 30 + (i - 384))] H ⟨⟨by show UInt64.toNat 30 < 48; decide, trivial⟩, trivial⟩ _ 19 (0x200000 + (c 30 + (i - 384))) 60000 p0 (by rw [z6]; decide) (.inr p2) (.inr (.inl p3)) hr
      have ef : effect O (s.mem, c) [.ce 30 (c 30 + (i - 384))] = (write s.mem (CELLS + 240) (word (c 30 + (i - 384))), set c 30 (c 30 + (i - 384))) := rfl
      rw [ef] at r1 r2; dsimp only at r1 r2
      have W : ∀ q, 2097152 ≤ q → q < CELLS ∨ CELLS + 384 ≤ q → s2.mem q = s.mem q := fun q q1 q2 => by rw [r2.at q q1 q2, write_off _ _ _ _ (by rw [word_len]; omega)]
      have so : ∀ p n, OUT ≤ p → p + n ≤ CELLS → slice s2.mem p n = slice s.mem p n := fun p n p1 p2 => slice_congr fun q q1 q2 => W q (by simp only [OUT] at p1; omega) (.inl (by omega))
      have ne : ∀ q, q ≠ 4 → q ≠ 30 → set (set c 30 (c 30 + (i - 384))) 4 19 q = c q := fun q q1 q2 => by rw [set_other _ _ _ _ q1, set_other _ _ _ _ q2]
      have pl : ∀ n, n = UInt64.toNat 60000 → slice (write s.mem (CELLS + 240) (word (c 30 + (i - 384)))) (0x200000 + (c 30 + (i - 384))).toNat n = slice s2.mem (OUT + (j + 60000)) n := fun n hn => by
        rw [ad, slice_other _ _ _ _ _ (.inl (by simp only [OUT, CELLS] at p3 ad ⊢; omega)), so _ _ (by omega) (by simp only [OUT, CELLS] at p3 ad ⊢; omega)]
      have sl := (pl _ rfl).trans (congrArg _ z6)
      obtain ⟨m', hm', s3, c3, v3, d3, H3, N3, o3, g3⟩ := ih (f - 60000) (by omega) (j + 60000) (by omega) r1 (set_same ..) (by rw [ne 0 (by decide) (by decide)]; exact hc0) (by rw [ne 1 (by decide) (by decide)]; exact h1)
        (by rw [so _ _ (Nat.le_refl _) (by simp only [OUT, CELLS]; omega)]; exact ho) (by rw [set_other _ _ _ _ (by decide), set_same]; exact i4) (by omega)
        sl
      exact ⟨m', by omega, s3, c3, v3, by rw [d3, r3]; rfl, H3, Near.trans ⟨fun q q1 q2 => W q (by omega) q2, fun q hq => ne q (fun z => hq (by rw [z]; decide)) (fun z => hq (by rw [z]; decide))⟩ N3, o3, g3⟩
/-- the question for `tree`, as it is put together -/
theorem packed (w : Mem) (h l z t : List UInt8) (hh : h.length = 8) (hz : z.length = 8) (z0 : z.getD 0 0 = 0) : slice (write (write (write (write w 0 h) 6 l) (6 + l.length) z) (7 + l.length) t) 0 (7 + l.length + t.length) = h.take 6 ++ (l ++ 0 :: t) := by
  have e1 : slice (write (write (write (write w 0 h) 6 l) (6 + l.length) z) (7 + l.length) t) 0 6 = h.take 6 := by
    rw [slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega))]; have := slice_part w 0 0 6 h (by omega); simpa using this
  have e2 : slice (write (write (write (write w 0 h) 6 l) (6 + l.length) z) (7 + l.length) t) 6 l.length = l := by
    rw [slice_other _ _ _ _ _ (.inl (by omega)), slice_other _ _ _ _ _ (.inl (by omega)), slice_write]
  have e3 : slice (write (write (write (write w 0 h) 6 l) (6 + l.length) z) (7 + l.length) t) (6 + l.length) 1 = [0] := by
    rw [slice_other _ _ _ _ _ (.inl (by omega))]; have := slice_part (write (write w 0 h) 6 l) (6 + l.length) 0 1 z (by omega); rw [Nat.add_zero] at this; rw [this]
    cases z with | nil => simp at hz | cons a z => have : a = 0 := z0; subst this; rfl
  rw [show 7 + l.length + t.length = 6 + (l.length + (1 + t.length)) by omega, slice_append, slice_append, slice_append, Nat.zero_add, e1, e2, e3, show 6 + l.length + 1 = 7 + l.length by omega, slice_write]; rfl
theorem tree_head (y : Bool) (c26 c27 : UInt64) (k room : Nat) (h26 : c26.toNat = k) (h27 : c27.toNat = room) (hk : k < 1000) (hroom : room ≤ 500000) :
    (word ((if y then (1 : UInt64) else 0) + c26 / 256 * 256 + c26 % 256 * 65536 + c27 / 65536 * 16777216 + c27 / 256 % 256 * 4294967296 + c27 % 256 * 1099511627776)).take 6 = [if y then 1 else 0, (k / 256).toUInt8, k.toUInt8, (room / 65536).toUInt8, (room / 256).toUInt8, room.toUInt8] := by
  have y0 : ∃ q : Nat, q ≤ 1 ∧ (if y then (1 : UInt64) else 0).toNat = q ∧ q.toUInt8 = if y then 1 else 0 := by cases y; exact ⟨0, by omega, rfl, rfl⟩; exact ⟨1, by omega, rfl, rfl⟩
  obtain ⟨q, q1, q2, q3⟩ := y0
  rw [head_word q (k / 256) (k % 256) (room / 65536) (room / 256 % 256) (room % 256) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ (by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_div, UInt64.toNat_mod, h26, h27, q2, UInt64.reduceToNat]; omega)]
  have md : ∀ m : Nat, (m % 256).toUInt8 = m.toUInt8 := fun m => UInt8.toNat_inj.1 (by simp [Nat.toUInt8])
  rw [md, md, md, q3]; rfl
theorem tree_ok {O n s c x out} (R : Ours O) {k room : Nat} {p : Text} {todo : List Text} {t : Option Text} {a b : List UInt8} (H : Holds s.mem c) (hl : slice s.mem TOD (enc (p :: todo)).length = enc (p :: todo)) (ht : slice s.mem TXT (t.getD []).length = t.getD [])
    (h26 : (c 26).toNat = k) (h27 : (c 27).toNat = room) (h29 : (c 29).toNat = (enc (p :: todo)).length) (g26 : Drive.g x 26 = c 26) (g27 : Drive.g x 27 = c 27) (g29 : Drive.g x 29 = c 29) (hk : k < 1000) (hroom : room ≤ 500000)
    (hq : (question k room p todo t).length ≤ 2 ^ 20) (hm' : Tree.m (question k room p todo t) = a ++ [0] ++ b) (h0 : 0 ∉ a) (hr : Comes O n s (Drive.tree x (if t.isSome then 1 else 0) (UInt64.ofNat (t.getD []).length) []) out) :
    ∃ m < n, ∃ s2 c2 v2, s2.drawn = s.drawn ∧ Holds s2.mem c2 ∧ Near s.mem c s2.mem c2 ∧
      if O.program 14 (question k room p todo t) = none then Comes O m s2 (Drive.tell (seen c2 v2) 0 []) out else
        slice s2.mem OUT (a.length + 1 + b.length) = a ++ 0 :: b ∧ Comes O m s2 (goOn (seen c2 v2) c2 a.length b.length) out := by
  have ql : (question k room p todo t).length = 7 + (enc (p :: todo)).length + (t.getD []).length := by simp only [question, List.length_cons, List.length_append]; omega
  have qe : ∀ hd : List UInt8, hd = [if t.isSome then 1 else 0, (k / 256).toUInt8, k.toUInt8, (room / 65536).toUInt8, (room / 256).toUInt8, room.toUInt8] → hd ++ (enc (p :: todo) ++ 0 :: t.getD []) = question k room p todo t := fun hd h => by rw [h]; rfl
  unfold Drive.tree at hr; dsimp only at hr
  rw [g26, g27, g29] at hr
  generalize hT : t.getD [] = T at *
  generalize hL : enc (p :: todo) = L at *
  have nT : (UInt64.ofNat T.length).toNat = T.length := by simp; omega
  have s1 : (7 + c 29).toNat = 7 + L.length := by rw [UInt64.toNat_add, h29]; show (7 + L.length) % _ = _; omega
  have s0 : (6 + c 29).toNat = 6 + L.length := by rw [UInt64.toNat_add, h29]; show (6 + L.length) % _ = _; omega
  have s2 : (7 + c 29 + UInt64.ofNat T.length).toNat = 7 + L.length + T.length := by rw [UInt64.toNat_add, s1, nT]; omega
  rw [if_neg (by rw [lt64, s2, show UInt64.toNat 1048576 = 2 ^ 20 by decide]; omega), nxt_app, oUT_eq, tOD_eq, tXT_eq, pk_0, cp_b, pk_b, cp_b, run_b, ce_b] at hr
  simp only [List.cons_append, nil_app'] at hr
  generalize hW : (if t.isSome then (1 : UInt64) else 0) + c 26 / 256 * 256 + c 26 % 256 * 65536 + c 27 / 65536 * 16777216 + c 27 / 256 % 256 * 4294967296 + c 27 % 256 * 1099511627776 = W at hr
  have wd := tree_head t.isSome (c 26) (c 27) k room h26 h27 hk hroom
  rw [hW] at wd
  have l0 : low 0 = 0 := rfl
  have l6 : low 6 = 6 := rfl
  have lD : low 0x1A00000 = TOD := rfl
  have lX : low 0x1800000 = TXT := rfl
  have l14 : low 14 = 14 := rfl
  have a1 : low (c 29) = L.length := by rw [low_of _ (by omega), h29]
  have a2 : low (6 + c 29) = 6 + L.length := by rw [low_of _ (by omega), s0]
  have a3 : low (7 + c 29) = 7 + L.length := by rw [low_of _ (by omega), s1]
  have a4 : low (UInt64.ofNat T.length) = T.length := by rw [low_of _ (by omega), nT]
  have a5 : low (7 + c 29 + UInt64.ofNat T.length) = 7 + L.length + T.length := by rw [low_of _ (by omega), s2]
  have wl := word_len
  generalize hw4 : write (write (write (write s.mem 0 (word W)) 6 L) (6 + L.length) (word 0)) (7 + L.length) T = w4
  have pk := packed s.mem (word W) L (word 0) T (wl W) (wl 0) rfl
  rw [hw4, wd, qe _ rfl] at pk
  have ef : effect O (s.mem, c) [.pk 0 W, .cp 0x1A00000 6 (c 29), .pk (6 + c 29) 0, .cp 0x1800000 (7 + c 29) (UInt64.ofNat T.length), .prog 14 (7 + c 29 + UInt64.ofNat T.length), .ce 30 0] =
      (write (after w4 (O.program 14 (question k room p todo t))) (CELLS + 240) (word 0), set (ran c (O.program 14 (question k room p todo t))) 30 0) := by
    simp only [effect, Act.on, l0, l6, lD, lX, l14, a1, a2, a3, a4, a5]
    rw [slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), hl, slice_other _ _ _ _ _ (.inr (by rw [wl]; simp only [TXT]; omega)), slice_other _ _ _ _ _ (.inr (by simp only [TXT]; omega)), slice_other _ _ _ _ _ (.inr (by rw [wl]; decide)), ht, hw4, pk]; rfl
  have fine : allFine O (s.mem, c) [.pk 0 W, .cp 0x1A00000 6 (c 29), .pk (6 + c 29) 0, .cp 0x1800000 (7 + c 29) (UInt64.ofNat T.length), .prog 14 (7 + c 29 + UInt64.ofNat T.length), .ce 30 0] :=
    ⟨⟨.inr (by rw [l0]; decide), by show low 0 + 8 ≤ _; decide⟩, ⟨.inr (by rw [l6, a1]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lD, l6, a1]; simp only [TOD, size] at *; omega⟩, ⟨.inr (by rw [a2]; simp only [CELLS]; omega), by show low _ + 8 ≤ _; rw [a2]; simp only [size]; omega⟩, ⟨.inr (by rw [a3, a4]; simp only [CELLS]; omega), by show (low _ + low _ ≤ _ ∧ low _ + low _ ≤ _) ∧ (low _ + low _ ≤ low _ ∨ low _ + low _ ≤ low _); rw [lX, a3, a4]; simp only [TXT, size] at *; omega⟩, ⟨by show low 14 ≠ 15 ∧ low 14 < MANY; rw [l14]; decide, by show low _ ≤ _; rw [a5]; omega⟩, ⟨by show UInt64.toNat 30 < 48; decide, trivial⟩, trivial⟩
  have z6 : UInt64.toNat 60000 = 60000 := by simp only [UInt64.reduceToNat]
  obtain ⟨m, hm, s3, r1, r2, r3⟩ := run_part (d := s.drawn) R _ H fine x 19 0x200000 60000 (by decide) (by omega) (.inr (by decide)) (.inr (.inl (by rw [z6]; decide))) hr
  have r3 : s3.drawn = s.drawn := r3
  rw [ef] at r1 r2; dsimp only at r1 r2
  have H4 : Holds w4 c := by
    rw [← hw4]; exact (((H.other _ _ (.inr (by rw [wl]; decide))).other _ _ (.inr (by simp only [CELLS]; omega))).other _ _ (.inr (by rw [wl]; simp only [CELLS]; omega))).other _ _ (.inr (by simp only [CELLS]; omega))
  obtain ⟨-, b2, b3⟩ := after_holds H4 (O.program 14 (question k room p todo t)) (R.short 14 _)
  have pr := R.tree (question k room p todo t)
  have N1 : Near s.mem c s3.mem (set (set (ran c (O.program 14 (question k room p todo t))) 30 0) 4 19) := by
    refine ⟨fun i i1 i2 => ?_, fun i hi => ?_⟩
    · rw [r2.at i (by omega) i2, write_off _ _ _ _ (by rw [wl]; omega), b2.at i i1 i2, ← hw4, write_off _ _ _ _ (by omega), write_off _ _ _ _ (by rw [wl]; omega), write_off _ _ _ _ (by omega), write_off _ _ _ _ (by rw [wl]; omega)]
    · rw [set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)]
      cases O.program 14 (question k room p todo t) <;> (rw [ran, set_other _ _ _ _ fun z => hi (by rw [z]; decide), set_other _ _ _ _ fun z => hi (by rw [z]; decide)])
  cases res : O.program 14 (question k room p todo t) with
  | none =>
    rw [res] at r1 N1
    obtain ⟨r0, r1⟩ := r1
    rw [m_part _ _ (set_same ..)] at r1; unfold Drive.part at r1; dsimp only at r1
    rw [if_pos (by rw [g_seen _ _ 0 (by decide), show UInt64.toNat 0 = 0 from rfl, set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_same]; simp)] at r1
    exact ⟨m, hm, s3, _, _, r3, r0, N1, by rw [if_pos rfl]; exact r1⟩
  | some o =>
    rw [res] at r1 r2 b2 b3 N1 pr
    have oe : o = a ++ 0 :: b := by rw [pr o rfl, hm']; simp
    have ol : o.length = a.length + 1 + b.length := by rw [oe]; simp; omega
    have ob := R.short 14 _ _ res
    have oo : slice s3.mem OUT o.length = o := by
      rw [slice_congr (w := after w4 (some o)) fun i i1 i2 => by rw [r2.at i (by simp only [OUT] at i1; omega) (.inl (by simp only [OUT, CELLS] at *; omega)), write_off _ _ _ _ (by rw [wl]; simp only [OUT, CELLS] at *; omega)]]; exact b3 o rfl
    rw [ol, oe] at oo
    have v0 : slice (write (after w4 (some o)) (CELLS + 240) (word 0)) (UInt64.toNat 0x200000) (UInt64.toNat 60000) = slice s3.mem (OUT + 0) 60000 := by
      rw [z6]; exact (slice_congr fun i i1 i2 => r2.at i i1 (.inl (Nat.lt_trans i2 (by decide)))).symm
    obtain ⟨m', hm', s4, c4, v4, d4, H4, N4, o4, g4⟩ := part_ok (n := m) R a b h0 (by omega) a.length 0 (by omega) r1 (set_same ..) (by rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), ran, set_other _ _ _ _ (by decide), set_same])
      (by rw [set_other _ _ _ _ (by decide), set_other _ _ _ _ (by decide), ran, set_same]; simp; omega) oo (by rw [set_other _ _ _ _ (by decide), set_same]; rfl) (by omega) v0
    exact ⟨m', by omega, s4, c4, v4, by rw [d4, r3], H4, N1.trans N4, by rw [if_neg (by simp)]; exact ⟨o4, g4⟩⟩
end Base
