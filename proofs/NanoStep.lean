-- SPDX-License-Identifier: GPL-2.0-only
import NanoDir
/-! # nano = Lean, 23: the program looks at one place more -/
namespace Files
open Fat (At le Vol ok first vol isDir cluster)
variable {x : List UInt8} {n : Nat} {D : Disk} {V : Vol}
/-- one place, as in `places` -/
def step1 (x : List UInt8) (q s i p : UInt64) (b : Buf) : Buf :=
  if bget b 33 == 1 then b else
  if bget b 32 == 1 then bset (bset (bset (bset b 33 1) 34 s) 35 i) 36 (rd x p) else
  let t := bget b 37 + 1
  let c := bset b 37 t
  let h := bget c 38
  if rd x p == 0 then bset (Change.room s i 1 h c) 32 1 else
  if rd x p == 0xE5 then bset (bset (Change.room s i 0 h c) 38 0) 48 0 else
  let d := bset c 38 (if rd x (p + 11) &&& 63 == 15 && rd x (p + 13) == bget c 42 then 1 else 0)
  let y := if rd x (p + 11) &&& 8 == 0 && Change.same 11 x p q == 1 then Change.here x s i p d else d
  let w := if bget y 38 == 1 then bget y 48 + 1 else 0
  let z := bget y 55 + (if Change.g x 47 == 3 && rd x (p + 11) &&& 8 == 0 && Change.same 11 x p (Change.nam x) == 1 then 1 else 0)
  bset (bset y 48 w) 55 z
theorem places_done (m : Nat) {b : Buf} (h : nb b 33 = 1) (x q s i p) : Change.places m x q s i p b = b := by
  cases m with
  | zero => rfl
  | succ m => unfold Change.places; rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact h)]
theorem places_step (m : Nat) {b : Buf} (l : 64 ≤ b.length) (x q s i p) : Change.places (m + 1) x q s i p b = Change.places m x q s (i + 1) (p + 32) (step1 x q s i p b) := by
  unfold step1; conv => lhs; unfold Change.places
  split
  · rename_i h; rw [places_done]; rw [beq_iff_eq, u64_nat] at h; exact h
  · split
    · rw [places_done]; simp [nbs, set_len, l]
    · dsimp only; split
      · rfl
      · split <;> rfl
/-- only these numbers move -/
def Moves (b b' : Buf) : Prop := b'.length = b.length ∧ ∀ j, j ∉ moved → nb b' j = nb b j
theorem Moves.refl (b) : Moves b b := ⟨rfl, fun _ _ => rfl⟩
theorem Moves.trans {b b' b''} (A : Moves b b') (B : Moves b' b'') : Moves b b'' := ⟨B.1.trans A.1, fun j h => (B.2 j h).trans (A.2 j h)⟩
theorem Moves.set (b : Buf) {i : UInt64} (h : i.toNat ∈ moved) (v : UInt64) : Moves b (bset b i v) := ⟨set_len _ _ _, fun j hj => nb_other _ (by rintro rfl; exact hj h) _⟩
theorem Last.skip {a X b p} (H : Last D a X b) (h : isA D a p = false) : Last D a (X ++ [p]) b := fun X1 q X2 e hq f => by
  rcases List.eq_nil_or_concat X2 with e2 | ⟨X3, r, e2⟩
  · subst e2; have := (List.append_inj' e rfl).2; injection this with this _; rw [this, hq] at h; cases h
  · rw [List.concat_eq_append] at e2; subst e2
    rw [show X1 ++ q :: (X3 ++ [r]) = (X1 ++ q :: X3) ++ [r] by simp] at e
    exact H X1 q X3 (List.append_inj' e rfl).1 hq (by rw [List.filter_append] at f; exact (List.append_eq_nil_iff.1 f).1)
/-- a place without the names -/
theorem Hits.skip {a c X b p} (H : Hits D a c X b) (h : isA D a p = false) (h' : ∀ c', c = some c' → isA D c' p = false) : Hits D a c (X ++ [p]) b := by
  refine ⟨by rw [H.often, List.filter_append]; simp [h], ?_, H.last.skip h⟩
  rw [H.other]; cases c with
    | none => rfl
    | some c => simp only [newOf, List.filter_append]; simp [h' c rfl]
/-- a place with the name -/
theorem Hits.more {a c X b b' p} (H : Hits D a c X b) (h : isA D a p = true) (o : nb b' 18 = nb b 18 + 1) (o' : nb b' 55 = newOf D c (X ++ [p]))
    (l : nb b' 19 = p.1 ∧ nb b' 20 = p.2 ∧ nb b' 21 = cluster (row D p) ∧ nb b' 22 = le (row D p) 28 4 ∧ nb b' 23 = ((row D p).getD 11 0).toNat ∧ nb b' 49 = run' D a X ∧ ∀ h ≤ X.length, Spots X p h (nb b' 53) (nb b' 54)) : Hits D a c (X ++ [p]) b' := by
  refine ⟨by rw [o, H.often, List.filter_append]; simp [h], o', fun X1 q X2 e hq f => ?_⟩
  rcases List.eq_nil_or_concat X2 with e2 | ⟨X3, r, e2⟩
  · subst e2; obtain ⟨e1, e3⟩ := List.append_inj' e rfl; injection e3 with e3 _; subst e1; subst e3; exact l
  · rw [List.concat_eq_append] at e2; subst e2
    rw [show X1 ++ q :: (X3 ++ [r]) = (X1 ++ q :: X3) ++ [r] by simp] at e
    have := (List.append_inj' e rfl).2; injection this with this _; subst this; rw [List.filter_append] at f; simp [h] at f
theorem and8 (r : UInt8) : (r.toUInt64 &&& 8 == 0) = decide (r &&& 8 = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt64.toNat_and, UInt8.toNat_and]; exact Iff.rfl
theorem and63 (r : UInt8) : (r.toUInt64 &&& 63 == 15) = decide (r &&& 63 = 15) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← UInt64.toNat_inj, ← UInt8.toNat_inj, UInt64.toNat_and, UInt8.toNat_and]; exact Iff.rfl
/-- the names that are looked for, in the input -/
structure Names (x : List UInt8) (q : UInt64) (a : Name) (c : Option Name) : Prop where
  small : x.length < 2 ^ 42
  len : a.length = 11
  here : At x q.toNat a
  other : (c = none ∧ nr x 47 ≠ 3) ∨ ∃ c', c = some c' ∧ nr x 47 = 3 ∧ c'.length = 11 ∧ At x (Change.nam x).toNat c'
theorem run_le (a : Name) (X : List (Nat × Nat)) : run' D a X ≤ X.length := by
  unfold run'; have := (List.takeWhile_prefix (l := X.reverse) (fun p => pieceB a (slotOf D p))).length_le; simpa using this
/-- **One place more** -/
theorem step_scan {q s i p : UInt64} {a : Name} {c : Option Name} (N : Names x q a c) (rl : (row D (s.toNat, i.toNat)).length = 32) (hr : At x p.toNat (row D (s.toNat, i.toNat)))
    {P : List (Nat × Nat)} {b : Buf} (l : 64 ≤ b.length) (short : P.length < 2 ^ 40) (sum : nb b 42 = (Dir.sumOf a).toNat) (sp : ∀ h ≤ P.length, Spots P (s.toNat, i.toNat) h (nb b 51) (nb b 52)) (H : Scan D a c P b) :
    Scan D a c (P ++ [(s.toNat, i.toNat)]) (step1 x q s i p b) ∧ Moves b (step1 x q s i p b) := by
  have hx := N.small
  generalize hz : (s.toNat, i.toNat) = z at rl hr sp ⊢
  have z1 : s.toNat = z.1 := by rw [← hz]
  have z2 : i.toNat = z.2 := by rw [← hz]
  have b0 := Fat.At.byte hr hx 0 (by rw [rl]; decide); rw [UInt64.add_zero] at b0
  have b0 : rd x p = (e0 (slotOf D z)).toUInt64 := b0
  have b11 : rd x (p + 11) = ((row D z).getD 11 0).toUInt64 := Fat.At.byte hr hx 11 (by rw [rl]; decide)
  have b13 : rd x (p + 13) = ((row D z).getD 13 0).toUInt64 := Fat.At.byte hr hx 13 (by rw [rl]; decide)
  unfold step1
  rcases H with L | ⟨X, w, Y, rfl, O⟩
  · rw [if_neg (by rw [beq_iff_eq, u64_nat]; have := L.on.2; rw [show (bget b 33).toNat = nb b 33 from rfl, this]; decide), if_neg (by rw [beq_iff_eq, u64_nat]; have := L.on.1; rw [show (bget b 32).toNat = nb b 32 from rfl, this]; decide)]
    dsimp only
    have t1 : (bget b 37 + 1).toNat = P.length + 1 := by rw [UInt64.toNat_add, show (bget b 37).toNat = nb b 37 from rfl, L.count]; simp only [UInt64.reduceToNat]; omega
    generalize hc : bset b 37 (bget b 37 + 1) = d
    have dl : d.length = b.length := by rw [← hc, set_len]
    have dk : ∀ j, j ≠ 37 → nb d j = nb b j := fun j hj => by rw [← hc]; exact nb_other _ (by simpa using hj) _
    have d37 : nb d 37 = P.length + 1 := by rw [← hc, nbs l (by decide)]; exact t1
    have Md : Moves b d := by rw [← hc]; exact .set _ (by decide) _
    have R0 : Rooms a (cands (P.map (slotOf D))) d := L.rooms.keep fun j hj => dk j (by rintro rfl; revert hj; decide)
    have H0 : Hits D a c P d := L.hits.keep fun j hj => dk j (by rintro rfl; revert hj; decide)
    have hh : ∀ y : Slot, bget d 38 = 0 ↔ goodB a (y, (P.map (slotOf D)).getLast?) = true := fun y => by
      rw [← UInt64.toNat_inj, show (bget d 38).toNat = nb d 38 from rfl, dk 38 (by decide), L.piece, List.getLast?_map]; cases P.getLast? with
      | none => simp [goodB]
      | some r => simp only [Option.map_some, goodB]; by_cases h : pieceB a (slotOf D r) = true <;> simp [h]
    have cs := cands_snoc (P.map (slotOf D)) (slotOf D z)
    have mp : (P ++ [z]).map (slotOf D) = P.map (slotOf D) ++ [slotOf D z] := by simp
    by_cases k0 : e0 (slotOf D z) = 0
    · -- the end
      rw [if_pos (by rw [b0, k0]; rfl)]
      obtain ⟨R1, l1, k1⟩ := room_says (by omega) R0 (s := s) (i := i) (w := 1) (z := slotOf D z) z1 z2 (by rw [if_pos k0]; rfl) (hh _)
      generalize Change.room s i 1 (bget d 38) d = r at R1 l1 k1
      have rk : ∀ j, j ≠ 32 → j ∉ [24, 25, 26, 27, 28, 29, 30, 31] → nb (bset r 32 1) j = nb d j := fun j h h' => by rw [nb_other _ (by simpa using h)]; exact k1 j h'
      refine ⟨.inr ⟨P, z, [], rfl, L.lives, k0, by simp [nbs, l1, dl, l], H0.keep fun j hj => rk j ?_ ?_, ?_, fun _ => ?_, by simp⟩, Md.trans ⟨by rw [set_len, l1], fun j hj => rk j ?_ ?_⟩⟩
      · rintro rfl; revert hj; decide
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega
      · rw [cs, if_pos (by simp [freeB, k0])]; exact R1.keep fun j hj => nb_other _ (by rintro rfl; revert hj; decide) _
      · rw [rk 33 (by decide) (by decide), dk 33 (by decide)]; exact L.on.2
      · rintro rfl; exact hj (by decide)
      · intro m; apply hj; simp only [moved, List.mem_cons, List.not_mem_nil, or_false] at m ⊢; omega
    · rw [if_neg (by rw [b0, show (0 : UInt64) = (0 : UInt8).toUInt64 from rfl, byte_is]; simpa using k0)]
      have lives : ∀ p ∈ P ++ [z], e0 (slotOf D p) ≠ 0 := fun p m => by
        rcases List.mem_append.1 m with m | m
        · exact L.lives p m
        · rw [List.mem_singleton.1 m]; exact k0
      by_cases k5 : e0 (slotOf D z) = 0xE5
      · -- deleted
        rw [if_pos (by rw [b0, k5]; rfl)]
        obtain ⟨R1, l1, k1⟩ := room_says (by omega) R0 (s := s) (i := i) (w := 0) (z := slotOf D z) z1 z2 (by rw [if_neg k0]; rfl) (hh _)
        generalize Change.room s i 0 (bget d 38) d = r at R1 l1 k1
        have rk : ∀ j, j ≠ 38 → j ≠ 48 → j ∉ [24, 25, 26, 27, 28, 29, 30, 31] → nb (bset (bset r 38 0) 48 0) j = nb d j := fun j h h1 h' => by
          rw [nb_other _ (by simpa using h1), nb_other _ (by simpa using h)]; exact k1 j h'
        have pB : pieceB a (slotOf D z) = false := by unfold pieceB; rw [show (slotOf D z).e.getD 0 0 = 0xE5 from k5]; simp
        have nA : ∀ a, isA D a z = false := fun a => by
          unfold isA Dir.listed; rw [show (row D z).getD 0 0 = 0xE5 from k5]; simp
        refine ⟨.inl ⟨lives, ?_, ?_, ?_, ?_, (H0.keep fun j hj => rk j ?_ ?_ ?_).skip (nA a) fun c _ => nA c, ?_⟩, Md.trans ⟨by rw [set_len, set_len, l1], fun j hj => rk j ?_ ?_ ?_⟩⟩
        · rw [rk 32 (by decide) (by decide) (by decide), rk 33 (by decide) (by decide) (by decide), dk 32 (by decide), dk 33 (by decide)]; exact L.on
        · rw [rk 37 (by decide) (by decide) (by decide), d37]; simp
        · rw [List.getLast?_append]; simp [nbs, set_len, l1, dl, l, pB]
        · rw [run_snoc, pB]; simp [nbs, set_len, l1, dl, l]
        · rintro rfl; revert hj; decide
        · rintro rfl; revert hj; decide
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢; omega
        · rw [mp, cs, if_pos (by simp [freeB, k5])]
          exact R1.keep fun j hj => by rw [nb_other _ (by rintro rfl; revert hj; decide), nb_other _ (by rintro rfl; revert hj; decide)]
        · rintro rfl; exact hj (by decide)
        · rintro rfl; exact hj (by decide)
        · intro m; apply hj; simp only [moved, List.mem_cons, List.not_mem_nil, or_false] at m ⊢; omega
      · -- an entry
        rw [if_neg (by rw [b0, show (0xE5 : UInt64) = (0xE5 : UInt8).toUInt64 from rfl, byte_is]; simpa using k5)]
        have nf : freeB (slotOf D z) = false := by simp [freeB, k0, k5]
        have pB : (rd x (p + 11) &&& 63 == 15 && rd x (p + 13) == bget d 42) = pieceB a (slotOf D z) := by
          have e42 : bget d 42 = (Dir.sumOf a).toUInt64 := by rw [← UInt64.toNat_inj, show (bget d 42).toNat = nb d 42 from rfl, dk 42 (by decide), sum]; rfl
          rw [b11, b13, e42, and63, byte_is]; unfold pieceB Dir.piece
          have : (slotOf D z).e.getD 0 0 ≠ 0xE5 := k5
          simp only [this, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq, Bool.decide_and]; rfl
        have iA : ∀ (a : Name) (q : UInt64), a.length = 11 → At x q.toNat a → (rd x (p + 11) &&& 8 == 0 && Change.same 11 x p q == 1) = isA D a z := fun a q al h => by
          have t := hr.sub 0 11 (by rw [rl]; decide); rw [List.drop_zero, Nat.add_zero] at t
          rw [b11, and8, Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq, same_eq hx 11 p q _ a (by simp [rl]) al t h]
          unfold isA Dir.listed; have : (row D z).getD 0 0 ≠ 0xE5 := k5
          simp only [this, ne_eq, not_false_eq_true, true_and, decide_eq_true_eq]
        have o3 : (if (Change.g x 47 == 3 && rd x (p + 11) &&& 8 == 0 && Change.same 11 x p (Change.nam x) == 1) = true then (1 : UInt64) else 0).toNat = newOf D c [z] := by
          rcases N.other with ⟨rfl, h⟩ | ⟨c', rfl, h, h2, h3⟩
          · rw [if_neg]; · rfl
            rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, u64_nat]; exact fun e => h e.1.1
          · have g3 : (Change.g x 47 == 3) = true := by rw [beq_iff_eq, u64_nat]; exact h
            rw [Bool.and_assoc, g3, Bool.true_and, iA c' _ h2 h3]; unfold newOf; cases h : isA D c' z <;> simp [h]
        rw [pB, iA a q N.len N.here]
        generalize hd : bset d 38 (if pieceB a (slotOf D z) = true then 1 else 0) = f
        have fl : f.length = b.length := by rw [← hd, set_len, dl]
        have fk : ∀ j, j ≠ 38 → nb f j = nb d j := fun j hj => by rw [← hd]; exact nb_other _ (by simpa using hj) _
        have f38 : nb f 38 = if pieceB a (slotOf D z) = true then 1 else 0 := by rw [← hd, nbs (by omega) (by decide)]; cases pieceB a (slotOf D z) <;> rfl
        have often := H0.often; have h18 : nb d 18 ≤ P.length := by rw [often]; exact List.length_filter_le _ _
        have k1 : (bget f 18 + 1).toNat = nb d 18 + 1 := by rw [UInt64.toNat_add, show (bget f 18).toNat = nb f 18 from rfl, fk 18 (by decide)]; simp only [UInt64.reduceToNat]; omega
        have cl : (Change.clu x p).toNat = cluster (row D z) := clu_eq hx rl hr
        have sz : (Change.l4 x (p + 28)).toNat = le (row D z) 28 4 := hr.l4 hx 28 (by rw [rl]; decide)
        generalize hy : (if isA D a z = true then Change.here x s i p f else f) = y
        have yl : y.length = b.length := by rw [← hy]; split <;> simp [Change.here, set_len, fl]
        have yk : ∀ j, j ∉ [18, 19, 20, 21, 22, 23, 49, 53, 54] → nb y j = nb f j := fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj; rw [← hy]; split
          · unfold Change.here; dsimp only
            rw [nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega)]
          · rfl
        have w1 : (if (bget y 38 == 1) = true then bget y 48 + 1 else 0 : UInt64).toNat = run' D a (P ++ [z]) := by
          have r := run_le (D := D) a P
          have e : (bget y 38 == 1) = pieceB a (slotOf D z) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, u64_nat, show (bget y 38).toNat = nb y 38 from rfl, yk 38 (by decide), f38]; cases pieceB a (slotOf D z) <;> simp
          rw [e, run_snoc]; split
          · rw [UInt64.toNat_add, show (bget y 48).toNat = nb y 48 from rfl, yk 48 (by decide), fk 48 (by decide), dk 48 (by decide), L.runs]; simp only [UInt64.reduceToNat]; omega
          · rfl
        have w2 : (bget y 55 + if (Change.g x 47 == 3 && rd x (p + 11) &&& 8 == 0 && Change.same 11 x p (Change.nam x) == 1) = true then 1 else 0).toNat = newOf D c (P ++ [z]) := by
          rw [UInt64.toNat_add, o3, show (bget y 55).toNat = nb y 55 from rfl, yk 55 (by decide), fk 55 (by decide), H0.other]
          have : newOf D c P ≤ P.length := by cases c with | none => exact Nat.zero_le _ | some c => exact List.length_filter_le _ _
          have t1 : newOf D c [z] ≤ 1 := by cases c with | none => exact Nat.zero_le _ | some c => exact List.length_filter_le _ _
          have : newOf D c (P ++ [z]) = newOf D c P + newOf D c [z] := by cases c with | none => rfl | some c => simp [newOf, List.filter_append]
          omega
        generalize (if (bget y 38 == 1) = true then bget y 48 + 1 else 0 : UInt64) = v1 at w1 ⊢
        generalize (bget y 55 + if (Change.g x 47 == 3 && rd x (p + 11) &&& 8 == 0 && Change.same 11 x p (Change.nam x) == 1) = true then 1 else 0) = v2 at w2 ⊢
        have gk : ∀ j, j ≠ 48 → j ≠ 55 → nb (bset (bset y 48 v1) 55 v2) j = nb y j := fun j h h' => by rw [nb_other _ (by simpa using h'), nb_other _ (by simpa using h)]
        have g55 : nb (bset (bset y 48 v1) 55 v2) 55 = v2.toNat := by simp [nbs, set_len, yl, l]
        have g48 : nb (bset (bset y 48 v1) 55 v2) 48 = v1.toNat := by simp [nbs, set_len, yl, l]
        have g38 : nb (bset (bset y 48 v1) 55 v2) 38 = if pieceB a (slotOf D z) = true then 1 else 0 := by rw [gk 38 (by decide) (by decide), yk 38 (by decide), f38]
        have gd : ∀ j, j ∉ [18, 19, 20, 21, 22, 23, 38, 48, 49, 53, 54, 55] → nb (bset (bset y 48 v1) 55 v2) j = nb d j := fun j hj => by
          simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
          rw [gk j (by omega) (by omega), yk j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), fk j (by omega)]
        refine ⟨.inl ⟨lives, ?_, ?_, ?_, ?_, ?_, ?_⟩, Md.trans ⟨by simp only [set_len, yl, dl], fun j hj => gd j fun m => ?_⟩⟩
        · rw [gd 32 (by decide), gd 33 (by decide), dk 32 (by decide), dk 33 (by decide)]; exact L.on
        · rw [gd 37 (by decide), d37]; simp
        · rw [g38, List.getLast?_append]; simp
        · rw [g48, w1]
        · by_cases A : isA D a z = true
          · rw [if_pos A] at hy
            have v : ∀ j v, nb y j = v → j ≠ 48 → j ≠ 55 → nb (bset (bset y 48 v1) 55 v2) j = v := fun j v h h1 h2 => by rw [gk j h1 h2, h]
            have fb : 64 ≤ f.length := by omega
            refine H0.more A (v 18 _ ?_ (by decide) (by decide)) (by rw [g55, w2]) ⟨v 19 _ ?_ (by decide) (by decide), v 20 _ ?_ (by decide) (by decide), v 21 _ ?_ (by decide) (by decide), v 22 _ ?_ (by decide) (by decide), v 23 _ ?_ (by decide) (by decide), v 49 _ ?_ (by decide) (by decide), ?_⟩
            · rw [← hy, ← k1]; simp [Change.here, nbs, set_len, fb]
            · rw [← hy, ← z1]; simp [Change.here, nbs, set_len, fb]
            · rw [← hy, ← z2]; simp [Change.here, nbs, set_len, fb]
            · rw [← hy, ← cl]; simp [Change.here, nbs, set_len, fb]
            · rw [← hy, ← sz]; simp [Change.here, nbs, set_len, fb]
            · rw [← hy, show ((row D z).getD 11 0).toNat = (rd x (p + 11)).toNat by rw [b11]; rfl]; simp [Change.here, nbs, set_len, fb]
            · rw [← hy, ← L.runs, ← dk 48 (by decide), ← fk 48 (by decide)]; simp [Change.here, nbs, set_len, fb, bget_nb]
            · rw [v 53 (nb b 51) (by rw [← hy, ← dk 51 (by decide), ← fk 51 (by decide)]; simp [Change.here, nbs, set_len, fb, bget_nb]) (by decide) (by decide),
                v 54 (nb b 52) (by rw [← hy, ← dk 52 (by decide), ← fk 52 (by decide)]; simp [Change.here, nbs, set_len, fb, bget_nb]) (by decide) (by decide)]; exact sp
          · rw [if_neg A] at hy; subst hy
            have A : isA D a z = false := by simpa using A
            refine ⟨?_, by rw [g55, w2], ?_⟩
            · rw [gk 18 (by decide) (by decide), fk 18 (by decide), often, List.filter_append]; simp [A]
            · have k : ∀ j ∈ [19, 20, 21, 22, 23, 49, 53, 54], nb (bset (bset f 48 v1) 55 v2) j = nb d j := fun j hj => by
                rw [gk j (by rintro rfl; revert hj; decide) (by rintro rfl; revert hj; decide), fk j (by rintro rfl; revert hj; decide)]
              unfold Last; rw [k 19 (by decide), k 20 (by decide), k 21 (by decide), k 22 (by decide), k 23 (by decide), k 49 (by decide), k 53 (by decide), k 54 (by decide)]
              exact H0.last.skip A
        · rw [mp, cs, nf]; simp only [Bool.false_eq_true, if_false, List.append_nil]; exact R0.keep fun j hj => gd j fun m => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj m; omega
        · apply hj; simp only [moved, List.mem_cons, List.not_mem_nil, or_false] at m ⊢; omega
  · cases Y with
    | nil =>
      rw [if_neg (by rw [beq_iff_eq, u64_nat]; have := O.next.1 rfl; rw [show (bget b 33).toNat = nb b 33 from rfl, this]; decide), if_pos (by rw [beq_iff_eq, u64_nat]; exact O.on)]
      have k : ∀ j, j ∉ [33, 34, 35, 36] → nb (bset (bset (bset (bset b 33 1) 34 s) 35 i) 36 (rd x p)) j = nb b j := fun j hj => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
        rw [nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega), nb_other _ (by simp; omega)]
      refine ⟨.inr ⟨X, w, [z], by simp, O.lives, O.zero, by rw [k 32 (by decide)]; exact O.on, O.hits.keep fun j hj => k j fun m => ?_, O.rooms.keep fun j hj => k j fun m => ?_, by simp, fun q t e => ?_⟩, ⟨by simp only [set_len], fun j hj => k j fun m => hj ?_⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj m; omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj m; omega
      · injection e with e _; subst e; rw [show (e0 (slotOf D z)).toNat = (rd x p).toNat by rw [b0]; rfl]; simp [nbs, set_len, l, z1, z2]
      · simp only [moved, List.mem_cons, List.not_mem_nil, or_false] at m ⊢; omega
    | cons y Y =>
      obtain ⟨o1, o2⟩ := O.next.2 y Y rfl
      rw [if_pos (by rw [beq_iff_eq, u64_nat]; exact o1)]
      exact ⟨.inr ⟨X, w, y :: (Y ++ [z]), by simp, O.lives, O.zero, O.on, O.hits, O.rooms, by simp, fun q t e => by injection e with e _; subst e; exact ⟨o1, o2⟩⟩, .refl _⟩
/-- all numbers fit into the state -/
structure Small (b : Buf) : Prop where all : ∀ j < 64, nb b j < 2 ^ 32
theorem Small.set {b : Buf} (S : Small b) (i : UInt64) {v : UInt64} (h : v.toNat < 2 ^ 32) : Small (bset b i v) := ⟨fun j hj => by
  by_cases q : i.toNat < b.length
  · rw [nb_set _ _ _ _ q]; split
    · exact h
    · exact S.all j hj
  · unfold bset; rw [List.set_eq_of_length_le (by omega)]; exact S.all j hj⟩
theorem rd_small (x : List UInt8) (p : UInt64) : (rd x p).toNat < 256 := by unfold rd; rw [UInt8.toNat_toUInt64]; exact UInt8.toNat_lt _
theorem l2_small (x : List UInt8) (p : UInt64) : (Change.l2 x p).toNat < 65536 := by
  unfold Change.l2; have := rd_small x p; have := rd_small x (p + 1); rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
theorem l4_small (x : List UInt8) (p : UInt64) : (Change.l4 x p).toNat < 2 ^ 32 := by
  unfold Change.l4; have := l2_small x p; have := l2_small x (p + 2); rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
theorem clu_small (x : List UInt8) (p : UInt64) : (Change.clu x p).toNat < 2 ^ 32 := by
  unfold Change.clu; have := l2_small x (p + 26); have := l2_small x (p + 20); rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
theorem Small.room {b : Buf} (S : Small b) {s i w h : UInt64} (hs : s.toNat < 2 ^ 32) (hi : i.toNat < 2 ^ 32) (hw : w.toNat < 2 ^ 32) : Small (Change.room s i w h b) := by
  unfold Change.room; dsimp only
  have c : Small (if bget b 28 == 0 then bset (bset (bset (bset b 28 1) 29 s) 30 i) 31 w else b) := by
    split; exact (((S.set _ (v := 1) (by decide)).set _ hs).set _ hi).set _ hw; exact S
  generalize (if bget b 28 == 0 then bset (bset (bset (bset b 28 1) 29 s) 30 i) 31 w else b) = d at c ⊢
  split; exact (((c.set _ (v := 1) (by decide)).set _ hs).set _ hi).set _ hw; exact c
theorem Small.step {b : Buf} (S : Small b) (l : 64 ≤ b.length) {x : List UInt8} {q s i p : UInt64} (hs : s.toNat < 2 ^ 32) (hi : i.toNat < 2 ^ 32) (c : nb b 33 ≠ 1 → nb b 32 ≠ 1 → nb b 37 < 2 ^ 31 ∧ nb b 48 < 2 ^ 31 ∧ nb b 18 < 2 ^ 31 ∧ nb b 55 < 2 ^ 31) : Small (step1 x q s i p b) := by
  unfold step1; split
  · exact S
  rename_i h33; rw [beq_iff_eq, u64_nat] at h33; split
  · exact (((S.set _ (v := 1) (by decide)).set _ hs).set _ hi).set _ (by have := rd_small x p; omega)
  rename_i h32; rw [beq_iff_eq, u64_nat] at h32; dsimp only
  obtain ⟨c1, c2, c3, c4⟩ := c h33 h32
  have ad : ∀ {b : Buf} {j : UInt64}, (bget b j).toNat < 2 ^ 31 → (bget b j + 1).toNat < 2 ^ 32 := fun h => by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have S1 := S.set 37 (ad (j := 37) c1)
  have n18 : nb (bset b 37 (bget b 37 + 1)) 18 = nb b 18 := nb_other _ (by decide) _
  have n48 : nb (bset b 37 (bget b 37 + 1)) 48 = nb b 48 := nb_other _ (by decide) _
  have n55 : nb (bset b 37 (bget b 37 + 1)) 55 = nb b 55 := nb_other _ (by decide) _
  have l1 : 64 ≤ (bset b 37 (bget b 37 + 1)).length := by rw [set_len]; exact l
  generalize bset b 37 (bget b 37 + 1) = d at S1 n18 n48 n55 l1 ⊢
  split
  · exact (S1.room hs hi (w := 1) (by decide)).set _ (v := 1) (by decide)
  split
  · exact ((S1.room hs hi (w := 0) (by decide)).set _ (v := 0) (by decide)).set _ (v := 0) (by decide)
  generalize hv : (if (rd x (p + 11) &&& 63 == 15 && rd x (p + 13) == bget d 42) = true then (1 : UInt64) else 0) = v1
  have S2 : Small (bset d 38 v1) := S1.set _ (by rw [← hv]; split <;> decide)
  have m18 : nb (bset d 38 v1) 18 = nb d 18 := nb_other _ (by decide) _
  have m48 : nb (bset d 38 v1) 48 = nb d 48 := nb_other _ (by decide) _
  have m55 : nb (bset d 38 v1) 55 = nb d 55 := nb_other _ (by decide) _
  have l2 : 64 ≤ (bset d 38 v1).length := by rw [set_len]; exact l1
  generalize bset d 38 v1 = f at S2 m18 m48 m55 l2 ⊢
  generalize hy : (if (rd x (p + 11) &&& 8 == 0 && Change.same 11 x p q == 1) = true then Change.here x s i p f else f) = y
  have S3 : Small y := by
    rw [← hy]; split
    · unfold Change.here; dsimp only
      exact ((((((((S2.set _ (ad (j := 18) (by show nb f 18 < _; omega))).set _ hs).set _ hi).set _ (clu_small _ _)).set _ (l4_small _ _)).set _ (by have := rd_small x (p + 11); omega)).set _ (S2.all 48 (by decide))).set _ (S2.all 51 (by decide))).set _ (S2.all 52 (by decide))
    · exact S2
  have y48 : nb y 48 = nb f 48 := by rw [← hy]; split; unfold Change.here; simp [nbs, set_len, l2]; rfl
  have y55 : nb y 55 = nb f 55 := by rw [← hy]; split; unfold Change.here; simp [nbs, set_len, l2]; rfl
  refine (S3.set _ ?_).set _ ?_
  · split
    · exact ad (j := 48) (by show nb y 48 < _; omega)
    · decide
  · rw [UInt64.toNat_add, show (bget y 55).toNat = nb y 55 from rfl]; split <;> simp only [UInt64.reduceToNat] <;> omega
end Files
