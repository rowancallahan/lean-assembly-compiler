-- uses: MemState
/-! ### Values: as text, as number, compared, calculated -/
theorem lift_ok {x : Except Reason α} {a} (h : x = .ok a) (st : Awk) : lift x st = .ok (a, st) := by subst h; rfl
theorem lift_error {x : Except Reason α} {q} (h : x = .error q) (st : Awk) : lift x st = .error q := by subst h; rfl
theorem Laid.p_cell {c s} (l : Laid c s) : bget s.v 0 = s.at 0 := rfl
theorem Laid.short {c s} (l : Laid c s) : s.h.length < 2 ^ 32 := by rw [l.hsize]; decide
theorem hasRoom_eq {c s} (l : Laid c s) (n : UInt64) : (hasRoom s.v n != 1) = !decide (s.p + n.toNat < (s.at 1).toNat) := by
  rw [hasRoom, bget_at' s 1 1 rfl, bget_at' s 0 0 rfl]
  have h := l.half.2.1; have t := l.top
  have e : (s.at 1 - s.at 0).toNat = (s.at 1).toNat - s.p := sub_nat _ _ h
  by_cases q : n < s.at 1 - s.at 0
  · rw [if_pos q]; rw [lt64, e] at q; simp; omega
  · rw [if_neg q]; rw [lt64, e] at q; simp; omega
theorem numText_eq {a n} (ha : IsNum a n) (t : UInt64) (h : Buf) (hh : h.length < 2 ^ 32) (ht : t.toNat + 21 ≤ h.length) :
    Str (numText a t h).h t (numText a t h).t (intText n) ∧ Keep h (numText a t h).h t.toNat (numText a t h).t.toNat ∧ (numText a t h).t.toNat ≤ t.toNat + 18 := by
  have small : (digits n.natAbs).length ≤ 17 := digits_upto 16 _ (Nat.lt_of_le_of_lt ha.1 (by decide))
  have sz := size_eq ha
  rw [numText, intText, isNeg_eq ha]
  rw [size53, isNeg_eq ha] at sz
  by_cases q : n < 0
  · rw [if_pos q] at sz ⊢; rw [if_pos (by decide)] at sz ⊢; rw [if_pos q]
    have t1 : (t + 1).toNat = t.toNat + 1 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
    obtain ⟨r1, r2⟩ := digitsAt_eq 19 (0 - a) (t + 1) (bset h t 45) (Nat.lt_trans (UInt64.toNat_lt _) (by decide)) (by rw [bset_len]; exact hh) (by rw [bset_len, t1]; omega)
    simp only [Nat.reduceAdd] at r1 r2
    rw [sz] at r1
    have k0 := bset_keep h t 45
    have l1 := r1.le
    refine ⟨?_, k0.then (by rw [t1] at r2; exact r2) (by omega) (by omega), by omega⟩
    refine (Str.one 45 (by rw [r2.1, bset_len]; omega) (by rw [r2.1, bset_len]; exact hh) ?_).join r1
    rw [r2.get t (.inl (by omega))]; exact bset_get _ _ _ (by omega)
  · rw [if_neg q] at sz ⊢; rw [if_neg (by decide)] at sz ⊢; rw [if_neg q]
    obtain ⟨r1, r2⟩ := digitsAt_eq 19 a t h (Nat.lt_trans (UInt64.toNat_lt _) (by decide)) hh (by omega)
    simp only [Nat.reduceAdd] at r1 r2
    rw [sz] at r1
    have l1 := r1.le
    exact ⟨r1, r2, by omega⟩
/-- a new text from p on -/
theorem State.text {c s st} (S : State c s st) {h' : Buf} {t : UInt64} {w : Bytes} (k : Keep s.h h' s.p t.toNat) (s1 : Str h' (s.at 0) t w) (h2 : t.toNat ≤ (s.at 1).toNat) :
    Sim c (ok3 (heapTo s.v h' s.o t) 3 (s.at 0) t) (.ok (w, st)) (GivesT s) := by
  have h1 := s1.1
  obtain ⟨S', g⟩ := S.more (k.wide _ _ (Nat.le_refl _) (Nat.le_trans h2 S.laid.top)) (by unfold Mem.p; omega) h2
  refine Sim.ok rfl S' ⟨g, rfl, s1, .inr ⟨by rw [g.lo]; exact S.laid.half.1, ?_⟩⟩
  show _ ≤ ((heapTo s.v h' s.o t).at 0).toNat
  rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; have := S.laid.vsize; omega)]; exact Nat.le_refl _
theorem asText_eq {c s st k a b x} (S : State c s st) (V : IsV s k a b x) : Sim c (asText s k a b) (.ok (x.text, st)) (GivesT s) := by
  have L := S.laid
  rw [asText]
  cases x with
  | none => rw [show k = 1 from V, if_pos (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, Str.empty (by simp), .inl (by simp)⟩
  | str => obtain ⟨rfl, h1, h2⟩ := V; exact Sim.ok rfl S ⟨Grow.refl _, rfl, h1, h2⟩
  | field => obtain ⟨rfl, h1, h2⟩ := V; exact Sim.ok rfl S ⟨Grow.refl _, rfl, h1, h2⟩
  | num n =>
    obtain ⟨rfl, h1⟩ := V
    rw [if_neg (by decide), if_neg (by decide), hasRoom_eq L]; dsimp only
    by_cases q : s.p + (20 : UInt64).toNat < (s.at 1).toNat
    · rw [if_neg (by simpa using q), bget_at' s 0 0 rfl]
      have tp := L.top
      simp only [UInt64.reduceToNat] at q
      obtain ⟨r1, r2, r3⟩ := numText_eq h1 (s.at 0) s.h L.short (by rw [L.hsize]; unfold Mem.p at q; omega)
      exact S.text r2 r1 (by unfold Mem.p at q; omega)
    · rw [if_pos (by simpa using q)]; exact Sim.full _
theorem asNum_eq {c s st k a b x} (S : State c s st) (cut : Bool) (V : IsV s k a b x) : Sim c (asNum s (if cut then 1 else 0) k a b) (lift (x.toNum cut) st) (GivesN s) := by
  have txt' : ∀ w, Str s.h a b w → k ≠ 1 → k ≠ 2 → Sim c (asNum s (if cut then 1 else 0) k a b) (lift (textNum cut w) st) (GivesN s) := by
    intro w sw k1 k2
    have r := readNum_eq sw S.laid.short
    rw [asNum, if_neg (by simpa using k2), if_neg (by simpa using k1)]; dsimp only
    rw [textNum]
    cases hd : decimal w with
    | none =>
      rw [hd] at r; rw [show (readNum s.h a b).got = 0 from r, if_pos (by decide)]
      exact Sim.ok rfl S ⟨Grow.refl _, rfl, by decide, by decide⟩
    | some p =>
      obtain ⟨d, l⟩ := p
      rw [hd] at r; dsimp only at r ⊢
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      rw [r1, if_neg (by decide)]
      cases hw : d.whole with
      | none =>
        rw [hw] at r5; dsimp only at r5
        rw [r5, if_pos (by simp)]
        exact .inr (.inr ⟨rfl, r4, S.laid.short⟩)
      | some p =>
        obtain ⟨n, exact'⟩ := p
        rw [hw] at r5; dsimp only at r5 ⊢
        obtain ⟨r5, r6⟩ := r5
        rw [r6]
        cases exact' <;> cases cut
        · rw [if_pos (by decide)]; exact .inr (.inr ⟨rfl, r4, S.laid.short⟩)
        · rw [if_neg (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, r5⟩
        · rw [if_neg (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, r5⟩
        · rw [if_neg (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, r5⟩
  cases x with
  | none => rw [show k = 1 from V, asNum, if_neg (by decide), if_pos (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, by decide, by decide⟩
  | num n => obtain ⟨rfl, h1⟩ := V; rw [asNum, if_pos (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, h1⟩
  | str w => obtain ⟨rfl, h1, _⟩ := V; exact txt' w h1 (by decide) (by decide)
  | field w => obtain ⟨rfl, h1, _⟩ := V; exact txt' w h1 (by decide) (by decide)
theorem isNumber_eq {c s k a b x} (L : Laid c s) (V : IsV s k a b x) : isNumber s.h k a b = if x.isNum then 1 else 0 := by
  rw [isNumber]
  cases x with
  | none => rw [show k = 1 from V]; rfl
  | num => rw [V.1]; rfl
  | str => rw [V.1]; rfl
  | field w => rw [V.1, if_neg (by decide), if_neg (by decide), looksNum_eq V.2.1 L.short]; rfl
theorem isTrue1_eq {c s k a b x} (L : Laid c s) (V : IsV s k a b x) : isTrue1 s.h k a b = if x.isTrue then 1 else 0 := by
  have em : ∀ w, Str s.h a b w → (if a == b then (0 : UInt64) else 1) = if decide (w ≠ []) = true then 1 else 0 := by
    intro w sw
    by_cases q : w = []
    · subst q; rw [if_pos (by simpa using sw.nil.1), if_neg (by simp)]
    · rw [if_neg, if_pos (by simpa using q)]; intro e; have := sw.1; rw [eq_of_beq e] at this; exact q (List.length_eq_zero_iff.1 (by omega))
  rw [isTrue1]
  cases x with
  | none => rw [show k = 1 from V]; rfl
  | num n =>
    rw [V.1, if_neg (by decide), if_pos (by decide)]
    have h := V.2
    by_cases q : n = 0
    · subst q; have : a = 0 := UInt64.toNat_inj.1 (by rw [h.2]; rfl)
      rw [this]; rfl
    · have : a ≠ 0 := by intro e; have := h.2; rw [e] at this; have := h.1; simp at *; omega
      rw [if_neg (by simpa using this), if_pos (by simpa [Val.isTrue] using q)]
  | str w => rw [V.1, if_neg (by decide), if_neg (by decide), if_neg (by simp)]; exact em w V.2.1
  | field w =>
    rw [V.1, if_neg (by decide), if_neg (by decide), looksNum_eq V.2.1 L.short, Val.isTrue]
    cases lk : looksNumber w with
    | false => rw [show ((4 : UInt64) == 4 && (if false = true then (1 : UInt64) else 0) == 1) = false by decide]; simp only [Bool.false_eq_true, if_false]; exact em w V.2.1
    | true =>
      rw [show ((4 : UInt64) == 4 && (if true = true then (1 : UInt64) else 0) == 1) = true by decide]; simp only [if_true]
      have r := readNum_eq V.2.1 L.short
      rw [looksNumber] at lk
      cases hd : decimal w with
      | none => rw [hd] at lk; cases lk
      | some p => rw [hd] at r; dsimp only at r ⊢; rw [r.2.2.1]; by_cases q : p.1.m = 0 <;> simp [q]
theorem compute_text {o a b w} : (compute o a b = .error (.notWhole w) ∨ compute o a b = .error (.large w)) → w = intText a ++ o.text ++ intText b := by
  intro h
  cases o <;> simp only [compute, checked] at h <;> (repeat' split at h) <;> simp_all
theorem compute_error {o a b q} (h : compute o a b = .error q) : q = .zero ∨ q = .notWhole (intText a ++ o.text ++ intText b) ∨ q = .large (intText a ++ o.text ++ intText b) := by
  cases o <;> simp only [compute, checked] at h <;> (repeat' split at h) <;> simp_all
theorem opSign_eq (o : Op) : ∃ g : UInt8, opSign o.code = g.toUInt64 ∧ o.text = [32, g, 32] := by
  cases o
  · exact ⟨43, by decide, by decide⟩
  · exact ⟨45, by decide, by decide⟩
  · exact ⟨42, by decide, by decide⟩
  · exact ⟨47, by decide, by decide⟩
  · exact ⟨37, by decide, by decide⟩
  · exact ⟨94, by decide, by decide⟩
theorem add3 {t : UInt64} (h : t.toNat < 2 ^ 40) : (t + 1).toNat = t.toNat + 1 ∧ (t + 2).toNat = t.toNat + 2 ∧ (t + 3).toNat = t.toNat + 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl)
/-- three numbers side by side -/
theorem put3_eq (h : Buf) (t k a b : UInt64) (ht : t.toNat + 3 ≤ h.length) (hh : h.length < 2 ^ 40) :
    Keep h (put3 h t k a b) t.toNat (t.toNat + 3) ∧ (put3 h t k a b).getD t.toNat 0 = k ∧ (put3 h t k a b).getD (t.toNat + 1) 0 = a ∧ (put3 h t k a b).getD (t.toNat + 2) 0 = b := by
  obtain ⟨t1, t2, _⟩ := add3 (t := t) (by omega)
  have q : ∀ i, (put3 h t k a b).getD i 0 = if i = t.toNat + 2 then b else if i = t.toNat + 1 then a else if i = t.toNat then k else h.getD i 0 := by
    intro i
    unfold put3 bset; simp only [List.getD_eq_getElem?_getD, List.getElem?_set, t1, t2, List.length_set]
    have z2 : t.toNat + 2 < h.length := by omega
    have z1 : t.toNat + 1 < h.length := by omega
    have z0 : t.toNat < h.length := by omega
    by_cases q1 : t.toNat + 2 = i
    · subst q1; simp [z0, z1, z2]
    by_cases q2 : t.toNat + 1 = i
    · subst q2; simp [z0, z1, z2]
    by_cases q3 : t.toNat = i
    · subst q3; simp [z0, z1, z2]
    simp [q1, q2, q3, Ne.symm q1, Ne.symm q2, Ne.symm q3]
  refine ⟨⟨by unfold put3 bset; simp, fun i hi => ?_⟩, ?_, ?_, ?_⟩
  · rw [q, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [q, if_neg (by omega), if_neg (by omega), if_pos rfl]
  · rw [q, if_neg (by omega), if_pos rfl]
  · rw [q, if_pos rfl]
theorem calcR_eq {c s st a b x y} (S : State c s st) (o : Op) (ha : IsNum a x) (hb : IsNum b y) : Sim c (calcR s o.code a b) (lift (compute o x y) st) (GivesN s) := by
  have L := S.laid
  have cq := calc_eq o ha hb
  rw [calcR]; dsimp only
  cases hr : compute o x y with
  | ok n => rw [hr] at cq; rw [cq.1, if_pos (by decide)]; exact Sim.ok rfl S ⟨Grow.refl _, rfl, cq.2⟩
  | error q =>
    -- the text of the reason
    have tx : (calc53 o.code a b).why ≠ 0 → (calc53 o.code a b).why ≠ 3 → ∀ q', (∀ s' p q'', s'.length < 2 ^ 32 → Str s' p q'' (intText x ++ o.text ++ intText y) → ∀ e : Mem, e.h = s' → Why { s := e, e := if (calc53 o.code a b).why == 1 then 2 else 3, k := 0, a := p, b := q'' } q') →
        Sim c (if (calc53 o.code a b).why == 0 then ok3 s 2 (calc53 o.code a b).k 0 else if (calc53 o.code a b).why == 3 then bad s 4 else if hasRoom s.v 50 != 1 then bad s 21 else
          { s := heapTo s.v (numText b ((numText a (bget s.v 0) s.h).t + 3) (put3 (numText a (bget s.v 0) s.h).h (numText a (bget s.v 0) s.h).t 32 (opSign o.code) 32)).h s.o (numText b ((numText a (bget s.v 0) s.h).t + 3) (put3 (numText a (bget s.v 0) s.h).h (numText a (bget s.v 0) s.h).t 32 (opSign o.code) 32)).t,
            e := if (calc53 o.code a b).why == 1 then 2 else 3, k := 0, a := bget s.v 0, b := (numText b ((numText a (bget s.v 0) s.h).t + 3) (put3 (numText a (bget s.v 0) s.h).h (numText a (bget s.v 0) s.h).t 32 (opSign o.code) 32)).t }) (.error q') (GivesN s) := by
      intro n0 n3 q' w
      rw [if_neg (by simpa using n0), if_neg (by simpa using n3), hasRoom_eq L]
      by_cases rm : s.p + (50 : UInt64).toNat < (s.at 1).toNat
      rotate_left
      · rw [if_pos (by simpa using rm)]; exact Sim.full _
      rw [if_neg (by simpa using rm), bget_at' s 0 0 rfl]
      have tp := L.top; have hs := L.hsize
      simp only [UInt64.reduceToNat] at rm; unfold Mem.p at rm
      obtain ⟨r1, r2, r3⟩ := numText_eq ha (s.at 0) s.h L.short (by omega)
      generalize numText a (s.at 0) s.h = r at r1 r2 r3 ⊢
      have l1 := r1.1
      obtain ⟨k1, g0, g1, g2⟩ := put3_eq r.h r.t 32 (opSign o.code) 32 (by rw [r2.1]; omega) (by rw [r2.1]; omega)
      obtain ⟨t1, t2, t3⟩ := add3 (t := r.t) (by omega)
      have hl : (put3 r.h r.t 32 (opSign o.code) 32).length = 2000000 := by rw [k1.1, r2.1, hs]
      obtain ⟨u1, u2, u3⟩ := numText_eq hb (r.t + 3) (put3 r.h r.t 32 (opSign o.code) 32) (by omega) (by omega)
      generalize numText b (r.t + 3) (put3 r.h r.t 32 (opSign o.code) 32) = u at u1 u2 u3 ⊢
      obtain ⟨g, og, ot⟩ := opSign_eq o
      have mid : Str u.h r.t (r.t + 3) o.text := by
        rw [ot]
        refine ⟨by rw [t3]; rfl, by rw [u2.1, hl]; omega, fun k hk => ?_⟩
        simp at hk
        rw [u2.2 _ (.inl (by omega))]
        rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
        · exact g0
        · exact g1.trans og
        · exact g2
      exact .inr (.inr (w _ _ _ (by rw [u2.1, hl]; decide) ((u2.str (k1.str r1 (.inl (Nat.le_refl _))) (.inl (by omega))).join mid |>.join u1) _ rfl))
    rw [hr] at cq
    rcases compute_error hr with rfl | rfl | rfl
    · rw [show (calc53 o.code a b).why = 3 from cq, if_neg (by decide), if_pos (by decide)]; exact Sim.wrong rfl rfl
    · have e : (calc53 o.code a b).why = 1 := cq
      exact tx (by rw [e]; decide) (by rw [e]; decide) _ fun h p q sh sq m hm => by subst hm; rw [e]; exact ⟨rfl, sq, sh⟩
    · have e : (calc53 o.code a b).why = 2 := cq
      exact tx (by rw [e]; decide) (by rw [e]; decide) _ fun h p q sh sq m hm => by subst hm; rw [e]; exact ⟨rfl, sq, sh⟩
theorem catR_eq {c s st a b d e w u} (S : State c s st) (h1 : Str s.h a b w) (l1 : Live s a b) (h2 : Str s.h d e u) (l2 : Live s d e) : Sim c (catR s a b d e) (.ok (w ++ u, st)) (GivesT s) := by
  have L := S.laid
  have a1 := h1.len; have a2 := h2.len; have b1 := h1.le; have b2 := h2.le
  have hs := L.hsize; have tp := L.top
  have b3 := l1.below L; have b4 := l2.below L
  have sum : (b - a + (e - d)).toNat = w.length + u.length := by rw [add_nat _ _ (by omega), a1, a2]
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [catR, hn]
  rw [hasRoom_eq L, sum]
  by_cases rm : s.p + (w.length + u.length) < (s.at 1).toNat
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact Sim.full _
  rw [if_neg (by simpa using rm), bget_at' s 0 0 rfl]
  unfold Mem.p at rm b3 b4
  have q1 : (s.at 0 + (b - a)).toNat = (s.at 0).toNat + w.length := by rw [add_nat _ _ (by omega), a1]
  have q2 : (s.at 0 + (b - a) + (e - d)).toNat = (s.at 0).toNat + w.length + u.length := by rw [add_nat _ _ (by omega), a2, q1]
  obtain ⟨r1, r2⟩ := again_eq w n a b (s.at 0) s.h h1 (by omega) L.short (by omega) (.inl b3) _ q1
  generalize again n a b (s.at 0) s.h = h' at r1 r2 ⊢
  obtain ⟨r3, r4⟩ := again_eq u n d e (s.at 0 + (b - a)) h' (r2.str h2 (.inl b4)) (by omega) (by rw [r2.1]; exact L.short) (by rw [r2.1]; omega) (.inl (by omega)) _ (by rw [q2, q1])
  exact S.text (r2.then r4 (by omega) (by omega)) ((r4.str r1 (.inl (Nat.le_refl _))).join r3) (by omega)
theorem orderNum_eq {a b x y} (ha : IsNum a x) (hb : IsNum b y) : orderNum a b = match compare x y with | .lt => 0 | .eq => 1 | .gt => 2 := by
  obtain ⟨a1, a2⟩ := ha; obtain ⟨b1, b2⟩ := hb
  have e : ∀ u : UInt64, (u + 9223372036854775808).toNat = (u.toNat + 2 ^ 63) % 2 ^ 64 := fun u => by rw [UInt64.toNat_add]; rfl
  rw [orderNum]
  by_cases q : x = y
  · subst q; rw [if_pos (by simp only [beq_iff_eq]; exact UInt64.toNat_inj.1 (a2.trans b2.symm)), show compare x x = .eq from Int.compare_eq_eq.2 rfl]
  · rw [if_neg (by simp only [beq_iff_eq]; intro r; rw [r] at a2; omega)]
    by_cases q' : x < y
    · rw [if_pos (by rw [lt64, e, e]; omega), show compare x y = .lt from Int.compare_eq_lt.2 q']
    · rw [if_neg (by rw [lt64, e, e]; omega), show compare x y = .gt from Int.compare_eq_gt.2 (by omega)]
theorem holds1_eq (o : Cmp) (r : Ordering) : holds1 o.code (match r with | .lt => 0 | .eq => 1 | .gt => 2) = if o.holds r then 1 else 0 := by cases o <;> cases r <;> decide
theorem truth_num (b : Bool) : IsNum (if b then 1 else 0) (if b then 1 else 0) := by cases b <;> exact ⟨by decide, by decide⟩
theorem compareR_eq {c s st k a b x l d e y} (S : State c s st) (o : Cmp) (V : IsV s k a b x) (V' : IsV s l d e y) :
    Sim c (compareR s o.code k a b l d e) ((lift (compareVals x y) st).bind fun (r, st) => .ok (truth (o.holds r), st)) (Gives s) := by
  rw [compareR, isNumber_eq S.laid V, isNumber_eq S.laid V', compareVals]
  have cond : ((if x.isNum then (1 : UInt64) else 0) == 1 && (if y.isNum then (1 : UInt64) else 0) == 1) = (x.isNum && y.isNum) := by cases x.isNum <;> cases y.isNum <;> decide
  rw [cond]
  cases q : x.isNum && y.isNum with
  | true =>
    rw [if_pos rfl, if_pos rfl, compareN]; dsimp only
    have h1 := asNum_eq S false V
    have sp : ((lift (do return compare (← x.toNum false) (← y.toNum false)) : M Ordering) st).bind (fun (r, st) => .ok (truth (o.holds r), st)) =
        (lift (x.toNum false) st).bind fun (i, st) => (lift (y.toNum false) st).bind fun (j, st) => .ok (truth (o.holds (compare i j)), st) := by
      cases x.toNum false <;> cases y.toNum false <;> rfl
    rw [sp]
    refine Sim.step h1 fun i st1 e1 _ S1 ⟨g1, _, n1⟩ => ?_
    refine Sim.step (asNum_eq S1 false (V'.grow S.laid g1)) fun j st2 e2 _ S2 ⟨g2, _, n2⟩ => ?_
    rw [orderNum_eq n1 n2, holds1_eq]
    exact Sim.ok rfl S2 ⟨g1.trans g2, rfl, truth_num _⟩
  | false =>
    rw [if_neg (by decide), if_neg (by decide), compareT]; dsimp only
    have sp : (lift (.ok (orderText x.text y.text)) st).bind (fun (r, st) => .ok (truth (o.holds r), st)) =
        (Except.ok (x.text, st) : Except Reason (Bytes × Awk)).bind fun (i, st) => (Except.ok (y.text, st) : Except Reason (Bytes × Awk)).bind fun (j, st) => .ok (truth (o.holds (orderText i j)), st) := rfl
    rw [sp]
    refine Sim.step (asText_eq S V) fun i st1 e1 _ S1 ⟨g1, _, t1, l1⟩ => ?_
    refine Sim.step (asText_eq S1 (V'.grow S.laid g1)) fun j st2 e2 _ S2 ⟨g2, _, t2, l2⟩ => ?_
    have t1' := g2.keep.str t1 (.inl (l1.below S1.laid))
    rw [orderAt_eq i j _ _ _ _ _ _ t1' t2 (by have := t1'.le; have := S2.laid.hsize; omega),
      show holds1 o.code _ = _ from Eq.trans (by cases orderText i j <;> rfl) (holds1_eq o (orderText i j))]
    exact Sim.ok rfl S2 ⟨g1.trans g2, rfl, truth_num _⟩
