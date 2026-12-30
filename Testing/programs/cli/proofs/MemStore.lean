-- uses: MemTable
/-! ### What stands on the left of an = -/
def IsLeft (c : Ctx) (s : Mem) (k a b : UInt64) : Left → Prop
  | .var x => k = 1 ∧ c.names[a.toNat]? = some x
  | .field n => k = 3 ∧ IsNum a n
  | .elem x key => ∃ g : UInt64, k = g + 4 ∧ c.names[g.toNat]? = some x ∧ Str s.h a b key ∧ Live s a b
theorem IsLeft.grow {c s s' st k a b l} (S : State c s st) (g : Grow s s') (h : IsLeft c s k a b l) : IsLeft c s' k a b l := by
  cases l with
  | var => exact h
  | field => exact h
  | elem => obtain ⟨i, h1, h2, h3, h4⟩ := h; exact ⟨i, h1, h2, g.keep.str h3 (.inl (h4.below S.laid)), h4.grow g⟩
theorem elt_place {c s st x} {g : UInt64} (S : State c s st) (h : c.names[g.toNat]? = some x) : (g + 4 == 1) = false ∧ (g + 4 == 3) = false ∧ g + 4 - 4 = g := by
  have := S.laid.below h; have few := names_few S.laid
  have e : (g + 4).toNat = g.toNat + 4 := by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  refine ⟨?_, ?_, by simp⟩ <;> (rw [beq_eq_false_iff_ne]; intro z; rw [z] at e; simp only [UInt64.reduceToNat] at e; omega)
theorem getL_eq {c s st k a b l} (S : State c s st) (h : IsLeft c s k a b l) : Sim c (getL s k a b) (l.get st) (Gives s) := by
  cases l with
  | var x => obtain ⟨rfl, h⟩ := h; rw [getL, if_pos (by decide)]; exact getV_eq S h
  | field n => obtain ⟨rfl, h⟩ := h; rw [getL, if_neg (by decide), if_pos (by decide)]; exact getF_eq S h
  | elem x key =>
    obtain ⟨g, rfl, h, h3, h4⟩ := h; obtain ⟨e1, e2, e3⟩ := elt_place S h
    rw [getL, e1, if_neg (by decide), e2, if_neg (by decide), e3]; exact getE_eq S h h3 h4
theorem setL_eq {c s st k a b l i d e y} (S : State c s st) (h : IsLeft c s k a b l) (V : IsV s i d e y) : Sim c (setL s k a b i d e) (l.set y st) (fun s' _ _ _ _ => Grow s s') := by
  cases l with
  | var x => obtain ⟨rfl, h⟩ := h; rw [setL, if_pos (by decide)]; exact setV_eq S h V
  | field n => obtain ⟨rfl, h⟩ := h; rw [setL, if_neg (by decide), if_pos (by decide)]; exact setF_eq S h V
  | elem x key =>
    obtain ⟨g, rfl, h, h3, h4⟩ := h; obtain ⟨e1, e2, e3⟩ := elt_place S h
    rw [setL, e1, if_neg (by decide), e2, if_neg (by decide), e3]; exact setE_eq S h h3 h4 V
theorem storeR_eq {c s st k a j l i d e y} (S : State c s st) (h : IsLeft c s k a j l) (V : IsV s i d e y) : Sim c (storeR s k a j i d e) ((l.set y st).bind fun (_, st) => .ok (y, st)) (Gives s) := by
  rw [storeR]; dsimp only
  exact Sim.step (setL_eq S h V) fun _ st1 _ _ S1 g => Sim.ok rfl S1 ⟨g, V.grow S.laid g⟩
theorem placeNum_eq {c s st k a j l} (S : State c s st) (h : IsLeft c s k a j l) : Sim c (placeNum s k a j) ((l.get st).bind fun (y, st) => lift (y.toNum false) st) (GivesN s) := by
  rw [placeNum]; dsimp only
  refine Sim.step (getL_eq S h) fun y st1 _ _ S1 ⟨g, V⟩ => ?_
  exact (asNum_eq S1 false V : Sim c (asNum _ 0 _ _ _) _ _).mono fun n ⟨g2, r⟩ => ⟨g.trans g2, r⟩
theorem assignR_eq {c s st k a j l o b n} (S : State c s st) (h : IsLeft c s k a j l) (hb : IsNum b n) :
    Sim c (assignR s k a j (Op.code o) b) (((l.get st).bind fun (y, st) => lift (y.toNum false) st).bind fun (m, st) => (lift (compute o m n) st).bind fun (r, st) => (l.set (.num r) st).bind fun (_, st) => .ok (.num r, st)) (Gives s) := by
  rw [assignR]; dsimp only
  refine Sim.step (placeNum_eq S h) fun m st1 _ _ S1 ⟨g1, _, hm⟩ => ?_
  refine Sim.step (calcR_eq S1 o hm hb) fun r st2 _ _ S2 ⟨g2, _, hr⟩ => ?_
  exact (storeR_eq S2 (h.grow S (g1.trans g2)) (y := .num r) ⟨rfl, hr⟩).mono fun x ⟨g3, V⟩ => ⟨(g1.trans g2).trans g3, V⟩
theorem incrR_eq {c s st k a j l z d} (S : State c s st) (h : IsLeft c s k a j l) (pre : Bool) (hz : IsNum z d) :
    Sim c (incrR s k a j (if pre then 1 else 0) z) (((l.get st).bind fun (y, st) => lift (y.toNum false) st).bind fun (m, st) => (lift (compute .add m d) st).bind fun (r, st) => (l.set (.num r) st).bind fun (_, st) => .ok (.num (if pre then r else m), st)) (Gives s) := by
  rw [incrR]; dsimp only
  refine Sim.step (placeNum_eq S h) fun m st1 _ _ S1 ⟨g1, _, hm⟩ => ?_
  refine Sim.step (calcR_eq S1 .add hm hz : Sim c (calcR _ 0 _ _) _ _) fun r st2 _ _ S2 ⟨g2, _, hr⟩ => ?_
  refine Sim.step (setL_eq S2 (h.grow S (g1.trans g2)) (y := .num r) ⟨rfl, hr⟩) fun _ st3 _ _ S3 g3 => ?_
  refine Sim.ok rfl S3 ⟨(g1.trans g2).trans g3, rfl, ?_⟩
  cases pre
  · exact hm
  · exact hr
/-! ### The functions for texts -/
theorem drop_eq {h a b w d m} (s : Str h a b w) (hd : IsNum d m) : Str h (substrFrom a b d) b (w.drop (m.toNat - 1)) ∧ a.toNat ≤ (substrFrom a b d).toNat := by
  have l1 := s.le; have l2 := s.len
  have rest : ∀ i : UInt64, i.toNat = a.toNat + (m.toNat - 1) → m.toNat - 1 ≤ w.length → Str h i b (w.drop (m.toNat - 1)) ∧ a.toNat ≤ i.toNat := by
    intro i hi hl
    have := s.piece i b (m.toNat - 1) w.length hi (by omega) hl (Nat.le_refl _)
    rw [List.take_of_length_le (by simp)] at this; exact ⟨this, by omega⟩
  rw [substrFrom, neg_test hd]
  have d0 : (d == 0) = decide (m = 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; obtain ⟨h1, h2⟩ := hd; show _ = 0 ↔ _; omega
  rw [d0]
  by_cases q : m < 0 ∨ m = 0
  · rw [if_pos (by simpa using q)]; exact rest a (by omega) (by omega)
  · rw [if_neg (by simpa using q)]
    have dn := hd.nat (by omega)
    have dp : (d - 1).toNat = m.toNat - 1 := by rw [sub_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; simp only [UInt64.reduceToNat]; omega
    by_cases q1 : b - a < d - 1
    · rw [if_pos q1]; rw [lt64, l2, dp] at q1
      rw [List.drop_of_length_le (by omega)]; exact ⟨Str.empty l1.2, by omega⟩
    · rw [if_neg q1]; rw [lt64, l2, dp] at q1
      exact rest _ (by rw [add_nat _ _ (by have := UInt64.toNat_lt b; omega), dp]) (by omega)
theorem take_eq {h a b w d m} (s : Str h a b w) (hd : IsNum d m) : Str h a (substrTo a b d) (w.take m.toNat) ∧ (substrTo a b d).toNat ≤ b.toNat := by
  have l1 := s.le; have l2 := s.len
  rw [substrTo, neg_test hd]
  by_cases q : m < 0
  · rw [if_pos (by simpa using q), show m.toNat = 0 by omega]; exact ⟨Str.empty (by omega), by omega⟩
  · rw [if_neg (by simpa using q)]
    have dn := hd.nat (by omega)
    by_cases q1 : b - a < d
    · rw [if_pos q1]; rw [lt64, l2] at q1; rw [List.take_of_length_le (by omega)]; exact ⟨s, Nat.le_refl _⟩
    · rw [if_neg q1]; rw [lt64, l2] at q1
      have e : (a + d).toNat = a.toNat + m.toNat := by rw [add_nat _ _ (by have := UInt64.toNat_lt b; omega)]; omega
      have := s.piece a (a + d) 0 m.toNat (by omega) e (by omega) (by omega)
      exact ⟨by simpa using this, by omega⟩
theorem findText_none (t w : Bytes) : ∀ k, w.length < t.length → findText t k w = 0 := by
  induction w with
  | nil => intro k h; rw [findText, if_neg]; cases t with | nil => simp at h
                                                            | cons => simp [List.isPrefixOf]
  | cons c w ih =>
    intro k h; rw [findText, if_neg]
    · exact ih _ (by simp at h; omega)
    · intro e; have := (List.isPrefixOf_iff_prefix.1 e).length_le; omega
theorem findText_le (t w : Bytes) : ∀ k, findText t k w ≤ k + w.length + 1 := by
  induction w with
  | nil => intro k; rw [findText]; split <;> simp
  | cons c w ih => intro k; have := ih (k + 1); rw [findText]; simp only [List.length_cons]; split <;> omega
theorem findAt_eq {h c d t} (s' : Str h c d t) (hh : h.length < 2 ^ 32) (w : Bytes) : ∀ (n : Nat) (i e k : UInt64) (K : Nat), Str h i e w → k.toNat = K + 1 → K + w.length < 2 ^ 33 → w.length < n → (findAt n h i e c d k).toNat = findText t K w := by
  induction w with
  | nil =>
    intro n i e k K s hk hK hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [findAt]
    by_cases q : e - i < d - c
    · rw [if_pos q]; rw [lt64, s.len, s'.len] at q; rw [findText_none t [] K q]; rfl
    · rw [if_neg q]; rw [lt64, s.len, s'.len] at q
      have : t = [] := List.length_eq_zero_iff.1 (by simp at q; simp [q])
      subst this
      have e1 : i + (d - c) = i := by rw [s'.nil.1]; simp
      rw [e1, equalAt_eq (Str.empty (h := h) (i := i) (by have := s.le; omega)) s' hh, if_pos rfl, if_pos (by decide), hk]; rfl
  | cons b w ih =>
    intro n i e k K s hk hK hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    have ls := s.le; have lt' := s'.le; have ln := s'.len
    rw [findAt]
    by_cases q : e - i < d - c
    · rw [if_pos q]; rw [lt64, s.len, s'.len] at q; rw [findText_none t _ K q]; rfl
    · rw [if_neg q]; rw [lt64, s.len, s'.len] at q
      have e1 : (i + (d - c)).toNat = i.toNat + t.length := by rw [add_nat _ _ (by omega), ln]
      have pc := s.piece i (i + (d - c)) 0 t.length (by omega) e1 (by omega) (by omega)
      simp only [Nat.sub_zero, List.drop_zero] at pc
      rw [equalAt_eq pc s' hh, findText]
      have pf : (t.isPrefixOf (b :: w) = true) ↔ (b :: w).take t.length = t := by rw [List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]; exact eq_comm
      by_cases z : (b :: w).take t.length = t
      · rw [if_pos z, if_pos (by decide), if_pos (pf.2 z), hk]
      · rw [if_neg z, if_neg (by decide), if_neg (fun y => z (pf.1 y)), if_pos h1]
        simp only [List.length_cons] at hK hn
        exact ih n _ _ _ (K + 1) h3 (by rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega), hk]; rfl) (by omega) (by omega)
theorem mapCase_eq (g : UInt64) (f : UInt8 → UInt8) (hf : ∀ c : UInt8, (if g == 0 && 65 ≤ c.toUInt64 && c.toUInt64 ≤ 90 then c.toUInt64 + 32 else if g == 1 && 97 ≤ c.toUInt64 && c.toUInt64 ≤ 122 then c.toUInt64 - 32 else c.toUInt64) = (f c).toUInt64)
    (l : List UInt8) : ∀ (n : Nat) (p e t : UInt64) (h : Buf), Str h p e l → l.length ≤ n → h.length < 2 ^ 32 → t.toNat + l.length ≤ h.length → e.toNat ≤ t.toNat → ∀ u : UInt64, u.toNat = t.toNat + l.length →
    Str (mapCase n g p e t h) t u (l.map f) ∧ Keep h (mapCase n g p e t h) t.toNat u.toNat := by
  induction l with
  | nil =>
    intro n p e t h s _ _ ht _ u hu
    have : mapCase n g p e t h = h := by cases n <;> simp [mapCase, s.nil.2]
    have hu : u = t := UInt64.toNat_inj.1 (by simpa using hu)
    rw [this, hu]; exact ⟨Str.empty (by simpa using ht), Keep.refl _ _ _⟩
  | cons c l ih =>
    intro n p e t h s hn hh ht q u hu
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, h4⟩ := s.cons
    have l1 := s.le; simp only [List.length_cons] at l1 hn ht hu
    rw [mapCase, if_pos h1]; dsimp only; rw [h2, hf]
    have t1 : (t + 1).toNat = t.toNat + 1 := (add3 (by omega)).1
    have k0 := bset_keep h t (f c).toUInt64
    obtain ⟨r1, r2⟩ := ih n (p + 1) e (t + 1) _ (k0.str h3 (by omega)) (by omega) (by rw [bset_len]; exact hh) (by rw [bset_len, t1]; omega) (by rw [t1]; omega) u (by omega)
    rw [t1] at r2
    refine ⟨(Str.one (f c) (by rw [r2.1, bset_len]; omega) (by rw [r2.1, bset_len]; exact hh) ?_).join r1, k0.then r2 (by omega) (by omega)⟩
    rw [r2.get t (.inl (by omega))]; exact bset_get _ _ _ (by omega)
theorem caseR_eq {c s st a b w} (S : State c s st) (g : UInt64) (f : UInt8 → UInt8) (hf : ∀ c : UInt8, (if g == 0 && 65 ≤ c.toUInt64 && c.toUInt64 ≤ 90 then c.toUInt64 + 32 else if g == 1 && 97 ≤ c.toUInt64 && c.toUInt64 ≤ 122 then c.toUInt64 - 32 else c.toUInt64) = (f c).toUInt64)
    (h1 : Str s.h a b w) (l1 : Live s a b) : Sim c (caseR s g a b) (.ok (.str (w.map f), st)) (Gives s) := by
  have L := S.laid
  have a1 := h1.len; have b1 := h1.le; have hs := L.hsize; have tp := L.top; have b3 := l1.below L
  obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [caseR, hn, hasRoom_eq L, a1]
  by_cases rm : s.p + w.length < (s.at 1).toNat
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact Sim.full _
  rw [if_neg (by simpa using rm), bget_at' s 0 0 rfl]
  unfold Mem.p at rm b3
  have q1 : (s.at 0 + (b - a)).toNat = (s.at 0).toNat + w.length := by rw [add_nat _ _ (by omega), a1]
  obtain ⟨r1, r2⟩ := mapCase_eq g f hf w n a b (s.at 0) s.h h1 (by omega) L.short (by omega) b3 _ q1
  have t := S.text r2 r1 (by omega)
  rcases t with e | e | ⟨e, S1, g1, k3, s3, l3⟩
  · cases e
  · cases e
  · exact .inr (.inr ⟨rfl, S1, g1, rfl, s3, l3⟩)
theorem lower_eq (c : UInt8) : (if (0 : UInt64) == 0 && 65 ≤ c.toUInt64 && c.toUInt64 ≤ 90 then c.toUInt64 + 32 else if (0 : UInt64) == 1 && 97 ≤ c.toUInt64 && c.toUInt64 ≤ 122 then c.toUInt64 - 32 else c.toUInt64) = (lower c).toUInt64 := by
  revert c; exact allBytes (by decide +kernel)
theorem upper_eq (c : UInt8) : (if (1 : UInt64) == 0 && 65 ≤ c.toUInt64 && c.toUInt64 ≤ 90 then c.toUInt64 + 32 else if (1 : UInt64) == 1 && 97 ≤ c.toUInt64 && c.toUInt64 ≤ 122 then c.toUInt64 - 32 else c.toUInt64) = (upper c).toUInt64 := by
  revert c; exact allBytes (by decide +kernel)
