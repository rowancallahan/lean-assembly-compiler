-- uses: MemFields
theorem Keep.cells {h h' : Buf} {a b : Nat} (k : Keep h h' a b) {i : Nat} (q : i < a ∨ b ≤ i) : h'.getD i 0 = h.getD i 0 := k.2 i q
/-- the numbers p .. p + m - 1 stand at t too -/
theorem again_cells (m : Nat) : ∀ (n : Nat) (p e t : UInt64) (h : Buf), e.toNat = p.toNat + m → m ≤ n → h.length < 2 ^ 32 → (e.toNat ≤ t.toNat ∨ t.toNat + m ≤ p.toNat) → t.toNat + m ≤ h.length → e.toNat ≤ h.length →
    Keep h (again n p e t h) t.toNat (t.toNat + m) ∧ ∀ i, i < m → (again n p e t h).getD (t.toNat + i) 0 = h.getD (p.toNat + i) 0 := by
  induction m with
  | zero =>
    intro n p e t h he _ _ _ _ _
    have : again n p e t h = h := by cases n with | zero => rfl | succ n => rw [again, if_neg (by rw [lt64]; omega)]
    rw [this]; exact ⟨Keep.refl _ _ _, fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro n p e t h he hn hh q ht hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have t1 := (add3 (t := t) (by omega)).1; have p1 := (add3 (t := p) (by omega)).1
    have k0 := bset_keep h t (bget h p)
    obtain ⟨r1, r2⟩ := ih n (p + 1) e (t + 1) (bset h t (bget h p)) (by omega) (by omega) (by rw [bset_len]; exact hh) (by omega) (by rw [bset_len]; omega) (by rw [bset_len]; exact hl)
    rw [again, if_pos (by rw [lt64]; omega)]
    rw [t1] at r1 r2; rw [p1] at r2
    refine ⟨k0.then (r1.wide _ _ (Nat.le_refl _) (by omega)) (by omega) (by omega), fun i hi => ?_⟩
    by_cases i0 : i = 0
    · subst i0; rw [r1.cells (.inl (by omega))]; exact bset_get h t _ (by omega)
    · rw [show t.toNat + i = t.toNat + 1 + (i - 1) by omega, r2 _ (by omega), k0.cells (by omega), show p.toNat + 1 + (i - 1) = p.toNat + i by omega]
/-- empty fields -/
theorem emptyF_eq (m : Nat) : ∀ (n : Nat) (i e : UInt64) (h : Buf), e.toNat = i.toNat + 3 * m → m < n → h.length < 2 ^ 32 → e.toNat ≤ h.length →
    Keep h (emptyF n i e h) i.toNat e.toNat ∧ ∀ j, j < m → (emptyF n i e h).getD (i.toNat + 3 * j) 0 = 4 ∧ (emptyF n i e h).getD (i.toNat + 3 * j + 1) 0 = 0 ∧ (emptyF n i e h).getD (i.toNat + 3 * j + 2) 0 = 0 := by
  induction m with
  | zero =>
    intro n i e h he hn _ _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [emptyF, if_neg (by rw [lt64]; omega)]; exact ⟨Keep.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  | succ m ih =>
    intro n i e h he hn hh hl
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨_, _, i3⟩ := add3 (t := i) (by omega)
    obtain ⟨k0, c1, c2, c3⟩ := put3_eq h i 4 0 0 (by omega) (by omega)
    obtain ⟨r1, r2⟩ := ih n (i + 3) e (put3 h i 4 0 0) (by omega) (by omega) (by rw [k0.1]; exact hh) (by rw [k0.1]; exact hl)
    rw [emptyF, if_pos (by rw [lt64]; omega)]
    rw [i3] at r1 r2
    refine ⟨k0.then r1 (by omega) (by omega), fun j hj => ?_⟩
    by_cases j0 : j = 0
    · subst j0; rw [r1.cells (.inl (by omega)), r1.cells (.inl (by omega)), r1.cells (.inl (by omega))]; exact ⟨c1, c2, c3⟩
    · have := r2 (j - 1) (by omega); rwa [show i.toNat + 3 + 3 * (j - 1) = i.toNat + 3 * j by omega] at this
/-- a new list of fields from f on -/
theorem State.fields' {c s st} (S : State c s st) {h' : Buf} {t n f : UInt64} {fs : List Val} (k : Keep s.h h' s.p 2000000) (hf : s.p ≤ f.toNat) (ht : f.toNat + 3 * fs.length ≤ t.toNat) (h2 : t.toNat ≤ (s.at 1).toNat) (hn : n.toNat = fs.length)
    (F : ∀ (i : Nat) x, fs[i]? = some x → IsV s (h'.getD (f.toNat + 3 * i) 0) (h'.getD (f.toNat + 3 * i + 1) 0) (h'.getD (f.toNat + 3 * i + 2) 0) x) :
    State c (Mem.mk (bset (bset (bset s.v 0 t) 2 n) 3 f) h' s.o) { st with fields := fs } ∧ Grow s (Mem.mk (bset (bset (bset s.v 0 t) 2 n) 3 f) h' s.o) := by
  obtain ⟨S1, g1⟩ := S.more k (t := t) (by omega) h2
  have vl : 12 ≤ s.v.length := by have := S.laid.vsize; omega
  generalize hs1 : heapTo s.v h' s.o t = s1' at S1 g1
  generalize hs2 : Mem.mk (bset (bset (bset s.v 0 t) 2 n) 3 f) h' s.o = s2
  have hh : s2.h = s1'.h := by subst hs1; subst hs2; rfl
  have A : ∀ j, s2.at j = if j = 2 then n else if j = 3 then f else s1'.at j := by
    intro j; subst hs1; subst hs2
    rw [at_set _ _ _ _ _ _ (by rw [bset_len, bset_len]; simp only [UInt64.reduceToNat]; omega), at_set _ _ _ _ _ _ (by rw [bset_len]; simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]
    by_cases q4 : j = 2
    · subst q4; rfl
    by_cases q5 : j = 3
    · subst q5; rfl
    rw [if_neg (Ne.symm q5), if_neg (Ne.symm q4), if_neg q4, if_neg q5]; rfl
  have a0 : s1'.p = t.toNat := by subst hs1; unfold Mem.p; rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have p2 : s2.p = s1'.p := by unfold Mem.p; rw [A, if_neg (by decide), if_neg (by decide)]
  have g2 : Grow s1' s2 := ⟨by rw [hh]; exact Keep.refl _ _ _, ⟨by rw [A]; rfl, by rw [A]; rfl, by rw [A]; rfl⟩, by rw [p2]; exact Nat.le_refl _⟩
  have L := S1.laid
  have hh2 : s2.h = h' := by subst hs2; rfl
  refine ⟨⟨⟨by rw [hh]; exact L.hsize, by subst hs1; subst hs2; in_front S.laid.cached, by subst hs1; subst hs2; have := L.few; simpa [heapTo, bset] using this, L.named, by rw [A]; exact L.low, by rw [A]; exact L.mid, by rw [g2.lo, p2, A, A]; exact L.half,
    by rw [A]; exact L.flags, by rw [hh]; exact L.consts, by rw [A]; exact L.zero⟩, fun j z j0 hz => ?_, S1.arrays.keep L g2 (fun k hk _ => by rw [A, if_neg (by omega), if_neg (by omega)]), ?_, fun j z hz => ?_, ?_, by subst hs2; exact S.out, by rw [A]; exact S1.status, fun j hj => ?_⟩, g1.trans g2⟩
  · rw [A, A, A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (S1.vars j z j0 hz).imp id fun V => V.grow L g2
  · rw [A, A, if_pos rfl, if_neg (by decide), if_pos rfl, p2, a0, (g1.trans g2).lo]; exact ⟨hn, ht, .inr (Nat.le_trans S.laid.half.1 hf)⟩
  · rw [hh2, A 3, if_neg (by decide), if_pos rfl]; exact (F j z hz).grow S.laid (g1.trans g2)
  · obtain ⟨w, h1, h2, h3⟩ := S1.line; rw [hh, A, A, A, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact ⟨w, h1, h2, h3.grow g2⟩
  · rw [A, if_neg (by omega), if_neg (by omega)]; exact S1.open' j hj
/-- the line is a text that is there -/
theorem State.lineTo {c s st} (S : State c s st) {k p q : UInt64} {w : Bytes} {y : Val} (h0 : LineIs k w y) (s1 : Str s.h p q w) (l1 : Live s p q) :
    State c (Mem.mk (bset (bset (bset s.v 4 p) 5 q) 11 k) s.h s.o) { st with line := y } ∧ Grow s (Mem.mk (bset (bset (bset s.v 4 p) 5 q) 11 k) s.h s.o) := by
  have vl : 12 ≤ s.v.length := by have := S.laid.vsize; omega
  generalize hs2 : Mem.mk (bset (bset (bset s.v 4 p) 5 q) 11 k) s.h s.o = s2
  have hh : s2.h = s.h := by subst hs2; rfl
  have A : ∀ j, s2.at j = if j = 4 then p else if j = 5 then q else if j = 11 then k else s.at j := by
    intro j; subst hs2
    rw [at_set _ _ _ _ _ _ (by rw [bset_len, bset_len]; simp only [UInt64.reduceToNat]; omega), at_set _ _ _ _ _ _ (by rw [bset_len]; simp only [UInt64.reduceToNat]; omega), at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]
    by_cases q4 : j = 4
    · subst q4; rfl
    by_cases q5 : j = 5
    · subst q5; rfl
    by_cases q11 : j = 11
    · subst q11; rfl
    rw [if_neg (Ne.symm q11), if_neg (Ne.symm q5), if_neg (Ne.symm q4), if_neg q4, if_neg q5, if_neg q11]
  have p2 : s2.p = s.p := by unfold Mem.p; rw [A, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have g2 : Grow s s2 := ⟨by rw [hh]; exact Keep.refl _ _ _, ⟨by rw [A]; rfl, by rw [A]; rfl, by rw [A]; rfl⟩, by rw [p2]; exact Nat.le_refl _⟩
  have L := S.laid
  refine ⟨⟨⟨by rw [hh]; exact L.hsize, by subst hs2; in_front L.cached, by subst hs2; have := L.few; simpa [bset] using this, L.named, by rw [A]; exact L.low, by rw [A]; exact L.mid, by rw [g2.lo, p2, A, A]; exact L.half,
    by rw [A]; exact L.flags, by rw [hh]; exact L.consts, by rw [A]; exact L.zero⟩, fun j z j0 hz => ?_, S.arrays.keep L g2 (fun k hk _ => by rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]), by rw [A, A, p2, g2.lo]; exact S.count, fun j z hz => ?_, ⟨w, by rw [A]; exact h0, ?_, ?_⟩, by subst hs2; exact S.out, by rw [A]; exact S.status, fun j hj => ?_⟩, g2⟩
  · rw [A, A, A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (S.vars j z j0 hz).imp id fun V => V.grow L g2
  · rw [hh, A 3, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact (S.fields j z hz).grow L g2
  · rw [A, A, if_pos rfl, if_neg (by decide), if_pos rfl, hh]; exact s1
  · rw [A, A, if_pos rfl, if_neg (by decide), if_pos rfl]; exact l1.grow g2
  · rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact S.open' j hj
theorem resize_get (fs : List Val) (n i : Nat) (hi : i < n) : (resize fs n)[i]? = some ((fs[i]?).getD (.field [])) := by
  rw [resize]
  by_cases q : i < fs.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos hi, List.getElem?_eq_getElem q]; rfl
  · rw [List.getElem?_append_right (by simp; omega), List.getElem?_eq_none (Nat.not_lt.1 q), List.getElem?_replicate, if_pos (by simp; omega)]; rfl
theorem resize_len (fs : List Val) (n : Nat) : (resize fs n).length = n := by simp [resize]; omega
/-- the cells after `resizeR`: old fields, then empty ones -/
theorem resizeR_raw {c s st} (S : State c s st) (n : UInt64) (hn : n.toNat < 2 ^ 32) : (resizeR s n).e = 21 ∨ (resizeR s n).e = 0 ∧ ∃ h' t, (resizeR s n).s = Mem.mk (bset (bset (bset s.v 0 t) 2 n) 3 (s.at 0)) h' s.o ∧ Keep s.h h' s.p 2000000 ∧
    s.p + 3 * n.toNat ≤ t.toNat ∧ t.toNat ≤ (s.at 1).toNat ∧
    ∀ (i : Nat) x, (resize st.fields n.toNat)[i]? = some x → IsV s (h'.getD (s.p + 3 * i) 0) (h'.getD (s.p + 3 * i + 1) 0) (h'.getD (s.p + 3 * i + 2) 0) x := by
  have L := S.laid
  have ct := S.count; have few := fields_few S; have pl := L.p_le; have hs := L.hsize; have tp := L.top
  have m3 : ∀ u : UInt64, u.toNat < 2 ^ 32 → (u * 3).toNat = 3 * u.toNat := fun u h => by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [resizeR, hasRoom_eq L, m3 n hn]
  by_cases rm : s.p + 3 * n.toNat < (s.at 1).toNat
  rotate_left
  · rw [if_pos (by simpa using rm)]; exact .inl rfl
  rw [if_neg (by simpa using rm)]
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hN, bget_at' s 2 2 rfl, bget_at' s 3 3 rfl, bget_at' s 0 0 rfl]
  right; refine ⟨rfl, ?_⟩
  unfold Mem.p at rm pl ct ⊢
  have dd : (if n < s.at 2 then n else s.at 2).toNat = min n.toNat st.fields.length := by
    by_cases q : n < s.at 2
    · rw [if_pos q]; rw [lt64] at q; omega
    · rw [if_neg q]; rw [lt64] at q; omega
  generalize (if n < s.at 2 then n else s.at 2) = d at dd ⊢
  have d3 := m3 d (by omega)
  have e1 : (s.at 3 + d * 3).toNat = (s.at 3).toNat + 3 * d.toNat := by rw [add_nat _ _ (by omega), d3]
  have e2 : (s.at 0 + d * 3).toNat = (s.at 0).toNat + 3 * d.toNat := by rw [add_nat _ _ (by omega), d3]
  have e3 : (s.at 0 + n * 3).toNat = (s.at 0).toNat + 3 * n.toNat := by rw [add_nat _ _ (by rw [m3 n hn]; omega), m3 n hn]
  obtain ⟨k1, r1⟩ := again_cells (3 * d.toNat) N (s.at 3) (s.at 3 + d * 3) (s.at 0) s.h e1 (by omega) L.short (.inl (by omega)) (by omega) (by omega)
  obtain ⟨k2, r2⟩ := emptyF_eq (n.toNat - d.toNat) N (s.at 0 + d * 3) (s.at 0 + n * 3) _ (by omega) (by omega) (by rw [k1.1]; exact L.short) (by rw [k1.1]; omega)
  refine ⟨_, _, rfl, (k1.then (by rw [e2] at k2; exact k2) (by omega) (by omega)).wide _ _ (Nat.le_refl _) (by omega), by omega, by omega, fun i x hx => ?_⟩
  have hi : i < n.toNat := by have := (List.getElem?_eq_some_iff.1 hx).1; rwa [resize_len] at this
  rw [resize_get _ _ _ hi] at hx; cases hx
  by_cases q : i < st.fields.length
  · rw [k2.cells (.inl (by omega)), k2.cells (.inl (by omega)), k2.cells (.inl (by omega)), show (s.at 0).toNat + 3 * i + 1 = (s.at 0).toNat + (3 * i + 1) by omega, show (s.at 0).toNat + 3 * i + 2 = (s.at 0).toNat + (3 * i + 2) by omega, r1 _ (by omega), r1 _ (by omega), r1 _ (by omega), List.getElem?_eq_getElem q]
    exact S.fields i _ (List.getElem?_eq_getElem q)
  · obtain ⟨z1, z2, z3⟩ := r2 (i - d.toNat) (by omega)
    rw [e2, show (s.at 0).toNat + 3 * d.toNat + 3 * (i - d.toNat) = (s.at 0).toNat + 3 * i by omega] at z1 z2 z3
    rw [z1, z2, z3, List.getElem?_eq_none (Nat.not_lt.1 q)]; exact ⟨rfl, Str.empty (by simp), .inl (by simp)⟩
/-- what `rebuild` does hangs on the new fields only -/
theorem rebuild_fields (fs : List Val) (st : Awk) : rebuild fs st = rebuild fs { st with fields := fs } := by
  have sp : ∀ st, rebuild fs st = (textOf "OFS" st).bind fun (sep, s) => .ok ((), { s with fields := fs, line := .str (joined sep (fs.map Val.text)) }) := fun st => rfl
  have h : ∀ st : Awk, textOf "OFS" st = if (look st.arrays (txt "OFS")).isSome then .error .program else .ok ((st.val (txt "OFS")).text, st) := by
    intro st
    show ((if (look st.arrays (txt "OFS")).isSome then stop .program else if txt "OFS" = txt "NF" then pure (Val.num st.fields.length) else pure ((look st.vars (txt "OFS")).getD .none) : M Val) st).bind (fun (x, s) => .ok (x.text, s)) = _
    rw [if_neg (show ¬ txt "OFS" = txt "NF" by decide)]; split <;> rfl
  rw [sp, sp, h, h]; dsimp only
  cases (look st.arrays (txt "OFS")).isSome <;> rfl
theorem field_test {a n} (h : IsNum a n) : (isNeg a == 1 || decide (65536 < a)) = decide (n < 0 ∨ (maxFields : Int) < n) := by
  have e : (maxFields : Int) = 65536 := rfl
  rw [neg_test h, Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, lt64, e]
  obtain ⟨h1, h2⟩ := h; simp only [UInt64.reduceToNat]; omega
theorem setNF_eq {c s st k a b y} (S : State c s st) (V : IsV s k a b y) : Sim c (setNF s k a b) (setVar (txt "NF") y st) (fun s' _ _ _ _ => Grow s s') := by
  have sp : setVar (txt "NF") y st = (lift (y.toNum false) st).bind fun (n, st) => if n < 0 ∨ maxFields < n then .error .field else rebuild (resize st.fields n.natAbs) st := by
    show (if txt "NF" = txt "NF" then (do let n ← lift (y.toNum false); if n < 0 ∨ maxFields < n then stop .field else rebuild (resize (← get).fields n.natAbs)) else _ : M Unit) st = _
    rw [if_pos rfl]
    cases y.toNum false with
    | error => rfl
    | ok n => show (if n < 0 ∨ maxFields < n then stop .field else _ : M Unit) st = if _ then _ else _
              split <;> rfl
  have p : Sim c (asNum s 0 k a b) _ _ := asNum_eq S false V
  rw [sp, setNF]; dsimp only
  refine Sim.step p fun n st1 e1 _ S1 ⟨g1, _, hn⟩ => ?_
  generalize asNum s 0 k a b = r at S1 g1 hn ⊢
  rw [field_test hn]
  by_cases q : n < 0 ∨ (maxFields : Int) < n
  · rw [if_pos (by simpa using q), if_pos q]; exact Sim.wrong rfl rfl
  rw [if_neg (by simpa using q), if_neg q, rebuild_fields]
  have an := hn.nat (by omega)
  have e : (maxFields : Int) = 65536 := rfl
  rcases resizeR_raw S1 r.a (by omega) with z | ⟨z, h', t, e2, k1, b1, b2, F⟩
  · rw [z, if_pos (by decide)]; exact .inr (.inl z)
  · rw [z, if_neg (by decide), e2]
    have pp : r.s.p = (r.s.at 0).toNat := rfl
    obtain ⟨S2, g2⟩ := S1.fields' (n := r.a) (f := r.s.at 0) (fs := resize st1.fields n.natAbs) k1 (Nat.le_refl _) (by rw [resize_len]; omega) b2 (by rw [resize_len]; exact an) (by rw [← an]; exact F)
    exact (rebuildR_eq S2).mono fun _ g3 => (g1.trans g2).trans g3
theorem setV_eq {c s st i x k a b y} (S : State c s st) (h : c.names[i.toNat]? = some x) (V : IsV s k a b y) : Sim c (setV s i k a b) (setVar x y st) (fun s' _ _ _ _ => Grow s s') := by
  rw [setV]
  by_cases q : i = 0
  · have : x = txt "NF" := (S.laid.nf h).2 (by rw [q]; rfl)
    subst this; rw [if_neg (by simpa using q)]; exact setNF_eq S V
  · have nx : ¬ x = txt "NF" := fun e => q (UInt64.toNat_inj.1 ((S.laid.nf h).1 e))
    have sp : setVar x y st = if (look st.arrays x).isSome then .error .program else .ok ((), { st with vars := store st.vars x y }) := by
      show (if x = txt "NF" then _ else (do if (look (← get).arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x y }) : M Unit) st = _
      rw [if_neg nx]
      show (if (look st.arrays x).isSome then stop .program else modify fun s => { s with vars := store s.vars x y } : M Unit) st = _
      split <;> rfl
    have i1 : 0 < i.toNat := by have : i.toNat ≠ 0 := fun e => q (UInt64.toNat_inj.1 e); omega
    have few := names_few S.laid
    have c0 := name_cell (S.laid.below h) few.1 0 (by decide)
    rw [show i * 3 + 12 + 0 = i * 3 + 12 by simp] at c0; simp only [UInt64.reduceToNat, Nat.add_zero] at c0
    rw [if_pos (by simpa using q), sp, bget_at' s _ _ c0, (S.arrays.kinds _ _ i1 h).1]
    by_cases k5 : s.at (12 + 3 * i.toNat) = 5
    · rw [k5, if_pos (by decide), if_pos (by decide)]; exact Sim.wrong rfl rfl
    obtain ⟨S1, g1⟩ := S.setv h q V k5
    rw [if_neg (by simpa using k5), if_neg (by simpa using k5)]; exact Sim.ok rfl S1 g1
