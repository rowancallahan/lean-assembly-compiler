-- uses: MemPlaces
/-! ### The line and its fields -/
/-- like `IsV`: the text ends at t0 at the latest -/
def IsT (h : Buf) (t0 : Nat) (k a b : UInt64) : Val → Prop
  | .none => k = 1
  | .num n => k = 2 ∧ IsNum a n
  | .str w => k = 3 ∧ Str h a b w ∧ b.toNat ≤ t0
  | .field w => k = 4 ∧ Str h a b w ∧ b.toNat ≤ t0
/-- values side by side from the cell j on -/
def Row (h : Buf) (t0 j : Nat) (xs : List Val) : Prop := ∀ (i : Nat) x, xs[i]? = some x → IsT h t0 (h.getD (j + 3 * i) 0) (h.getD (j + 3 * i + 1) 0) (h.getD (j + 3 * i + 2) 0) x
theorem IsT.keep {h h' : Buf} {t0 T k a b x} (V : IsT h t0 k a b x) (q : Keep h h' t0 T) : IsT h' t0 k a b x := by
  cases x with
  | none => exact V
  | num => exact V
  | str => exact ⟨V.1, q.str V.2.1 (.inl V.2.2), V.2.2⟩
  | field => exact ⟨V.1, q.str V.2.1 (.inl V.2.2), V.2.2⟩
theorem Row.keep {h h' : Buf} {t0 j xs T} (R : Row h t0 j xs) (q : Keep h h' t0 T) (hj : j + 3 * xs.length ≤ t0) : Row h' t0 j xs := by
  intro i x hx
  have hi := (List.getElem?_eq_some_iff.1 hx).1
  rw [q.2 _ (.inl (by omega)), q.2 _ (.inl (by omega)), q.2 _ (.inl (by omega))]; exact (R i x hx).keep q
theorem IsV.isT {c s k a b x} (L : Laid c s) (V : IsV s k a b x) : IsT s.h s.p k a b x := by
  cases x with
  | none => exact V
  | num => exact V
  | str => exact ⟨V.1, V.2.1, V.2.2.below L⟩
  | field => exact ⟨V.1, V.2.1, V.2.2.below L⟩
theorem valText_eq {h : Buf} {t0 k a b x} (V : IsT h t0 k a b x) (t e : UInt64) (hh : h.length < 2 ^ 32) (he : e.toNat ≤ h.length) (h0 : t0 ≤ t.toNat) (room : t.toNat + (if k < 3 then (20 : UInt64) else b - a).toNat < e.toNat) :
    Str (valText k a b t h).h t (valText k a b t h).t x.text ∧ Keep h (valText k a b t h).h t.toNat (valText k a b t h).t.toNat ∧ (valText k a b t h).t.toNat ≤ t.toNat + (if k < 3 then (20 : UInt64) else b - a).toNat := by
  have text : ∀ w, Str h a b w → b.toNat ≤ t0 → t.toNat + (b - a).toNat < e.toNat → Str (again 1099511627776 a b t h) t (t + (b - a)) w ∧ Keep h (again 1099511627776 a b t h) t.toNat (t + (b - a)).toNat ∧ (t + (b - a)).toNat ≤ t.toNat + (b - a).toNat := by
    intro w sw hb rm
    obtain ⟨n, hn, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    have l1 := sw.le; have l2 := sw.len
    have q1 : (t + (b - a)).toNat = t.toNat + w.length := by rw [add_nat _ _ (by omega), l2]
    rw [hn]; obtain ⟨r1, r2⟩ := again_eq w n a b t h sw (by omega) hh (by omega) (.inl (by omega)) _ q1
    exact ⟨r1, r2, by omega⟩
  rw [valText]
  cases x with
  | none => rw [show k = 1 from V, if_neg (by decide), if_pos (by decide)]; dsimp only; exact ⟨Str.empty (by omega), Keep.refl _ _ _, by omega⟩
  | num n =>
    obtain ⟨rfl, V⟩ := V
    simp only [show (2 : UInt64) < 3 by decide, if_true, UInt64.reduceToNat] at room ⊢
    rw [if_pos (by decide)]
    obtain ⟨r1, r2, r3⟩ := numText_eq V t h hh (by omega)
    exact ⟨r1, r2, by omega⟩
  | str w =>
    obtain ⟨rfl, h1, h2⟩ := V
    simp only [show ¬ (3 : UInt64) < 3 by decide, if_false] at room ⊢
    rw [if_neg (by decide), if_neg (by decide)]; exact text w h1 h2 room
  | field w =>
    obtain ⟨rfl, h1, h2⟩ := V
    simp only [show ¬ (4 : UInt64) < 3 by decide, if_false] at room ⊢
    rw [if_neg (by decide), if_neg (by decide)]; exact text w h1 h2 room
theorem joinAt_eq (xs : List Val) : ∀ (n : Nat) (j m p q t e : UInt64) (h : Buf) (t0 : Nat) (sep : Bytes), Row h t0 j.toNat xs → j.toNat + 3 * xs.length ≤ t0 → m.toNat = xs.length → Str h p q sep → q.toNat ≤ t0 → t0 ≤ t.toNat →
    h.length < 2 ^ 32 → t.toNat ≤ e.toNat → e.toNat ≤ h.length → xs.length < n →
    (joinAt n j m p q t e h).ok = 0 ∨ (joinAt n j m p q t e h).ok = 1 ∧ Str (joinAt n j m p q t e h).h t (joinAt n j m p q t e h).t (joined sep (xs.map Val.text)) ∧
      Keep h (joinAt n j m p q t e h).h t.toNat (joinAt n j m p q t e h).t.toNat ∧ (joinAt n j m p q t e h).t.toNat ≤ e.toNat := by
  induction xs with
  | nil =>
    intro n j m p q t e h t0 sep R hj hm ss hq h0 hh te he hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : m = 0 := UInt64.toNat_inj.1 hm
    rw [joinAt, if_pos (by simpa using this)]; dsimp only; exact .inr ⟨rfl, Str.empty (by omega), Keep.refl _ _ _, te⟩
  | cons x xs ih =>
    intro n j m p q t e h t0 sep R hj hm ss hq h0 hh te he hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    simp only [List.length_cons] at hj hm hn
    have m0 : m ≠ 0 := by intro e; rw [e] at hm; simp at hm
    obtain ⟨j1, j2, j3⟩ := add3 (t := j) (by omega)
    have V := R 0 x rfl
    simp only [Nat.mul_zero, Nat.add_zero] at V
    rw [joinAt, if_neg (by simpa using m0)]; dsimp only
    unfold bget; rw [j1, j2]
    generalize h.getD j.toNat 0 = k at V ⊢
    generalize h.getD (j.toNat + 1) 0 = a at V ⊢
    generalize h.getD (j.toNat + 2) 0 = b at V ⊢
    have ls := ss.len; have ls' := ss.le
    have small : (if k < 3 then (20 : UInt64) else b - a).toNat < 2 ^ 33 := by
      by_cases z : k < 3
      · rw [if_pos z]; decide
      · rw [if_neg z]; cases x with
        | none => exact absurd (show k < 3 by rw [show k = 1 from V]; decide) z
        | num => exact absurd (show k < 3 by rw [V.1]; decide) z
        | str => have := V.2.1.len; have := V.2.1.le; omega
        | field => have := V.2.1.len; have := V.2.1.le; omega
    by_cases rm : (if k < 3 then (20 : UInt64) else b - a) + (q - p) < e - t
    rotate_left
    · rw [if_pos (by simpa using rm)]; exact .inl rfl
    rw [if_neg (by simpa using rm)]
    rw [lt64, add_nat _ _ (by omega), sub_nat _ _ te, ls] at rm
    obtain ⟨r1, r2, r3⟩ := valText_eq V t e hh he h0 (by omega)
    generalize valText k a b t h = r at r1 r2 r3 ⊢
    have l1 := r1.le
    by_cases one : m = 1
    · have : xs = [] := by rw [one] at hm; simpa using hm
      subst this
      rw [if_pos (by simpa using one)]; exact .inr ⟨rfl, r1, r2, by dsimp only; omega⟩
    · have ne : xs ≠ [] := fun z => by rw [z] at hm; exact one (UInt64.toNat_inj.1 hm)
      rw [if_neg (by simpa using one)]
      obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
      rw [hN]
      have q1 : (r.t + (q - p)).toNat = r.t.toNat + sep.length := by rw [add_nat _ _ (by omega), ls]
      have s2 := r2.str ss (.inl (by omega))
      obtain ⟨u1, u2⟩ := again_eq sep N p q r.t r.h s2 (by omega) (by rw [r2.1]; exact hh) (by rw [r2.1]; omega) (.inl (by omega)) _ q1
      have k2 := r2.then u2 (by omega) (by omega)
      have m1 : (m - 1).toNat = xs.length := by have := (pred_nat m m0).1; omega
      have R2 : Row (again N p q r.t r.h) t0 (j + 3).toNat xs := by
        rw [j3]
        have := R.keep (k2.wide t0 (r.t + (q - p)).toNat (by omega) (Nat.le_refl _)) (by simpa using hj)
        intro i x hx; have := this (i + 1) x (by simpa using hx)
        rwa [show j.toNat + 3 * (i + 1) = j.toNat + 3 + 3 * i by omega] at this
      rcases ih n (j + 3) (m - 1) p q (r.t + (q - p)) e _ t0 sep R2 (by omega) m1 (u2.str s2 (.inl (by omega))) hq (by omega) (by rw [k2.1]; exact hh) (by omega) (by rw [k2.1]; exact he) (by omega) with z | ⟨z1, z2, z3, z4⟩
      · exact .inl z
      · have l3 := z2.le
        refine .inr ⟨z1, ?_, k2.then z3 (by omega) (by omega), z4⟩
        have jj : joined sep ((x :: xs).map Val.text) = x.text ++ sep ++ joined sep (xs.map Val.text) := by
          cases xs with
          | nil => exact absurd rfl ne
          | cons y ys => rfl
        rw [jj]; exact ((z3.str (u2.str r1 (.inl (Nat.le_refl _))) (.inl (by omega))).join (z3.str u1 (.inl (Nat.le_refl _)))).join z2
theorem ofs_name : ownVars[4]? = some (txt "OFS") ∧ txt "OFS" ≠ txt "NF" ∧ ownVars[3]? = some (txt "FS") ∧ txt "FS" ≠ txt "NF" ∧ ownVars[5]? = some (txt "ORS") ∧ txt "ORS" ≠ txt "NF" := by decide
/-- the cells 0, 4, 5 and 11 are new: a new line -/
theorem State.line' {c s st} (S : State c s st) {h' : Buf} {t : UInt64} {w : Bytes} (k : Keep s.h h' s.p 2000000) (s1 : Str h' (s.at 0) t w) (h2 : t.toNat ≤ (s.at 1).toNat) :
    State c (Mem.mk (bset (bset (bset (bset s.v 0 t) 4 (s.at 0)) 5 t) 11 3) h' s.o) { st with line := .str w } ∧ Grow s (Mem.mk (bset (bset (bset (bset s.v 0 t) 4 (s.at 0)) 5 t) 11 3) h' s.o) := by
  have h1 : s.p ≤ t.toNat := by have := s1.1; unfold Mem.p; omega
  obtain ⟨S1, g1⟩ := S.more k h1 h2
  have vl : 12 ≤ s.v.length := by have := S.laid.vsize; omega
  generalize hs1 : heapTo s.v h' s.o t = s1' at S1 g1
  generalize hs2 : Mem.mk (bset (bset (bset (bset s.v 0 t) 4 (s.at 0)) 5 t) 11 3) h' s.o = s2
  have hh : s2.h = s1'.h := by subst hs1; subst hs2; rfl
  have A : ∀ j, s2.at j = if j = 4 then s.at 0 else if j = 5 then t else if j = 11 then 3 else s1'.at j := by
    intro j; subst hs1; subst hs2
    rw [at_set _ _ _ _ _ _ (by rw [bset_len, bset_len, bset_len]; simp only [UInt64.reduceToNat]; omega), at_set _ _ _ _ _ _ (by rw [bset_len, bset_len]; simp only [UInt64.reduceToNat]; omega), at_set _ _ _ _ _ _ (by rw [bset_len]; simp only [UInt64.reduceToNat]; omega)]
    simp only [UInt64.reduceToNat]
    by_cases q4 : j = 4
    · subst q4; rfl
    by_cases q5 : j = 5
    · subst q5; rfl
    by_cases q11 : j = 11
    · subst q11; rfl
    rw [if_neg (Ne.symm q11), if_neg (Ne.symm q5), if_neg (Ne.symm q4), if_neg q4, if_neg q5, if_neg q11]; rfl
  have a0 : s2.at 0 = t := by rw [A, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; subst hs1; rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have p2 : s2.p = s1'.p := by unfold Mem.p; rw [A, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  have g2 : Grow s1' s2 := ⟨by rw [hh]; exact Keep.refl _ _ _, ⟨by rw [A]; rfl, by rw [A]; rfl, by rw [A]; rfl⟩, by rw [p2]; exact Nat.le_refl _⟩
  have L := S1.laid
  have hh2 : s2.h = h' := by subst hs2; rfl
  refine ⟨⟨⟨by rw [hh]; exact L.hsize, by subst hs1; subst hs2; in_front S.laid.cached, by subst hs1; subst hs2; have := L.few; simpa [heapTo, bset] using this, L.named, by rw [A]; exact L.low, by rw [A]; exact L.mid, by rw [g2.lo, p2, A, A]; exact L.half,
    by rw [A]; exact L.flags, by rw [hh]; exact L.consts, by rw [A]; exact L.zero⟩, fun j z j0 hz => ?_, S1.arrays.keep L g2 (fun k hk _ => by rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]), by rw [A, A, p2, g2.lo]; exact S1.count, fun j z hz => ?_, ⟨w, ⟨by rw [A]; rfl, rfl⟩, ?_, ?_⟩, by subst hs2; exact S.out, by rw [A]; exact S1.status, fun j hj => ?_⟩, g1.trans g2⟩
  · rw [A, A, A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (S1.vars j z j0 hz).imp id fun V => V.grow L g2
  · rw [hh, A 3, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact (S1.fields j z hz).grow L g2
  · rw [A, A, if_pos rfl, if_neg (by decide), if_pos rfl, hh2]; exact s1
  · rw [A, A, if_pos rfl, if_neg (by decide), if_pos rfl]; right
    rw [(g1.trans g2).lo]; refine ⟨S.laid.half.1, ?_⟩; unfold Mem.p; rw [a0]; exact Nat.le_refl _
  · rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact S1.open' j hj
/-- the line is made of the fields again -/
theorem rebuildR_eq {c s st} (S : State c s st) : Sim c (rebuildR s) (rebuild st.fields st) (fun s' _ _ _ _ => Grow s s') := by
  have ofs := ofs_name
  have L := S.laid
  have p := textV_eq (k := 4) (x := "OFS") S (by rw [L.names12 (by decide)]; exact ofs.1) ofs.2.1
  have sp : rebuild st.fields st = (textOf "OFS" st).bind fun (sep, s) => .ok ((), { s with fields := st.fields, line := .str (joined sep (st.fields.map Val.text)) }) := rfl
  rw [rebuildR, sp]; dsimp only
  refine Sim.step p fun sep st1 e1 _ S1 ⟨g1, _, t1, l1⟩ => ?_
  rw [textOf_eq (i := 4) S ofs.2.1 (by rw [L.names12 (by decide)]; exact ofs.1) (by decide)] at e1; cases e1
  generalize textV s 4 = r at S1 g1 t1 l1 ⊢
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [hN, bget_at' r.s 3 3 rfl, bget_at' r.s 2 2 rfl, bget_at' r.s 0 0 rfl, bget_at' r.s 1 1 rfl]
  have L1 := S1.laid
  have ct := S1.count; have few := fields_few S1
  have R : Row r.s.h r.s.p (r.s.at 3).toNat st.fields := fun i x hx => (S1.fields i x hx).isT L1
  rcases joinAt_eq st.fields N (r.s.at 3) (r.s.at 2) r.a r.b (r.s.at 0) (r.s.at 1) r.s.h r.s.p _ R ct.2.1 ct.1 t1 (l1.below L1) (Nat.le_refl _) L1.short L1.half.2.1 (by rw [L1.hsize]; exact L1.top) (by omega) with z | ⟨z1, z2, z3, z4⟩
  · rw [z, if_pos (by decide)]; exact Sim.full _
  · rw [z1, if_neg (by decide)]
    obtain ⟨S2, g2⟩ := S1.line' (z3.wide _ _ (Nat.le_refl _) (Nat.le_trans z4 L1.top)) z2 z4
    exact Sim.ok rfl S2 (g1.trans g2)
