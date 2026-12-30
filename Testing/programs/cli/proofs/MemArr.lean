-- uses: MemForm
/-! ### Whole arrays (lib/AwkTable.lean): delete, count, the key of several values -/
/-- the rows from j on that stay are moved to t and on -/
theorem cutE_eq {h : Buf} (all g a b m : UInt64) : ∀ (R : List Six) (n : Nat) (j t : UInt64) (v : Buf), R.length < n → m.toNat = j.toNat + 6 * R.length → t.toNat ≤ j.toNat → m.toNat ≤ v.length → v.length < 2 ^ 32 → sixes v j.toNat R.length = R →
    ∀ keep : List Six, keep = R.filter (fun r => !(r.t &&& 8589934591 == g && (all == 1 || equalAt h r.p r.q a b == 1))) →
    (cutE n all g a b j m t v h).t.toNat = t.toNat + 6 * keep.length ∧ Keep v (cutE n all g a b j m t v h).v t.toNat m.toNat ∧ sixes (cutE n all g a b j m t v h).v t.toNat keep.length = keep
  | [], n + 1, j, t, v, _, hm, tj, _, _, _, keep, hk => by
    subst hk; rw [cutE, if_pos (by simp [lt64]; simp at hm; omega)]; exact ⟨rfl, Keep.refl _ _ _, rfl⟩
  | r :: R, n + 1, j, t, v, hn, hm, tj, mv, hv, hr, keep, hk => by
    rw [List.length_cons] at hn hm
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := six_get v (j := j) (by omega)
    obtain ⟨_, _, _, _, _, j6⟩ := add6 (j := j) (by omega)
    obtain ⟨_, _, _, _, _, t6⟩ := add6 (j := t) (by omega)
    rw [List.length_cons, sixes] at hr
    obtain ⟨r1, r2⟩ := List.cons.inj hr
    rw [cutE, if_neg (by simp [lt64]; omega)]; dsimp only
    rw [g0, g1, g2, g3, g4, g5, r1]
    rw [List.filter_cons] at hk
    cases q : (r.t &&& 8589934591 == g && (all == 1 || equalAt h r.p r.q a b == 1)) with
    | true =>
      rw [q, if_neg (by decide)] at hk
      rw [if_pos rfl]
      obtain ⟨a1, a2, a3⟩ := cutE_eq all g a b m R n (j + 6) t v (by omega) (by omega) (by omega) mv hv (by rw [j6]; exact r2) keep hk
      exact ⟨a1, a2, a3⟩
    | false =>
      rw [q, if_pos (by decide)] at hk
      rw [if_neg (by decide)]
      obtain ⟨k1, c1⟩ := six_eq v t r.t r.p r.q r.k r.c r.d (by omega) hv
      obtain ⟨a1, a2, a3⟩ := cutE_eq all g a b m R n (j + 6) (t + 6) (six v t r.t r.p r.q r.k r.c r.d) (by omega) (by omega) (by omega) (by rw [k1.1]; exact mv) (by rw [k1.1]; exact hv)
        (by rw [j6, sixes_keep _ _ fun k h1 _ => k1.2 k (.inr (by omega))]; exact r2) _ rfl
      rw [t6] at a1 a2 a3
      subst hk
      refine ⟨by rw [a1, List.length_cons]; omega, k1.then a2 (by omega) (by omega), ?_⟩
      rw [List.length_cons, sixes, a3, sixAt_keep fun k _ h2 => a2.2 k (.inl h2), c1]
/-- the same for pairs -/
theorem filter_pairs {s : Mem} (Z : List (Six × Elt)) (p : Six → Bool) (q : Elt → Bool) (h : ∀ z ∈ Z, p z.1 = q z.2) :
    (Z.map (·.1)).filter p = (Z.filter fun z => q z.2).map (·.1) ∧ (Z.filter fun z => q z.2).map (·.2) = (Z.map (·.2)).filter q := by
  induction Z with
  | nil => exact ⟨rfl, rfl⟩
  | cons z Z ih =>
    obtain ⟨h1, h2⟩ := ih fun y hy => h y (by simp [hy])
    have h0 := h z (by simp)
    simp only [List.map_cons, List.filter_cons, h0]
    cases q z.2 <;> simp [h1, h2]
theorem rel_filter (T : List Elt) (i : Nat) (p : Elt → Bool) (q : Bytes × Val → Bool) (h : ∀ e, e.own = i + 3 → p e = q (e.key, e.val)) : rel (T.filter p) i = (rel T i).filter q := by
  induction T with
  | nil => rfl
  | cons e T ih =>
    rw [rel_cons, List.filter_append, ← ih, List.filter_cons]
    by_cases o : e.own = i + 3
    · rw [if_pos o, h e o]
      rw [List.filter_cons]; cases q (e.key, e.val) <;> simp [rel_cons, o]
    · rw [if_neg o]
      cases p e <;> simp [rel_cons, o]
theorem div6 {a b : UInt64} {n : Nat} (h : a.toNat = b.toNat + 6 * n) : ((a - b) / 6).toNat = n := by
  rw [UInt64.toNat_div, sub_nat _ _ (by omega)]; simp only [UInt64.reduceToNat]; omega
/-- some elements of g go; q says which stay -/
theorem dropR_run {c s st x a b} {g all : UInt64} (q : Bytes × Val → Bool) (S : State c s st) (hx : c.names[g.toNat]? = some x) (hq : ∀ r e, SixIs s r e → (all == 1 || equalAt s.h r.p r.q a b == 1) = !q (e.key, e.val)) :
    Sim c (dropR s all g a b) ((getArray x st).bind fun (l, st) => setArray x (l.filter q) st) (fun s' _ _ _ _ => Grow s s' ∧ s'.p = s.p ∧ s'.h = s.h ∧ s'.at 1 = s.at 1) := by
  have L := S.laid; have fd := c.f_eq; have vs := L.vsize; have vf := L.few
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have gl := L.below hx
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨t1, t2, t3⟩ := S.tabEnd T
  have ln := T.count.2
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have g3 : (g + 3).toNat = g.toNat + 3 := (add3 (t := g) (by omega)).2.2
  rw [dropR, isArr_eq S hx, getArray_eq]
  by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
  · rw [if_pos ar, if_pos (by decide), if_pos ar]; exact Sim.wrong rfl rfl
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L.nf hx).2 e)); omega
  rw [if_neg ar, if_neg (by decide), if_neg ar]
  show Sim c _ (setArray x _ st) _
  rw [setArray_eq, if_neg ar, hN]; dsimp only
  let p : Elt → Bool := fun e => !(decide (e.own = g.toNat + 3) && !q (e.key, e.val))
  obtain ⟨f1, f2⟩ := filter_pairs (s := s) Z (fun r => !(r.t &&& 8589934591 == g + 3 && (all == 1 || equalAt s.h r.p r.q a b == 1))) p (fun z hz => by
    have R := T.pairs.2 z hz
    rw [R.owner (g + 3), hq _ _ R, g3])
  obtain ⟨a1, a2, a3⟩ := cutE_eq (h := s.h) all (g + 3) a b (_root_.tabEnd s.v) (Z.map (·.1)) N (bget s.v 14) (bget s.v 14) s.v (by rw [List.length_map]; omega) (by rw [t1, t2, List.length_map]) (Nat.le_refl _) (by omega) (by omega)
    (by rw [t1, List.length_map]; exact T.pairs.1) _ rfl
  rw [f1, List.length_map] at a1 a3
  generalize cutE N all (g + 3) a b (bget s.v 14) (_root_.tabEnd s.v) (bget s.v 14) s.v s.h = r at a1 a2 a3 ⊢
  rw [t1] at a2 a3
  have le : (Z.filter fun z => p z.2).length ≤ Z.length := List.length_filter_le _ _
  have hid : ∀ e : Elt, 2 ^ 32 ≤ e.own → p e = true := fun e he => by
    have : ¬ e.own = g.toNat + 3 := by omega
    simp [p, this]
  obtain ⟨S1, g1, _⟩ := S.put (n := (r.t - bget s.v 14) / 6) (Z' := Z.filter fun z => p z.2) (l := rel (((Z.filter fun z => p z.2)).map (·.2)) g.toNat) T hx ar (a2.wide _ _ (Nat.le_refl _) (by omega)) a3
    (fun z hz => T.pairs.2 z (List.mem_filter.1 hz).1) ⟨div6 a1, by omega⟩
    (T.uniq.sublist (by rw [f2]; exact ((List.filter_sublist).filter _).map _)) rfl
    (fun i _ hi => by
      rw [f2, rel_filter _ i p (fun _ => true) (fun e he => by
        have : ¬ e.own = g.toNat + 3 := by omega
        simp [p, this])]
      exact List.filter_eq_self.2 fun _ _ => rfl)
    (by
      rw [f2, List.filter_filter, ← T.hid]
      refine List.filter_congr fun e _ => ?_
      by_cases o : 2 ^ 32 ≤ e.own
      · rw [hid e o, Bool.and_true]
      · simp [o])
  have cells := put_cells (n := (r.t - bget s.v 14) / 6) S g0 gl (a2.wide _ _ (Nat.le_refl _) (by omega : _ ≤ c.n))
  refine Sim.ok (x := ()) ?_ S1 ⟨g1, ?_, rfl, g1.same.1⟩
  · rw [f2, rel_filter _ g.toNat p q (fun e he => by simp [p, he]), T.rels _ _ g0 hx]
  · exact congrArg UInt64.toNat (cells.1.2 0 (.inl (by omega)))
theorem deleteAll_eq {c s st x} {g : UInt64} (S : State c s st) (hx : c.names[g.toNat]? = some x) : Sim c (dropR s 1 g 0 0) (setArray x [] st) (fun s' _ _ _ _ => Grow s s' ∧ s'.p = s.p ∧ s'.h = s.h ∧ s'.at 1 = s.at 1) := by
  have p := dropR_run (a := 0) (b := 0) (all := 1) (fun _ => false) S hx (fun _ _ _ => rfl)
  have : ((getArray x st).bind fun (l, st) => setArray x (l.filter fun _ => false) st) = setArray x [] st := by
    rw [setArray_eq, getArray_eq]
    by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
    · rw [if_pos ar, if_pos ar]; rfl
    · rw [if_neg ar, if_neg ar]; show setArray x (List.filter _ _) st = _
      rw [setArray_eq, if_neg ar, List.filter_eq_nil_iff.2 (by simp)]
  rwa [this] at p
/-- the length of a text is a number -/
theorem len_num {h a b w} (s : Str h a b w) (hh : h.length < 2 ^ 32) : IsNum (b - a) (w.length : Int) := by have := s.len; have := s.le; exact ⟨by omega, by omega⟩
theorem countE_eq (g : UInt64) (G : Nat) (hG : g.toNat = G) {s : Mem} : ∀ (Z : List (Six × Elt)) (n : Nat) (j m k : UInt64), Z.length < n → m.toNat = j.toNat + 6 * Z.length → m.toNat < 2 ^ 32 → k.toNat + Z.length < 2 ^ 32 → Pairs s j.toNat Z →
    (countE n g j m k s.v).toNat = k.toNat + ((Z.map (·.2)).filter (·.own = G)).length
  | [], n + 1, j, m, k, _, hm, _, _, _ => by rw [countE, if_pos (by simp [lt64]; simp at hm; omega)]; rfl
  | z :: Z, n + 1, j, m, k, hn, hm, hs, hk, P => by
    rw [List.length_cons] at hn hm hk
    obtain ⟨g0, _⟩ := six_get s.v (j := j) (by omega)
    obtain ⟨_, _, _, _, _, j6⟩ := add6 (j := j) (by omega)
    have r := P.1; rw [List.length_cons, sixes] at r
    obtain ⟨r1, r2⟩ := List.cons.inj r
    have r1 : sixAt s.v j.toNat = z.1 := r1
    have k1 := (add3 (t := k) (by omega)).1
    have P' : Pairs s (j + 6).toNat Z := ⟨by rw [j6]; exact r2, fun y hy => P.2 y (by simp [hy])⟩
    rw [countE, if_neg (by simp [lt64]; omega), owner, g0, r1, (P.2 z (by simp)).owner g, hG, List.map_cons, List.filter_cons]
    by_cases q : z.2.own = G
    · rw [if_pos (by simpa using q), if_pos (by simpa using q), countE_eq g G hG Z n (j + 6) m (k + 1) (by omega) (by omega) hs (by omega) P', k1, List.length_cons]; omega
    · rw [if_neg (by simpa using q), if_neg (by simpa using q), countE_eq g G hG Z n (j + 6) m k (by omega) (by omega) hs (by omega) P']
theorem lengthR_eq {c s st x} {g : UInt64} (S : State c s st) (hx : c.names[g.toNat]? = some x) :
    Sim c (lengthR s g) (match look st.arrays x with | some l => .ok (.num l.length, st) | none => (getVar x st).bind fun (y, st) => .ok (.num y.text.length, st)) (Gives s) := by
  have L := S.laid; have fd := c.f_eq; have vs := L.vsize; have vf := L.few
  have few := names_few L; have gl := L.below hx
  have c0 := name_cell gl few.1 0 (by decide)
  rw [show g * 3 + 12 + 0 = g * 3 + 12 by simp] at c0; simp only [UInt64.reduceToNat, Nat.add_zero] at c0
  have some5 : (g != 0 && bget s.v (g * 3 + 12) == 5) = (look st.arrays x).isSome := by
    rw [bget_at' s _ _ c0]
    by_cases q : g = 0
    · have : x = txt "NF" := (L.nf hx).2 (by rw [q]; rfl)
      rw [this, S.arrays.nf]; simp [q]
    · have i1 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => q (UInt64.toNat_inj.1 e); omega
      rw [(S.arrays.kinds _ _ i1 hx).1, show (g != 0) = true by simpa using q, Bool.true_and]; rfl
  rw [lengthR, some5]
  cases h : look st.arrays x with
  | none =>
    rw [if_neg (by decide)]; dsimp only
    have : ((getVar x st).bind fun (y, st) => (.ok (.num y.text.length, st) : Except Reason (Val × Awk))) = ((getVar x st).bind fun (y, st) => .ok (y.text, st)).bind fun (w, st) => .ok (.num w.length, st) := by cases getVar x st <;> rfl
    rw [this]
    refine Sim.step (textV_any S hx) fun w st1 _ _ S1 ⟨g1, _, t1, _⟩ => ?_
    exact Sim.ok rfl S1 ⟨g1, rfl, len_num t1 S1.laid.short⟩
  | some l =>
    rw [if_pos (show (some l).isSome = true from rfl)]
    obtain ⟨Z, T⟩ := S.tabs
    obtain ⟨t1, t2, t3⟩ := S.tabEnd T
    have ln := T.count.2
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    have g0 : 0 < g.toNat := by
      have : g.toNat ≠ 0 := fun e => by have : x = txt "NF" := (L.nf hx).2 e
                                        rw [this, S.arrays.nf] at h; cases h
      omega
    have rl := T.rels _ _ g0 hx
    rw [h, Option.getD_some] at rl
    have ce := countE_eq (g + 3) (g.toNat + 3) (add3 (t := g) (by omega)).2.2 Z N (bget s.v 14) (_root_.tabEnd s.v) 0 (by omega) (by rw [t1, t2]) (by omega) (by simp only [UInt64.reduceToNat]; omega) (by rw [t1]; exact T.pairs)
    have le : ((Z.map (·.2)).filter (·.own = g.toNat + 3)).length ≤ Z.length := Nat.le_trans (List.length_filter_le _ _) (by simp)
    rw [hN]
    refine Sim.ok rfl S ⟨Grow.refl _, rfl, ?_⟩
    simp only [UInt64.reduceToNat, Nat.zero_add] at ce
    have e : l.length = ((Z.map (·.2)).filter (·.own = g.toNat + 3)).length := by rw [rl, rel, List.length_map]
    exact ⟨by omega, by omega⟩
/-! the key -/
/-- values that wait, in a heap that is used up to t0 -/
def Chain (h : Buf) (t0 : Nat) : List Val → UInt64 → Prop
  | [], j => j = 0
  | x :: xs, j => xs.length < j.toNat ∧ j.toNat + 4 ≤ t0 ∧ IsT h t0 (bget h j) (bget h (j + 1)) (bget h (j + 2)) x ∧ Chain h t0 xs (bget h (j + 3))
theorem Wait.chain {c s} (L : Laid c s) : ∀ (xs : List Val) (j : UInt64), Wait s xs j → Chain s.h s.p xs j
  | [], _, h => h
  | _ :: xs, _, ⟨h0, h1, h2, h3⟩ => ⟨h0, h1, h2.isT L, h3.chain L xs _⟩
theorem Chain.keep {h h' : Buf} {t0 T : Nat} (k : Keep h h' t0 T) (small : t0 < 2 ^ 32) : ∀ (xs : List Val) (j : UInt64), Chain h t0 xs j → Chain h' t0 xs j
  | [], _, h => h
  | _ :: xs, j, ⟨h0, h1, h2, h3⟩ => by
    obtain ⟨j1, j2, j3⟩ := add3 (t := j) (by omega)
    refine ⟨h0, h1, ?_, ?_⟩
    · rw [k.get j (.inl (by omega)), k.get (j + 1) (.inl (by omega)), k.get (j + 2) (.inl (by omega))]; exact h2.keep k
    · rw [k.get (j + 3) (.inl (by omega))]; exact Chain.keep k small xs _ h3
theorem keysAt_eq {p q e : UInt64} {sep : Bytes} {t0 : Nat} : ∀ (xs : List Val) (n : Nat) (j t : UInt64) (h : Buf), xs ≠ [] → Chain h t0 xs j → Str h p q sep → q.toNat ≤ t0 → t0 ≤ t.toNat → h.length < 2 ^ 32 → t.toNat ≤ e.toNat → e.toNat ≤ h.length → xs.length < n →
    (keysAt n j p q t e h).ok = 0 ∨ (keysAt n j p q t e h).ok = 1 ∧ Str (keysAt n j p q t e h).h t (keysAt n j p q t e h).t (joined sep (xs.map Val.text)) ∧ Keep h (keysAt n j p q t e h).h t.toNat (keysAt n j p q t e h).t.toNat ∧ (keysAt n j p q t e h).t.toNat ≤ e.toNat
  | [], _, _, _, _, ne, _, _, _, _, _, _, _, _ => absurd rfl ne
  | x :: xs, n + 1, j, t, h, _, ⟨c0, c1, c2, c3⟩, ss, hq, h0, hh, te, he, hn => by
    rw [List.length_cons] at hn
    have l1 := ss.le; have l2 := ss.len
    rw [keysAt]; dsimp only
    generalize bget h j = k at c2 ⊢
    generalize bget h (j + 1) = a at c2 ⊢
    generalize bget h (j + 2) = b at c2 ⊢
    have small : (if k < 3 then (20 : UInt64) else b - a).toNat < 2 ^ 32 := by
      by_cases q : k < 3
      · rw [if_pos q]; decide
      · rw [if_neg q]
        have : ∀ w, Str h a b w → (b - a).toNat < 2 ^ 32 := fun w s => by have := s.len; have := s.le; omega
        cases x with
        | none => rw [show k = 1 from c2] at q; exact absurd (by decide) q
        | num => rw [c2.1] at q; exact absurd (by decide) q
        | str => exact this _ c2.2.1
        | field => exact this _ c2.2.1
    have vt := valText_eq c2 t e hh he h0
    generalize (if k < 3 then (20 : UInt64) else b - a) = need at small vt ⊢
    by_cases rm : need + (q - p) < e - t
    rotate_left
    · rw [if_pos (by simpa using rm)]; exact .inl rfl
    rw [if_neg (by simpa using rm)]
    have ad : need.toNat + (q - p).toNat < 2 ^ 64 := by rw [l2]; omega
    rw [lt64, add_nat _ _ ad, l2, sub_nat _ _ te] at rm
    obtain ⟨v1, v2, v3⟩ := vt (by omega)
    generalize valText k a b t h = r at v1 v2 v3 ⊢
    have l3 := v1.le
    by_cases i0 : bget h (j + 3) = 0
    · rw [if_pos (by simpa using i0)]
      cases xs with
      | nil => exact .inr ⟨rfl, v1, v2, by show r.t.toNat ≤ e.toNat; omega⟩
      | cons y ys => have := c3.1; rw [i0] at this; exact absurd this (Nat.not_lt_zero _)
    rw [if_neg (by simpa using i0)]
    have ne : xs ≠ [] := by rintro rfl; exact i0 c3
    obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
    rw [hN]
    have q1 : (r.t + (q - p)).toNat = r.t.toNat + sep.length := by rw [add_nat _ _ (by omega), l2]
    obtain ⟨s1, s2⟩ := again_eq sep N p q r.t r.h (v2.str ss (.inl (by omega))) (by omega) (by rw [v2.1]; exact hh) (by rw [v2.1]; omega) (.inl (by omega)) _ q1
    generalize again N p q r.t r.h = h2 at s1 s2 ⊢
    have K : Keep h h2 t.toNat (r.t + (q - p)).toNat := v2.then s2 (by omega) (by omega)
    have K0 : Keep h h2 t0 (r.t + (q - p)).toNat := K.wide _ _ h0 (Nat.le_refl _)
    rcases keysAt_eq (e := e) xs n (bget h (j + 3)) (r.t + (q - p)) h2 ne (c3.keep K0 (by omega)) (K0.str ss (.inl hq)) hq (by rw [q1]; omega) (by rw [K.1]; exact hh) (by rw [q1]; omega) (by rw [K.1]; exact he) (by omega) with z | ⟨z1, z2, z3, z4⟩
    · exact .inl z
    · refine .inr ⟨z1, ?_, K.then z3 (by omega) (by have := z2.le; omega), z4⟩
      have o1 := z3.str (s2.str v1 (.inl (Nat.le_refl _))) (.inl (by omega))
      have o2 := z3.str s1 (.inl (Nat.le_refl _))
      cases xs with
      | nil => exact absurd rfl ne
      | cons y ys =>
        show Str _ _ _ (x.text ++ sep ++ joined sep ((y :: ys).map Val.text))
        exact (o1.join o2).join z2
/-- the key of the values that wait from j on -/
def keyOfs (xs : List Val) (st : Awk) : Except Reason (Bytes × Awk) := (textOf "SUBSEP" st).bind fun (sep, st) => .ok (joined sep (xs.map Val.text), st)
theorem keyR_eq {c s st xs j} (S : State c s st) (ne : xs ≠ []) (W : Wait s xs j) : Sim c (keyR s j) (keyOfs xs st) (GivesT s) := by
  have nm : ownVars[6]? = some (txt "SUBSEP") ∧ txt "SUBSEP" ≠ txt "NF" := by decide
  have pf := textV_eq (k := 6) (x := "SUBSEP") S (by rw [S.laid.names12 (by decide)]; exact nm.1) nm.2
  rw [keyR, keyOfs]; dsimp only
  refine Sim.step pf fun f st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
  generalize textV s 6 = r at S1 g1 t1 l1 ⊢
  have L1 := S1.laid
  have C := (W.grow S.laid g1).chain L1
  have pl := L1.p_le; have hs := L1.hsize; have tp := L1.top; have hf := L1.half.2.1
  have wl := (W.grow S.laid g1).length
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [bget_at' r.s 0 0 rfl, bget_at' r.s 1 1 rfl, hN]
  rcases keysAt_eq (e := r.s.at 1) xs N j (r.s.at 0) r.s.h ne C t1 (l1.below L1) (Nat.le_refl _) L1.short hf (by omega) (by omega) with z | ⟨z1, z2, z3, z4⟩
  · rw [z, if_pos (by decide)]; exact Sim.full _
  · rw [z1, if_neg (by decide)]
    exact (S1.text z3 z2 z4).mono fun w ⟨g2, r⟩ => ⟨g1.trans g2, r⟩
theorem placeR_eq {c s st xs j x} {g : UInt64} (S : State c s st) (ne : xs ≠ []) (W : Wait s xs j) (hx : c.names[g.toNat]? = some x) : Sim c (placeR s g j) ((keyOfs xs st).bind fun (k, st) => .ok (.elem x k, st)) (fun s' k a b l => Grow s s' ∧ IsLeft c s' k a b l) := by
  rw [placeR]; dsimp only
  refine Sim.step (keyR_eq S ne W) fun w st1 _ _ S1 ⟨g1, _, t1, l1⟩ => ?_
  exact Sim.ok rfl S1 ⟨g1, g, rfl, hx, t1, l1⟩
theorem inR_eq {c s st xs j x} {g : UInt64} (S : State c s st) (ne : xs ≠ []) (W : Wait s xs j) (hx : c.names[g.toNat]? = some x) :
    Sim c (inR s g j) ((keyOfs xs st).bind fun (k, st) => (getArray x st).bind fun (l, st) => .ok (truth (l.any (·.1 = k)), st)) (Gives s) := by
  rw [inR]; dsimp only
  refine Sim.step (keyR_eq S ne W) fun key st1 _ _ S1 ⟨g1, _, k, lk⟩ => ?_
  generalize keyR s j = r at S1 g1 k lk ⊢
  have L := S1.laid; have fd := c.f_eq; have vs := L.vsize; have vf := L.few
  have gl := L.below hx
  obtain ⟨Z, T⟩ := S1.tabs
  obtain ⟨t1, t2, t3⟩ := S1.tabEnd T
  have ln := T.count.2
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have g3 : (g + 3).toNat = g.toNat + 3 := (add3 (t := g) (by omega)).2.2
  rw [isArr_eq S1 hx, getArray_eq]
  by_cases ar : (look st1.vars x).isSome ∨ x = txt "NF"
  · rw [if_pos ar, if_pos (by decide), if_pos ar]; exact Sim.wrong rfl rfl
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L.nf hx).2 e)); omega
  rw [if_neg ar, if_neg (by decide), if_neg ar, tagOf_eq k L.short, g3, hN]
  have fe := findE_eq k L.short (by omega : g.toNat + 3 < 2 ^ 33) Z N (bget r.s.v 14) (_root_.tabEnd r.s.v) (by omega) (by rw [t2, t1]) (by omega) (by rw [t1]; exact T.pairs)
  rw [t1] at fe
  generalize findE N (tagIs (g.toNat + 3) key) r.a r.b (bget r.s.v 14) (_root_.tabEnd r.s.v) r.s.v r.s.h = i at fe ⊢
  have key' : decide (i < _root_.tabEnd r.s.v) = ((look st1.arrays x).getD []).any (·.1 = key) := by
    rw [T.rels _ _ g0 hx]
    rcases first_elt (g.toNat + 3) key Z with ⟨h1, h2⟩ | ⟨A, z, B, e, h1, h2, h3⟩
    · rw [h2] at fe
      rw [decide_eq_false (by rw [lt64]; omega)]
      refine (List.any_eq_false.2 fun y hy => ?_).symm
      simpa using rel_none (fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; exact h1 z hz) y hy
    · rw [h3] at fe
      have zl : Z.length = A.length + 1 + B.length := by rw [e]; simp; omega
      rw [decide_eq_true (by rw [lt64]; omega)]
      refine (List.any_eq_true.2 ⟨(key, z.2.val), ?_, by simp⟩).symm
      rw [e, List.map_append, rel_append, List.map_cons, rel_cons, if_pos h2.1, h2.2]; simp
  refine Sim.ok rfl S1 ⟨g1, ?_⟩
  rw [← key']
  by_cases q : i < _root_.tabEnd r.s.v
  · rw [if_pos q, decide_eq_true q]; exact ⟨rfl, by decide, by decide⟩
  · rw [if_neg q, decide_eq_false q]; exact ⟨rfl, by decide, by decide⟩
theorem deleteOne_eq {c s st xs j x} {g : UInt64} (S : State c s st) (ne : xs ≠ []) (W : Wait s xs j) (hx : c.names[g.toNat]? = some x) :
    Sim c (deleteR s g j) ((keyOfs xs st).bind fun (k, st) => (getArray x st).bind fun (l, st) => setArray x (l.filter (·.1 ≠ k)) st) (fun s' _ _ _ _ => Grow s s') := by
  have j0 : j ≠ 0 := by
    intro e; cases xs with
    | nil => exact ne rfl
    | cons y ys => have := W.1; rw [e] at this; exact absurd this (Nat.not_lt_zero _)
  rw [deleteR, if_neg (by simpa using j0)]; dsimp only
  refine Sim.step (keyR_eq S ne W) fun key st1 _ _ S1 ⟨g1, _, k, lk⟩ => ?_
  exact (dropR_run (all := 0) (fun y => decide (y.1 ≠ key)) S1 hx fun r e R => by
    rw [equalAt_eq R.key.1 k S1.laid.short]; by_cases q : e.key = key <;> simp [q]).mono fun _ g2 => g1.trans g2.1
