-- uses: MemLoop
/-! ### `split`: the pieces become the elements 1, 2 .. -/
def pieceElts (g : Nat) : Nat → List Bytes → List Elt
  | _, [] => []
  | c, w :: W => ⟨g, digits c, .field w⟩ :: pieceElts g (c + 1) W
/-- the new row is the new element; the key is one of K, the text one of V -/
def NewIs (h : Buf) (K V : UInt64 → UInt64 → Prop) (r : Six) (e : Elt) : Prop :=
  r.t = tagIs e.own e.key ∧ (Str h r.p r.q e.key ∧ K r.p r.q) ∧ ∃ w, e.val = .field w ∧ r.k = 4 ∧ Str h r.c r.d w ∧ V r.c r.d
theorem piecesE_eq {g m e q : UInt64} {lo t0 : Nat} : ∀ (W : List Bytes) (n : Nat) (i c t p : UInt64) (v h : Buf), W.length < n → m.toNat = i.toNat + 3 * W.length → m.toNat ≤ lo → t0 ≤ lo → lo ≤ p.toNat → p.toNat ≤ q.toNat → q.toNat ≤ h.length → h.length < 2 ^ 32 →
    (∃ k, t.toNat + 6 * k = e.toNat) → e.toNat ≤ v.length → v.length < 2 ^ 32 → c.toNat + W.length < 2 ^ 32 →
    (∀ (j : Nat) w, W[j]? = some w → Str h (h.getD (i.toNat + 3 * j + 1) 0) (h.getD (i.toNat + 3 * j + 2) 0) w ∧ (h.getD (i.toNat + 3 * j + 2) 0).toNat ≤ t0) → ∀ V : UInt64 → UInt64 → Prop, (∀ (j : Nat), j < W.length → V (h.getD (i.toNat + 3 * j + 1) 0) (h.getD (i.toNat + 3 * j + 2) 0)) →
    (piecesE n g i m c t e p q v h).ok ≠ 1 ∨ (piecesE n g i m c t e p q v h).ok = 1 ∧ p.toNat ≤ (piecesE n g i m c t e p q v h).t.toNat ∧ (piecesE n g i m c t e p q v h).t.toNat ≤ q.toNat ∧ Keep h (piecesE n g i m c t e p q v h).h p.toNat (piecesE n g i m c t e p q v h).t.toNat ∧
      t.toNat + 6 * W.length ≤ e.toNat ∧ Keep v (piecesE n g i m c t e p q v h).b t.toNat (t.toNat + 6 * W.length) ∧
      ∃ Z : List (Six × Elt), Z.map (·.2) = pieceElts g.toNat c.toNat W ∧ sixes (piecesE n g i m c t e p q v h).b t.toNat W.length = Z.map (·.1) ∧ ∀ z ∈ Z, NewIs (piecesE n g i m c t e p q v h).h (fun a b => p.toNat ≤ a.toNat ∧ b.toNat ≤ (piecesE n g i m c t e p q v h).t.toNat) V z.1 z.2
  | [], n + 1, i, c, t, p, v, h, _, hm, _, _, _, pq, _, _, ⟨k, hk⟩, _, _, _, _, _, _ => by
    rw [piecesE, if_pos (by simp [lt64]; simp at hm; omega)]
    exact .inr ⟨rfl, Nat.le_refl _, pq, Keep.refl _ _ _, by simp; omega, Keep.refl _ _ _, [], rfl, rfl, fun _ h => absurd h (by simp)⟩
  | w :: W, n + 1, i, c, t, p, v, h, hn, hm, ml, tl, lp, pq, hq, hh, ⟨k, hk⟩, he, hv, hc, X, V, HV => by
    rw [List.length_cons] at hn hm hc
    obtain ⟨i1, i2, i3⟩ := add3 (t := i) (by omega)
    obtain ⟨_, _, _, _, _, t6⟩ := add6 (j := t) (by omega)
    have c1 := (add3 (t := c) (by omega)).1
    rw [piecesE, if_neg (by simp [lt64]; omega)]
    by_cases rm : t < e ∧ 20 < q - p
    rotate_left
    · rw [if_pos (by simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact Classical.not_and_iff_not_or_not.1 rm)]; exact .inl (by show (0 : UInt64) ≠ 1; decide)
    rw [if_neg (by simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]; exact fun z => Classical.not_and_iff_not_or_not.2 z rm)]; dsimp only
    rw [lt64, lt64, sub_nat _ _ pq] at rm; simp only [UInt64.reduceToNat] at rm
    obtain ⟨d1, d2⟩ := digitsAt_eq 19 c p h (by omega) hh (by omega)
    have dl := digits_upto 19 c.toNat (by omega)
    generalize digitsAt (19 + 1) c p h = r at d1 d2 ⊢
    have l1 := d1.le
    have X0 := X 0 w rfl; have V0 := HV 0 (by simp)
    simp only [Nat.mul_zero, Nat.add_zero] at X0 V0
    have b1 : bget h (i + 1) = h.getD (i.toNat + 1) 0 := by unfold bget; rw [i1]
    have b2 : bget h (i + 2) = h.getD (i.toNat + 2) 0 := by unfold bget; rw [i2]
    rw [b1, b2, tagOf_eq d1 (by rw [d2.1]; exact hh)]
    generalize h.getD (i.toNat + 1) 0 = a at X0 V0 ⊢
    generalize h.getD (i.toNat + 2) 0 = b at X0 V0 ⊢
    obtain ⟨k1, s1⟩ := six_eq v t (tagIs g.toNat (digits c.toNat)) p r.t 4 a b (by omega) hv
    have same : ∀ j, j < W.length → r.h.getD ((i + 3).toNat + 3 * j + 1) 0 = h.getD (i.toNat + 3 * (j + 1) + 1) 0 ∧ r.h.getD ((i + 3).toNat + 3 * j + 2) 0 = h.getD (i.toNat + 3 * (j + 1) + 2) 0 := fun j hj => by
      rw [d2.2 _ (.inl (by omega)), d2.2 _ (.inl (by omega)), i3, show i.toNat + 3 * (j + 1) = i.toNat + 3 + 3 * j by omega]; exact ⟨rfl, rfl⟩
    rcases piecesE_eq (g := g) (m := m) (e := e) (q := q) (lo := lo) (t0 := t0) W n (i + 3) (c + 1) (t + 6) r.t (six v t (tagIs g.toNat (digits c.toNat)) p r.t 4 a b) r.h (by omega) (by omega) ml tl (by omega) (by omega) (by rw [d2.1]; exact hq) (by rw [d2.1]; exact hh)
      ⟨k - 1, by rw [t6]; omega⟩ (by rw [k1.1]; exact he) (by rw [k1.1]; exact hv) (by omega)
      (fun j y hy => by
        have jl := (List.getElem?_eq_some_iff.1 hy).1
        obtain ⟨e1, e2⟩ := same j jl
        rw [e1, e2]; obtain ⟨x1, x2⟩ := X (j + 1) y (by simpa using hy)
        exact ⟨d2.str x1 (.inl (by omega)), x2⟩) V (fun j hj => by obtain ⟨e1, e2⟩ := same j hj; rw [e1, e2]; exact HV (j + 1) (by simp; omega)) with z | ⟨z1, z2, z3, z4, z5, z6, Z, y1, y2, y3⟩
    · exact .inl z
    · rw [t6] at z5 z6 y2; rw [c1] at y1
      have o1 := d1; have o2 := d2.str X0.1 (.inl (by omega))
      refine .inr ⟨z1, by omega, z3, d2.then z4 (by omega) z2, by rw [List.length_cons]; omega, (k1.trans z6).wide _ _ (by omega) (by rw [List.length_cons]; omega),
        (⟨tagIs g.toNat (digits c.toNat), p, r.t, 4, a, b⟩, ⟨g.toNat, digits c.toNat, .field w⟩) :: Z, by rw [List.map_cons, y1]; rfl, ?_, fun z hz => ?_⟩
      · rw [List.length_cons, sixes, y2, sixAt_keep fun k _ h2 => z6.2 k (.inl h2), s1]; rfl
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨rfl, ⟨z4.str o1 (.inl (Nat.le_refl _)), Nat.le_refl _, z2⟩, w, rfl, rfl, z4.str o2 (.inl (show b.toNat ≤ r.t.toNat by omega)), V0⟩
        · obtain ⟨h1, ⟨h2, h3, h4⟩, h5⟩ := y3 z hz
          exact ⟨h1, ⟨h2, by omega, h4⟩, h5⟩
theorem digits_back (k : Nat) : digitsFrom 0 (digits k) = k := by
  have one : ∀ k, k < 10 → (48 + k).toUInt8.toNat - 48 = k := by decide
  induction k using digits.induct with
  | case1 k h => rw [digits, if_pos h]; show 0 * 10 + _ = _; rw [one k h]; omega
  | case2 k h ih => rw [digits, if_neg h, digitsFrom_append, ih]; show _ * 10 + _ = _; rw [one _ (by omega)]; omega
theorem pieceElts_own (g : Nat) : ∀ (W : List Bytes) (c : Nat) e, e ∈ pieceElts g c W → e.own = g ∧ ∃ k, c ≤ k ∧ e.key = digits k
  | [], _, _, h => absurd h (by simp [pieceElts])
  | w :: W, c, e, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨rfl, c, Nat.le_refl _, rfl⟩
    · obtain ⟨h1, k, h2, h3⟩ := pieceElts_own g W (c + 1) e h; exact ⟨h1, k, by omega, h3⟩
theorem pieceElts_uniq (g : Nat) : ∀ (W : List Bytes) (c : Nat), ((pieceElts g c W).map fun e => (e.own, e.key)).Nodup
  | [], _ => List.nodup_nil
  | w :: W, c => by
    refine List.nodup_cons.2 ⟨fun h => ?_, pieceElts_uniq g W (c + 1)⟩
    obtain ⟨e, he, e2⟩ := List.mem_map.1 h
    obtain ⟨_, k, h2, h3⟩ := pieceElts_own g W (c + 1) e he
    have : digits k = digits c := h3.symm.trans (Prod.mk.inj e2).2
    have := congrArg (digitsFrom 0) this; rw [digits_back, digits_back] at this; omega
theorem pieceElts_len (g : Nat) : ∀ (W : List Bytes) (c : Nat), (pieceElts g c W).length = W.length
  | [], _ => rfl
  | w :: W, c => by rw [pieceElts, List.length_cons, pieceElts_len g W, List.length_cons]
/-- the elements as the specification has them -/
theorem pieceElts_list (g : Nat) (W : List Bytes) (c : Nat) : (pieceElts g (c + 1) W).map (fun e => (e.key, e.val)) = (List.range W.length).map fun (k : Nat) => (intText ((c + k : Nat) + 1), Val.field (W[k]?.getD [])) := by
  induction W generalizing c with
  | nil => rfl
  | cons w W ih =>
    rw [pieceElts, List.map_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · refine List.map_congr_left fun k _ => ?_
      show _ = (intText (((c + (k + 1) : Nat) : Int) + 1), _)
      rw [show c + 1 + k = c + (k + 1) by omega]; rfl
theorem splitA_eq {c s st p q w a b f x} {g : UInt64} {pat : Bool} (S : State c s st) (hx : c.names[g.toNat]? = some x) (s2 : Str s.h p q w) (l3 : Live s p q) (t1 : Str s.h a b f) (l2 : Live s a b) :
    Sim c (splitA s g p q (if pat then 1 else 0) a b) ((lift (splitSep pat f w) st).bind fun (l, st) => (setArray x ((List.range l.length).map fun (k : Nat) => (intText (k + 1), .field (l[k]?.getD []))) st).bind fun (_, st) => .ok (.num l.length, st)) (Gives s) := by
  rw [splitA]; dsimp only
  refine Sim.step (partsR_eq S s2 l3 t1 l2) fun ps st1 _ _ S1 ⟨g1, ei, sq⟩ => ?_
  generalize partsR s p q (if pat then 1 else 0) a b = r at S1 g1 ei sq ⊢
  rcases sq with z | ⟨_, u1, _, u2, u3⟩
  · exact absurd (show (1 : UInt64) = 0 from z) (by decide)
  dsimp only at u1 u2 u3
  have L1 := S1.laid
  have hs1 := L1.hsize; have tp1 := L1.top
  have pp1 : r.s.p = (r.s.at 0).toNat := rfl
  obtain ⟨S2, g2⟩ := S1.more (Keep.refl _ _ _) (t := r.b) (by omega) u2
  have p2 : (heapTo r.s.v r.s.h r.s.o r.b).p = r.b.toNat := by
    unfold Mem.p; rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; have := L1.vsize; omega)]; rfl
  have q2 : (heapTo r.s.v r.s.h r.s.o r.b).at 1 = r.s.at 1 := g2.same.1
  have d := deleteAll_eq (g := g) S2 hx
  have sd : ∀ l st, setArray x l st = (setArray x [] st).bind fun (_, st) => .ok ((), { st with arrays := store st.arrays x l }) := by
    intro l st; rw [setArray_eq, setArray_eq]
    by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
    · rw [if_pos ar, if_pos ar]; rfl
    · rw [if_neg ar, if_neg ar]; show _ = Except.ok ((), { st with arrays := store (store st.arrays x []) x l }); rw [store_store]
  have go : ∀ (l : List (Bytes × Val)) st, ((setArray x l st).bind fun (_, st) => (.ok (.num ps.length, st) : Except Reason (Val × Awk))) = (setArray x [] st).bind fun (_, st) => .ok (.num ps.length, { st with arrays := store st.arrays x l }) := by
    intro l st; rw [sd]; cases setArray x [] st <;> rfl
  rw [go]
  refine Sim.step d fun _ st3 e3 _ S3 ⟨g3, p3, h3, q3, _⟩ => ?_
  rw [setArray_eq] at e3
  have ar : ¬ ((look st1.vars x).isSome ∨ x = txt "NF") := fun z => by rw [if_pos z] at e3; cases e3
  rw [if_neg ar] at e3
  have st3e : st3 = { st1 with arrays := store st1.arrays x [] } := by injection e3 with e; injection e with _ e; exact e.symm
  generalize dropR (heapTo r.s.v r.s.h r.s.o r.b) 1 g 0 0 = y at S3 g3 p3 h3 q3 ⊢
  dsimp only [Except.bind]
  have L3 := S3.laid; have fd := c.f_eq; have vs := L3.vsize; have vf := L3.few
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have gl := L3.below hx
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L3.nf hx).2 e)); omega
  have nx : x ≠ txt "NF" := fun e => ar (.inr e)
  obtain ⟨Z, T⟩ := S3.tabs
  obtain ⟨t1', t2', t3'⟩ := S3.tabEnd T
  have ln := T.count.2
  have hs := L3.hsize; have tp := L3.top; have pl := L3.half
  have hh : y.s.h = r.s.h := h3
  have p3 : y.s.p = r.b.toNat := p3.trans p2
  have q3 : y.s.at 1 = r.s.at 1 := q3.trans q2
  have g13 := (g1.trans g2).trans g3
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  obtain ⟨E, hE, hE'⟩ : ∃ E : UInt64, 300000 = E ∧ E.toNat = 300000 := ⟨300000, rfl, by decide +kernel⟩
  rw [hN, hE, bget_at' y.s 1 1 rfl]
  have g33 : (g + 3).toNat = g.toNat + 3 := (add3 (t := g) (by omega)).2.2
  have e1 : (bget y.s.v 14 + E).toNat = c.f + 300000 := by rw [add_nat _ _ (by omega), t1', hE']
  have qb := l3.below S.laid
  have qr := g1.up
  have ai : r.a.toNat = r.s.p := by rw [ei]; rfl
  have nl : ((r.b - r.a) / 3).toNat = ps.length := by rw [UInt64.toNat_div, sub_nat _ _ (by omega)]; simp only [UInt64.reduceToNat]; omega
  have pieces : ∀ (j : Nat) w, ps[j]? = some w → Str y.s.h (y.s.h.getD (r.a.toNat + 3 * j + 1) 0) (y.s.h.getD (r.a.toNat + 3 * j + 2) 0) w ∧ (y.s.h.getD (r.a.toNat + 3 * j + 2) 0).toNat ≤ s.p ∧ p.toNat ≤ (y.s.h.getD (r.a.toNat + 3 * j + 1) 0).toNat ∧ (y.s.h.getD (r.a.toNat + 3 * j + 2) 0).toNat ≤ q.toNat := by
    intro j w hw; rw [hh, ai, pp1]; obtain ⟨_, c2, c3, c4⟩ := u3 j w hw; exact ⟨c2, by omega, c3, c4⟩
  have lq := l3.grow g13
  rcases piecesE_eq (g := g + 3) (m := r.b) (e := bget y.s.v 14 + E) (q := y.s.at 1) (lo := r.b.toNat) (t0 := s.p) ps N r.a 1 (_root_.tabEnd y.s.v) r.b y.s.v y.s.h (by omega) (by omega) (Nat.le_refl _) (by omega) (Nat.le_refl _) (by rw [q3]; exact u2) (by omega) L3.short
    ⟨50000 - Z.length, by omega⟩ (by omega) (by omega) (by simp only [UInt64.reduceToNat]; omega) (fun j w hw => ⟨(pieces j w hw).1, (pieces j w hw).2.1⟩) (fun a b => p.toNat ≤ a.toNat ∧ b.toNat ≤ q.toNat) (fun j hj => (pieces j _ (List.getElem?_eq_getElem hj)).2.2) with z | ⟨z1, z2, z3, z4, z5, z6, K, y1, y2, y3⟩
  · rw [if_pos (by simpa using z)]; exact Sim.full _
  rw [if_neg (by simpa using z1)]
  generalize piecesE N (g + 3) r.a r.b 1 (_root_.tabEnd y.s.v) (bget y.s.v 14 + E) r.b (y.s.at 1) y.s.v y.s.h = o at z1 z2 z3 z4 z5 z6 y1 y2 y3 ⊢
  rw [e1, t2'] at z5; rw [t2'] at z6 y2
  rw [g33, show (1 : UInt64).toNat = 0 + 1 from rfl] at y1
  have Kl : K.length = ps.length := by rw [← pieceElts_len (g.toNat + 3) ps (0 + 1), ← y1, List.length_map]
  -- first the heap, then the table
  obtain ⟨S4, g4⟩ := S3.more (h' := o.h) (t := o.t) (z4.wide _ _ (by omega) (by omega)) (by omega) z3
  have T4 : Tabs c (heapTo y.s.v o.h y.s.o o.t) st3 Z := by
    have k0 := bset_keep y.s.v 0 o.t
    simp only [UInt64.reduceToNat] at k0
    refine ⟨⟨(sixes_keep _ _ fun k h1 _ => k0.2 k (by omega)).trans T.pairs.1, fun z hz => ?_⟩, ⟨(congrArg UInt64.toNat (k0.2 13 (by omega))).trans T.count.1, ln⟩, T.uniq, T.rels, T.hid⟩
    have R := T.pairs.2 z hz
    exact ⟨R.own, R.tag, ⟨g4.keep.str R.key.1 (.inl (R.key.2.below L3)), R.key.2.grow g4⟩, R.val.grow L3 g4⟩
  generalize hs4 : heapTo y.s.v o.h y.s.o o.t = s4 at S4 g4 T4
  have at4 : ∀ j, s4.at j = if 0 = j then o.t else y.s.at j := fun j => by subst hs4; rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have h4 : s4.h = o.h := by subst hs4; rfl
  have lo4 : s4.lo = y.s.lo := g4.lo
  have p4 : s4.p = o.t.toNat := by unfold Mem.p; rw [at4, if_pos rfl]
  have v4 : s4.v.length = y.s.v.length := by subst hs4; exact bset_len _ _ _
  generalize hs5 : Mem.mk (bset (bset o.b 13 ((_root_.tabEnd y.s.v - bget y.s.v 14) / 6 + (r.b - r.a) / 3)) 0 o.t) o.h y.s.o = s5
  have l5 : ((_root_.tabEnd y.s.v - bget y.s.v 14) / 6 + (r.b - r.a) / 3).toNat = Z.length + ps.length := by
    rw [add_nat _ _ (by rw [div6 (n := Z.length) (by rw [t1', t2']), nl]; omega), div6 (n := Z.length) (by rw [t1', t2']), nl]
  have at5 : ∀ j, s5.at j = if 0 = j then o.t else if 13 = j then (_root_.tabEnd y.s.v - bget y.s.v 14) / 6 + (r.b - r.a) / 3 else o.b.getD j 0 := fun j => by
    subst hs5; rw [at_set _ _ _ _ _ _ (by rw [bset_len, z6.1]; simp only [UInt64.reduceToNat]; omega), at_set _ _ _ _ _ _ (by rw [z6.1]; simp only [UInt64.reduceToNat]; omega)]; rfl
  have low : ∀ j, j ≠ 13 → j < c.f + 6 * Z.length → s5.at j = s4.at j := fun j h1 h2 => by
    rw [at5, at4]; by_cases j0 : 0 = j
    · rw [if_pos j0, if_pos j0]
    · rw [if_neg j0, if_neg j0, if_neg (Ne.symm h1), z6.2 j (.inl h2)]; rfl
  have big : ∀ j, 14 ≤ j → s5.at j = o.b.getD j 0 := fun j hj => by rw [at5, if_neg (by omega), if_neg (by omega)]
  have v5 : s5.v.length = y.s.v.length := by subst hs5; show (bset (bset _ _ _) _ _).length = _; rw [bset_len, bset_len, z6.1]
  have h5 : s5.h = s4.h := by rw [h4]; subst hs5; rfl
  have o5 : s5.o = s4.o := by subst hs5; subst hs4; rfl
  have liveK : ∀ a b : UInt64, r.b.toNat ≤ a.toNat ∧ b.toNat ≤ o.t.toNat → Live s4 a b := fun a b ⟨h1, h2⟩ => .inr ⟨by rw [lo4]; omega, by rw [p4]; exact h2⟩
  have liveV : ∀ a b : UInt64, p.toNat ≤ a.toNat ∧ b.toNat ≤ q.toNat → Live s4 a b := fun a b ⟨h1, h2⟩ => by
    have := lq.grow g4; unfold Live at this ⊢; omega
  have Kown : ∀ z ∈ K, z.2.own = g.toNat + 3 := fun z hz => (pieceElts_own _ ps _ z.2 (by rw [← y1]; exact List.mem_map.2 ⟨z, hz, rfl⟩)).1
  have R4 : ∀ z ∈ Z ++ K, SixIs s4 z.1 z.2 := by
    intro z hz; rcases List.mem_append.1 hz with hz | hz
    · exact T4.pairs.2 z hz
    · obtain ⟨n1, ⟨n2, n3⟩, w, n4, n5, n6, n7⟩ := y3 z hz
      exact ⟨by rw [Kown z hz]; omega, n1, ⟨by rw [h4]; exact n2, liveK _ _ n3⟩, by rw [n4]; exact ⟨n5, by rw [h4]; exact n6, liveV _ _ n7⟩⟩
  have none3 : look st3.arrays x = some [] := by rw [st3e]; show look (store _ _ _) _ = _; rw [look_store, if_pos rfl]
  have relZ : rel (Z.map (·.2)) g.toNat = [] := by rw [← T.rels _ _ g0 hx, none3]; rfl
  have noZ : ∀ e ∈ Z.map (·.2), e.own ≠ g.toNat + 3 := by
    intro e he h
    have : (e.key, e.val) ∈ rel (Z.map (·.2)) g.toNat := List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using h⟩, rfl⟩
    rw [relZ] at this; simp at this
  have relK : ∀ i, rel (K.map (·.2)) i = if i = g.toNat then (List.range ps.length).map (fun (k : Nat) => (intText (k + 1), Val.field (ps[k]?.getD []))) else [] := by
    intro i; rw [rel]
    by_cases q : i = g.toNat
    · rw [if_pos q, List.filter_eq_self.2 (fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; rw [Kown z hz, q]; simp), y1, pieceElts_list]; simp
    · rw [if_neg q, List.filter_eq_nil_iff.2 (fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; rw [Kown z hz]; simp; omega)]; rfl
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L3.named.1; rw [e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  obtain ⟨S5, g5⟩ := S4.arr (s' := s5) (Z := Z ++ K) (as := store st3.arrays x ((List.range ps.length).map fun (k : Nat) => (intText (k + 1), .field (ps[k]?.getD [])))) (hd := c.hid) (dp := c.dep) h5 o5
    ⟨v5.trans v4.symm, fun j hj => by
      by_cases j1 : j < c.f + 6 * Z.length
      · exact low j (by omega) j1
      · show s5.at j = s4.at j; rw [big j (by omega), at4, if_neg (by omega), z6.2 j (.inr (by omega))]; rfl⟩ (low _ (by omega) (by omega)) (low _ (by omega) (by omega)) (fun k hk => low _ (by omega) (by omega))
    (fun j z j0 hz => .inl ⟨fun i hi => low _ (by omega) (by have := L3.below hz; omega), by
      rw [look_store]; by_cases q : x = z
      · subst q; rw [if_pos rfl, none3]; rfl
      · rw [if_neg q]⟩)
    (by rw [look_store, if_neg nx]; exact S3.arrays.nf) (by rw [low _ (by omega) (by omega)]; exact S4.arrays.deep) ⟨by rw [at5, if_neg (by omega), if_pos rfl, l5, List.length_append, Kl], by rw [List.length_append, Kl]; omega⟩
    ⟨by
      rw [List.length_append, sixes_add, Kl, List.map_append]
      have o1 : sixes s5.v c.f Z.length = Z.map (·.1) := (sixes_keep _ _ fun k h1 h2 => low k (by omega) h2).trans T4.pairs.1
      have o2 : sixes s5.v (c.f + 6 * Z.length) ps.length = K.map (·.1) := (sixes_keep _ _ fun k h1 _ => big k (by omega)).trans y2
      rw [o1, o2], fun z hz => (R4 z hz).heap h5 fun j hj => low _ (by omega) (by omega)⟩
    (by
      rw [List.map_append, List.filter_append, List.map_append]
      refine List.nodup_append.2 ⟨T.uniq, ?_, fun u hu v hv e => ?_⟩
      · rw [y1]; exact (pieceElts_uniq _ ps _).sublist ((List.filter_sublist).map _)
      · obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu; obtain ⟨v', hv', rfl⟩ := List.mem_map.1 hv
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hv').1
        exact noZ u' (List.mem_filter.1 hu').1 ((Prod.mk.inj e).1.trans (Kown z hz)))
    (fun i w i0 hw => by
      rw [look_store, List.map_append, rel_append, relK]
      by_cases q : x = w
      · subst q; rw [if_pos rfl, L3.name_eq hw hx, if_pos rfl, relZ]; rfl
      · rw [if_neg q, if_neg (fun e => q (by subst e; exact Option.some.inj (hx.symm.trans hw))), List.append_nil]; exact T.rels i w i0 hw)
    (by rw [List.map_append, List.filter_append, T.hid, List.filter_eq_nil_iff.2 (fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; rw [Kown z hz]; simp; omega), List.append_nil])
  exact Sim.ok rfl S5 ⟨(g13.trans g4).trans g5, rfl, by rw [IsNum]; omega⟩
