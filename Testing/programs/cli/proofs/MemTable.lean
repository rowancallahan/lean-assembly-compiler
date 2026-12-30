-- uses: MemSplit
/-! ### The table of the elements (lib/AwkTable.lean) as a list of rows, six numbers each -/
structure Six where
  t : UInt64
  p : UInt64
  q : UInt64
  k : UInt64
  c : UInt64
  d : UInt64
def sixAt (v : Buf) (b : Nat) : Six := ⟨v.getD b 0, v.getD (b + 1) 0, v.getD (b + 2) 0, v.getD (b + 3) 0, v.getD (b + 4) 0, v.getD (b + 5) 0⟩
def sixes (v : Buf) : Nat → Nat → List Six
  | _, 0 => []
  | b, n + 1 => sixAt v b :: sixes v (b + 6) n
theorem sixes_len (v : Buf) : ∀ n b, (sixes v b n).length = n
  | 0, _ => rfl
  | n + 1, b => by rw [sixes, List.length_cons, sixes_len v n]
theorem sixes_add (v : Buf) (m : Nat) : ∀ n b, sixes v b (n + m) = sixes v b n ++ sixes v (b + 6 * n) m
  | 0, b => by simp [sixes]
  | n + 1, b => by rw [show n + 1 + m = (n + m) + 1 by omega, sixes, sixes, sixes_add v m n (b + 6), List.cons_append, show b + 6 + 6 * n = b + 6 * (n + 1) by omega]
theorem sixAt_keep {v v' : Buf} {b : Nat} (h : ∀ k, b ≤ k → k < b + 6 → v'.getD k 0 = v.getD k 0) : sixAt v' b = sixAt v b := by
  rw [sixAt, sixAt, h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]
theorem sixes_keep {v v' : Buf} : ∀ n b, (∀ k, b ≤ k → k < b + 6 * n → v'.getD k 0 = v.getD k 0) → sixes v' b n = sixes v b n
  | 0, _, _ => rfl
  | n + 1, b, h => by rw [sixes, sixes, sixAt_keep fun k h1 h2 => h k h1 (by omega), sixes_keep n (b + 6) fun k h1 h2 => h k (by omega) (by omega)]
theorem add6 {j : UInt64} (h : j.toNat < 2 ^ 40) : (j + 1).toNat = j.toNat + 1 ∧ (j + 2).toNat = j.toNat + 2 ∧ (j + 3).toNat = j.toNat + 3 ∧ (j + 4).toNat = j.toNat + 4 ∧ (j + 5).toNat = j.toNat + 5 ∧ (j + 6).toNat = j.toNat + 6 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [add_nat _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl)
theorem six_get (v : Buf) {j : UInt64} (h : j.toNat < 2 ^ 40) : bget v j = (sixAt v j.toNat).t ∧ bget v (j + 1) = (sixAt v j.toNat).p ∧ bget v (j + 2) = (sixAt v j.toNat).q ∧ bget v (j + 3) = (sixAt v j.toNat).k ∧ bget v (j + 4) = (sixAt v j.toNat).c ∧ bget v (j + 5) = (sixAt v j.toNat).d := by
  obtain ⟨a1, a2, a3, a4, a5, _⟩ := add6 h
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> (unfold bget sixAt; simp only [a1, a2, a3, a4, a5])
theorem six_eq (v : Buf) (j g a b k c d : UInt64) (hj : j.toNat + 6 ≤ v.length) (hv : v.length < 2 ^ 32) :
    Keep v (six v j g a b k c d) j.toNat (j.toNat + 6) ∧ sixAt (six v j g a b k c d) j.toNat = ⟨g, a, b, k, c, d⟩ := by
  obtain ⟨_, _, a3, _⟩ := add6 (j := j) (by omega)
  obtain ⟨k1, c0, c1, c2⟩ := put3_eq v j g a b (by omega) (by omega)
  obtain ⟨k2, d0, d1, d2⟩ := put3_eq (put3 v j g a b) (j + 3) k c d (by rw [k1.1]; omega) (by rw [k1.1]; omega)
  rw [a3] at k2 d0 d1 d2
  refine ⟨(k1.then k2 (by omega) (by omega)).wide _ _ (by omega) (by omega), ?_⟩
  show sixAt (put3 (put3 v j g a b) (j + 3) k c d) j.toNat = _
  rw [sixAt, d0, d1, d2, k2.2 _ (.inl (by omega)), k2.2 _ (.inl (by omega)), k2.2 _ (.inl (by omega)), c0, c1, c2]
/-! the tag -/
theorem hash_step {h a b c l} (s : Str h a b (c :: l)) (n : Nat) (x : UInt64) : hashAt (n + 1) h a b x = hashAt n h (a + 1) b ((x * 31 + c.toUInt64) &&& 1073741823) := by
  obtain ⟨h1, h2, _, _⟩ := s.cons
  rw [hashAt, if_pos h1, h2]
theorem hashAt_eq {h b} : ∀ (l : Bytes) (n : Nat) (a x : UInt64), Str h a b l → l.length < n → hashAt n h a b x = l.foldl (fun a c => (a * 31 + c.toUInt64) &&& 1073741823) x
  | [], n + 1, a, x, s, _ => by rw [hashAt, if_neg s.nil.2]; rfl
  | c :: l, n + 1, a, x, s, hn => by rw [hash_step s, hashAt_eq l n (a + 1) _ s.cons.2.2.1 (by simpa using hn)]; rfl
theorem and_lt (x : UInt64) : (x &&& 1073741823).toNat < 2 ^ 30 := by
  rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
theorem hashOf_lt (l : Bytes) : (hashOf l).toNat < 2 ^ 30 := by
  have : ∀ (l : Bytes) (x : UInt64), x.toNat < 2 ^ 30 → (l.foldl (fun a c => (a * 31 + c.toUInt64) &&& 1073741823) x).toNat < 2 ^ 30 := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons c l ih => exact fun x _ => ih _ (and_lt _)
  exact this l 0 (by decide)
theorem tag_nat {own : Nat} (key : Bytes) (h : own < 2 ^ 33) : (tagIs own key).toNat = own + (hashOf key).toNat * 2 ^ 33 := by
  have := hashOf_lt key
  have e : own.toUInt64.toNat = own := by show own % 2 ^ 64 = own; omega
  have m : (hashOf key * 8589934592).toNat = (hashOf key).toNat * 2 ^ 33 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rw [tagIs, add_nat _ _ (by rw [e, m]; omega), e, m]
theorem tag_own {own : Nat} (key : Bytes) (h : own < 2 ^ 33) : (tagIs own key &&& 8589934591).toNat = own := by
  rw [UInt64.toNat_and, tag_nat key h, show (8589934591 : UInt64).toNat = 2 ^ 33 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem tagOf_eq {h a b key} {g : UInt64} (s : Str h a b key) (hh : h.length < 2 ^ 32) : tagOf h g a b = tagIs g.toNat key := by
  have := s.le
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  rw [tagOf, hN, hashAt_eq key N a 0 s (by omega), tagIs, hashOf, show g.toNat.toUInt64 = g by simp]
/-- the row is the element -/
structure SixIs (s : Mem) (r : Six) (e : Elt) : Prop where
  own : 3 ≤ e.own ∧ e.own < 2 ^ 33
  tag : r.t = tagIs e.own e.key
  key : Str s.h r.p r.q e.key ∧ Live s r.p r.q
  val : IsV s r.k r.c r.d e.val
theorem SixIs.owner {s r e} (h : SixIs s r e) (g : UInt64) : (r.t &&& 8589934591 == g) = decide (e.own = g.toNat) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, h.tag, ← UInt64.toNat_inj, tag_own _ h.own.2]
theorem SixIs.same {s r e a b g key} (h : SixIs s r e) (k : Str s.h a b key) (hh : s.h.length < 2 ^ 32) (hg : g < 2 ^ 33) : (r.t == tagIs g key && equalAt s.h r.p r.q a b == 1) = decide (e.own = g ∧ e.key = key) := by
  rw [equalAt_eq h.key.1 k hh, h.tag, Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro ⟨h1, h2⟩
    have e2 : e.key = key := Classical.byContradiction fun z => by rw [if_neg z] at h2; exact absurd h2 (by decide)
    exact ⟨by rw [← tag_own e.key h.own.2, h1, tag_own key hg], e2⟩
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, if_pos rfl⟩
/-- rows and elements side by side -/
def Pairs (s : Mem) (f : Nat) (Z : List (Six × Elt)) : Prop := sixes s.v f Z.length = Z.map (·.1) ∧ ∀ z ∈ Z, SixIs s z.1 z.2
theorem elems_pairs {s : Mem} : ∀ (T : List Elt) (f : Nat), (∀ j e, T[j]? = some e → ElemIs s (f + 6 * j) e) → ∃ Z, Pairs s f Z ∧ T = Z.map (·.2)
  | [], f, _ => ⟨[], ⟨rfl, fun _ h => absurd h (by simp)⟩, rfl⟩
  | e :: T, f, h => by
    obtain ⟨Z, ⟨h1, h2⟩, h3⟩ := elems_pairs T (f + 6) fun j e he => by rw [show f + 6 + 6 * j = f + 6 * (j + 1) by omega]; exact h (j + 1) e he
    obtain ⟨a1, a2, a3, a4⟩ := h 0 e rfl
    refine ⟨(sixAt s.v f, e) :: Z, ⟨by rw [List.length_cons, sixes, h1]; rfl, fun z hz => ?_⟩, by rw [h3]; rfl⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · exact ⟨a1, a2, a3, a4⟩
    · exact h2 z hz
theorem pairs_elems {s : Mem} : ∀ (Z : List (Six × Elt)) (f : Nat), Pairs s f Z → ∀ (j : Nat) e, (Z.map (·.2))[j]? = some e → ElemIs s (f + 6 * j) e
  | z :: Z, f, h, 0, e, he => by
    cases he
    have := h.1; rw [List.length_cons, sixes] at this
    have r := (List.cons.inj this).1
    obtain ⟨a1, a2, a3, a4⟩ := h.2 z (by simp)
    have r : sixAt s.v f = z.1 := r
    rw [← r] at a2 a3 a4; exact ⟨a1, a2, a3, a4⟩
  | z :: Z, f, h, j + 1, e, he => by
    have := h.1; rw [List.length_cons, sixes] at this
    rw [show f + 6 * (j + 1) = f + 6 + 6 * j by omega]
    exact pairs_elems Z (f + 6) ⟨(List.cons.inj this).2, fun z hz => h.2 z (by simp [hz])⟩ j e he
/-- the same rows in a memory with the same heap -/
theorem SixIs.heap {s s' r e} (h : SixIs s r e) (hh : s'.h = s.h) (h0 : ∀ j, j < 12 → s'.at j = s.at j) : SixIs s' r e := by
  have lv : ∀ a b, Live s a b → Live s' a b := fun a b l => by unfold Live Mem.lo Mem.p at *; rw [h0 0 (by omega), h0 1 (by omega), h0 7 (by omega), h0 8 (by omega)]; exact l
  refine ⟨h.own, h.tag, by rw [hh]; exact ⟨h.key.1, lv _ _ h.key.2⟩, ?_⟩
  have v := h.val; revert v
  cases e.val with
  | none => exact id
  | num => exact id
  | str => exact fun v => ⟨v.1, by rw [hh]; exact v.2.1, lv _ _ v.2.2⟩
  | field => exact fun v => ⟨v.1, by rw [hh]; exact v.2.1, lv _ _ v.2.2⟩
theorem Ctx.f_hid (c : Ctx) (h : List Elt) (d : Nat) : ({ c with hid := h, dep := d } : Ctx).f = c.f := by rw [Ctx.f_eq, Ctx.f_eq]
/-- the table changed, and perhaps a name became an array: what is to be shown for the new state -/
theorem State.arr {c s st s' Z as hd dp} (S : State c s st) (hh : s'.h = s.h) (ho : s'.o = s.o) (kv : Keep s.v s'.v 12 c.n) (e12 : s'.at 12 = s.at 12) (e14 : s'.at 14 = s.at 14)
    (op : ∀ k, k < c.r → s'.at (12 + 3 * c.names.length + k) = s.at (12 + 3 * c.names.length + k))
    (nm : ∀ j z, 0 < j → c.names[j]? = some z → ((∀ i, i < 3 → s'.at (12 + 3 * j + i) = s.at (12 + 3 * j + i)) ∧ (look as z).isSome = (look st.arrays z).isSome) ∨
      ((s'.at (12 + 3 * j) = 5 ∧ s'.at (12 + 3 * j + 1) = 0 ∧ s'.at (12 + 3 * j + 2) = 0) ∧ (look as z).isSome = true ∧ (s.at (12 + 3 * j) = 0 ∨ s.at (12 + 3 * j) = 5)))
    (nf : look as (txt "NF") = none) (de : (s'.at (c.f - 1)).toNat = dp ∧ dp < 50000 ∧ ∀ e ∈ hd, e.own ≤ 2 ^ 32 + dp)
    (ct : (s'.at 13).toNat = Z.length ∧ Z.length ≤ 50000) (tb : Pairs s' c.f Z) (un : (((Z.map (·.2)).filter (·.own < 2 ^ 32)).map fun e => (e.own, e.key)).Nodup)
    (ra : ∀ i x, 0 < i → c.names[i]? = some x → (look as x).getD [] = rel (Z.map (·.2)) i) (rh : (Z.map (·.2)).filter (2 ^ 32 ≤ ·.own) = hd) :
    State { c with hid := hd, dep := dp } s' { st with arrays := as } ∧ Grow s s' := by
  have L := S.laid
  have few := names_few L
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have a : ∀ k, k < 12 → s'.at k = s.at k := fun k h => kv.2 k (.inl h)
  have g : Grow s s' := ⟨by rw [hh]; exact Keep.refl _ _ _, ⟨a _ (by omega), a _ (by omega), a _ (by omega)⟩, by unfold Mem.p; rw [a _ (by omega)]; exact Nat.le_refl _⟩
  have p' : s'.p = s.p := by unfold Mem.p; rw [a _ (by omega)]
  have kind : ∀ j z, 0 < j → c.names[j]? = some z → s.at (12 + 3 * j) = 0 ∨ s.at (12 + 3 * j) = 5 → st.val z = .none := by
    intro j z j0 hz h
    rcases S.vars j z j0 hz with v | v
    · exact v.2
    · have := v.kind; rcases h with h | h <;> simp [h] at this
  refine ⟨⟨⟨by rw [hh]; exact L.hsize, L.cached.keep kv (Nat.le_refl _), by rw [kv.1]; exact L.few, L.named, by rw [a _ (by omega)]; exact L.low, by rw [a _ (by omega)]; exact L.mid, by rw [g.lo, p', a _ (by omega), a _ (by omega)]; exact L.half,
    by rw [a _ (by omega)]; exact L.flags, by rw [hh]; exact L.consts, by rw [e12]; exact L.zero⟩, fun j z j0 hz => ?_, ⟨fun j z j0 hz => ?_, fun j z j0 hz h5 => ?_, S.arrays.own, nf, by rw [e14, Ctx.f_hid]; exact S.arrays.start, by rw [Ctx.f_hid]; exact de,
      ⟨Z.map (·.2), by rw [Ctx.f_hid]; exact ⟨by rw [List.length_map]; exact ct, pairs_elems Z _ tb, un⟩, ra, rh⟩⟩, by rw [a _ (by omega), a _ (by omega), p', g.lo]; exact S.count, fun j z hz => ?_, ?_, by rw [ho]; exact S.out, by rw [a _ (by omega)]; exact S.status, fun k hk => by rw [op k hk]; exact S.open' k hk⟩, g⟩
  · rcases nm j z j0 hz with ⟨h1, _⟩ | ⟨h1, _, h3⟩
    · have := h1 0 (by omega); have i1 := h1 1 (by omega); have i2 := h1 2 (by omega)
      rw [i1, i2, show s'.at (12 + 3 * j) = s.at (12 + 3 * j) from this]
      exact (S.vars j z j0 hz).imp id fun V => V.grow L g
    · exact .inl ⟨.inr h1.1, kind j z j0 hz h3⟩
  · have k := S.arrays.kinds j z j0 hz
    rcases nm j z j0 hz with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [show s'.at (12 + 3 * j) = s.at (12 + 3 * j) from h1 0 (by omega)]
      exact ⟨h2.trans k.1, k.2⟩
    · refine ⟨by rw [h1.1]; exact h2, k.2.trans ?_⟩
      rw [h1.1]; rcases h3 with h3 | h3 <;> rw [h3] <;> decide
  · rcases nm j z j0 hz with ⟨h1, _⟩ | ⟨h1, _⟩
    · have := h1 0 (by omega); have i1 := h1 1 (by omega); have i2 := h1 2 (by omega)
      rw [show s'.at (12 + 3 * j) = s.at (12 + 3 * j) from this] at h5
      obtain ⟨x, y⟩ := S.arrays.arr j z j0 hz h5
      rw [i1, i2]; exact ⟨g.keep.str x (.inl (y.below L)), y.grow g⟩
    · rw [h1.2.1, h1.2.2]; exact ⟨Str.empty (Nat.zero_le _), .inl (Nat.zero_le _)⟩
  · rw [hh, a _ (by omega)]; exact (S.fields j z hz).grow L g
  · obtain ⟨w, h1, h2, h3⟩ := S.line; rw [hh, a _ (by omega), a _ (by omega), a _ (by omega)]; exact ⟨w, h1, h2, h3.grow g⟩
/-! the elements of one array -/
def isElt (g : Nat) (key : Bytes) (e : Elt) : Bool := decide (e.own = g ∧ e.key = key)
theorem rel_append (A B : List Elt) (i : Nat) : rel (A ++ B) i = rel A i ++ rel B i := by simp [rel]
theorem rel_cons (e : Elt) (B : List Elt) (i : Nat) : rel (e :: B) i = (if e.own = i + 3 then [(e.key, e.val)] else []) ++ rel B i := by
  rw [rel, List.filter_cons]; by_cases q : e.own = i + 3
  · rw [if_pos (by simpa using q), if_pos q]; rfl
  · rw [if_neg (by simpa using q), if_neg q]; rfl
theorem rel_none {A : List Elt} {i : Nat} {key : Bytes} (h : ∀ e ∈ A, isElt (i + 3) key e = false) : ∀ z ∈ rel A i, z.1 ≠ key := by
  intro z hz e
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
  have := h u h1; rw [isElt, decide_eq_false_iff_not] at this
  exact this ⟨by simpa using h2, e⟩
theorem look_append {α} (A B : List (Bytes × α)) (k : Bytes) (h : ∀ z ∈ A, z.1 ≠ k) : look (A ++ B) k = look B k := by
  rw [look, List.find?_append, List.find?_eq_none.2 (fun z hz => by simpa using h z hz)]; rfl
theorem look_none {α} (A : List (Bytes × α)) (k : Bytes) (h : ∀ z ∈ A, z.1 ≠ k) : look A k = none := by
  rw [look, List.find?_eq_none.2 (fun z hz => by simpa using h z hz)]; rfl
theorem store_new {α} (A : List (Bytes × α)) (k : Bytes) (a : α) (h : ∀ z ∈ A, z.1 ≠ k) : store A k a = A ++ [(k, a)] := by
  rw [store, if_neg]; rw [List.any_eq_true]; rintro ⟨z, h1, h2⟩; exact h z h1 (by simpa using h2)
theorem store_mid {α} (A B : List (Bytes × α)) (k : Bytes) (a b : α) (h : ∀ z ∈ A, z.1 ≠ k) (h' : ∀ z ∈ B, z.1 ≠ k) : store (A ++ (k, b) :: B) k a = A ++ (k, a) :: B := by
  have q : ∀ C : List (Bytes × α), (∀ z ∈ C, z.1 ≠ k) → C.map (fun e => if e.1 = k then (k, a) else e) = C := fun C hC => by
    conv => rhs; rw [← List.map_id C]
    exact List.map_congr_left fun z hz => if_neg (hC z hz)
  rw [store, if_pos (by simp), List.map_append, List.map_cons, q A h, q B h', if_pos rfl]
theorem store_store {α} (l : List (Bytes × α)) (k : Bytes) (a b : α) : store (store l k a) k b = store l k b := by
  have h : (store l k a).any (·.1 = k) = true := by
    rw [store]; split
    · next h => obtain ⟨z, h1, h2⟩ := List.any_eq_true.1 h
                exact List.any_eq_true.2 ⟨(k, a), List.mem_map.2 ⟨z, h1, if_pos (by simpa using h2)⟩, by simp⟩
    · simp
  rw [store, if_pos h, store, store]
  split
  · rw [List.map_map]; exact List.map_congr_left fun z _ => by by_cases q : z.1 = k <;> simp [q]
  · next q =>
    rw [List.map_append]; congr 1
    · conv => rhs; rw [← List.map_id l]
      exact List.map_congr_left fun z hz => if_neg fun e => q (List.any_eq_true.2 ⟨z, hz, by simpa using e⟩)
    · simp
theorem getArray_eq (x : Bytes) (st : Awk) : getArray x st = if (look st.vars x).isSome ∨ x = txt "NF" then .error .program else .ok ((look st.arrays x).getD [], st) := by
  show (if _ then stop .program else _ : M _) st = _
  split <;> rfl
theorem setArray_eq (x : Bytes) (l : List (Bytes × Val)) (st : Awk) : setArray x l st = if (look st.vars x).isSome ∨ x = txt "NF" then .error .program else .ok ((), { st with arrays := store st.arrays x l }) := by
  have h : ∀ (m : M (List (Bytes × Val))) (y : Except Reason (List (Bytes × Val) × Awk)), m st = y → (do discard m; modify fun s => { s with arrays := store s.arrays x l } : M Unit) st = y.bind fun (_, st) => .ok ((), { st with arrays := store st.arrays x l }) := by
    intro m y h; subst h
    show ((Except.map _ (m st) : Except Reason (Unit × Awk)).bind _) = _
    cases m st <;> rfl
  rw [setArray, h _ _ (getArray_eq x st)]
  by_cases q : (look st.vars x).isSome ∨ x = txt "NF"
  · rw [if_pos q, if_pos q]; rfl
  · rw [if_neg q, if_neg q]; rfl
/-- the elements Z are the table of the state -/
structure Tabs (c : Ctx) (s : Mem) (st : Awk) (Z : List (Six × Elt)) : Prop where
  pairs : Pairs s c.f Z
  count : (s.at 13).toNat = Z.length ∧ Z.length ≤ 50000
  uniq : (((Z.map (·.2)).filter (·.own < 2 ^ 32)).map fun e => (e.own, e.key)).Nodup
  rels : ∀ i x, 0 < i → c.names[i]? = some x → (look st.arrays x).getD [] = rel (Z.map (·.2)) i
  hid : (Z.map (·.2)).filter (2 ^ 32 ≤ ·.own) = c.hid
theorem State.tabs {c s st} (S : State c s st) : ∃ Z, Tabs c s st Z := by
  obtain ⟨T, t1, t2, t3⟩ := S.arrays.elems
  obtain ⟨Z, z1, z2⟩ := elems_pairs T c.f t1.elems
  have := t1.count; have u := t1.uniq
  subst z2; rw [List.length_map] at this
  exact ⟨Z, z1, this, u, t2, t3⟩
theorem State.tabEnd {c s st Z} (S : State c s st) (T : Tabs c s st Z) : (bget s.v 14).toNat = c.f ∧ (tabEnd s.v).toNat = c.f + 6 * Z.length ∧ (bget s.v 13).toNat = Z.length := by
  have fd := c.f_eq; have := S.laid.vsize; have := S.laid.few
  have h1 : (bget s.v 14).toNat = c.f := S.arrays.start
  have h2 : (bget s.v 13).toNat = Z.length := T.count.1
  have := T.count.2
  have m : (bget s.v 13 * 6).toNat = Z.length * 6 := by rw [UInt64.toNat_mul, h2]; simp only [UInt64.reduceToNat]; omega
  refine ⟨h1, ?_, h2⟩
  rw [_root_.tabEnd, add_nat _ _ (by omega), m, h1]; omega
theorem isArr_eq {c s st} (S : State c s st) {g : UInt64} {x} (h : c.names[g.toNat]? = some x) : isArr s.v g = if (look st.vars x).isSome ∨ x = txt "NF" then 0 else 1 := by
  have few := names_few S.laid
  have c0 := name_cell (S.laid.below h) few.1 0 (by decide)
  rw [show g * 3 + 12 + 0 = g * 3 + 12 by simp] at c0; simp only [UInt64.reduceToNat, Nat.add_zero] at c0
  rw [isArr]
  rw [bget_at' s _ _ c0]
  by_cases q : g = 0
  · have : x = txt "NF" := (S.laid.nf h).2 (by rw [q]; rfl)
    rw [if_neg (by simp [q]), if_pos (.inr this)]
  · have nx : ¬ x = txt "NF" := fun e => q (UInt64.toNat_inj.1 ((S.laid.nf h).1 e))
    have i1 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => q (UInt64.toNat_inj.1 e); omega
    rw [(S.arrays.kinds _ _ i1 h).2]
    generalize s.at (12 + 3 * g.toNat) = k
    by_cases k0 : k = 0
    · subst k0; simp [q, nx]
    by_cases k5 : k = 5
    · subst k5; simp [q, nx]
    simp [q, nx, k0, k5]
theorem findE_eq {s a b g key} (k : Str s.h a b key) (hh : s.h.length < 2 ^ 32) (hg : g < 2 ^ 33) : ∀ (Z : List (Six × Elt)) (n : Nat) (j m : UInt64), Z.length < n → m.toNat = j.toNat + 6 * Z.length → m.toNat < 2 ^ 32 → Pairs s j.toNat Z →
    (findE n (tagIs g key) a b j m s.v s.h).toNat = j.toNat + 6 * (Z.map (·.2)).findIdx (isElt g key)
  | [], n + 1, j, m, _, hm, _, _ => by rw [findE, if_pos (by simp [lt64]; simp at hm; omega)]; exact hm
  | z :: Z, n + 1, j, m, hn, hm, hs, P => by
    rw [List.length_cons] at hn hm
    obtain ⟨g0, g1, g2, _⟩ := six_get s.v (j := j) (by omega)
    obtain ⟨_, _, _, _, _, j6⟩ := add6 (j := j) (by omega)
    have r := P.1; rw [List.length_cons, sixes] at r
    obtain ⟨r1, r2⟩ := List.cons.inj r
    have r1 : sixAt s.v j.toNat = z.1 := r1
    rw [findE, if_neg (by simp [lt64]; omega), g0, g1, g2, r1, (P.2 z (by simp)).same k hh hg, List.map_cons, List.findIdx_cons]
    show (if isElt g key z.2 = true then _ else _ : UInt64).toNat = _
    cases h : isElt g key z.2
    · rw [if_neg (by decide), findE_eq k hh hg Z n (j + 6) m (by omega) (by omega) hs ⟨by rw [j6]; exact r2, fun y hy => P.2 y (by simp [hy])⟩]; show _ = j.toNat + 6 * (_ + 1); omega
    · rfl
/-- the first element that is the one, or none is -/
theorem first_elt (g : Nat) (key : Bytes) : ∀ Z : List (Six × Elt), ((∀ z ∈ Z, isElt g key z.2 = false) ∧ (Z.map (·.2)).findIdx (isElt g key) = Z.length) ∨
    ∃ A z B, Z = A ++ z :: B ∧ (∀ z ∈ A, isElt g key z.2 = false) ∧ (z.2.own = g ∧ z.2.key = key) ∧ (Z.map (·.2)).findIdx (isElt g key) = A.length
  | [] => .inl ⟨fun _ h => absurd h (by simp), rfl⟩
  | z :: Z => by
    rw [List.map_cons, List.findIdx_cons]
    cases h : isElt g key z.2 with
    | true => exact .inr ⟨[], z, Z, rfl, fun _ h => absurd h (by simp), of_decide_eq_true h, rfl⟩
    | false =>
      rcases first_elt g key Z with ⟨h1, h2⟩ | ⟨A, y, B, rfl, h1, h2, h3⟩
      · exact .inl ⟨fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact h; exact h1 y hy, by rw [h2]; rfl⟩
      · exact .inr ⟨z :: A, y, B, rfl, fun y hy => by rcases List.mem_cons.1 hy with rfl | hy; exact h; exact h1 y hy, h2, by rw [h3]; rfl⟩
theorem uniq_rest {A B : List Elt} {e : Elt} (h : (((A ++ e :: B).filter (·.own < 2 ^ 32)).map fun e => (e.own, e.key)).Nodup) (he : e.own < 2 ^ 32) : ∀ u ∈ B, isElt e.own e.key u = false := by
  intro u hu
  rw [isElt, decide_eq_false_iff_not]; intro ⟨h1, h2⟩
  rw [List.filter_append, List.map_append, List.filter_cons, if_pos (by simpa using he), List.map_cons] at h
  have := (List.nodup_cons.1 (List.nodup_append.1 h).2.1).1
  exact this (List.mem_map.2 ⟨u, List.mem_filter.2 ⟨hu, by simpa [h1] using he⟩, by rw [h1, h2]⟩)
/-- the cells after the table and the name g changed -/
theorem put_cells {c s st v' n} {g : UInt64} (S : State c s st) (g0 : 0 < g.toNat) (hg : g.toNat < c.names.length) (kv : Keep s.v v' c.f c.n) :
    Keep s.v (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0) 12 c.n ∧ (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD 13 0 = n ∧
    (∀ j, j ≠ 13 → j < c.f → j < 12 + 3 * g.toNat ∨ 12 + 3 * g.toNat + 3 ≤ j → (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD j 0 = s.at j) ∧
    ((put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD (12 + 3 * g.toNat) 0 = 5 ∧ (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD (12 + 3 * g.toNat + 1) 0 = 0 ∧ (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD (12 + 3 * g.toNat + 2) 0 = 0) ∧
    ∀ j, c.f ≤ j → (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD j 0 = v'.getD j 0 := by
  have few := names_few S.laid; have vs := S.laid.vsize; have vf := S.laid.few; have fd := c.f_eq
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have c0 := name_cell hg few.1 0 (by decide)
  rw [show g * 3 + 12 + 0 = g * 3 + 12 by simp] at c0; simp only [UInt64.reduceToNat, Nat.add_zero] at c0
  have k1 := bset_keep v' 13 n
  obtain ⟨k2, d0, d1, d2⟩ := put3_eq (bset v' 13 n) (g * 3 + 12) 5 0 0 (by rw [bset_len, kv.1, c0]; omega) (by rw [bset_len, kv.1]; omega)
  rw [c0] at k2 d0 d1 d2
  simp only [UInt64.reduceToNat] at k1
  refine ⟨⟨by rw [k2.1, k1.1, kv.1], fun j hj => ?_⟩, ?_, fun j h1 h2 h3 => ?_, ⟨d0, d1, d2⟩, fun j hj => ?_⟩
  · rw [k2.2 j (by omega), k1.2 j (by omega), kv.2 j (by omega)]
  · rw [k2.2 13 (by omega)]; exact bset_get v' 13 n (by rw [kv.1]; simp only [UInt64.reduceToNat]; omega)
  · rw [k2.2 j (by omega), k1.2 j (by omega), kv.2 j (by omega)]; rfl
  · rw [k2.2 j (by omega), k1.2 j (by omega)]
/-- the array x has the elements l now -/
theorem State.put {c s st v' n x l Z Z'} {g : UInt64} (S : State c s st) (T : Tabs c s st Z) (hx : c.names[g.toNat]? = some x) (ar : ¬ ((look st.vars x).isSome ∨ x = txt "NF")) (kv : Keep s.v v' c.f c.n)
    (P : sixes v' c.f Z'.length = Z'.map (·.1)) (Q : ∀ z ∈ Z', SixIs s z.1 z.2) (hn : n.toNat = Z'.length ∧ Z'.length ≤ 50000) (un : (((Z'.map (·.2)).filter (·.own < 2 ^ 32)).map fun e => (e.own, e.key)).Nodup)
    (hl : l = rel (Z'.map (·.2)) g.toNat) (ot : ∀ i, 0 < i → i ≠ g.toNat → rel (Z'.map (·.2)) i = rel (Z.map (·.2)) i) (hd : (Z'.map (·.2)).filter (2 ^ 32 ≤ ·.own) = c.hid) :
    State c (Mem.mk (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0) s.h s.o) { st with arrays := store st.arrays x l } ∧ Grow s (Mem.mk (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0) s.h s.o) ∧
    Tabs c (Mem.mk (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0) s.h s.o) { st with arrays := store st.arrays x l } Z' := by
  have L := S.laid; have fd := c.f_eq
  have hg := L.below hx
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L.nf hx).2 e)); omega
  have nx : x ≠ txt "NF" := fun e => ar (.inr e)
  obtain ⟨k1, c13, co, ⟨n0, n1, n2⟩, ct⟩ := put_cells (n := n) S g0 hg kv
  generalize hs' : Mem.mk (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0) s.h s.o = s'
  have sv : s'.v = put3 (bset v' 13 n) (g * 3 + 12) 5 0 0 := by subst hs'; rfl
  have hh : s'.h = s.h := by subst hs'; rfl
  have ho : s'.o = s.o := by subst hs'; rfl
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  have e : ∀ j, s'.at j = (put3 (bset v' 13 n) (g * 3 + 12) 5 0 0).getD j 0 := fun j => by unfold Mem.at; rw [sv]
  have low : ∀ j, j < 12 → s'.at j = s.at j := fun j hj => (e j).trans (co j (by omega) (by omega) (.inl (by omega)))
  have P' : Pairs s' c.f Z' := ⟨by rw [← P, sv]; exact sixes_keep _ _ fun k h1 _ => ct k h1, fun z hz => (Q z hz).heap hh low⟩
  have ln : (s'.at 13).toNat = Z'.length ∧ Z'.length ≤ 50000 := by rw [e, c13]; exact hn
  have ra : ∀ i z, 0 < i → c.names[i]? = some z → (look (store st.arrays x l) z).getD [] = rel (Z'.map (·.2)) i := by
    intro i z i0 hz
    rw [look_store]
    by_cases q : x = z
    · subst q; rw [if_pos rfl, L.name_eq hz hx]; exact hl
    · rw [if_neg q, ot i i0 (fun e => q (by subst e; exact Option.some.inj (hx.symm.trans hz)))]; exact T.rels i z i0 hz
  obtain ⟨S1, g1⟩ := S.arr (s' := s') (Z := Z') (as := store st.arrays x l) (hd := c.hid) (dp := c.dep) hh ho (by rw [sv]; exact k1) ((e 12).trans (co 12 (by omega) (by omega) (.inl (by omega))))
    ((e 14).trans (co 14 (by omega) (by omega) (.inl (by omega)))) (fun k hk => (e _).trans (co _ (by omega) (by omega) (.inr (by omega))))
    (fun j z j0 hz => by
      rw [look_store]
      by_cases q : j = g.toNat
      · subst q; obtain rfl : x = z := Option.some.inj (hx.symm.trans hz)
        refine .inr ⟨⟨(e _).trans n0, (e _).trans n1, (e _).trans n2⟩, by rw [if_pos rfl]; rfl, ?_⟩
        have := (S.arrays.kinds _ _ j0 hz).2
        rw [show (look st.vars x).isSome = false by simpa using fun h => ar (.inl h)] at this
        have := of_decide_eq_false this.symm; exact Classical.byContradiction fun z => this ⟨fun h => z (.inl h), fun h => z (.inr h)⟩
      · have jl := L.below hz
        exact .inl ⟨fun i hi => (e _).trans (co _ (by omega) (by omega) (by omega)), by rw [if_neg (show ¬ x = z from fun e => q (L.name_eq (e ▸ hz) hx))]⟩)
    (by rw [look_store, if_neg nx]; exact S.arrays.nf) (by rw [e, co _ (by omega) (by omega) (.inr (by omega))]; exact S.arrays.deep) ln P' un ra hd
  exact ⟨S1, g1, P', ln, un, ra, hd⟩
/-- the element z of the table, and what the table is -/
structure EltAt (c : Ctx) (s : Mem) (st : Awk) (j : UInt64) (g : Nat) (key : Bytes) (y : Val) (A B : List (Six × Elt)) (z : Six × Elt) : Prop where
  tabs : Tabs c s st (A ++ z :: B)
  place : j.toNat = c.f + 6 * A.length
  first : ∀ z ∈ A, isElt (g + 3) key z.2 = false
  is : z.2 = ⟨g + 3, key, y⟩
theorem elemR_eq {c s st x a b key} {g : UInt64} (S : State c s st) (hx : c.names[g.toNat]? = some x) (k : Str s.h a b key) (lk : Live s a b) :
    ((elemR s g a b).e = 1 ∧ getArray x st = .error .program) ∨ (elemR s g a b).e = 21 ∨ (elemR s g a b).e = 0 ∧ ∃ l st1, ¬ ((look st.vars x).isSome ∨ x = txt "NF") ∧ getArray x st = .ok (l, st) ∧
      st1 = (if (look l key).isSome then st else { st with arrays := store st.arrays x (store l key .none) }) ∧ State c (elemR s g a b).s st1 ∧ Grow s (elemR s g a b).s ∧
      ∃ A B z, EltAt c (elemR s g a b).s st1 (elemR s g a b).a g.toNat key ((look l key).getD .none) A B z := by
  have L := S.laid; have fd := c.f_eq; have vs := L.vsize; have vf := L.few
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have gl := L.below hx
  obtain ⟨Z, T⟩ := S.tabs
  obtain ⟨t1, t2, t3⟩ := S.tabEnd T
  have ln := T.count.2
  obtain ⟨N, hN, n40⟩ : ∃ n, 1099511627776 = n ∧ 2 ^ 32 ≤ n := ⟨_, rfl, by decide⟩
  have g3 : (g + 3).toNat = g.toNat + 3 := (add3 (t := g) (by omega)).2.2
  rw [elemR, isArr_eq S hx, getArray_eq]
  by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
  · rw [if_pos ar, if_pos (by decide), if_pos ar]; exact .inl ⟨rfl, rfl⟩
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L.nf hx).2 e)); omega
  rw [if_neg ar, if_neg (by decide), if_neg ar, tagOf_eq k L.short, g3]; dsimp only
  rw [hN]
  have fe := findE_eq k L.short (by omega : g.toNat + 3 < 2 ^ 33) Z N (bget s.v 14) (_root_.tabEnd s.v) (by omega) (by rw [t2, t1]) (by omega) (by rw [t1]; exact T.pairs)
  rw [t1] at fe
  generalize findE N (tagIs (g.toNat + 3) key) a b (bget s.v 14) (_root_.tabEnd s.v) s.v s.h = j at fe ⊢
  have rl := T.rels _ _ g0 hx
  right
  rcases first_elt (g.toNat + 3) key Z with ⟨h1, h2⟩ | ⟨A, z, B, e, h1, h2, h3⟩
  · rw [h2] at fe
    have rn : ∀ y ∈ rel (Z.map (·.2)) g.toNat, y.1 ≠ key := rel_none fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; exact h1 z hz
    rw [if_neg (by rw [lt64]; omega)]
    by_cases rm : bget s.v 13 < 50000
    rotate_left
    · rw [if_pos (by simpa using rm)]; exact .inl rfl
    rw [if_neg (by simpa using rm)]
    rw [lt64, t3] at rm; simp only [UInt64.reduceToNat] at rm
    have jm : _root_.tabEnd s.v = j := UInt64.toNat_inj.1 (by omega)
    right; refine ⟨rfl, _, _, ar, rfl, rfl, ?_⟩
    rw [rl, look_none _ _ rn, if_neg (by simp), store_new _ _ _ rn, jm]
    obtain ⟨k1, r1⟩ := six_eq s.v j (tagIs (g.toNat + 3) key) a b 1 0 0 (by omega) (by omega)
    rw [fe] at k1 r1
    have R : SixIs s ⟨tagIs (g.toNat + 3) key, a, b, 1, 0, 0⟩ ⟨g.toNat + 3, key, .none⟩ := ⟨⟨Nat.le_add_left 3 g.toNat, show g.toNat + 3 < 2 ^ 33 by omega⟩, rfl, ⟨k, lk⟩, rfl⟩
    have own : ∀ i, 0 < i → i ≠ g.toNat → rel ((Z ++ [((⟨tagIs (g.toNat + 3) key, a, b, 1, 0, 0⟩ : Six), (⟨g.toNat + 3, key, .none⟩ : Elt))]).map (·.2)) i = rel (Z.map (·.2)) i := by
      intro i _ hi; rw [List.map_append, rel_append, List.map_cons, rel_cons, if_neg (fun e : g.toNat + 3 = i + 3 => hi (by omega))]; exact List.append_nil _
    obtain ⟨S1, g1, T1⟩ := S.put (n := bget s.v 13 + 1) (l := rel (Z.map (·.2)) g.toNat ++ [(key, .none)]) (Z' := Z ++ [((⟨tagIs (g.toNat + 3) key, a, b, 1, 0, 0⟩ : Six), (⟨g.toNat + 3, key, .none⟩ : Elt))]) T hx ar (k1.wide _ _ (by omega) (by omega))
      (by rw [List.length_append, List.length_singleton, sixes_add, sixes_keep _ _ (fun k h1 h2 => k1.2 k (.inl h2)), T.pairs.1, List.map_append, sixes, sixes, r1]; rfl)
      (fun z hz => by rcases List.mem_append.1 hz with hz | hz; exact T.pairs.2 z hz; rw [List.mem_singleton.1 hz]; exact R)
      ⟨by rw [(add3 (t := bget s.v 13) (by omega)).1, t3, List.length_append]; rfl, by rw [List.length_append, List.length_singleton]; omega⟩
      (by
        rw [List.map_append, List.filter_append, List.map_append]
        refine List.nodup_append.2 ⟨T.uniq, ?_, ?_⟩
        · rw [List.map_cons, List.filter_cons]; split <;> simp
        · intro y hy w hw e; subst e
          obtain ⟨u, hu, eu⟩ := List.mem_map.1 hy; obtain ⟨u', hu', eu'⟩ := List.mem_map.1 hw
          rw [← eu] at eu'
          obtain rfl : u' = ⟨g.toNat + 3, key, .none⟩ := by have := (List.mem_filter.1 hu').1; simpa using this
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hu).1
          have := h1 z hz; rw [isElt, decide_eq_false_iff_not] at this
          exact this ⟨(Prod.mk.inj eu').1.symm, (Prod.mk.inj eu').2.symm⟩)
      (by rw [List.map_append, rel_append, List.map_cons, rel_cons, if_pos rfl]; simp [rel])
      own (by rw [List.map_append, List.filter_append, T.hid, List.map_cons, List.filter_cons, if_neg (by simp; omega)]; simp)
    exact ⟨S1, g1, Z, [], _, T1, fe, h1, rfl⟩
  · rw [h3] at fe
    have zl : Z.length = A.length + 1 + B.length := by rw [e]; simp; omega
    rw [if_pos (by rw [lt64]; omega)]
    right; refine ⟨rfl, _, _, ar, rfl, rfl, ?_⟩
    have lk' : look ((look st.arrays x).getD []) key = some z.2.val := by
      rw [rl, e, List.map_append, rel_append, look_append _ _ _ (rel_none fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; exact h1 z hz), List.map_cons, rel_cons, if_pos h2.1]
      show look ((z.2.key, z.2.val) :: _) key = _
      rw [look_cons, if_pos h2.2]
    rw [lk']
    show State c s st ∧ Grow s s ∧ ∃ A B y, EltAt c s st j g.toNat key z.2.val A B y
    exact ⟨S, Grow.refl _, A, B, z, by rw [← e]; exact T, fe, h1, by obtain ⟨a1, a2⟩ := h2; rw [← a1, ← a2]⟩
theorem Pairs.mid {s f A z B} (P : Pairs s f (A ++ z :: B)) : sixAt s.v (f + 6 * A.length) = z.1 ∧ sixes s.v f A.length = A.map (·.1) ∧ sixes s.v (f + 6 * A.length + 6) B.length = B.map (·.1) := by
  have h := P.1
  rw [List.length_append, sixes_add, List.length_cons, sixes, List.map_append, List.map_cons] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [sixes_len, List.length_map])
  exact ⟨(List.cons.inj h2).1, h1, (List.cons.inj h2).2⟩
theorem getE_eq {c s st x a b key} {g : UInt64} (S : State c s st) (hx : c.names[g.toNat]? = some x) (k : Str s.h a b key) (lk : Live s a b) : Sim c (getE s g a b) ((Left.elem x key).get st) (Gives s) := by
  have sp : (Left.elem x key).get st = if (look st.vars x).isSome ∨ x = txt "NF" then .error .program else
      .ok ((look ((look st.arrays x).getD []) key).getD .none, if (look ((look st.arrays x).getD []) key).isSome then st else { st with arrays := store st.arrays x (store ((look st.arrays x).getD []) key .none) }) := by
    show ((getArray x st).bind fun (l, st) => (match look l key with | some x => pure x | none => do setArray x (store l key .none); return .none : M Val) st) = _
    rw [getArray_eq]
    by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
    · rw [if_pos ar, if_pos ar]; rfl
    rw [if_neg ar, if_neg ar]
    show (match look ((look st.arrays x).getD []) key with | some x => pure x | none => _ : M Val) st = _
    cases look ((look st.arrays x).getD []) key with
    | some y => rfl
    | none => show ((setArray x (store ((look st.arrays x).getD []) key .none) st).bind _) = _
              rw [setArray_eq, if_neg ar]; rfl
  rw [sp, getE]
  rcases elemR_eq S hx k lk with ⟨z, e⟩ | z | ⟨z, l, st1, ar, e, h1, S1, g1, A, B, y, E⟩
  · rw [getArray_eq] at e
    by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
    · rw [if_pos ar, z, if_pos (by decide)]; exact .inr (.inr z)
    · rw [if_neg ar] at e; cases e
  · rw [z, if_pos (by decide)]; exact .inr (.inl z)
  · rw [getArray_eq, if_neg ar] at e; cases e
    rw [z, if_neg (by decide), if_neg ar, ← h1]
    generalize elemR s g a b = r at S1 g1 E ⊢
    have L1 := S1.laid; have fd := c.f_eq; have := E.tabs.count.2; have := E.place; have := L1.vsize; have := L1.few
    rw [List.length_append, List.length_cons] at *
    obtain ⟨_, _, _, g3, g4, g5⟩ := six_get r.s.v (j := r.a) (by omega)
    rw [g3, g4, g5, E.place, E.tabs.pairs.mid.1]
    refine Sim.ok rfl S1 ⟨g1, ?_⟩
    have := (E.tabs.pairs.2 y (by simp)).val; rw [E.is] at this; exact this
/-- an element has a new value -/
theorem State.setElt {c s st j key y A B z x i d e b} {g : UInt64} (S : State c s st) (E : EltAt c s st j g.toNat key y A B z) (hx : c.names[g.toNat]? = some x) (ar : ¬ ((look st.vars x).isSome ∨ x = txt "NF")) (V : IsV s i d e b) :
    State c (Mem.mk (put3 s.v (j + 3) i d e) s.h s.o) { st with arrays := store st.arrays x (store ((look st.arrays x).getD []) key b) } ∧ Grow s (Mem.mk (put3 s.v (j + 3) i d e) s.h s.o) := by
  have L := S.laid; have fd := c.f_eq; have T := E.tabs
  have few := names_few L; have vs := L.vsize; have vf := L.few
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  have hg := L.below hx
  have g0 : 0 < g.toNat := by have : g.toNat ≠ 0 := fun e => ar (.inr ((L.nf hx).2 e)); omega
  have nx : x ≠ txt "NF" := fun e => ar (.inr e)
  have n12 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := L.named.1; rw [e, List.length_append]; have : ownVars.length = 12 := by decide
                                       omega
  have ct := T.count; have pl := E.place
  rw [List.length_append, List.length_cons] at ct
  have j3 := (add3 (t := j) (by omega)).2.2
  obtain ⟨k1, c0, c1, c2⟩ := put3_eq s.v (j + 3) i d e (by omega) (by omega)
  rw [j3, pl] at k1 c0 c1 c2
  obtain ⟨m1, m2, m3⟩ := T.pairs.mid
  have zr := T.pairs.2 z (by simp)
  have ez := E.is
  generalize hs' : Mem.mk (put3 s.v (j + 3) i d e) s.h s.o = s'
  have sv : s'.v = put3 s.v (j + 3) i d e := by subst hs'; rfl
  have hh : s'.h = s.h := by subst hs'; rfl
  have ho : s'.o = s.o := by subst hs'; rfl
  have at' : ∀ k, k < c.f → s'.at k = s.at k := fun k hk => by unfold Mem.at; rw [sv]; exact k1.2 k (.inl (by omega))
  have rr := T.rels _ _ g0 hx
  have some' : (look st.arrays x).isSome = true := by
    cases h : look st.arrays x with
    | some => rfl
    | none => rw [h, List.map_append, rel_append, List.map_cons, rel_cons, ez, if_pos rfl] at rr; simp at rr
  have u := T.uniq
  rw [List.map_append, List.map_cons, ez] at u
  have nA : ∀ u ∈ rel (A.map (·.2)) g.toNat, u.1 ≠ key := rel_none fun e he => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 he; exact E.first z hz
  have nB : ∀ u ∈ rel (B.map (·.2)) g.toNat, u.1 ≠ key := rel_none (uniq_rest u (show g.toNat + 3 < 2 ^ 32 by omega))
  let z' : Six × Elt := (⟨z.1.t, z.1.p, z.1.q, i, d, e⟩, ⟨g.toNat + 3, key, b⟩)
  have R' : SixIs s z'.1 z'.2 := ⟨by have := zr.own; rw [ez] at this; exact this, by have := zr.tag; rw [ez] at this; exact this, by have := zr.key; rw [ez] at this; exact this, V⟩
  have rr' : ∀ i, 0 < i → rel ((A ++ z' :: B).map (·.2)) i = if i = g.toNat then store ((look st.arrays x).getD []) key b else rel ((A ++ z :: B).map (·.2)) i := by
    intro i _
    rw [List.map_append, rel_append, List.map_cons, rel_cons]
    by_cases q : i = g.toNat
    · subst q
      rw [if_pos rfl, if_pos rfl, rr, List.map_append, rel_append, List.map_cons, rel_cons, ez, if_pos rfl]
      exact (store_mid _ _ key b y nA nB).symm
    · rw [if_neg (fun h : g.toNat + 3 = i + 3 => q (by omega)), if_neg q, List.map_append, rel_append, List.map_cons, rel_cons, ez, if_neg (fun h : g.toNat + 3 = i + 3 => q (by omega))]
  exact S.arr (s' := s') (Z := A ++ z' :: B) (hd := c.hid) (dp := c.dep) hh ho (by rw [sv]; exact k1.wide _ _ (by omega) (by omega)) (at' _ (by omega)) (at' _ (by omega)) (fun k hk => at' _ (by omega))
    (fun j z j0 hz => .inl ⟨fun i hi => at' _ (by have := L.below hz; omega), by
      rw [look_store]; by_cases q : x = z
      · subst q; rw [if_pos rfl, some']; rfl
      · rw [if_neg q]⟩)
    (by rw [look_store, if_neg nx]; exact S.arrays.nf) (by rw [at' _ (by omega)]; exact S.arrays.deep) (by rw [at' _ (by omega), List.length_append, List.length_cons]; exact ct)
    ⟨by
      rw [List.length_append, sixes_add, List.length_cons, sixes, List.map_append, List.map_cons, sv, sixes_keep _ _ (fun k _ h2 => k1.2 k (.inl (by omega))), m2, sixes_keep _ _ (fun k h1 _ => k1.2 k (.inr (by omega))), m3]
      congr 2
      have o := congrArg Six.t m1; have p := congrArg Six.p m1; have q := congrArg Six.q m1
      simp only [sixAt] at o p q
      rw [sixAt, k1.2 _ (.inl (by omega)), k1.2 _ (.inl (by omega)), k1.2 _ (.inl (by omega)), c0, show c.f + 6 * A.length + 4 = c.f + 6 * A.length + 3 + 1 from rfl, c1, show c.f + 6 * A.length + 5 = c.f + 6 * A.length + 3 + 2 from rfl, c2, o, p, q],
     fun w hw => SixIs.heap (by
      rcases List.mem_append.1 hw with h | h
      · exact T.pairs.2 w (by simp [h])
      · rcases List.mem_cons.1 h with rfl | h
        · exact R'
        · exact T.pairs.2 w (by simp [h])) hh fun j hj => at' _ (by omega)⟩
    (by
      have := T.uniq
      rw [List.map_append, List.map_cons, List.filter_append, List.map_append, List.filter_cons] at this ⊢
      rw [ez] at this
      by_cases q : g.toNat + 3 < 2 ^ 32
      · rw [if_pos (by simpa using q)] at this ⊢; exact this
      · omega)
    (fun i w i0 hw => by
      rw [look_store, rr' i i0]
      by_cases q : x = w
      · subst q; rw [if_pos rfl, if_pos (L.name_eq hw hx)]; rfl
      · rw [if_neg q, if_neg (fun e => q (by subst e; exact Option.some.inj (hx.symm.trans hw)))]; exact T.rels i w i0 hw)
    (by
      have := T.hid
      rw [List.map_append, List.map_cons, List.filter_append, List.filter_cons, if_neg (by simp [z']; omega)]
      rw [List.map_append, List.map_cons, List.filter_append, List.filter_cons, if_neg (by rw [ez]; simp; omega)] at this; exact this)
theorem setE_eq {c s st x a b key i d e y} {g : UInt64} (S : State c s st) (hx : c.names[g.toNat]? = some x) (k : Str s.h a b key) (lk : Live s a b) (V : IsV s i d e y) : Sim c (setE s g a b i d e) ((Left.elem x key).set y st) (fun s' _ _ _ _ => Grow s s') := by
  have sp : (Left.elem x key).set y st = if (look st.vars x).isSome ∨ x = txt "NF" then .error .program else .ok ((), { st with arrays := store st.arrays x (store ((look st.arrays x).getD []) key y) }) := by
    show ((getArray x st).bind fun (l, st) => setArray x (store l key y) st) = _
    rw [getArray_eq]
    by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
    · rw [if_pos ar, if_pos ar]; rfl
    rw [if_neg ar, if_neg ar]
    show setArray x _ st = _
    rw [setArray_eq, if_neg ar]
  rw [sp, setE]
  rcases elemR_eq S hx k lk with ⟨z, e⟩ | z | ⟨z, l, st1, ar, e, h1, S1, g1, A, B, w, E⟩
  · rw [getArray_eq] at e
    by_cases ar : (look st.vars x).isSome ∨ x = txt "NF"
    · rw [if_pos ar, z, if_pos (by decide)]; exact .inr (.inr z)
    · rw [if_neg ar] at e; cases e
  · rw [z, if_pos (by decide)]; exact .inr (.inl z)
  · rw [getArray_eq, if_neg ar] at e; cases e
    rw [z, if_neg (by decide), if_neg ar]
    have v1 : st1.vars = st.vars := by rw [h1]; split <;> rfl
    obtain ⟨S2, g2⟩ := S1.setElt E hx (by rw [v1]; exact ar) (V.grow S.laid g1)
    refine Sim.ok (x := ()) ?_ S2 (g1.trans g2)
    rw [h1]
    cases h : look ((look st.arrays x).getD []) key with
    | some => rfl
    | none =>
      show _ = Except.ok ((), { st with arrays := store (store st.arrays x _) x (store ((look (store st.arrays x (store ((look st.arrays x).getD []) key .none)) x).getD []) key y) })
      rw [look_store, if_pos rfl, Option.getD_some, store_store, store_store]
