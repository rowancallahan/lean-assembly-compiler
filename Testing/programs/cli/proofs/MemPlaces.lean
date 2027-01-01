-- uses: MemValue
/-! ### Variables and fields -/
theorem own12 : ownVars.length = 12 := by decide
theorem Laid.name {c s} (L : Laid c s) {i : Nat} {x} (h : c.names[i]? = some x) : i < c.names.length ∧ 12 ≤ c.names.length ∧ (i < 12 → ownVars[i]? = some x) := by
  obtain ⟨⟨own, e⟩, _⟩ := L.named
  refine ⟨(List.getElem?_eq_some_iff.1 h).1, by rw [e, List.length_append, own12]; omega, fun q => ?_⟩
  rw [e, List.getElem?_append_left (by rw [own12]; exact q)] at h; exact h
theorem Laid.names12 {c s} (L : Laid c s) {i : Nat} (h : i < 12) : c.names[i]? = ownVars[i]? := by obtain ⟨⟨own, e⟩, _⟩ := L.named; rw [e, List.getElem?_append_left (by rw [own12]; exact h)]
/-- two names with the same text are the same -/
theorem Laid.name_eq {c s} (L : Laid c s) {i j : Nat} {x} (h : c.names[i]? = some x) (h' : c.names[j]? = some x) : i = j :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.1 h).1 L.named.2).1 (h.trans h'.symm)
theorem Laid.nf {c s} (L : Laid c s) {i : Nat} {x} (h : c.names[i]? = some x) : x = txt "NF" ↔ i = 0 := by
  have h0 : c.names[0]? = some (txt "NF") := by rw [L.names12 (by decide)]; decide
  constructor
  · intro e; subst e; exact L.name_eq h h0
  · intro e; subst e; rw [h0] at h; exact (Option.some.inj h).symm
theorem getVar_eq (st : Awk) (x : Bytes) : getVar x st = if (look st.arrays x).isSome then .error .program else .ok (if x = txt "NF" then .num st.fields.length else st.val x, st) := by
  show (if (look st.arrays x).isSome then stop .program else if x = txt "NF" then pure (Val.num st.fields.length) else pure ((look st.vars x).getD .none) : M Val) st = _
  by_cases z : (look st.arrays x).isSome = true
  · rw [if_pos z, if_pos z]; rfl
  rw [if_neg z, if_neg z]
  by_cases q : x = txt "NF"
  · rw [if_pos q, if_pos q]; rfl
  · rw [if_neg q, if_neg q]; rfl
/-- awk's own variables are no arrays -/
theorem State.plain {c s st i x} (S : State c s st) (h : c.names[i]? = some x) (i12 : i < 12) : look st.arrays x = none := by
  by_cases i0 : i = 0
  · rw [(S.laid.nf h).2 i0]; exact S.arrays.nf
  · have k := S.arrays.kinds i x (by omega) h
    have o := S.arrays.own i x (by omega) i12 h
    rw [o] at k
    have : s.at (12 + 3 * i) ≠ 5 := by have := k.2; simp at this; exact this.2
    have k1 := k.1; rw [show decide (s.at (12 + 3 * i) = 5) = false by simpa using this] at k1; simpa using k1
/-- the cell of the name k -/
theorem name_cell {k : UInt64} {n : Nat} (h : k.toNat < n) (hn : n < 2 ^ 40) (d : UInt64) (hd : d.toNat < 3) : (k * 3 + 12 + d).toNat = 12 + 3 * k.toNat + d.toNat := by
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
theorem names_few {c s} (L : Laid c s) : c.names.length < 2 ^ 40 ∧ 12 + 3 * c.names.length ≤ s.v.length := by have := L.vsize; have := L.few; omega
theorem fields_few {c s st} (S : State c s st) : 3 * st.fields.length ≤ 2000000 := by have := S.count.2.1; have := S.laid.p_le; omega
theorem getV_eq {c s st k x} (S : State c s st) (h : c.names[k.toNat]? = some x) : Sim c (getV s k) (getVar x st) (Gives s) := by
  have L := S.laid
  rw [getVar_eq, getV]
  by_cases q : k = 0
  · rw [if_pos (by simpa using q), if_neg (by rw [S.plain h (by rw [q]; decide)]; decide), if_pos ((L.nf h).2 (by rw [q]; rfl)), bget_at' s 2 2 rfl]
    refine Sim.ok rfl S ⟨Grow.refl _, rfl, ?_⟩
    have := S.count.1; have := fields_few S; exact ⟨by omega, by omega⟩
  · have k0 : 0 < k.toNat := by have : k.toNat ≠ 0 := fun e => q (UInt64.toNat_inj.1 e); omega
    have few := names_few L; have kl := (L.name h).1
    rw [if_neg (by simpa using q), if_neg (show ¬ x = txt "NF" from fun e => by have := (L.nf h).1 e; omega)]; dsimp only
    have c0 := name_cell kl few.1 0 (by decide); have c1 := name_cell kl few.1 1 (by decide); have c2 := name_cell kl few.1 2 (by decide)
    rw [show k * 3 + 12 + 0 = k * 3 + 12 by simp] at c0
    rw [bget_at' s _ _ c0, bget_at' s _ _ c1, bget_at' s _ _ c2, (S.arrays.kinds _ _ k0 h).1]
    simp only [UInt64.reduceToNat, Nat.add_zero]
    by_cases k5 : s.at (12 + 3 * k.toNat) = 5
    · rw [k5, if_neg (by decide), if_pos (by decide), if_pos (by decide)]; exact Sim.wrong rfl rfl
    rw [show decide (s.at (12 + 3 * k.toNat) = 5) = false by simpa using k5, if_neg (by decide : ¬ false = true)]
    rcases S.vars _ _ k0 h with ⟨z, e⟩ | V
    · rw [if_pos (by simpa using z.resolve_right k5), e]; exact Sim.ok rfl S ⟨Grow.refl _, rfl⟩
    · have : s.at (12 + 3 * k.toNat) ≠ 0 := by
        cases hv : st.val x <;> rw [hv] at V
        · rw [show _ = _ from V]; decide
        · rw [V.1]; decide
        · rw [V.1]; decide
        · rw [V.1]; decide
      rw [if_neg (by simpa using this), if_neg (by simpa using k5)]; exact Sim.ok rfl S ⟨Grow.refl _, V⟩
theorem textOf_eq {c s st i} (S : State c s st) {x : String} (h : txt x ≠ txt "NF") (n : c.names[i]? = some (txt x)) (i12 : i < 12) : textOf x st = .ok ((st.val (txt x)).text, st) := by
  show ((getVar (txt x)) st).bind _ = _
  rw [getVar_eq, S.plain n i12, if_neg (by decide), if_neg h]; rfl
/-- the text of any name -/
theorem textV_any {c s st k x} (S : State c s st) (h : c.names[k.toNat]? = some x) : Sim c (textV s k) ((getVar x st).bind fun (y, st) => .ok (y.text, st)) (GivesT s) := by
  rw [textV]; dsimp only
  refine Sim.step (getV_eq S h) fun y st1 _ _ S1 ⟨g, V⟩ => ?_
  exact (asText_eq S1 V).mono fun x ⟨g2, r⟩ => ⟨g.trans g2, r⟩
theorem textV_eq {c s st k} {x : String} (S : State c s st) (h : c.names[k.toNat]? = some (txt x)) (_ : txt x ≠ txt "NF") : Sim c (textV s k) (textOf x st) (GivesT s) := textV_any S h
theorem neg_test {a n} (h : IsNum a n) : (isNeg a == 1) = decide (n < 0) := by rw [isNeg_eq h]; by_cases q : n < 0 <;> simp [q]
/-- a number that is not negative, as it stands -/
theorem IsNum.nat {a n} (h : IsNum a n) (q : 0 ≤ n) : a.toNat = n.natAbs := by obtain ⟨h1, h2⟩ := h; omega
theorem getF_eq {c s st a n} (S : State c s st) (h : IsNum a n) : Sim c (getF s a) (getField n st) (Gives s) := by
  have L := S.laid
  have sp : getField n st = if n < 0 then .error .field else if n = 0 then .ok (st.line, st) else .ok ((st.fields[n.natAbs - 1]?).getD (.field []), st) := by
    show (if n < 0 then stop .field else if n = 0 then pure st.line else pure ((st.fields[n.natAbs - 1]?).getD (.field [])) : M Val) st = _
    split; rfl; split <;> rfl
  rw [sp, getF, neg_test h]
  by_cases q : n < 0
  · rw [if_pos q, if_pos (by simpa using q)]; exact Sim.wrong rfl rfl
  rw [if_neg q, if_neg (by simpa using q)]
  have an := h.nat (by omega)
  by_cases q0 : n = 0
  · subst q0
    have : a = 0 := UInt64.toNat_inj.1 an
    subst this
    rw [if_pos rfl, if_pos (by decide), bget_at' s 4 4 rfl, bget_at' s 5 5 rfl, bget_at' s 11 11 rfl]
    obtain ⟨w, e, h1, h2⟩ := S.line
    exact Sim.ok rfl S ⟨Grow.refl _, e.isV h1 h2⟩
  · have a0 : a ≠ 0 := by intro e; rw [e] at an; simp at an; omega
    rw [if_neg q0, if_neg (by simpa using a0), bget_at' s 2 2 rfl]
    have ct := S.count
    by_cases q1 : s.at 2 < a
    · rw [if_pos q1, List.getElem?_eq_none (by rw [lt64] at q1; omega)]
      exact Sim.ok rfl S ⟨Grow.refl _, rfl, Str.empty (by simp), .inl (by simp)⟩
    · rw [if_neg q1]; dsimp only
      rw [lt64] at q1
      have hi : n.natAbs - 1 < st.fields.length := by omega
      have few := fields_few S; have pl := L.p_le
      have j0 : (s.at 3 + (a * 3 - 3)).toNat = (s.at 3).toNat + 3 * (n.natAbs - 1) := by
        have m : (a * 3).toNat = a.toNat * 3 := by rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
        have m' : (a * 3 - 3).toNat = a.toNat * 3 - 3 := by rw [sub_nat _ _ (by rw [m]; simp only [UInt64.reduceToNat]; omega), m]; rfl
        rw [add_nat _ _ (by omega), m']; omega
      obtain ⟨j1, j2, _⟩ := add3 (t := s.at 3 + (a * 3 - 3)) (by omega)
      have V := S.fields _ _ (List.getElem?_eq_getElem hi)
      rw [List.getElem?_eq_getElem hi, bget_at' s 3 3 rfl]
      refine Sim.ok rfl S ⟨Grow.refl _, ?_⟩
      unfold bget; rw [j1, j2, j0]; exact V
/-! ### Storing a value -/
theorem look_cons (e : Bytes × α) (l : List (Bytes × α)) (x : Bytes) : look (e :: l) x = if e.1 = x then some e.2 else look l x := by
  unfold look; rw [List.find?_cons]; by_cases q : e.1 = x <;> simp [q]
theorem look_store (l : List (Bytes × α)) (k : Bytes) (a : α) (x : Bytes) : look (store l k a) x = if k = x then some a else look l x := by
  have key : ∀ l : List (Bytes × α), look (l.map fun e => if e.1 = k then (k, a) else e) x = if k = x then (if l.any (·.1 = k) then some a else none) else look l x := by
    intro l
    induction l with
    | nil => simp [look]
    | cons e l ih =>
      rw [List.map_cons, look_cons, look_cons, ih, List.any_cons]
      by_cases q : e.1 = k
      · rw [if_pos q, q]; by_cases q' : k = x <;> simp [q']
      · rw [if_neg q]; by_cases q' : k = x
        · subst q'; rw [show decide (e.1 = k) = false by simpa using q, Bool.false_or, if_neg q]; simp
        · simp [q']
  rw [store]
  by_cases q : l.any (·.1 = k)
  · rw [if_pos q, key l, if_pos q]
  · rw [if_neg q]; unfold look; rw [List.find?_append]
    by_cases q' : k = x
    · subst q'
      have : l.find? (fun e => decide (e.1 = k)) = none := by rw [List.find?_eq_none]; intro e he h; exact q (List.any_eq_true.2 ⟨e, he, h⟩)
      rw [this]; simp
    · simp [q']
theorem setV_cells {c s} (L : Laid c s) {i : UInt64} (hi : i.toNat < c.names.length) (k a b : UInt64) (j : Nat) : (Mem.mk (put3 s.v (i * 3 + 12) k a b) s.h s.o).at j =
    if j = 12 + 3 * i.toNat then k else if j = 12 + 3 * i.toNat + 1 then a else if j = 12 + 3 * i.toNat + 2 then b else s.at j := by
  have few := names_few L
  have c0 := name_cell hi few.1 0 (by decide)
  rw [show i * 3 + 12 + 0 = i * 3 + 12 by simp] at c0; simp only [UInt64.reduceToNat, Nat.add_zero] at c0
  obtain ⟨p1, p2, p3, p4⟩ := put3_eq s.v (i * 3 + 12) k a b (by omega) (by have := L.few; omega)
  rw [c0] at p1 p2 p3 p4
  unfold Mem.at
  by_cases q1 : j = 12 + 3 * i.toNat
  · rw [if_pos q1, q1]; exact p2
  by_cases q2 : j = 12 + 3 * i.toNat + 1
  · rw [if_neg q1, if_pos q2, q2]; exact p3
  by_cases q3 : j = 12 + 3 * i.toNat + 2
  · rw [if_neg q1, if_neg q2, if_pos q3, q3]; exact p4
  · rw [if_neg q1, if_neg q2, if_neg q3]; exact p1.2 j (by omega)
theorem IsV.kind {s k a b y} (V : IsV s k a b y) : k ≠ 0 ∧ k ≠ 5 := by
  cases y with
  | none => rw [show k = 1 from V]; decide
  | num => rw [V.1]; decide
  | str => rw [V.1]; decide
  | field => rw [V.1]; decide
/-- a variable has a new value: the arrays are the same -/
theorem Tab.setv {c s s' st i x y} (L : Laid c s) (T : Tab c s st) (g : Grow s s') (hx : c.names[i]? = some x) (n5 : s.at (12 + 3 * i) ≠ 5) (k : s'.at (12 + 3 * i) ≠ 0 ∧ s'.at (12 + 3 * i) ≠ 5)
    (h : ∀ j, j ≠ 12 + 3 * i → j ≠ 12 + 3 * i + 1 → j ≠ 12 + 3 * i + 2 → s'.at j = s.at j) (i0 : 0 < i) : Tab c s' { st with vars := store st.vars x y } := by
  have il := L.below hx; have fd := c.f_eq
  have look' : ∀ z, look (store st.vars x y) z = if x = z then some y else look st.vars z := fun z => look_store _ _ _ _
  refine ⟨fun j z j0 hz => ?_, fun j z j0 hz => ?_, fun j z j0 j12 hz => ?_, T.nf, by rw [h _ (by omega) (by omega) (by omega)]; exact T.start, by rw [h _ (by omega) (by omega) (by omega)]; exact T.deep, ?_⟩
  · show (look st.arrays z).isSome = _ ∧ (look (store st.vars x y) z).isSome = _
    rw [look']
    by_cases q : j = i
    · subst q; obtain rfl : x = z := Option.some.inj (hx.symm.trans hz)
      rw [(T.kinds j x j0 hx).1, if_pos rfl]; simp [k.1, k.2, n5]
    · rw [if_neg (show ¬ x = z from fun e => q (L.name_eq (e ▸ hz) hx)), h _ (by omega) (by omega) (by omega)]; exact T.kinds j z j0 hz
  · by_cases q : j = i
    · subst q; exact fun e => absurd e k.2
    · rw [h _ (by omega) (by omega) (by omega), h _ (by omega) (by omega) (by omega), h _ (by omega) (by omega) (by omega)]
      intro e; obtain ⟨a, b⟩ := T.arr j z j0 hz e; exact ⟨g.keep.str a (.inl (b.below L)), b.grow g⟩
  · show (look (store st.vars x y) z).isSome = true
    rw [look']; split; rfl; exact T.own j z j0 j12 hz
  · obtain ⟨E, t1, t2, t3⟩ := T.elems
    refine ⟨E, ⟨by rw [h _ (by omega) (by omega) (by omega)]; exact t1.count, fun j e he => (t1.elems j e he).keep L g fun k h1 h2 => h k (by omega) (by omega) (by omega), t1.uniq⟩, t2, t3⟩
/-- a variable, not NF, has a new value -/
theorem State.setv {c s st} (S : State c s st) {i : UInt64} {x k a b y} (hx : c.names[i.toNat]? = some x) (i0 : i ≠ 0) (V : IsV s k a b y) (n5 : s.at (12 + 3 * i.toNat) ≠ 5) :
    State c (Mem.mk (put3 s.v (i * 3 + 12) k a b) s.h s.o) { st with vars := store st.vars x y } ∧ Grow s (Mem.mk (put3 s.v (i * 3 + 12) k a b) s.h s.o) := by
  have L := S.laid
  have il := (L.name hx).1
  have A := setV_cells L il k a b
  generalize hs' : Mem.mk (put3 s.v (i * 3 + 12) k a b) s.h s.o = s' at A ⊢
  have hh : s'.h = s.h := by subst hs'; rfl
  have low : ∀ j, j < 12 → s'.at j = s.at j := fun j hj => by rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have p' : s'.p = s.p := by unfold Mem.p; rw [low 0 (by decide)]
  have g : Grow s s' := ⟨by rw [hh]; exact Keep.refl _ _ _, ⟨low 1 (by decide), low 7 (by decide), low 8 (by decide)⟩, by rw [p']; exact Nat.le_refl _⟩
  have vl : s'.v.length = s.v.length := by subst hs'; unfold put3 bset; simp
  have i1 : 0 < i.toNat := by have : i.toNat ≠ 0 := fun e => i0 (UInt64.toNat_inj.1 e); omega
  refine ⟨⟨⟨by rw [hh]; exact L.hsize, by
    subst hs'; have few := names_few L
    have c0 := name_cell il few.1 0 (by decide); have c1 := name_cell il few.1 1 (by decide); have c2 := name_cell il few.1 2 (by decide)
    rw [show i * 3 + 12 + 0 = i * 3 + 12 by simp] at c0; simp only [UInt64.reduceToNat] at c0 c1 c2
    unfold put3; in_front L.cached, by rw [vl]; exact L.few, L.named, by rw [low 7 (by decide)]; exact L.low, by rw [low 8 (by decide)]; exact L.mid, by rw [g.lo, p', low 1 (by decide), low 8 (by decide)]; exact L.half,
    by rw [low 10 (by decide)]; exact L.flags, by rw [hh]; exact L.consts, by rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact L.zero⟩, fun j z j0 hz => ?_, S.arrays.setv L g hx n5 (by rw [A, if_pos rfl]; exact V.kind) (fun j h1 h2 h3 => by rw [A, if_neg h1, if_neg h2, if_neg h3]) i1, by rw [low 2 (by decide), low 3 (by decide), p', g.lo]; exact S.count, fun j z hz => ?_, ?_, by subst hs'; exact S.out, by rw [low 6 (by decide)]; exact S.status, fun j hj => ?_⟩, g⟩
  · have vv : ({ st with vars := store st.vars x y } : Awk).val z = if x = z then y else st.val z := by unfold Awk.val; rw [look_store]; split <;> rfl
    rw [vv]
    by_cases q : x = z
    · subst q; have : j = i.toNat := L.name_eq hz hx
      subst this
      rw [if_pos rfl]; right
      rw [A, A, A, if_pos rfl, if_neg (by omega), if_pos rfl, if_neg (by omega), if_neg (by omega), if_pos rfl]; exact V.grow L g
    · have : j ≠ i.toNat := fun e => q (by rw [e] at hz; exact Option.some.inj (hx.symm.trans hz))
      rw [if_neg q, A, A, A, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact (S.vars j z j0 hz).imp id fun V => V.grow L g
  · rw [hh, low 3 (by decide)]; exact (S.fields j z hz).grow L g
  · obtain ⟨w, h1, h2, h3⟩ := S.line; rw [hh, low 4 (by decide), low 5 (by decide), low 11 (by decide)]; exact ⟨w, h1, h2, h3.grow g⟩
  · rw [A, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact S.open' j hj
