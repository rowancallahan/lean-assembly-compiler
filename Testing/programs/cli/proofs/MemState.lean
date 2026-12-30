-- uses: RuleRead
/-! ## The interpreter: which memory is which state
The heap h: the constants, then two halves; one of them is in use, its texts end where the free room begins. -/
/-- an element of the table: the array, 3 + the number of its name, or 2^32 + d for the d-th loop around this place; key and value -/
structure Elt where
  own : Nat
  key : Bytes
  val : Val
/-- what the program was read into: the heap with the constants (only them), the names, the tree and how many rules there are -/
structure Ctx where
  c : Buf
  names : List Bytes
  t : Buf
  r : Nat
  /-- the keys that the loops `for (k in a)` around this place still have to come to -/
  hid : List Elt := []
  /-- how many such loops there are around this place -/
  dep : Nat := 0
/-- the cell k of v -/
def Mem.at (s : Mem) (k : Nat) : UInt64 := s.v.getD k 0
/-- where the free room begins -/
def Mem.p (s : Mem) : Nat := (s.at 0).toNat
/-- where the half in use begins -/
def Mem.lo (s : Mem) : Nat := if s.at 1 = s.at 8 then (s.at 7).toNat else (s.at 8).toNat
/-- the cells a .. b - 1 are constants or in the half in use -/
def Live (s : Mem) (a b : UInt64) : Prop := b.toNat ≤ (s.at 7).toNat ∨ s.lo ≤ a.toNat ∧ b.toNat ≤ s.p
/-- the three numbers k a b are the value -/
def IsV (s : Mem) (k a b : UInt64) : Val → Prop
  | .none => k = 1
  | .num n => k = 2 ∧ IsNum a n
  | .str w => k = 3 ∧ Str s.h a b w ∧ Live s a b
  | .field w => k = 4 ∧ Str s.h a b w ∧ Live s a b
/-- the line is the text w; k is its kind -/
def LineIs (k : UInt64) (w : Bytes) : Val → Prop
  | .none => k = 1 ∧ w = []
  | .num _ => False
  | .str u => k = 3 ∧ u = w
  | .field u => k = 4 ∧ u = w
theorem LineIs.text {k w x} (h : LineIs k w x) : x.text = w := by
  cases x with
  | none => exact h.2.symm
  | num => exact h.elim
  | str => exact h.2
  | field => exact h.2
theorem LineIs.isV {s k a b w x} (h : LineIs k w x) (h1 : Str s.h a b w) (h2 : Live s a b) : IsV s k a b x := by
  cases x with
  | none => exact h.1
  | num => exact h.elim
  | str => obtain ⟨h, rfl⟩ := h; exact ⟨h, h1, h2⟩
  | field => obtain ⟨h, rfl⟩ := h; exact ⟨h, h1, h2⟩
/-- the value of a variable, `Val.none` if it has none -/
def Awk.val (st : Awk) (x : Bytes) : Val := (look st.vars x).getD .none
/-- the names and constants of the tree that is run -/
structure Laid (c : Ctx) (s : Mem) : Prop where
  hsize : s.h.length = 2000000
  cached : Cached (12 + 3 * c.names.length + (c.r + 300001)) s.v
  few : s.v.length < 2 ^ 22
  named : (∃ own, c.names = ownVars ++ own) ∧ c.names.Nodup
  low : (s.at 7).toNat = c.c.length ∧ 0 < c.c.length
  mid : c.c.length ≤ (s.at 8).toNat ∧ (s.at 8).toNat ≤ 2000000
  half : s.lo ≤ s.p ∧ s.p ≤ (s.at 1).toNat ∧ (s.at 1 = s.at 8 ∨ (s.at 1).toNat = 2000000)
  flags : (s.at 10).toNat = 12 + 3 * c.names.length
  consts : ∀ i, i < c.c.length → s.h.getD i 0 = c.c.getD i 0
  zero : s.at 12 = 0 ∨ s.at 12 = 1
/-- the new cells are in front of the patterns -/
macro "in_front" h:term : tactic => `(tactic| (repeat' (first | exact $h | refine Cached.set ?_ _ _ ?_ | omega | (simp only [UInt64.reduceToNat]; omega))))
theorem Laid.vsize {c s} (l : Laid c s) : 12 + 3 * c.names.length + (c.r + 300001) < s.v.length := l.cached.size
/-! The table of the elements (lib/AwkTable.lean) -/
def hashOf (l : Bytes) : UInt64 := l.foldl (fun a c => (a * 31 + c.toUInt64) &&& 1073741823) 0
def tagIs (own : Nat) (key : Bytes) : UInt64 := own.toUInt64 + hashOf key * 8589934592
/-- the six cells from b on are the element -/
structure ElemIs (s : Mem) (b : Nat) (e : Elt) : Prop where
  own : 3 ≤ e.own ∧ e.own < 2 ^ 33
  tag : s.at b = tagIs e.own e.key
  key : Str s.h (s.at (b + 1)) (s.at (b + 2)) e.key ∧ Live s (s.at (b + 1)) (s.at (b + 2))
  val : IsV s (s.at (b + 3)) (s.at (b + 4)) (s.at (b + 5)) e.val
/-- the elements of the name i, as the specification has them -/
def rel (T : List Elt) (i : Nat) : List (Bytes × Val) := (T.filter (·.own = i + 3)).map fun e => (e.key, e.val)
/-- the table is T; f is its first cell -/
structure Table (s : Mem) (f : Nat) (T : List Elt) : Prop where
  count : (s.at 13).toNat = T.length ∧ T.length ≤ 50000
  elems : ∀ j e, T[j]? = some e → ElemIs s (f + 6 * j) e
  /-- a key comes only once in an array -/
  uniq : ((T.filter (·.own < 2 ^ 32)).map fun e => (e.own, e.key)).Nodup
/-- where the table begins -/
@[irreducible] def Ctx.f (c : Ctx) : Nat := 12 + 3 * c.names.length + (c.r + 1)
theorem Ctx.f_eq (c : Ctx) : c.f = 12 + 3 * c.names.length + (c.r + 1) := by unfold Ctx.f; rfl
/-- the arrays: which names are arrays, and their elements -/
structure Tab (c : Ctx) (s : Mem) (st : Awk) : Prop where
  kinds : ∀ i x, 0 < i → c.names[i]? = some x → (look st.arrays x).isSome = decide (s.at (12 + 3 * i) = 5) ∧ (look st.vars x).isSome = decide (s.at (12 + 3 * i) ≠ 0 ∧ s.at (12 + 3 * i) ≠ 5)
  arr : ∀ i x, 0 < i → c.names[i]? = some x → s.at (12 + 3 * i) = 5 → Str s.h (s.at (12 + 3 * i + 1)) (s.at (12 + 3 * i + 2)) [] ∧ Live s (s.at (12 + 3 * i + 1)) (s.at (12 + 3 * i + 2))
  own : ∀ i x, 0 < i → i < 12 → c.names[i]? = some x → (look st.vars x).isSome = true
  nf : look st.arrays (txt "NF") = none
  start : (s.at 14).toNat = c.f
  deep : (s.at (c.f - 1)).toNat = c.dep ∧ c.dep < 50000 ∧ ∀ e ∈ c.hid, e.own ≤ 2 ^ 32 + c.dep
  elems : ∃ T, Table s c.f T ∧ (∀ i x, 0 < i → c.names[i]? = some x → (look st.arrays x).getD [] = rel T i) ∧ T.filter (2 ^ 32 ≤ ·.own) = c.hid
structure State (c : Ctx) (s : Mem) (st : Awk) : Prop where
  laid : Laid c s
  vars : ∀ i x, 0 < i → c.names[i]? = some x → ((s.at (12 + 3 * i) = 0 ∨ s.at (12 + 3 * i) = 5) ∧ st.val x = .none) ∨ IsV s (s.at (12 + 3 * i)) (s.at (12 + 3 * i + 1)) (s.at (12 + 3 * i + 2)) (st.val x)
  arrays : Tab c s st
  count : (s.at 2).toNat = st.fields.length ∧ (s.at 3).toNat + 3 * st.fields.length ≤ s.p ∧ (st.fields = [] ∨ s.lo ≤ (s.at 3).toNat)
  fields : ∀ (i : Nat) x, st.fields[i]? = some x → IsV s (s.h.getD ((s.at 3).toNat + 3 * i) 0) (s.h.getD ((s.at 3).toNat + 3 * i + 1) 0) (s.h.getD ((s.at 3).toNat + 3 * i + 2) 0) x
  line : ∃ w, LineIs (s.at 11) w st.line ∧ Str s.h (s.at 4) (s.at 5) w ∧ Live s (s.at 4) (s.at 5)
  out : s.o = st.out
  status : (s.at 6).toNat = st.status ∧ st.status < 256
  open' : ∀ k, k < c.r → s.at (12 + 3 * c.names.length + k) = if st.open'.contains k then 1 else 0
/-- from s to s' only free room was used -/
structure Grow (s s' : Mem) : Prop where
  keep : Keep s.h s'.h s.p 2000000
  same : s'.at 1 = s.at 1 ∧ s'.at 7 = s.at 7 ∧ s'.at 8 = s.at 8
  up : s.p ≤ s'.p
theorem Grow.refl (s : Mem) : Grow s s := ⟨Keep.refl _ _ _, ⟨rfl, rfl, rfl⟩, Nat.le_refl _⟩
theorem Grow.trans {s s' s'' : Mem} (g : Grow s s') (g' : Grow s' s'') : Grow s s'' :=
  ⟨(g.keep.trans g'.keep).wide _ _ (by have := g.up; omega) (by omega), ⟨g'.same.1.trans g.same.1, g'.same.2.1.trans g.same.2.1, g'.same.2.2.trans g.same.2.2⟩, Nat.le_trans g.up g'.up⟩
theorem Grow.lo {s s' : Mem} (g : Grow s s') : s'.lo = s.lo := by unfold Mem.lo; rw [g.same.1, g.same.2.1, g.same.2.2]
theorem Live.grow {s s' : Mem} {a b} (g : Grow s s') (l : Live s a b) : Live s' a b := by
  unfold Live at *; rw [g.lo, g.same.2.1]; have := g.up; omega
theorem Laid.low_le {c s} (l : Laid c s) : (s.at 7).toNat ≤ s.lo := by unfold Mem.lo; split; exact Nat.le_refl _; rw [l.low.1]; exact l.mid.1
theorem Laid.top {c s} (l : Laid c s) : (s.at 1).toNat ≤ 2000000 := by rcases l.half.2.2 with h | h; rw [h]; exact l.mid.2; omega
theorem Laid.p_le {c s} (l : Laid c s) : s.p ≤ 2000000 := Nat.le_trans l.half.2.1 l.top
theorem Live.below {c s a b} (l : Laid c s) (h : Live s a b) : b.toNat ≤ s.p := by have := l.low_le; have := l.half.1; unfold Live at h; omega
theorem IsV.grow {c s s' k a b x} (l : Laid c s) (g : Grow s s') (h : IsV s k a b x) : IsV s' k a b x := by
  cases x with
  | none => exact h
  | num => exact h
  | str => exact ⟨h.1, g.keep.str h.2.1 (.inl (h.2.2.below l)), h.2.2.grow g⟩
  | field => exact ⟨h.1, g.keep.str h.2.1 (.inl (h.2.2.below l)), h.2.2.grow g⟩
/-- constants stay where they are -/
theorem Laid.str {c s a b w} (l : Laid c s) (h : Str c.c a b w) : Str s.h a b w ∧ Live s a b := by
  refine ⟨⟨h.1, by have := h.2.1; have := l.low_le; have := l.half.1; have := l.p_le; have := l.low.1; have := l.hsize; omega, fun k hk => ?_⟩, .inl (by rw [l.low.1]; exact h.2.1)⟩
  rw [l.consts _ (by have := h.1; have := h.2.1; omega)]; exact h.2.2 k hk
/-! ### Cells -/
theorem bget_at' (s : Mem) (i : UInt64) (k : Nat) (h : i.toNat = k) : bget s.v i = s.at k := by rw [← h]; rfl
theorem at_set (v h : Buf) (o : Bytes) (i c : UInt64) (k : Nat) (hi : i.toNat < v.length) : (Mem.mk (bset v i c) h o).at k = if i.toNat = k then c else (Mem.mk v h o).at k := by
  unfold Mem.at bset; simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases q : i.toNat = k
  · subst q; simp [hi]
  · simp [q]
theorem Laid.below {c s} (l : Laid c s) {i x} (h : c.names[i]? = some x) : i < c.names.length := (List.getElem?_eq_some_iff.1 h).1
theorem ElemIs.keep {c s s' b e} (l : Laid c s) (g : Grow s s') (h : ∀ k, b ≤ k → k < b + 6 → s'.at k = s.at k) (E : ElemIs s b e) : ElemIs s' b e := by
  refine ⟨E.own, by rw [h _ (by omega) (by omega)]; exact E.tag, ?_, ?_⟩
  · rw [h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact ⟨g.keep.str E.key.1 (.inl (E.key.2.below l)), E.key.2.grow g⟩
  · rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]; exact E.val.grow l g
theorem Table.keep {c s s' f T} (l : Laid c s) (g : Grow s s') (h : ∀ k, 12 ≤ k → k < f + 300000 → s'.at k = s.at k) (hf : 13 ≤ f) (t : Table s f T) : Table s' f T := by
  refine ⟨by rw [h _ (by omega) (by omega)]; exact t.count, fun j e hj => (t.elems j e hj).keep l g fun k h1 h2 => h k (by omega) ?_, t.uniq⟩
  have := (List.getElem?_eq_some_iff.1 hj).1; have := t.count.2; omega
/-- only the cells below 12 and the heap change -/
theorem Tab.keep {c s s' st st'} (l : Laid c s) (T : Tab c s st) (g : Grow s s') (h : ∀ k, 12 ≤ k → k < 12 + 3 * c.names.length + (c.r + 300001) → s'.at k = s.at k) (ha : st'.arrays = st.arrays := by rfl) (hv : st'.vars = st.vars := by rfl) : Tab c s' st' := by
  have fd := c.f_eq
  have n1 : 12 ≤ c.names.length := by obtain ⟨own, e⟩ := l.named.1; rw [e, List.length_append]; have : ownVars.length = 12 := by decide
                                      omega
  refine ⟨fun i x i0 hx => ?_, fun i x i0 hx => ?_, fun i x i0 i12 hx => ?_, by rw [ha]; exact T.nf, by rw [h _ (by omega) (by omega)]; exact T.start, by rw [h _ (by omega) (by omega)]; exact T.deep, ?_⟩
  · have := l.below hx; rw [ha, hv, h _ (by omega) (by omega)]; exact T.kinds i x i0 hx
  · have := l.below hx; rw [h _ (by omega) (by omega), h _ (by omega) (by omega), h _ (by omega) (by omega)]
    intro z; obtain ⟨a, b⟩ := T.arr i x i0 hx z; exact ⟨g.keep.str a (.inl (b.below l)), b.grow g⟩
  · rw [hv]; exact T.own i x i0 i12 hx
  · obtain ⟨E, t1, t2, t3⟩ := T.elems
    have h' : ∀ k, 12 ≤ k → k < c.f + 300000 → s'.at k = s.at k := by intro k h1 h2; rw [fd, Nat.add_assoc, Nat.add_assoc c.r 1 300000] at h2; exact h k h1 h2
    exact ⟨E, t1.keep l g h' (by omega), fun i x i0 hx => by rw [ha]; exact t2 i x i0 hx, t3⟩
/-- more of the free room is used: the state is the same -/
theorem State.more {c s st} (S : State c s st) {h' : Buf} {t : UInt64} (k : Keep s.h h' s.p 2000000) (h1 : s.p ≤ t.toNat) (h2 : t.toNat ≤ (s.at 1).toNat) :
    State c (heapTo s.v h' s.o t) st ∧ Grow s (heapTo s.v h' s.o t) := by
  have vl : 12 ≤ s.v.length := by have := S.laid.vsize; omega
  have a : ∀ k, (heapTo s.v h' s.o t).at k = if 0 = k then t else s.at k := fun k => by rw [heapTo, at_set _ _ _ _ _ _ (by simp only [UInt64.reduceToNat]; omega)]; rfl
  have g : Grow s (heapTo s.v h' s.o t) := ⟨k, ⟨by rw [a]; rfl, by rw [a]; rfl, by rw [a]; rfl⟩, by unfold Mem.p at *; rw [a]; exact h1⟩
  have p' : (heapTo s.v h' s.o t).p = t.toNat := by unfold Mem.p; rw [a]; rfl
  have L := S.laid
  have lw := L.low_le; have lh := L.half.1
  refine ⟨⟨⟨by rw [← L.hsize]; exact k.1, L.cached.set _ _ (by simp only [UInt64.reduceToNat]; omega), by rw [heapTo, bset_len]; exact L.few, L.named, by rw [a]; exact L.low, by rw [a]; exact L.mid, ?_, by rw [a]; exact L.flags, fun i hi => ?_, by rw [a]; exact L.zero⟩, fun i x h0 hx => ?_, S.arrays.keep L g fun k hk _ => by rw [a, if_neg (by omega)], ?_, fun i x hx => ?_, ?_, S.out, by rw [a]; exact S.status, fun j hj => ?_⟩, g⟩
  · rw [g.lo, p', a, a]; exact ⟨by omega, h2, L.half.2.2⟩
  · rw [← L.consts i hi]; exact k.2 i (.inl (by have := L.low.1; omega))
  · rw [a, a, a, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact (S.vars i x h0 hx).imp id fun h => h.grow L g
  · rw [a, a, g.lo, p']; have := S.count; exact ⟨this.1, by have := this.2.1; show (s.at 3).toNat + _ ≤ _; omega, this.2.2⟩
  · have hc := S.count.2.1
    have hi : i < st.fields.length := (List.getElem?_eq_some_iff.1 hx).1
    rw [a, if_neg (by omega)]
    have e : ∀ j, j < s.p → (heapTo s.v h' s.o t).h.getD j 0 = s.h.getD j 0 := fun j hj => k.2 j (.inl hj)
    rw [e _ (by omega), e _ (by omega), e _ (by omega)]
    exact (S.fields i x hx).grow L g
  · obtain ⟨w, h1, h2, h3⟩ := S.line
    rw [a, a, a, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact ⟨w, h1, k.str h2 (.inl (h3.below L)), h3.grow g⟩
  · rw [a, if_neg (by omega)]; exact S.open' j hj
/-! ### What an answer of the program says -/
/-- the reason of the program is the reason of the specification -/
def Why (r : Ans) : Reason → Prop
  | .program => r.e = 1
  | .notWhole w => r.e = 2 ∧ Str r.s.h r.a r.b w ∧ r.s.h.length < 2 ^ 32
  | .large w => r.e = 3 ∧ Str r.s.h r.a r.b w ∧ r.s.h.length < 2 ^ 32
  | .zero => r.e = 4
  | .field => r.e = 5
  | .pattern => r.e = 7
  | .steps => r.e = 8
  | .format => r.e = 9
/-- The answer r is what `m` does from the state st on: the same reason, or the same state and a result with the property R. Or it says 20, not there yet, or 21, no room -/
def Sim (c : Ctx) (r : Ans) (m : Except Reason (α × Awk)) (R : Mem → UInt64 → UInt64 → UInt64 → α → Prop) : Prop :=
  r.e = 20 ∨ r.e = 21 ∨ match m with
  | .error q => Why r q
  | .ok (x, st) => r.e = 0 ∧ State c r.s st ∧ R r.s r.k r.a r.b x
/-- the state is grown and the value is there -/
def Gives (s : Mem) (s' : Mem) (k a b : UInt64) (x : Val) : Prop := Grow s s' ∧ IsV s' k a b x
def GivesN (s : Mem) (s' : Mem) (k a b : UInt64) (n : Int) : Prop := Grow s s' ∧ k = 2 ∧ IsNum a n
def GivesT (s : Mem) (s' : Mem) (k a b : UInt64) (w : Bytes) : Prop := Grow s s' ∧ k = 3 ∧ Str s'.h a b w ∧ Live s' a b
theorem Sim.wrong {c s e R q} {m : Except Reason (α × Awk)} (h : m = .error q) (w : Why (bad s e) q) : Sim c (bad s e) m R := by subst h; exact .inr (.inr w)
theorem Sim.full {c s R} (m : Except Reason (α × Awk)) : Sim c (bad s 21) m R := .inr (.inl rfl)
theorem Sim.ok {c s st k a b R x} {m : Except Reason (α × Awk)} (h : m = .ok (x, st)) (S : State c s st) (p : R s k a b x) : Sim c (ok3 s k a b) m R := by subst h; exact .inr (.inr ⟨rfl, S, p⟩)
/-- first r, then F -/
theorem Sim.step {c r R R'} {m : Except Reason (α × Awk)} {f : α × Awk → Except Reason (β × Awk)} {F : Ans} (p : Sim c r m R)
    (q : ∀ x st, m = .ok (x, st) → r.e = 0 → State c r.s st → R r.s r.k r.a r.b x → Sim c F (f (x, st)) R') : Sim c (if r.e != 0 then r else F) (m.bind f) R' := by
  rcases p with h | h | h
  · rw [if_pos (by rw [h]; decide)]; exact .inl h
  · rw [if_pos (by rw [h]; decide)]; exact .inr (.inl h)
  · cases m with
    | error e =>
      have : r.e ≠ 0 := by cases e <;> simp only [Why] at h <;> first | (rw [h]; decide) | (rw [h.1]; decide) | exact h.elim
      rw [if_pos (by simpa using this)]; exact .inr (.inr h)
    | ok y => obtain ⟨x, st⟩ := y; rw [if_neg (by rw [h.1]; decide)]; exact q x st rfl h.1 h.2.1 h.2.2
theorem Sim.mono {c r R R'} {m : Except Reason (α × Awk)} (p : Sim c r m R) (q : ∀ x, R r.s r.k r.a r.b x → R' r.s r.k r.a r.b x) : Sim c r m R' := by
  rcases p with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ?_); cases m with
    | error e => exact h
    | ok y => exact ⟨h.1, h.2.1, q _ h.2.2⟩
