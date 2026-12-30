-- uses: MemLine
/-! ### Patterns while the program runs -/
def Ctx.n (c : Ctx) : Nat := 12 + 3 * c.names.length + (c.r + 300001)
theorem Str.text {h : Buf} {i e : UInt64} {l : Bytes} (s : Str h i e l) (hh : h.length < 2 ^ 32) : Text h i e l := by
  have sl := s.le
  refine ⟨by omega, h.take i.toNat, h.drop e.toNat, ?_, by simp; omega, by simp; omega⟩
  apply List.ext_getElem?; intro k
  rw [List.getElem?_append]
  split
  · rename_i q; rw [List.length_take] at q; rw [List.getElem?_take, if_pos (by omega)]
  · rename_i q; simp at q
    rw [show (List.take i.toNat h).length = i.toNat by simp; omega, List.getElem?_append]
    split
    · rename_i q2; rw [List.length_map] at q2
      have := s.2.2 _ q2
      rw [List.getD_eq_getElem?_getD, show i.toNat + (k - i.toNat) = k by omega, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_map, List.getElem?_eq_getElem q2, Option.map_some, this]
    · rename_i q2; rw [List.length_map] at q2 ⊢; rw [List.getElem?_drop]; congr 1; omega
/-- cells in front of the patterns are new -/
theorem Cached.keep {n v v' a b} (C : Cached n v) (k : Keep v v' a b) (h : b ≤ n) : Cached n v' := by
  obtain ⟨w, r, rfl, rfl, e⟩ := C
  refine ⟨v'.take w.length, r, ?_, by rw [List.length_take, k.1]; simp, e⟩
  have kl := k.1
  simp only [List.length_append, List.length_cons] at kl
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  rw [List.getElem_append]
  split
  · rw [List.getElem_take]
  · rename_i q
    have q : w.length ≤ j := by simp at q; omega
    have := k.2 j (.inr (by omega))
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem (by simp; omega), Option.getD_some, Option.getD_some, List.getElem_append_right q] at this
    rw [this]; congr 1; simp; omega
/-- v' is v with other marks in the patterns or with more patterns -/
structure Same' (n : Nat) (v v' : Buf) : Prop where
  cached : Cached n v'
  small : v'.length < 2 ^ 22
  cells : ∀ j, j < n → v'.getD j 0 = v.getD j 0
theorem Same'.trans {n v v' v''} (a : Same' n v v') (b : Same' n v' v'') : Same' n v v'' := ⟨b.cached, b.small, fun j h => (b.cells j h).trans (a.cells j h)⟩
/-- what `first` finds with a pattern of the cache -/
theorem Slot.find {n v z s p} (S : Slot n v z s p) (vl : v.length < 2 ^ 22) {h : Buf} {i j e : UInt64} {w : Bytes} (st : Str h i e w) (hh : h.length < 2 ^ 32) (a : Nat) (hj : j.toNat = i.toNat + a) (ha : a ≤ w.length) :
    (Same' n v (first h z i j e v).b ∧ Slot n (first h z i j e v).b z s p) ∧
      match firstMatch p w a with
      | none => (first h z i j e v).k = 0
      | some (x, y) => (first h z i j e v).k ≠ 0 ∧ (e + 1 - (first h z i j e v).k).toNat = i.toNat + x ∧ (first h z i j e v).t.toNat = i.toNat + y ∧ a ≤ x ∧ x ≤ y ∧ y ≤ w.length := by
  obtain ⟨pre, lg, post, h1, h2, h3, ⟨f1, f2, t, f3, f4⟩, h5⟩ := S
  have sl := st.le
  have hb : Held t pre post z v := ⟨⟨lg, f3, h1, h2, f2⟩, by omega⟩
  obtain ⟨⟨t', b1, b2⟩, b3⟩ := first_eq f4 hb (st.text hh) a hj ha (by omega)
  refine ⟨?_, b3⟩
  generalize first h z i j e v = g at b1
  obtain ⟨⟨lg', c1, c2, c3, c4⟩, _⟩ := b1
  have ll : lg'.length = lg.length := by omega
  have fo : IsFor s p lg' := ⟨f1, c4, t', c1, b2⟩
  rw [c2]
  refine ⟨⟨h5 lg' fo ll, ?_, fun j hj => ?_⟩, pre, lg', post, rfl, c3, h3, fo, fun lg'' x y => h5 lg'' x (y.trans ll)⟩
  · rw [h1] at vl; simp only [List.length_append] at vl ⊢; omega
  · rw [h1, getD_append, if_pos (by omega), getD_append, if_pos (by omega)]
/-- the state is the same with another cache, and with more in the free room -/
theorem State.cache {c s st} (S : State c s st) {v' h' : Buf} (k : Keep s.h h' s.p 2000000) (V : Same' c.n s.v v') : State c (Mem.mk v' h' s.o) st ∧ Grow s (Mem.mk v' h' s.o) := by
  have L := S.laid
  have nm := names_few L
  have nn : c.n = 12 + 3 * c.names.length + (c.r + 300001) := rfl
  generalize hs' : Mem.mk v' h' s.o = s'
  have a : ∀ k, k < c.n → s'.at k = s.at k := fun k h => by subst hs'; exact V.cells k h
  have g : Grow s s' := ⟨by subst hs'; exact k, ⟨a _ (by omega), a _ (by omega), a _ (by omega)⟩, by unfold Mem.p; rw [a _ (by omega)]; exact Nat.le_refl _⟩
  have p' : s'.p = s.p := by unfold Mem.p; rw [a _ (by omega)]
  have lw := L.low_le; have lh := L.half.1
  have hh : s'.h = h' := by subst hs'; rfl
  have n0 : 0 < c.names.length := by obtain ⟨own, h⟩ := L.named.1; rw [h]; simp [ownVars]
  refine ⟨⟨⟨by rw [hh, ← L.hsize]; exact k.1, by subst hs'; exact V.cached, by subst hs'; exact V.small, L.named, by rw [a _ (by omega)]; exact L.low, by rw [a _ (by omega)]; exact L.mid, ?_, by rw [a _ (by omega)]; exact L.flags, fun i hi => ?_, by rw [a _ (by omega)]; exact L.zero⟩, fun i x h0 hx => ?_, S.arrays.keep L g (fun k _ h => a k h), ?_, fun i x hx => ?_, ?_, by subst hs'; exact S.out, by rw [a _ (by omega)]; exact S.status, fun j hj => ?_⟩, g⟩
  · rw [g.lo, p', a _ (by omega), a _ (by omega)]; exact L.half
  · rw [← L.consts i hi, hh]; exact k.2 i (.inl (by have := L.low.1; omega))
  · have hi := (List.getElem?_eq_some_iff.1 hx).1
    rw [a _ (by omega), a _ (by omega), a _ (by omega)]
    exact (S.vars i x h0 hx).imp id fun h => h.grow L g
  · rw [a _ (by omega), a _ (by omega), g.lo, p']; exact S.count
  · have hc := S.count.2.1
    have hi : i < st.fields.length := (List.getElem?_eq_some_iff.1 hx).1
    have e : ∀ j, j < s.p → s'.h.getD j 0 = s.h.getD j 0 := fun j hj => by rw [hh]; exact k.2 j (.inl hj)
    rw [a _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)]
    exact (S.fields i x hx).grow L g
  · obtain ⟨w, h1, h2, h3⟩ := S.line
    rw [hh, a _ (by omega), a _ (by omega), a _ (by omega)]; exact ⟨w, h1, k.str h2 (.inl (h3.below L)), h3.grow g⟩
  · rw [a _ (by omega)]; exact S.open' j hj
theorem State.same {c s st} (S : State c s st) : Same' c.n s.v s.v := ⟨S.laid.cached, S.laid.few, fun _ _ => rfl⟩
/-- the text d .. e - 1 is read as a pattern -/
theorem patR_eq {c s st d e w} (S : State c s st) (t1 : Str s.h d e w) (l1 : Live s d e) : (patR s d e).e = 21 ∨ (patR s d e).e = 7 ∧ awkPattern w = none ∨
    (patR s d e).e = 0 ∧ ∃ p, awkPattern w = some p ∧ State c (patR s d e).s st ∧ Grow s (patR s d e).s ∧ Slot c.n (patR s d e).s.v (patR s d e).a w p := by
  have L := S.laid
  have be := l1.below L; have lo := L.low; have lw := L.low_le; have lh := L.half; have tp := L.top; have hs := L.hsize
  have pp : s.p = (s.at 0).toNat := rfl
  have C := compile_eq (t := s.at 0) (m := s.at 1) (n := c.n) t1 (by omega) (by omega) (by omega) (by omega) hs L.cached L.few
  rw [patR, bget_at' s 0 0 rfl, bget_at' s 1 1 rfl]; dsimp only
  generalize compile d e (s.at 0) (s.at 1) s.h s.v = r at C ⊢
  rcases C.small with q | q | q
  · right; left; rw [q]; exact ⟨rfl, C.refused q⟩
  · right; right; rw [q]; refine ⟨rfl, ?_⟩
    obtain ⟨p, h1, h2⟩ := C.fine q
    have q0 : r.ok ≠ 0 := by rw [q]; decide
    obtain ⟨u, hu⟩ := (C.cached q0).2
    obtain ⟨S1, g1⟩ := S.cache (h' := r.h) (C.keep.wide _ _ (Nat.le_refl _) tp) ⟨(C.cached q0).1, C.size q0, fun j hj => by rw [← hu, getD_append, if_pos (by have := L.vsize; unfold Ctx.n at hj; omega)]⟩
    exact ⟨p, h1, S1, g1, h2⟩
  · left; rw [q]; rfl
