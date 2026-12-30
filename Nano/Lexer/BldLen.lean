/- Nano/Lexer/BldLen: how long the words of the building stage can get (`BldSpec.go`). -/
import Nano.Lexer.BldSpec
import Nano.Lexer.LstLen
namespace BldSpec
open DsSpec FunSpec CtrSpec LstSpec

theorem upg {k : UInt64} {f : Nat} {ts : W} {d : Nat} {w r : W} (h : upto k f ts d = some (w, r)) : ts.length = w.length + r.length := up_len h
theorem tail_lt {r : W} {x : UInt64} (h : r.head? = some x) : r.length = r.tail.length + 1 := by cases r with | nil => cases h | cons a l => simp

theorem close_lt : ∀ (f : Nat) (ts r : W) (d : Nat), PrjSpec.close f ts d = some r → r.length < ts.length
  | 0, _, _, _, h => by simp [PrjSpec.close] at h
  | f + 1, ts, r, d, h => by
    simp only [PrjSpec.close] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, e2⟩ := sp e
    dsimp only at h
    split at h
    · have := close_lt _ _ _ _ h; omega
    split at h
    · split at h
      · cases h; omega
      · have := close_lt _ _ _ _ h; omega
    · have := close_lt _ _ _ _ h; omega

theorem simple_len {ts w r : W} (h : simple ts = some (w, r)) : w.length + r.length ≤ ts.length + 1 ∧ r.length + 1 ≤ ts.length := by
  unfold simple at h
  obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨l1, l2⟩ := sp e
  dsimp only at h
  split at h
  · cases h; omega
  split at h
  · rename_i u hu
    cases h
    unfold toU8 at hu; dsimp only at hu; split at hu
    · cases hu; simp; omega
    · cases hu
  split at h
  · obtain ⟨r2, hc, h⟩ := Option.map_eq_some_iff.1 h
    cases h
    have := close_lt _ _ _ _ hc
    simp only [BldSpec.sl, List.length_take, List.length_drop]; omega
  · cases h

theorem elems_len : ∀ (f : Nat) (ts w r : W), elems f ts = some (w, r) → w.length + 2 * r.length ≤ 2 * ts.length ∧ r.length + 1 ≤ ts.length
  | 0, _, _, _, h => by simp [elems] at h
  | f + 1, ts, w, r, h => by
    simp only [elems] at h
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l1, l2⟩ := simple_len e
    dsimp only at h
    split at h
    · rename_i q; have := tail_lt q; cases h; rw [List.length_append]; simp only [List.length_cons, List.length_nil]; omega
    split at h
    · rename_i q; have := tail_lt q
      obtain ⟨⟨w', r'⟩, h', h⟩ := Option.map_eq_some_iff.1 h
      cases h
      obtain ⟨i1, i2⟩ := elems_len f _ _ _ h'
      rw [List.length_append, List.length_append]; simp only [List.length_cons, List.length_nil]; omega
    · cases h

theorem puts_len : ∀ (f : Nat) (ts : W) (d : Nat), (puts f ts d).length ≤ 2 * f
  | 0, _, _ => by simp [puts]
  | f + 1, ts, d => by
    simp only [puts]
    split
    · simp
    · split
      · simp
      · have := fun r d => puts_len f r d
        rw [List.length_append]
        refine Nat.le_trans (Nat.add_le_add (show _ ≤ 2 by split <;> simp) (this _ _)) (by omega)

theorem iteS {c : Prop} {_ : Decidable c} {a b : Option (W × W)} {x : W × W} (h : (if c then a else b) = some x) : (c ∧ a = some x) ∨ (¬ c ∧ b = some x) := by by_cases q : c <;> simp_all

/-- what a mode leaves over -/
def slk (S m : Nat) : Nat := if m = 1 ∨ m = 7 ∨ m = 8 ∨ m = 5 then S else 0

theorem lO : O.length = 6 := rfl
theorem lP : P.length = 6 := rfl
theorem lV : V.length = 6 := rfl
theorem lA : APP.length = 6 := rfl
theorem lI : API.length = 6 := rfl
theorem lK : CAI.length = 6 := rfl
theorem lN : NIL.length = 6 := rfl

set_option maxHeartbeats 2000000 in
/-- **the length bound**: `N` bounds the text, `B` is what each word of it may cost -/
theorem tr_len {cx : Cx} {N S B : Nat} (hS : 3 * N + 60 ≤ S) (hB : S + 6 * N + 200 ≤ B) : ∀ (f m : Nat) (z : UInt64) (q p ts w r : W), ts.length ≤ N → q.length ≤ N + 6 → p.length ≤ N + 8 → tr cx f m z q p ts = some (w, r) →
    w.length + B * r.length + slk S m ≤ B * ts.length ∧ r.length ≤ ts.length
  | 0, _, _, _, _, _, _, _, _, _, _, h => by simp [tr] at h
  | f + 1, m, z, q, p, ts, w, r, hN, hq, hp, h => by
    have IH := fun m z q p ts w r h1 h2 h3 h4 => tr_len (cx := cx) hS hB f m z q p ts w r h1 h2 h3 h4
    have bl : ∀ {x y : Nat}, x ≤ y → B * x ≤ B * y := fun h => Nat.mul_le_mul_left B h
    have bm : ∀ {x y : Nat}, x + 1 ≤ y → B * x + B ≤ B * y := fun h => by have := Nat.mul_le_mul_left B h; rwa [Nat.mul_succ] at this
    have hP : BldSpec.P.length ≤ N + 6 := by rw [lP]; omega
    have hO : BldSpec.O.length ≤ N + 6 := by rw [lO]; omega
    have h0 : ([] : W).length ≤ N + 6 := by simp
    have h0' : ([] : W).length ≤ N + 8 := by simp
    have h1 : ([1] : W).length ≤ N + 6 := by simp
    have h2 : ([30, 31] : W).length ≤ N + 6 := by simp
    by_cases m4 : m = 4
    · subst m4
      simp only [tr] at h
      split at h
      · cases h
      obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      have l1 := upg e
      dsimp only at h
      split at h
      · cases h
      rename_i q1
      have l2 := tail_lt (Classical.not_not.1 (fun c => q1 (.inl c)))
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2⟩ := IH 0 _ _ _ _ _ _ (by omega) hO h0' e2
      have := bm (x := r1.tail.length) (y := ts.length) (by omega)
      dsimp only at h
      split at h
      · obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i3, i4⟩ := IH 4 _ _ _ _ _ _ (by omega) h0 h0' e3
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
      · cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
    by_cases m8 : m = 8
    · subst m8
      simp only [tr] at h
      split at h
      · rename_i q1
        have l1 := tail_lt q1.1
        obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
        have l2 : (ts.drop 7).length + 1 ≤ ts.length := by rw [List.length_drop]; omega
        obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) h0 h0' e
        have := bm l2
        dsimp only at h
        split at h
        · rename_i q2
          have l3 := tail_lt q2
          have := bl (x := r1.tail.length) (y := r1.length) (by omega)
          cases h
          simp only [slk, List.length_append, List.length_cons, List.length_nil, lV] at *; simp at *; omega
        · cases h
      · obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨l1, l2⟩ := simple_len e
        have := bm l2
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
    by_cases m5 : m = 5
    · subst m5
      simp only [tr] at h
      obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨i1, i2⟩ := IH 8 _ _ _ _ _ _ hN hq h0' e
      dsimp only at h
      split at h
      · rename_i q1
        have l1 := tail_lt q1
        have := bl (x := r1.tail.length) (y := r1.length) (by omega)
        cases h
        simp only [slk] at *; simp at *; omega
      split at h
      · rename_i q1
        have l1 := tail_lt q1
        have := bl (x := r1.tail.length) (y := r1.length) (by omega)
        obtain ⟨⟨w2, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i3, i4⟩ := IH 5 _ _ _ _ _ _ (by omega) hq h0' e2
        cases h
        simp only [slk, List.length_append] at *; simp at *; omega
      · cases h
    rw [tr.eq_5 _ _ _ _ _ _ _ m4 m8 m5] at h
    by_cases m1 : m = 1 ∨ m = 7
    · -- one step
      rw [ite_eq_left m1] at h
      have sm : slk S m = S := by unfold slk; rw [ite_eq_left]; rcases m1 with x | x <;> simp [x]
      rw [sm]
      obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l1, l2⟩ := sp e
      have T := bm (x := r1.length) (y := ts.length) (by omega)
      dsimp only at h
      split at h
      · split at h
        · rename_i q1; have l3 := tail_lt q1
          have := bl (x := r1.tail.length) (y := r1.length) (by omega)
          cases h; omega
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          try dsimp only at e2
          obtain ⟨l3, l4⟩ := elems_len _ _ _ _ e2
          have l5 := puts_len (r1.length + 1) r1 0
          have := bl (x := r2.length) (y := r1.length) (by omega)
          cases h
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
      split at h
      · split at h
        · obtain ⟨r2, hc, h⟩ := Option.map_eq_some_iff.1 h
          have l3 := close_lt _ _ _ _ hc
          have := bl (x := r2.length) (y := r1.length) (by omega)
          cases h
          simp only [List.length_append, List.length_cons, List.length_nil, BldSpec.sl, List.length_take, List.length_drop, lK]; omega
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
          try dsimp only at e2
          obtain ⟨i1, i2⟩ := IH 1 _ _ _ _ _ _ (by omega) hq h0' e2
          dsimp only at h
          split at h
          · rename_i q1; have l3 := tail_lt q1
            have := bl (x := r2.tail.length) (y := r2.length) (by omega)
            cases h
            simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
          · cases h
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) h0 h0' e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e3
        have t2 : r2.tail.length ≤ r2.length := by simp
        obtain ⟨i3, i4⟩ := IH 1 _ _ _ _ _ _ (by omega) hq h0' e3
        have := bl t2
        dsimp only at h
        split at h
        · cases h
        obtain ⟨⟨w3, r4⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e4
        have t3 : r3.tail.length ≤ r3.length := by simp
        obtain ⟨i5, i6⟩ := IH 1 _ _ _ _ _ _ (by omega) hq h0' e4
        have := bl t3
        dsimp only at h
        split at h
        · cases h
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 7 _ _ _ _ _ _ (by omega) hq h0' e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        obtain ⟨i3, i4⟩ := IH 3 _ _ _ _ _ _ (by omega) h0 h0' e3
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
      split at h
      · split at h
        · split at h
          · cases h
          obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          try dsimp only at e2
          obtain ⟨i1, i2⟩ := IH 3 _ _ _ _ _ _ (by omega) h0 h0' e2
          cases h
          simp only [slk, List.length_append] at *; simp at *; omega
        split at h
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          try dsimp only at e2
          obtain ⟨i1, i2⟩ := IH 3 _ _ _ _ _ _ (by omega) h0 h0' e2
          cases h
          simp only [slk, List.length_append, List.length_cons, List.length_nil, lA] at *; simp at *; omega
        · cases h
          have : (if a = cx.inp then API else APP).length = 6 := by split <;> rfl
          simp only [List.length_append, List.length_cons, List.length_nil, this]; omega
      · cases h
    rw [ite_eq_right m1] at h
    by_cases m2 : m = 2 ∨ m = 3
    · -- a condition, a number, or arguments
      rw [ite_eq_left m2] at h
      have sm : slk S m = 0 := by unfold slk; rw [ite_eq_right]; omega
      rw [sm]
      by_cases tn : ts = []
      · rw [ite_eq_left tn] at h
        split at h
        · cases h; simp
        · cases h
      rw [ite_eq_right tn] at h
      obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l1, l2⟩ := sp e
      have T := bm (x := r1.length) (y := ts.length) (by omega)
      have NX : ∀ q ts' w r, ts'.length ≤ r1.length → q.length ≤ N + 6 → tr cx f m z q [] ts' = some (w, r) → w.length + B * r.length ≤ B * ts'.length ∧ r.length ≤ ts'.length := by
        intro q ts' w r g1 g2 g3
        have := IH m z q [] ts' w r (by omega) g2 h0' g3
        rw [sm] at this; exact this
      dsimp only at h
      split at h
      · cases h; simp
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) h0 h0' e2
        dsimp only at h
        split at h
        · cases h
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        have t2 : r2.tail.length ≤ r2.length := by simp
        obtain ⟨i3, i4⟩ := NX _ _ _ _ (by omega) h1 e3
        have := bl t2
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
      split at h
      · split at h
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          try dsimp only at e2
          have t2 : r1.tail.length ≤ r1.length := by simp
          obtain ⟨i1, i2⟩ := NX _ _ _ _ t2 h1 e2
          have := bl t2
          cases h
          simp only [List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
        · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
          try dsimp only at e2
          obtain ⟨i1, i2⟩ := IH 1 _ _ _ _ _ _ hN h2 h0' e2
          obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
          try dsimp only at e3
          obtain ⟨i3, i4⟩ := IH m _ _ _ _ _ _ (by omega) h1 h0' e3
          rw [sm] at i3
          cases h
          simp only [slk, List.length_append] at *; simp at *; omega
      split at h
      · split at h
        · split at h
          · cases h
          obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
          try dsimp only at e2
          obtain ⟨i1, i2⟩ := IH 3 _ _ _ _ _ _ (by omega) h1 h0' e2
          cases h
          simp only [slk, List.length_append] at *; simp at *; omega
        · cases h; simp
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · split at h
        · cases h
        obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 3 _ _ _ _ _ _ (by omega) h0 h0' e2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        obtain ⟨i3, i4⟩ := IH 2 _ _ _ _ _ _ (by omega) h1 h0' e3
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
      split at h
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        have t2 : r1.tail.length ≤ r1.length := by simp
        obtain ⟨i1, i2⟩ := IH 1 _ _ _ _ _ _ (by omega) (by omega) h0' e2
        have := bl t2
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        obtain ⟨i3, i4⟩ := IH 2 _ _ _ _ _ _ (by omega) h1 h0' e3
        cases h
        simp only [slk, List.length_append, List.length_cons, List.length_nil] at *; simp at *; omega
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) (by split <;> simp) h0' e2
        cases h
        simp only [slk, List.length_append] at *; simp at *; omega
    -- a result or a sequence
    rw [ite_eq_right m2] at h
    have sm : slk S m = 0 := by unfold slk; rw [ite_eq_right]; omega
    rw [sm]
    obtain ⟨⟨a, r1⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l1, l2⟩ := sp e
    have T := bm (x := r1.length) (y := ts.length) (by omega)
    -- the rest of a sequence, and a result
    have NX : ∀ ts' w r, ts'.length ≤ ts.length → tr cx f m z q p ts' = some (w, r) → w.length + B * r.length ≤ B * ts'.length ∧ r.length ≤ ts'.length := by
      intro ts' w r g1 g2
      have := IH m z q p ts' w r (by omega) hq hp g2
      rw [sm] at this; exact this
    have RS : ∀ z ts' w r, ts'.length ≤ ts.length → tr cx f 0 z BldSpec.O [] ts' = some (w, r) → w.length + B * r.length ≤ B * ts'.length ∧ r.length ≤ ts'.length := by
      intro z ts' w r g1 g2
      exact IH 0 z BldSpec.O [] ts' w r (by omega) hO h0' g2
    have tl : ∀ r : W, r.tail.length ≤ r.length := fun r => by simp
    have tb : ∀ r : W, B * r.tail.length ≤ B * r.length := fun r => bl (tl r)
    dsimp only at h
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `let`
      obtain ⟨⟨pn, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      have l3 := upg e2
      dsimp only at h
      split at h
      · cases h
      rename_i q1
      have l4 := tail_lt (Classical.not_not.1 (fun c => q1 (.inl c)))
      obtain ⟨⟨u, ee⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e3
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨y, v1⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e4
      obtain ⟨l5, l6⟩ := sp e4
      have T2 := bm (x := r2.tail.length) (y := ts.length) (by omega)
      dsimp only at h
      split at h
      · split at h
        · cases h
        obtain ⟨⟨w1, r3⟩, e5, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e5
        have g : ∀ v : W, v.length ≤ r2.tail.length → tr cx f 6 13 BldSpec.P ([LET] ++ pn ++ [9]) v = some (w1, r3) → w1.length + B * r3.length ≤ B * r2.tail.length ∧ r3.length ≤ r2.tail.length := by
          intro v g1 g2
          obtain ⟨i1, i2⟩ := IH 6 _ _ _ _ _ _ (by omega) hP (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) g2
          have := bl g1
          have z6 : slk S 6 = 0 := rfl
          omega
        have t1 := tl v1
        obtain ⟨i1, i2⟩ := g _ (by split <;> omega) e5
        dsimp only at h
        split at h
        · cases h
        obtain ⟨⟨w2, r4⟩, e6, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e6
        have t2 := tl r3; have t3 := tb r3
        obtain ⟨i3, i4⟩ := RS _ _ _ _ (by omega) e6
        injection h with h h'; subst h h'
        have own : (if y.head? = some 14 ∧ y ≠ cx.inp ∧ v1.head? = some 87 then y else NIL).length ≤ N + 6 := by
          split
          · omega
          · rw [lN]; omega
        simp only [List.length_append, List.length_cons, List.length_nil, lP]; omega
      · obtain ⟨⟨w1, r3⟩, e5, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e5
        obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) h0 h0' e5
        obtain ⟨⟨w2, r4⟩, e6, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e6
        have t2 := tl r3; have t3 := tb r3
        obtain ⟨i3, i4⟩ := RS _ _ _ _ (by omega) e6
        injection h with h h'; subst h h'
        have z2 : slk S 2 = 0 := rfl
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `if`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) h0 h0' e2
      simp only [slk] at i1; simp at i1
      obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e3
      have t1 := tl r2; have t2 := tb r2
      obtain ⟨i3, i4⟩ := RS _ _ _ _ (by omega) e3
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨w3, r4⟩, e4, h⟩ := Option.map_eq_some_iff.1 h
      try dsimp only at e4
      have t3 := tl r3; have t4 := tb r3
      obtain ⟨i5, i6⟩ := RS _ _ _ _ (by omega) e4
      injection h with h h'; subst h h'
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `match`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      obtain ⟨i1, i2⟩ := IH 2 _ _ _ _ _ _ (by omega) h0 h0' e2
      simp only [slk] at i1; simp at i1
      obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
      try dsimp only at e3
      obtain ⟨i3, i4⟩ := IH 4 _ _ _ _ _ _ (by omega) h0 h0' e3
      simp only [slk] at i3; simp at i3
      injection h with h h'; subst h h'
      have : MATCH.length = 12 := rfl
      simp only [List.length_append]; omega
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `e :: R`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      obtain ⟨i1, i2⟩ := IH 8 _ _ _ _ _ _ hN hq h0' e2
      simp only [slk] at i1; simp at i1
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
      try dsimp only at e3
      have t3 := tl r2; have t4 := tb r2
      obtain ⟨i3, i4⟩ := NX _ _ _ (by omega) e3
      injection h with h h'; subst h h'
      simp only [List.length_append]; omega
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `[e, .., e]`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      obtain ⟨i1, i2⟩ := IH 5 _ _ _ _ _ _ (by omega) hq h0' e2
      simp only [slk] at i1; simp at i1
      dsimp only at h
      split at h
      · obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        have t3 := tl r2; have t4 := tb r2
        obtain ⟨i3, i4⟩ := NX _ _ _ (by omega) e3
        injection h with h h'; subst h h'
        simp only [List.length_append]; omega
      · cases h
        simp only [List.length_append]; omega
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · split at h
      · -- `( A ++ B ) ++ R`
        obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 6 _ _ _ _ _ _ (by omega) hq (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) e2
        simp only [slk] at i1; simp at i1
        dsimp only at h
        split at h
        · cases h
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        have t3 := tl r2; have t4 := tb r2; have t5 := tl r2.tail; have t6 := tb r2.tail
        obtain ⟨i3, i4⟩ := NX _ _ _ (by omega) e3
        injection h with h h'; subst h h'
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
        try dsimp only at e2
        obtain ⟨i1, i2⟩ := IH 1 _ _ _ _ _ _ hN hq h0' e2
        simp only [slk] at i1; simp at i1
        dsimp only at h
        split at h
        · cases h
        obtain ⟨⟨w2, r3⟩, e3, h⟩ := Option.map_eq_some_iff.1 h
        try dsimp only at e3
        have t3 := tl r2; have t4 := tb r2
        obtain ⟨i3, i4⟩ := NX _ _ _ (by omega) e3
        injection h with h h'; subst h h'
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    rcases iteS h with ⟨-, h⟩ | ⟨-, h⟩
    · -- `( R )`
      obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      obtain ⟨i1, i2⟩ := RS _ _ _ _ (by omega) e2
      have t3 := tl r2; have t4 := tb r2
      dsimp only at h
      split at h
      · cases h
      · cases h
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · obtain ⟨⟨w1, r2⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      try dsimp only at e2
      obtain ⟨i1, i2⟩ := IH 1 _ _ _ _ _ _ hN hq h0' e2
      simp only [slk] at i1; simp at i1
      dsimp only at h
      split at h
      · cases h
      · cases h
        simp only [List.length_append]; omega

theorem last_len : ∀ (f : Nat) (c l : W), (last f c l).length ≤ max c.length l.length
  | 0, _, _ => by simp only [last]; omega
  | f + 1, c, l => by
    simp only [last]
    split
    · rename_i u r h
      have := upg h; have := last_len f r r; simp only [List.length_cons] at *; omega
    · omega

section
variable {N S B : Nat} (hS : 3 * N + 60 ≤ S) (hB : S + 6 * N + 200 ≤ B)
include hS hB

/-- a result, from its first word on -/
theorem res_len {cx : Cx} {f : Nat} {z : UInt64} {ts w r : W} (hN : ts.length ≤ N) (h : tr cx f 0 z O [] ts = some (w, r)) : w.length + B * r.length ≤ B * ts.length ∧ r.length ≤ ts.length :=
  tr_len hS hB f 0 z O [] ts w r hN (by rw [lO]; omega) (by simp) h

theorem arms_len {cx : Cx} : ∀ (f : Nat) (b w : W), b.length ≤ N → form.arms cx f b = some w → w.length ≤ B * b.length
  | 0, _, _, _, h => by simp [form.arms] at h
  | f + 1, b, w, hN, h => by
    simp only [form.arms] at h
    split at h
    · cases h
    obtain ⟨⟨p, r⟩, e, h⟩ := Option.bind_eq_some_iff.1 h
    have l1 := upg e
    dsimp only at h
    split at h
    · cases h
    rename_i q1
    have l2 := tail_lt (Classical.not_not.1 (fun c => q1 (.inl c)))
    obtain ⟨⟨w1, r1⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨i1, i2⟩ := res_len hS hB (by omega) e1
    have T := Nat.mul_le_mul_left B (show r.tail.length + 1 ≤ b.length by omega)
    rw [Nat.mul_succ] at T
    dsimp only at h i1
    split at h
    · injection h with h; subst h
      simp only [List.length_append, List.length_cons, List.length_nil, lO]; omega
    · obtain ⟨w2, e2, h⟩ := Option.map_eq_some_iff.1 h
      have := arms_len f _ _ (by omega) e2
      subst h
      simp only [List.length_append, List.length_cons, List.length_nil, lO]; omega

theorem form_len {ds : Defs} {n ts w : W} {b : Bool} (hN : ts.length ≤ N) (h : form ds n ts = some (w, b)) : w.length ≤ B * ts.length + B := by
  unfold form at h
  dsimp only at h
  obtain ⟨⟨hd, e⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨g, c⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, b'⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at e2 e3 h
  have l1 := upg e1; have l2 := upg e2
  generalize inp (ts.length + 1) (if e = [] then g else hd) = xi at h
  have l3 : c.length = t.length + b'.length := by
    split at e3
    · rename_i q; injection e3 with e3; injection e3 with e3 e4; rw [q, ← e3, ← e4]; rfl
    · exact upg e3
  have all : ∀ (cx : Cx) (F : Nat), (tr cx F 2 0 [] [] ts).map (fun (w, _) => (w, false)) = some (w, b) → w.length ≤ B * ts.length + B := by
    intro cx F h
    obtain ⟨⟨w1, r1⟩, e, h⟩ := Option.map_eq_some_iff.1 h
    have := (tr_len hS hB F 2 0 [] [] ts w1 r1 hN (by simp) (by simp) e).1
    injection h with h h'; subst h; omega
  have tb : ∀ x : W, x.tail.length ≤ x.length := fun x => by simp
  have E : B * e.tail.length ≤ B * ts.length := Nat.mul_le_mul_left B (by have := tb e; omega)
  have E' : B * b'.length ≤ B * ts.length := Nat.mul_le_mul_left B (by omega)
  have te := tb e
  split at h
  · exact all _ _ h
  split at h
  · split at h
    · cases h
    obtain ⟨⟨w1, r1⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
    have := (res_len hS hB (by omega) e4).1
    dsimp only at h this
    split at h
    · injection h with h; injection h with h h'; subst h
      simp only [List.length_append, List.length_cons, List.length_nil, lO, lN]; omega
    · cases h
  split at h
  · split at h
    · exact all _ _ h
    obtain ⟨⟨w1, r1⟩, e4, h⟩ := Option.bind_eq_some_iff.1 h
    have := (res_len hS hB (by omega) e4).1
    dsimp only at h this
    split at h
    · injection h with h; injection h with h h'; subst h
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop, lO, bnd]; omega
    · cases h
  · split at h
    · exact all _ _ h
    obtain ⟨w1, e4, h⟩ := Option.map_eq_some_iff.1 h
    have i1 := arms_len hS hB _ _ _ (by omega) e4
    have i2 := last_len (t.length + 1) t []
    injection h with h h'; subst h
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_take] at *; omega

theorem go_len : ∀ (f : Nat) (ds : Defs) (ts w : W), ts.length ≤ N → go f ds ts = some w → w.length ≤ B * ts.length
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ds, ts, w, hN, h => by
    simp only [go] at h
    split at h
    · cases h; simp
    split at h
    · rename_i q1
      have l0 := tail_lt q1
      obtain ⟨⟨n, r⟩, e1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l1, l2⟩ := sp e1
      dsimp only at h
      split at h
      · cases h
      obtain ⟨⟨d, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      have l3 := upg e2
      obtain ⟨⟨w1, b⟩, e3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w2, e4, h⟩ := Option.map_eq_some_iff.1 h
      dsimp only at e2 e3 e4 l3
      have i1 := form_len hS hB (by omega) e3
      have i2 := go_len f _ _ _ (by omega) e4
      have T := Nat.mul_le_mul_left B (show d.length + r'.length + 1 + 1 ≤ ts.length by omega)
      rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add] at T
      dsimp only at h
      subst h
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · obtain ⟨⟨d, r'⟩, e2, h⟩ := Option.bind_eq_some_iff.1 h
      have l3 := upg e2
      obtain ⟨w2, e4, h⟩ := Option.map_eq_some_iff.1 h
      dsimp only at e4 l3 h
      have i2 := go_len f _ _ _ (by omega) e4
      have T := Nat.mul_le_mul_left B (show d.length + r'.length ≤ ts.length by omega)
      rw [Nat.mul_add] at T
      have := Nat.le_mul_of_pos_left d.length (show 0 < B by omega)
      subst h
      simp only [List.length_append]; omega
end

set_option maxRecDepth 20000 in
/-- the helper defs are short -/
theorem pre_len (o : W) : (pre o).length ≤ 1200 := by
  have h1 : (cat CAT [4]).length ≤ 250 := Nat.le_of_ble_eq_true rfl
  have h2 : (cat CAI [37, 38]).length ≤ 250 := Nat.le_of_ble_eq_true rfl
  have h3 : (app APP CAT [4]).length ≤ 250 := Nat.le_of_ble_eq_true rfl
  have h4 : (app API CAI [37, 38]).length ≤ 250 := Nat.le_of_ble_eq_true rfl
  unfold pre; dsimp only
  have x1 : (if occ APP (o.length + 1) o = true then cat CAT [4] ++ app APP CAT [4] else []).length ≤ 500 := by
    split
    · rw [List.length_append]; omega
    · simp
  have x2 : (if occ API (o.length + 1) o = true ∨ occ CAI (o.length + 1) o = true then cat CAI [37, 38] else []).length ≤ 250 := by split; assumption; simp
  have x3 : (if occ API (o.length + 1) o = true then app API CAI [37, 38] else []).length ≤ 250 := by split; assumption; simp
  have x4 : (if occ NIL (o.length + 1) o = true then [1] ++ NIL ++ [8, 37, 38, 9, 30, 31] else []).length ≤ 20 := by split <;> simp [NIL, nm]
  simp only [List.length_append]; omega

end BldSpec
