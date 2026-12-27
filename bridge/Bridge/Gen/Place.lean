/- Bridge.Gen.Place: a fuel loop's counter at any place among its parameters.  `mv c (x :: l)` is the list `l` with `x` put at place `c`
(ParSpec.lean, the order of the source); a loop def's parameters are `mv c (.nt :: rest)`, and in its body the counter is bvar `fi` with
`c + fi = rest.length`. -/
import Nano.Expr.SrcOrder
import Nano.Expr.ExprSpec

namespace Bridge.Gen
open ParSpec

universe u
variable {α : Type u}

theorem mv_zero (l : List α) : mv 0 l = l := by cases l <;> simp [mv]

/-- a parameter list with `x` at place `c`, read from the inside -/
theorem mv_reverse {c f : Nat} {x : α} {l : List α} (h : c + f = l.length) : (mv c (x :: l)).reverse = mv f (x :: l.reverse) := by
  simp only [mv, List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  rw [List.reverse_drop, List.reverse_take]
  congr 1
  · congr 1; omega
  · congr 1; congr 1; omega

theorem mv_get {c : Nat} {x : α} {l : List α} (h : c ≤ l.length) : (mv c (x :: l))[c]? = some x := by
  simp only [mv]
  have : (l.take c).length = c := by simp; omega
  rw [List.getElem?_append_right (by omega), this]; simp

theorem mv_get_lt {c i : Nat} {x : α} {l : List α} (h : c ≤ l.length) (hi : i < c) : (mv c (x :: l))[i]? = l[i]? := by
  simp only [mv]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_take, ite_eq_left hi]

theorem mv_get_gt {c i : Nat} {x : α} {l : List α} (h : c ≤ l.length) (hi : c ≤ i) : (mv c (x :: l))[i + 1]? = l[i]? := by
  simp only [mv]
  have hc : (l.take c).length = c := by simp; omega
  rw [List.getElem?_append_right (by omega), hc, show i + 1 - c = (i - c) + 1 by omega, List.getElem?_cons_succ, List.getElem?_drop]
  congr 1; omega

theorem mv_eraseIdx {c : Nat} {x : α} {l : List α} (h : c ≤ l.length) : (mv c (x :: l)).eraseIdx c = l := by
  simp only [mv]
  have hc : (l.take c).length = c := by simp; omega
  rw [List.eraseIdx_append_of_length_le (by omega), hc, Nat.sub_self]; simp

/-- the place of the element that is `fi` from the inside -/
def placeOf (ps : List α) (fi : Nat) : Nat := ps.length - 1 - fi

theorem at_place {ps : List α} {fi : Nat} {a : α} (h : ps.reverse[fi]? = some a) :
    ps = mv (placeOf ps fi) (a :: ps.eraseIdx (placeOf ps fi)) ∧ placeOf ps fi + fi = (ps.eraseIdx (placeOf ps fi)).length := by
  have hl : fi < ps.length := by have := (List.getElem?_eq_some_iff.1 h).1; simpa using this
  have hg : ps[placeOf ps fi]? = some a := by rw [← h, List.getElem?_reverse hl]; rfl
  have hc : placeOf ps fi < ps.length := by unfold placeOf; omega
  have hle : (ps.eraseIdx (placeOf ps fi)).length = ps.length - 1 := List.length_eraseIdx_of_lt hc
  refine ⟨?_, by rw [hle]; unfold placeOf; omega⟩
  generalize placeOf ps fi = c at hg hc
  rw [List.eraseIdx_eq_take_drop_succ]
  have h1 : (ps.take c).length = c := by simp; omega
  simp only [mv]
  rw [List.take_left' h1, List.drop_left' h1]
  have := (List.getElem?_eq_some_iff.1 hg).2
  rw [← this, List.getElem_cons_drop, List.take_append_drop]

theorem placeOf_mv {c fi : Nat} {x : α} {l : List α} (h : c + fi = l.length) : placeOf (mv c (x :: l)) fi = c := by
  unfold placeOf; rw [mv_length]; simp; omega

theorem mv_rev_get {c fi : Nat} {x : α} {l : List α} (h : c + fi = l.length) : (mv c (x :: l)).reverse[fi]? = some x := by
  rw [mv_reverse h]; exact mv_get (by simp; omega)

end Bridge.Gen

namespace Bridge.Gen.NoFuel
open ExprSpec

/-- free occurrence of de Bruijn index `j` -/
def mentions : Nat → X → Bool
  | j, .bv i => i == j
  | j, .app f a => mentions j f || mentions j a
  | j, .lam t b => mentions j t || mentions (j + 1) b
  | j, .pi t b => mentions j t || mentions (j + 1) b
  | j, .lt _ t v b => mentions j t || mentions j v || mentions (j + 1) b
  | _, .c _ _ => false
  | _, .nat _ => false

end Bridge.Gen.NoFuel
