-- uses: TreeRead
/-! ### Values: one level of the program at a time -/
macro "level" : tactic => `(tactic| (rw [valueAt]; simp (decide := true) only [Bool.and_eq_true, Bool.or_eq_true, false_and, true_and, and_true, and_false, false_or, or_false, true_or, or_true, if_true, if_false]))
theorem valueAt_in (n : Nat) (gt eq a i : UInt64) (w t : Buf) (c : bget w i = 24) (d : bget w (i + 3) = 3) : valueAt (n + 1) 1 gt eq 3 a i w t =
    let r := lastValue a i t
    if r.ok != 1 then r else
    let q := node r.t (i + 6) 23 (bget w (i + 4)) r.k 0
    if q.ok != 1 then q else valueAt n 1 gt 0 3 q.k (i + 6) w q.t := by
  rw [valueAt]; dsimp only; rw [c, d]; rfl
theorem valueAt_more (n : Nat) (gt eq lv a i : UInt64) (w t : Buf) (no : (lv == 3 && bget w i == 24 && bget w (i + 3) == 3) = false) : valueAt (n + 1) 1 gt eq lv a i w t =
    let c := bget w i
    if rowNode lv c == 0 then { t := t, i := i, k := a, ok := 1 } else
    let r := valueAt n 0 gt (if lv < 5 then 1 else 0) (lv + 1) 0 (if lv == 6 then i else if lv < 3 then skipNl (i + 3) w else i + 3) w t
    if r.ok != 1 then r else
    let q := node r.t r.i (rowNode lv c) a r.k (if rowNode lv c == 13 then rowCode lv c - 1 else if c == 65 then 1 else 0)
    if q.ok != 1 || lv == 4 then q else valueAt n 1 gt 0 lv q.k r.i w q.t := by
  rw [valueAt]; dsimp only; rw [show ((1 : UInt64) == 1 && lv == 3 && bget w i == 24 && bget w (i + 3) == 3) = false by rw [← no]; simp [Bool.and_assoc]]; rfl
theorem valueAt_list (n : Nat) (gt eq lv a i : UInt64) (w t : Buf) : valueAt (n + 1) 2 gt eq lv a i w t =
    let r := valueAt n 0 gt 1 0 0 i w t
    if r.ok != 1 then r else if bget w r.i != 54 then lastValue r.k r.i r.t else
    let q := valueAt n 2 gt 0 0 0 (skipNl (r.i + 3) w) w r.t
    if q.ok != 1 then q else node q.t q.i 20 r.k q.k (bget q.t (q.k + 3) + 1) := by
  level
theorem valueAt_0 (n : Nat) (gt eq a i : UInt64) (w t : Buf) : valueAt (n + 1) 0 gt eq 0 a i w t =
    let r := valueAt n 0 gt 1 1 0 i w t
    if r.ok != 1 then r else if bget w r.i != 67 then r else
    let q := valueAt n 0 gt 1 0 0 (r.i + 3) w r.t
    if q.ok != 1 then q else if bget w q.i != 68 then noTree q.t else
    let p := valueAt n 0 gt 1 0 0 (q.i + 3) w q.t
    if p.ok != 1 then p else node p.t p.i 7 r.k q.k p.k := by
  level

theorem valueAt_5 (n : Nat) (gt eq a i : UInt64) (w t : Buf) : valueAt (n + 1) 0 gt eq 5 a i w t =
    let r := valueAt n 0 gt 1 6 0 i w t
    if r.ok != 1 then r else if compareCode gt (bget w r.i) == 0 then r else
    let q := valueAt n 0 gt 1 6 0 (r.i + 3) w r.t
    if q.ok != 1 then q else node q.t q.i 11 r.k q.k (compareCode gt (bget w r.i) - 1) := by level
theorem valueAt_9 (n : Nat) (gt eq a i : UInt64) (w t : Buf) : valueAt (n + 1) 0 gt eq 9 a i w t =
    if signNode (bget w i) == 0 then valueAt n 0 gt eq 10 0 i w t else
    let r := valueAt n 0 gt 0 9 0 (i + 3) w t
    if r.ok != 1 then r else node r.t r.i (signNode (bget w i)) r.k 0 0 := by level
theorem valueAt_10 (n : Nat) (gt eq a i : UInt64) (w t : Buf) : valueAt (n + 1) 0 gt eq 10 a i w t =
    let r := valueAt n 0 gt eq 11 0 i w t
    if r.ok != 1 then r else if bget w r.i != 60 then r else
    let q := valueAt n 0 gt 0 9 0 (r.i + 3) w r.t
    if q.ok != 1 then q else node q.t q.i 13 r.k q.k 5 := by level
theorem valueAt_11 (n : Nat) (gt eq a i : UInt64) (w t : Buf) : valueAt (n + 1) 0 gt eq 11 a i w t =
    let c := bget w i
    let r := valueAt n 0 gt 0 12 0 (if c == 35 || c == 36 then i + 3 else i) w t
    if r.ok != 1 then r else
    if c == 35 || c == 36 then (if isPlace r.t r.k == 1 then node r.t r.i 6 r.k 1 (stepBy c) else noTree r.t) else
    if isPlace r.t r.k != 1 then r else
    if bget w r.i == 35 || bget w r.i == 36 then node r.t (r.i + 3) 6 r.k 0 (stepBy (bget w r.i)) else
    if eq != 1 || assignCode (bget w r.i) == 0 then r else
    let q := valueAt n 0 gt 1 0 0 (r.i + 3) w r.t
    if q.ok != 1 then q else node q.t q.i 5 r.k q.k (assignCode (bget w r.i) - 1) := by level
theorem valueAt_12 (n : Nat) (gt eq a i : UInt64) (w t : Buf) : valueAt (n + 1) 0 gt eq 12 a i w t =
    let c := bget w i
    let d := bget w (i + 3)
    if c == 1 || c == 2 || c == 3 && d != 51 || c == 5 then node t (i + 3) (if c == 5 then 18 else c) (bget w (i + 1)) (bget w (i + 2)) 0 else
    if c != 70 && c != 49 && c != 4 && c != 3 then noTree t else
    if c == 4 && bget w (i + 1) == 0 && (d != 49 || bget w (i + 6) == 50) then
      let r := node t (if d == 49 then i + 9 else i + 3) 21 0 0 0
      if r.ok != 1 then r else node r.t r.i 17 0 r.k 0
    else if c == 4 && d != 49 then noTree t else
    let r := if c == 70 then valueAt n 0 gt 0 (if signNode d != 0 then 9 else if d == 35 || d == 36 then 11 else 12) 0 (i + 3) w t else valueAt n 2 1 0 0 0 (if c == 49 then i + 3 else i + 6) w t
    if r.ok != 1 then r else
    let e := bget w r.i
    if c == 70 then node r.t r.i 4 r.k 0 0 else
    if c == 3 then (if e != 52 then noTree r.t else node r.t (r.i + 3) 22 (bget w (i + 1)) r.k 0) else
    if c == 49 then
      if e == 50 && bget r.t (r.k + 3) != 1 && bget w (r.i + 3) == 24 && bget w (r.i + 6) == 3 then node r.t (r.i + 9) 23 (bget w (r.i + 7)) r.k 0 else
      if e != 50 || bget r.t (r.k + 3) != 1 then noTree r.t else
      if isPlace r.t (bget r.t (r.k + 1)) == 1 then node r.t (r.i + 3) 16 (bget r.t (r.k + 1)) 0 0 else { t := r.t, i := r.i + 3, k := bget r.t (r.k + 1), ok := 1 }
    else if e != 50 || takes (bget w (i + 1)) (bget r.t (r.k + 3)) != 1 then noTree r.t else node r.t (r.i + 3) 17 (bget w (i + 1)) r.k 0 := by level
/-- 1, 2, 3, 4, 6, 7, 8 -/
def rows : List UInt64 := [1, 2, 3, 4, 6, 7, 8]
theorem valueAt_row (n : Nat) (gt eq lv a i : UInt64) (w t : Buf) (h : lv ∈ rows) : valueAt (n + 1) 0 gt eq lv a i w t =
    let r := valueAt n 0 gt (if eq == 1 || lv < 5 then 1 else 0) (lv + 1) 0 i w t
    if r.ok != 1 then r else valueAt n 1 gt 0 lv r.k r.i w r.t := by
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> level
