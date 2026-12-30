-- uses: MemPieces
/-! ### `evalR`, one kind of node after the other -/
section
attribute [local irreducible] inR placeR dropR deleteR snapR popR unsnapR splitO splitA lengthR getL storeR assignR incrR subR matchR formR printfR waitR doneR compareR catR calcR fitsR asNum asText caseR
variable (n : Nat) (k : UInt64) (t : Buf) (s : Mem)
/-- the parts of a node -/
local notation "X" => bget t (k + 1)
local notation "Y" => bget t (k + 2)
local notation "Z" => bget t (k + 3)
macro "node" h:ident : tactic => `(tactic| (rw [evalR]; dsimp only; rw [$h:ident]; rfl))
theorem ev_num (h : bget t k = 1) : evalR (n + 1) 0 k t s = ok3 s 2 X 0 := by node h
theorem ev_str (h : bget t k = 2) : evalR (n + 1) 0 k t s = ok3 s 3 X Y := by node h
theorem ev_name (h : bget t k = 3) : evalR (n + 1) 0 k t s = let r := evalR n 4 k t s; if r.e != 0 then r else getL r.s r.k r.a r.b := by node h
theorem ev_field (h : bget t k = 4) : evalR (n + 1) 0 k t s = let r := evalR n 4 k t s; if r.e != 0 then r else getL r.s r.k r.a r.b := by node h
theorem ev_elem (h : bget t k = 22) : evalR (n + 1) 0 k t s = let r := evalR n 4 k t s; if r.e != 0 then r else getL r.s r.k r.a r.b := by node h
theorem ev_isIn (h : bget t k = 23) : evalR (n + 1) 0 k t s = let r := evalR n 3 Y t s; if r.e != 0 then r else inR r.s X r.a := by node h
theorem ev_set (h : bget t k = 5) (z : Z = 0) : evalR (n + 1) 0 k t s = let r := evalR n 4 X t s; if r.e != 0 then r else let u := evalR n 0 Y t r.s; if u.e != 0 then u else storeR u.s r.k r.a r.b u.k u.a u.b := by
  rw [evalR]; dsimp only; rw [h, z]; rfl
theorem ev_assign (h : bget t k = 5) (z : Z ≠ 0) : evalR (n + 1) 0 k t s = let r := evalR n 4 X t s; if r.e != 0 then r else let u := evalR n 1 Y t r.s; if u.e != 0 then u else assignR u.s r.k r.a r.b (Z - 1) u.a := by
  rw [evalR]; dsimp only; rw [h]
  have z' : (Z == 0) = false := by simpa using z
  have e1 : secondM 0 5 X Z = 1 := by show (if (Z == 0) = true then (0 : UInt64) else 1) = 1; rw [z']; rfl
  have e2 : ∀ k a b l d e s, twoR 0 5 X Y Z k a b l d e t s = assignR s k a b (Z - 1) d := by intro k a b l d e s; show (if (Z == 0) = true then _ else _) = _; rw [z']; rfl
  rw [e1, e2]; rfl
theorem ev_incr (h : bget t k = 6) : evalR (n + 1) 0 k t s = let r := evalR n 4 X t s; if r.e != 0 then r else incrR r.s r.k r.a r.b Y Z := by node h
theorem ev_cond (h : bget t k = 7) : evalR (n + 1) 0 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else if isTrue1 r.s.h r.k r.a r.b == 1 then evalR n 0 Y t r.s else evalR n 0 Z t r.s := by node h
theorem enough_or (x h q : UInt64) : enough 0 8 x h q = if h == 1 then 1 else 0 := by by_cases z : h = 1; subst z; rfl; simp [enough, z]
theorem enough_and (x h q : UInt64) : enough 0 9 x h q = if h == 1 then 0 else 1 := by by_cases z : h = 1; subst z; rfl; simp [enough, z]
theorem enough_loop (x h q : UInt64) : enough 5 35 x h q = if h == 1 then 0 else 1 := by by_cases z : h = 1; subst z; rfl; simp [enough, z]
theorem ev_or (h : bget t k = 8) : evalR (n + 1) 0 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else if isTrue1 r.s.h r.k r.a r.b == 1 then ok3 r.s 2 (isTrue1 r.s.h r.k r.a r.b) 0 else
    let u := evalR n 0 Y t r.s; if u.e != 0 then u else ok3 u.s 2 (isTrue1 u.s.h u.k u.a u.b) 0 := by
  rw [evalR]; dsimp only; rw [h]
  show (let r := evalR n 0 X t s; if r.e != 0 then r else if enough 0 8 X (isTrue1 r.s.h r.k r.a r.b) _ == 1 then ok3 r.s 2 (isTrue1 r.s.h r.k r.a r.b) 0 else _) = _
  dsimp only; rw [enough_or]
  by_cases z : (isTrue1 (evalR n 0 X t s).s.h (evalR n 0 X t s).k (evalR n 0 X t s).a (evalR n 0 X t s).b == 1) = true
  · rw [if_pos z, if_pos z]; rfl
  · rw [if_neg z, if_neg z]; rfl
theorem ev_and (h : bget t k = 9) : evalR (n + 1) 0 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else if isTrue1 r.s.h r.k r.a r.b == 1 then
    (let u := evalR n 0 Y t r.s; if u.e != 0 then u else ok3 u.s 2 (isTrue1 u.s.h u.k u.a u.b) 0) else ok3 r.s 2 (isTrue1 r.s.h r.k r.a r.b) 0 := by
  rw [evalR]; dsimp only; rw [h]
  show (let r := evalR n 0 X t s; if r.e != 0 then r else if enough 0 9 X (isTrue1 r.s.h r.k r.a r.b) _ == 1 then ok3 r.s 2 (isTrue1 r.s.h r.k r.a r.b) 0 else _) = _
  dsimp only; rw [enough_and]
  by_cases z : (isTrue1 (evalR n 0 X t s).s.h (evalR n 0 X t s).k (evalR n 0 X t s).a (evalR n 0 X t s).b == 1) = true
  · rw [if_pos z, if_pos z]; rfl
  · rw [if_neg z, if_neg z]; rfl
theorem ev_not (h : bget t k = 10) : evalR (n + 1) 0 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else ok3 r.s 2 (1 - isTrue1 r.s.h r.k r.a r.b) 0 := by node h
theorem ev_cmp (h : bget t k = 11) : evalR (n + 1) 0 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else let u := evalR n 0 Y t r.s; if u.e != 0 then u else compareR u.s Z r.k r.a r.b u.k u.a u.b := by node h
theorem ev_cat (h : bget t k = 12) : evalR (n + 1) 0 k t s = let r := evalR n 2 X t s; if r.e != 0 then r else let u := evalR n 2 Y t r.s; if u.e != 0 then u else catR u.s r.a r.b u.a u.b := by node h
theorem ev_calc (h : bget t k = 13) : evalR (n + 1) 0 k t s = let r := evalR n 1 X t s; if r.e != 0 then r else let u := evalR n 1 Y t r.s; if u.e != 0 then u else calcR u.s Z r.a u.a := by node h
theorem ev_neg (h : bget t k = 14) : evalR (n + 1) 0 k t s = let r := evalR n 1 X t s; if r.e != 0 then r else ok3 r.s 2 (0 - r.a) 0 := by node h
theorem ev_pos (h : bget t k = 15) : evalR (n + 1) 0 k t s = evalR n 1 X t s := by node h
theorem ev_paren (h : bget t k = 16) : evalR (n + 1) 0 k t s = evalR n 0 X t s := by node h
theorem ev_asNum : evalR (n + 1) 1 k t s = let r := evalR n 0 k t s; if r.e != 0 then r else asNum r.s 0 r.k r.a r.b := by rw [evalR]; rfl
theorem ev_asText : evalR (n + 1) 2 k t s = let r := evalR n 0 k t s; if r.e != 0 then r else asText r.s r.k r.a r.b := by rw [evalR]; rfl
theorem ev_nil (h : bget t k = 21) : evalR (n + 1) 3 k t s = ok3 s 0 0 0 := by node h
theorem ev_cons (h : bget t k = 20) : evalR (n + 1) 3 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else let u := evalR n 3 Y t r.s; if u.e != 0 then u else waitR u.s r.k r.a r.b u.a := by node h
theorem ev_lname (h : bget t k = 3) : evalR (n + 1) 4 k t s = ok3 s 1 X 0 := by node h
theorem ev_lfield (h : bget t k = 4) : evalR (n + 1) 4 k t s = let r := evalR n 1 X t s; if r.e != 0 then r else ok3 r.s 3 r.a 0 := by node h
theorem ev_lelem (h : bget t k = 22) : evalR (n + 1) 4 k t s = let r := evalR n 3 Y t s; if r.e != 0 then r else placeR r.s X r.a := by node h
theorem ev_lbad (h : bget t k ≠ 3) (h' : bget t k ≠ 4) (h2 : bget t k ≠ 22) : evalR (n + 1) 4 k t s = bad s 1 := by
  rw [evalR]; dsimp only
  rw [show isLeaf 4 (bget t k) X Y (bget t (Y + 1)) t = 1 by show (if (bget t k == 4 || bget t k == 22) = true then (0 : UInt64) else 1) = 1; rw [if_neg (by simp [h', h2])]]
  show (if (bget t k == 3) = true then ok3 s 1 X 0 else bad s 1) = _
  rw [if_neg (by simpa using h)]
/-! statements -/
theorem ev_line (h : bget t k = 30) (h' : bget t X = 21) : evalR (n + 1) 5 k t s = doneR s.v s.h (outName s.v s.h 5 (outAt 1099511627776 s.h (bget s.v 4) (bget s.v 5) s.o)) := by
  rw [evalR]; dsimp only; rw [h, show isLeaf 5 30 X Y (bget t (Y + 1)) t = 1 by show (if (_ && (bget t X == 21) || _ || _ || _) = true then (1 : UInt64) else 0) = 1; rw [h']; rfl]; rfl
theorem ev_print (h : bget t k = 30) (h' : bget t X ≠ 21) : evalR (n + 1) 5 k t s = let r := evalR n 3 X t s; if r.e != 0 then r else doneR r.s.v r.s.h (outName r.s.v r.s.h 5 (outList 1099511627776 r.s.v r.s.h r.a r.s.o)) := by
  rw [evalR]; dsimp only; rw [h, show isLeaf 5 30 X Y (bget t (Y + 1)) t = 0 by show (if (_ && (bget t X == 21) || _ || _ || _) = true then (1 : UInt64) else 0) = 0; rw [show (bget t X == 21) = false by simpa using h']; rfl]; rfl
theorem ev_expr (h : bget t k = 31) : evalR (n + 1) 5 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else doneR r.s.v r.s.h r.s.o := by node h
theorem ev_printf (h : bget t k = 42) : evalR (n + 1) 5 k t s = let r := evalR n 3 X t s; if r.e != 0 then r else printfR r.s r.a := by node h
theorem ev_first (h : bget t k = 32) : evalR (n + 1) 5 k t s = let r := evalR n 5 X t s; if r.e != 0 then r else if r.k != 0 then r else evalR n 5 Y t r.s := by node h
theorem ev_none (h : bget t k = 33) : evalR (n + 1) 5 k t s = ok3 s 0 0 0 := by node h
theorem ev_if (h : bget t k = 34) : evalR (n + 1) 5 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else if isTrue1 r.s.h r.k r.a r.b == 1 then evalR n 5 Y t r.s else evalR n 5 Z t r.s := by node h
theorem ev_do (h : bget t k = 36) : evalR (n + 1) 5 k t s = let r := evalR n 5 X t s; if r.e != 0 then r else if r.k == 1 then ok3 r.s 0 0 0 else if 2 < r.k then r else
    let u := evalR n 0 Y t r.s; if u.e != 0 then u else if isTrue1 u.s.h u.k u.a u.b == 1 then evalR n 5 k t u.s else ok3 u.s 0 0 0 := by
  rw [evalR]; dsimp only; rw [h]
  show (let r := evalR n 5 X t s; if r.e != 0 then r else if (r.k == 1) = true then ok3 r.s 0 0 0 else if (decide (2 < r.k)) = true then r else _) = _
  simp only [decide_eq_true_eq]; rfl
theorem ev_jump (c : UInt64) (hc : c = 37 ∨ c = 38 ∨ c = 39 ∨ c = 40) (h : bget t k = c) : evalR (n + 1) 5 k t s = ok3 s (c - 36) 0 0 := by
  rcases hc with rfl | rfl | rfl | rfl <;> node h
theorem ev_exit (h : bget t k = 41) : evalR (n + 1) 5 k t s = let r := evalR n 1 X t s; if r.e != 0 then r else ok3 (setCell r.s 6 (r.a % 256)) 4 0 0 := by node h
theorem ev_loop (h : bget t k = 35) : evalR (n + 1) 5 k t s = let r := evalR n 0 X t s; if r.e != 0 then r else if isTrue1 r.s.h r.k r.a r.b == 1 then
    (let u := evalR n 5 Y t r.s; if u.e != 0 then u else if u.k == 1 then ok3 u.s 0 0 0 else if 2 < u.k then u else let w := evalR n 5 Z t u.s; if w.e != 0 then w else evalR n 5 k t w.s) else ok3 r.s 0 0 0 := by
  rw [evalR]; dsimp only; rw [h]
  show (let r := evalR n 0 X t s; if r.e != 0 then r else if enough 5 35 X (isTrue1 r.s.h r.k r.a r.b) _ == 1 then ok3 r.s 0 0 0 else
    let u := evalR n 5 Y t r.s; if u.e != 0 then u else if (u.k == 1) = true then ok3 u.s 0 0 0 else if (decide (2 < u.k)) = true then u else _) = _
  dsimp only; rw [enough_loop]
  by_cases z : (isTrue1 (evalR n 0 X t s).s.h (evalR n 0 X t s).k (evalR n 0 X t s).a (evalR n 0 X t s).b == 1) = true
  · rw [if_pos z, if_pos z]; simp only [decide_eq_true_eq]; rfl
  · rw [if_neg z, if_neg z]; rfl
theorem ev_deleteAll (h : bget t k = 43) (y : bget t Y = 21) : evalR (n + 1) 5 k t s = dropR s 1 X 0 0 := by
  rw [evalR]; dsimp only; rw [h, show isLeaf 5 43 X Y (bget t (Y + 1)) t = 1 by rw [isLeaf, y]; rfl]; rfl
theorem ev_delete (h : bget t k = 43) (y : bget t Y ≠ 21) : evalR (n + 1) 5 k t s = let r := evalR n 3 Y t s; if r.e != 0 then r else deleteR r.s X r.a := by
  rw [evalR]; dsimp only; rw [h, show isLeaf 5 43 X Y (bget t (Y + 1)) t = 0 by rw [isLeaf, show (bget t Y == 21) = false by simpa using y]; rfl]; rfl
theorem ev_forIn (h : bget t k = 44) : evalR (n + 1) 5 k t s = let r := snapR s Y; if r.e != 0 then r else evalR n 7 k t r.s := by node h
theorem ev_round : evalR (n + 1) 7 k t s = let r := popR s X; if r.e != 0 || r.k == 0 then r else
    let u := evalR n 5 Z t r.s; if u.e != 0 then u else if u.k == 1 then unsnapR u.s 0 else if 2 < u.k then unsnapR u.s u.k else evalR n 7 k t u.s := by rw [evalR]; rfl
/-! functions; the arguments stand from the node Y on -/
local notation "I" => bget t (Y + 1)
theorem ev_len0 (h : bget t k = 17) (x : X = 0) (y : bget t Y = 21) : evalR (n + 1) 0 k t s = ok3 s 2 (bget s.v 5 - bget s.v 4) 0 := by
  rw [evalR]; dsimp only; rw [h, x, show isLeaf 0 17 0 Y I t = 1 by rw [isLeaf, y]; rfl]
  show (if (bget t Y == 21) = true then _ else _) = _; rw [y]; rfl
theorem ev_lenV (h : bget t k = 17) (x : X = 0) (y : bget t Y = 20) (i : bget t I = 3) : evalR (n + 1) 0 k t s = lengthR s (bget t (I + 1)) := by
  rw [evalR]; dsimp only; rw [h, x, show isLeaf 0 17 0 Y I t = 1 by rw [isLeaf, y, i]; rfl]
  show (if (bget t Y == 21) = true then _ else _) = _; rw [y]; rfl
theorem ev_len (h : bget t k = 17) (x : X = 0) (y : bget t Y = 20) (i : bget t I ≠ 3) : evalR (n + 1) 0 k t s = let r := evalR n 2 I t s; if r.e != 0 then r else ok3 r.s 2 (r.b - r.a) 0 := by
  rw [evalR]; dsimp only; rw [h, x, show isLeaf 0 17 0 Y I t = 0 by rw [isLeaf, y, show (bget t I == 3) = false by simpa using i]; rfl]; rfl
theorem ev_sub2 (h : bget t k = 17) (x : X = 1) (j : bget t (bget t (bget t (Y + 2) + 2)) = 21) : evalR (n + 1) 0 k t s =
    let r := evalR n 2 I t s; if r.e != 0 then r else let u := evalR n 1 (bget t (bget t (Y + 2) + 1)) t r.s; if u.e != 0 then u else ok3 u.s 3 (substrFrom r.a r.b u.a) r.b := by
  rw [evalR]; dsimp only; rw [h, x, j]; rfl
theorem ev_sub3 (h : bget t k = 17) (x : X = 1) (j : bget t (bget t (bget t (Y + 2) + 2)) ≠ 21) : evalR (n + 1) 0 k t s =
    let r := evalR n 2 I t s; if r.e != 0 then r else let u := evalR n 1 (bget t (bget t (Y + 2) + 1)) t r.s; if u.e != 0 then u else
    let w := evalR n 1 (bget t (bget t (bget t (Y + 2) + 2) + 1)) t u.s; if w.e != 0 then w else ok3 w.s 3 (substrFrom r.a r.b u.a) (substrTo (substrFrom r.a r.b u.a) r.b w.a) := by
  rw [evalR]; dsimp only; rw [h, x, show (bget t (bget t (bget t (Y + 2) + 2)) == 21) = false by simpa using j]; rfl
theorem ev_index (h : bget t k = 17) (x : X = 2) : evalR (n + 1) 0 k t s =
    let r := evalR n 2 I t s; if r.e != 0 then r else let u := evalR n 2 (bget t (bget t (Y + 2) + 1)) t r.s; if u.e != 0 then u else ok3 u.s 2 (findAt 1099511627776 u.s.h r.a r.b u.a u.b 1) 0 := by
  rw [evalR]; dsimp only; rw [h, x]; rfl
/-! `split`: the second argument is no name; there is no third one, or it is a pattern; or it is a value -/
local notation "J" => bget t (Y + 2)
theorem ev_splitN (h : bget t k = 17) (x : X = 10) (y : bget t Y = 20) (m : noName J t = 1) : evalR (n + 1) 0 k t s = bad s 1 := by
  rw [evalR]; dsimp only; rw [h, x, show isLeaf 0 17 10 Y I t = 1 by rw [isLeaf, m]; rfl]
  show (if (bget t Y == 21) = true then _ else bad s 1) = _
  rw [y]; rfl
theorem ev_splitO (h : bget t k = 17) (x : X = 10) (m : noName J t = 0) (l : lone 10 Y I t = 1) : evalR (n + 1) 0 k t s = let r := evalR n 2 I t s; if r.e != 0 then r else splitO r.s Y r.a r.b t := by
  rw [evalR]; dsimp only; rw [h, x, l, show isLeaf 0 17 10 Y I t = 0 by rw [isLeaf, m]; rfl]; rfl
theorem ev_split (h : bget t k = 17) (x : X = 10) (m : noName J t = 0) (l : lone 10 Y I t = 0) : evalR (n + 1) 0 k t s =
    let r := evalR n 2 I t s; if r.e != 0 then r else let u := evalR n 2 (bget t (bget t (J + 2) + 1)) t r.s; if u.e != 0 then u else splitA u.s (bget t (bget t (J + 1) + 1)) r.a r.b 0 u.a u.b := by
  rw [evalR]; dsimp only; rw [h, x, l, show isLeaf 0 17 10 Y I t = 0 by rw [isLeaf, m]; rfl]; rfl
theorem ev_form (h : bget t k = 17) (x : X = 9) : evalR (n + 1) 0 k t s = let r := evalR n 3 Y t s; if r.e != 0 then r else formR r.s r.a := by rw [evalR]; dsimp only; rw [h, x]; rfl
theorem ev_low (h : bget t k = 17) (x : X = 3) : evalR (n + 1) 0 k t s = let r := evalR n 2 I t s; if r.e != 0 then r else caseR r.s 0 r.a r.b := by rw [evalR]; dsimp only; rw [h, x]; rfl
theorem ev_up (h : bget t k = 17) (x : X = 4) : evalR (n + 1) 0 k t s = let r := evalR n 2 I t s; if r.e != 0 then r else caseR r.s 1 r.a r.b := by rw [evalR]; dsimp only; rw [h, x]; rfl
theorem ev_quot (h : bget t k = 17) (x : X = 5) (i : bget t I = 13) (i3 : bget t (I + 3) = 3) : evalR (n + 1) 0 k t s =
    let r := evalR n 1 (bget t (I + 1)) t s; if r.e != 0 then r else let u := evalR n 1 (bget t (I + 2)) t r.s; if u.e != 0 then u else
    if u.a == 0 then bad u.s 4 else ok3 u.s 2 (signed (if isNeg r.a == isNeg u.a then 0 else 1) (size53 r.a / size53 u.a)) 0 := by
  rw [evalR]; dsimp only; rw [h, x, show lone 5 Y I t = 1 by rw [lone, i, i3]; rfl]; rfl
theorem ev_int (h : bget t k = 17) (x : X = 5) (i : (bget t I == 13 && bget t (I + 3) == 3) = false) : evalR (n + 1) 0 k t s = let r := evalR n 0 I t s; if r.e != 0 then r else asNum r.s 1 r.k r.a r.b := by
  rw [evalR]; dsimp only; rw [h, x, show lone 5 Y I t = 0 by rw [lone, if_neg (by decide), i]; rfl]; rfl
theorem ev_ere (h : bget t k = 18) : evalR (n + 1) 0 k t s = fitsR s 0 (bget s.v 4) (bget s.v 5) X Y := by node h
theorem ev_pat (h : bget t k = 18) : evalR (n + 1) 6 k t s = ok3 s 3 X Y := by node h
theorem ev_patText (h : bget t k ≠ 18) : evalR (n + 1) 6 k t s = evalR n 2 k t s := by
  rw [evalR]; dsimp only
  show (if (bget t k != 18) = true then evalR n 2 k t s else _) = _
  rw [if_pos (by simpa using h)]
theorem ev_fits (h : bget t k = 19) : evalR (n + 1) 0 k t s = let r := evalR n 2 X t s; if r.e != 0 then r else let u := evalR n 6 Y t r.s; if u.e != 0 then u else fitsR u.s Z r.a r.b u.a u.b := by node h
theorem ev_match (h : bget t k = 17) (x : X = 6) : evalR (n + 1) 0 k t s =
    let r := evalR n 2 I t s; if r.e != 0 then r else let u := evalR n 6 (bget t (bget t (Y + 2) + 1)) t r.s; if u.e != 0 then u else matchR u.s r.a r.b u.a u.b := by
  rw [evalR]; dsimp only; rw [h, x]; rfl
theorem ev_put2 (x : UInt64) (hx : x = 7 ∨ x = 8) (h : bget t k = 17) (x' : X = x) (j : bget t (bget t (bget t (Y + 2) + 2)) = 21) : evalR (n + 1) 0 k t s =
    let r := evalR n 6 I t s; if r.e != 0 then r else let u := evalR n 2 (bget t (bget t (Y + 2) + 1)) t r.s; if u.e != 0 then u else subR u.s (x - 7) r.a r.b u.a u.b 3 0 0 := by
  rw [evalR]; dsimp only; rw [h, x', j]
  generalize lone x Y I t = q
  have f1 : ∀ b, ((0 : UInt64) == 5 && b) = false := fun _ => rfl
  rcases hx with rfl | rfl
  · have e1 : firstM 0 17 7 q = 6 := rfl
    have e2 : ∀ k a b l d e s, twoR 0 17 7 Y Z k a b l d e t s = subR s (7 - 7) a b d e 3 0 0 := fun _ _ _ _ _ _ _ => rfl
    have e3 : firstK 0 17 k 7 Y I q t = I := rfl
    have e4 : ∀ h, enough 0 17 7 h q = 0 := fun _ => rfl
    have e5 : secondM 0 17 7 Z = 2 := rfl
    have e6 : isLeaf 0 17 7 Y I t = 0 := rfl
    rw [e1, e3, e5, e6]
    simp (decide := true) only [e2, e4, f1, Bool.false_and, if_true, if_false]
  · have e1 : firstM 0 17 8 q = 6 := rfl
    have e2 : ∀ k a b l d e s, twoR 0 17 8 Y Z k a b l d e t s = subR s (8 - 7) a b d e 3 0 0 := fun _ _ _ _ _ _ _ => rfl
    have e3 : firstK 0 17 k 8 Y I q t = I := rfl
    have e4 : ∀ h, enough 0 17 8 h q = 0 := fun _ => rfl
    have e5 : secondM 0 17 8 Z = 2 := rfl
    have e6 : isLeaf 0 17 8 Y I t = 0 := rfl
    rw [e1, e3, e5, e6]
    simp (decide := true) only [e2, e4, f1, Bool.false_and, if_true, if_false]
theorem ev_put3 (x : UInt64) (hx : x = 7 ∨ x = 8) (h : bget t k = 17) (x' : X = x) (j : bget t (bget t (bget t (Y + 2) + 2)) ≠ 21) : evalR (n + 1) 0 k t s =
    let r := evalR n 6 I t s; if r.e != 0 then r else let u := evalR n 2 (bget t (bget t (Y + 2) + 1)) t r.s; if u.e != 0 then u else
    let w := evalR n 4 (bget t (bget t (bget t (Y + 2) + 2) + 1)) t u.s; if w.e != 0 then w else subR w.s (x - 7) r.a r.b u.a u.b w.k w.a w.b := by
  rw [evalR]; dsimp only; rw [h, x', show (bget t (bget t (bget t (Y + 2) + 2)) == 21) = false by simpa using j]
  generalize lone x Y I t = q
  have f1 : ∀ b, ((0 : UInt64) == 5 && b) = false := fun _ => rfl
  rcases hx with rfl | rfl
  · have e1 : firstM 0 17 7 q = 6 := rfl
    have e2 : ∀ k a b l d e s, twoR 0 17 7 Y Z k a b l d e t s = subR s (7 - 7) a b d e 3 0 0 := fun _ _ _ _ _ _ _ => rfl
    have e3 : firstK 0 17 k 7 Y I q t = I := rfl
    have e4 : ∀ h, enough 0 17 7 h q = 0 := fun _ => rfl
    have e5 : secondM 0 17 7 Z = 2 := rfl
    have e6 : isLeaf 0 17 7 Y I t = 0 := rfl
    rw [e1, e3, e5, e6]
    simp (decide := true) only [e2, e4, f1, Bool.false_and, if_true, if_false]
  · have e1 : firstM 0 17 8 q = 6 := rfl
    have e2 : ∀ k a b l d e s, twoR 0 17 8 Y Z k a b l d e t s = subR s (8 - 7) a b d e 3 0 0 := fun _ _ _ _ _ _ _ => rfl
    have e3 : firstK 0 17 k 8 Y I q t = I := rfl
    have e4 : ∀ h, enough 0 17 8 h q = 0 := fun _ => rfl
    have e5 : secondM 0 17 8 Z = 2 := rfl
    have e6 : isLeaf 0 17 8 Y I t = 0 := rfl
    rw [e1, e3, e5, e6]
    simp (decide := true) only [e2, e4, f1, Bool.false_and, if_true, if_false]
end
