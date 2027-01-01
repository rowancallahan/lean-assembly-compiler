-- uses: Read AllOpts Text NumOpt Print
/-- a number as `-n` says it: 0 `rn` (right), 1 `ln` (left), 2 `rz` (right with zeros), `w` wide -/
def numberText (f w : Nat) (k : Int) : List UInt8 :=
  let sign : List UInt8 := if k < 0 then [45] else []
  let pad := w - (sign.length + (digits k.natAbs).length)
  if f = 0 then List.replicate pad 32 ++ sign ++ digits k.natAbs else if f = 1 then sign ++ digits k.natAbs ++ List.replicate pad 32
  else sign ++ List.replicate pad 48 ++ digits k.natAbs
/-- which lines of a section get a number -/
inductive Sty where
  | all
  | text
  | none
  | pat (p : Pat)
/-- `th tb tf`: which lines of header, body and footer to number;
`one two`: the delimiter characters -/
structure Cfg where
  w : Nat
  step : Nat
  start : Int
  l : Nat
  th : Sty
  tb : Sty
  tf : Sty
  f : Nat
  p : Bool
  sep : List UInt8
  one : UInt8
  two : UInt8
/-- the section that a line starts: 0 header (the delimiter three times), 1 body (twice), 2 footer (once) -/
def starts (c : Cfg) (a : List UInt8) : Option Nat :=
  if a = [c.one, c.two, c.one, c.two, c.one, c.two] then some 0 else if a = [c.one, c.two, c.one, c.two] then some 1
  else if a = [c.one, c.two] then some 2 else none
def kindOf (c : Cfg) (s : Nat) : Sty := if s = 0 then c.th else if s = 1 then c.tb else c.tf
/-- has the line `a` a number; `l` is `-l`, `b` the empty lines in a row, this one included -/
def wants (t : Sty) (l b : Nat) (a : List UInt8) : Bool := match t with
  | .all => decide (a ≠ [] ∨ l ≤ b)
  | .text => decide (a ≠ [])
  | .none => false
  | .pat p => decide (Contains p a)
/-- the lines in section `s`, the next number `k`, `b` empty lines in a row without a number. A logical page begins with its
header, so there the numbers start anew (not with -p). A delimiter line gives an empty line. A line without number is written
alone: no number, no separator -/
def numbered (c : Cfg) : Nat → Int → Nat → List (List UInt8) → List UInt8
  | _, _, _, [] => []
  | s, k, b, a :: t => match starts c a with
    | some s' => [10] ++ numbered c s' (if s' = 0 ∧ c.p = false then c.start else k) 0 t
    | none =>
      let b' := if a = [] then b + 1 else 0
      if wants (kindOf c s) c.l b' a then
        numberText c.f c.w k ++ c.sep ++ a ++ [10] ++ numbered c s (k + c.step) 0 t
      else a ++ [10] ++ numbered c s k b' t
/-- `a`, `t`, `n`, or `p` and a basic regular expression; `d` without the option. No answer: the value is none of these, the
expression is wrong, or it takes too much room -/
def styleOf (v : Option (List UInt8)) (d : UInt8) : Option Sty :=
  match v.getD [d] with
  | [] => Option.none
  | b :: r =>
    if b = 112 then match patternOf .basic false r with
      | some p => if 65536 < 5 + room p then Option.none else some (.pat p)
      | Option.none => Option.none
    else if r ≠ [] then Option.none
    else if b = 97 then some .all else if b = 116 then some .text else if b = 110 then some Sty.none else Option.none
def format? (v : Option (List UInt8)) : Option Nat :=
  let a := v.getD [114, 110]
  if a = [114, 110] then some 0 else if a = [108, 110] then some 1 else if a = [114, 122] then some 2 else none
def delim? (v : Option (List UInt8)) : Option (UInt8 × UInt8) :=
  match v.getD [92, 58] with
  | [a] => some (a, 58)
  | [a, b] => some (a, b)
  | _ => none
/-- `-v`: a number, with a minus sign also a negative one -/
def startOf (v : Option (List UInt8)) : Option Int :=
  match v with
  | some (45 :: r) => (numberOr 1 (some r)).map fun n => -(n : Int)
  | v => (numberOr 1 v).map fun n => (n : Int)
/-- the number `k` in nano's 64 bits -/
def u (k : Int) : UInt64 := UInt64.ofNat (k % 18446744073709551616).toNat
theorem u_nat (k : Int) : (u k).toNat = (k % 18446744073709551616).toNat := by
  rw [u, UInt64.toNat_ofNat']; have := Int.emod_nonneg k (show (18446744073709551616 : Int) ≠ 0 by decide)
  have := Int.emod_lt_of_pos k (show (0 : Int) < 18446744073709551616 by decide); omega
/-- 112 is `p` (the option, and the first byte of a pattern type); 98 `b`, 104 `h`, 102 `f`, 100 `d`, 108 `l`, 110 `n`, 119 `w`, 115 `s`, 118 `v`, 105 `i` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [112] [98, 104, 102, 100, 108, 110, 119, 115, 118, 105] [] args with
  | some (l, []) =>
    match styleOf (valueOf 104 l) 110, styleOf (valueOf 98 l) 116, styleOf (valueOf 102 l) 110, format? (valueOf 110 l), delim? (valueOf 100 l) with
    | some th, some tb, some tf, some f, some (one, two) =>
      match numberTo 4096 6 (valueOf 119 l), startOf (valueOf 118 l), numberOr 1 (valueOf 105 l), numberTo (2 ^ 30) 1 (valueOf 108 l) with
      | some w, some k, some step, some lb =>
        if k.natAbs ≤ 2 ^ 40 ∧ step ≤ 2 ^ 30 then
          (0, numbered ⟨w, step, k, lb, th, tb, tf, f, has 112 l, (valueOf 115 l).getD [9], one, two⟩ 1 k 0 (lines inp))
        else (1, [])
      | _, _, _, _ => (1, [])
    | _, _, _, _, _ => (1, [])
  | _ => (1, [])
/-- how the program says a type -/
def styleCode : Sty → UInt64
  | .all => 2
  | .text => 1
  | .none => 0
  | .pat _ => 3
/-- the patterns so far: `P` stands behind `pre`; or the buffer is empty: one is wrong, or it takes too much room -/
def SoFar (pre : Buf) (M : Nat) (b : Buf) : Option Pat → Prop
  | none => b = []
  | some P => b = [] ∧ 65536 < pre.length + room P ∨ b.length ≤ M ∧ ∃ l, Num P l ∧ b = pre ++ l
theorem readStyle1_eq {x p j a pre b P} (f : Bool) (k : Kind) (M : Nat) (hM : b.length + 32 * a.length + 11 ≤ M ∧ 2 ^ 39 ≤ M ∧ M ≤ 2 ^ 57) (hx : 0 < p.toNat) (h : Seg x p j a) (h0 : 0 ∉ a) (hj : rd x j = 0) (hb : ∃ l, Num P l ∧ b = pre ++ l) :
    SoFar pre (M + 16) (readStyle1 x k.code (oneIf f) p b) ((patternOf k f a).map (.alt P)) := by
  obtain ⟨l, h1, h2⟩ := hb
  have hle := h.le
  have he : argEnd (len' x) x p = j := argEnd_eq a h0 (len' x) x p j h hj h.fuel
  have hs : (bsize b).toNat = b.length := size_at b (by omega)
  have w : Within x p j a [] := ⟨h, ⟨j, Seg.none h.1 (by omega), hj⟩, by simpa using h0, hx⟩
  have key := reads_eq (M := M) (z := 65536) (by show 65536 + _ ≤ _ ∧ _; omega) false f k (len' x) (a.length + 1) 0 2 p (bsize b + 1) (bsize b + 2) 0 _ _ _ a b [7] [6] [6] (bpush (bpush (bpush b 7) 6) 6) w (by unfold len'; omega) (by omega) rfl (by omega)
    num_nothing num_empty num_empty (by simp [bpush]) (by rw [add_nat _ _ (by simp; omega), hs]; rfl) (by rw [add_nat _ _ (by simp; omega), hs]; rfl) (by simp [bpush]; omega) (by show 65536 ≤ _; omega)
  simp only [readStyle1, he, patternOf]
  rw [show (2 : UInt64).toNat = 2 from rfl, show (65536 : UInt64).toNat = 65536 from rfl, show oneIf false = 0 from rfl] at key
  cases q : readPat k false f (a.length + 1) 0 2 .nothing .empty .empty a with
  | none => rw [q] at key; have key : _ = _ := key; simp only [key, beq_self_eq_true, if_true]; exact rfl
  | some g =>
    obtain ⟨g, l'⟩ := g
    rw [q] at key
    have r1 := h1.2
    have hbl : b.length = pre.length + l.length := by rw [h2]; simp
    rcases key with ⟨k1, k2⟩ | ⟨k1, _, _, k2, lg, k3, k4⟩
    · simp only [k1, beq_self_eq_true, if_true]; exact .inl ⟨rfl, by simp only [room]; omega⟩
    · simp only [beq_eq_false_iff_ne.2 k1, Bool.false_eq_true, if_false]
      have k5 := congrArg List.length k4; simp at k5
      obtain ⟨la, a1, a2⟩ := h1.alt k3 (pre := pre) (i := bsize b) (b := (reads (len' x) x k.code 0 (oneIf f) 65536 0 2 (bsize b + 1) (bsize b + 2) p j (bpush (bpush (bpush b 7) 6) 6)).b) (by rw [k4, h2]) (by omega) (by omega)
      refine .inr ⟨?_, la, a1, a2⟩
      have := a1.2; have := k3.2; rw [a2]; simp only [room, List.length_append] at *; omega
/-- the buffer holds a form of the pattern `P`, with any marks -/
def Ready (P : Pat) (z : UInt64) (b : Buf) : Prop := ∃ t, Held t [] [] z b ∧ ∀ w, t.on w = P.build.on w
theorem Ready.size {P z b} (h : Ready P z b) : bsize b = z := by
  obtain ⟨t, ⟨⟨l, _, h2, h3, _⟩, h5⟩, _⟩ := h
  simp at h2 h3; subst h2
  exact UInt64.toNat_inj.1 (by rw [size_at _ h5, h3])
theorem Ready.line {P z b x i e l} (h : Ready P z b) (hs : Seg x i e l) (hx : l.length < len' x) : Ready P z (search x z i e b).b ∧ (search x z i e b).ok = oneIf (decide (Contains P l)) := by
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨a1, a2⟩ := search_eq h1 hs hx
  refine ⟨⟨_, a1, fun w => by rw [search_on, h2]⟩, ?_⟩
  rw [a2]; congr 1; rw [Bool.eq_iff_iff, search_contains P t l (h2 l), decide_eq_true_eq]
/-- the buffer `b` holds the pattern of the type `t`, if it has one -/
def Holds (t : Sty) (b : Buf) : Prop := ∀ p, t = .pat p → Ready (.alt .nothing p) (bsize b) b
theorem nothing_or (p : Pat) (a : List UInt8) : Contains (.alt .nothing p) a ↔ Contains p a :=
  ⟨fun ⟨u, m, v, e, h⟩ => ⟨u, m, v, e, h.resolve_left (fun q => q)⟩, fun ⟨u, m, v, e, h⟩ => ⟨u, m, v, e, Or.inr h⟩⟩
/-- the search in the buffer of a pattern type: the buffer still holds the pattern -/
theorem Holds.search {p b x i e a} (h : Holds (.pat p) b) (hs : Seg x i e a) (hx : a.length < len' x) :
    Holds (.pat p) (search x (bsize b) i e b).b ∧ (search x (bsize b) i e b).ok = oneIf (decide (Contains p a)) := by
  obtain ⟨r1, r2⟩ := (h p rfl).line hs hx
  refine ⟨fun q e => ?_, by rw [r2]; congr 1; exact decide_eq_decide.2 (nothing_or p a)⟩
  cases e; rw [r1.size]; exact r1
theorem look_eq {x i j a} (h : Seg x i j a) (hx : a.length < len' x) (st : Nat → Sty) (u v w : Buf) (hu : Holds (st 0) u) (hv : Holds (st 1) v) (hw : Holds (st 2) w)
    (c : UInt64) (hc : c.toNat < 3) :
    let r := look x i j (styleCode (st c.toNat)) c u v w
    Holds (st 0) r.u ∧ Holds (st 1) r.v ∧ Holds (st 2) r.w ∧ r.ok = oneIf (match st c.toNat with | .pat p => decide (Contains p a) | _ => false) := by
  have c0 : (c == 0) = decide (c.toNat = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
  have c1 : (c == 1) = decide (c.toNat = 1) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; rfl
  simp only []
  cases q : st c.toNat with
  | pat p =>
    have t3 : (styleCode (.pat p) != 3) = false := rfl
    rw [look, t3]; simp only [Bool.false_eq_true, if_false, c0, c1, decide_eq_true_eq]
    by_cases z0 : c.toNat = 0
    · rw [if_pos z0]; rw [z0] at q; obtain ⟨s1, s2⟩ := (q ▸ hu : Holds (.pat p) u).search h hx
      exact ⟨q ▸ s1, hv, hw, s2⟩
    rw [if_neg z0]
    by_cases z1 : c.toNat = 1
    · rw [if_pos z1]; rw [z1] at q; obtain ⟨s1, s2⟩ := (q ▸ hv : Holds (.pat p) v).search h hx
      exact ⟨hu, q ▸ s1, hw, s2⟩
    rw [if_neg z1]
    have z2 : c.toNat = 2 := by omega
    rw [z2] at q; obtain ⟨s1, s2⟩ := (q ▸ hw : Holds (.pat p) w).search h hx
    exact ⟨hu, hv, q ▸ s1, s2⟩
  | all => rw [look, if_pos (by rfl)]; exact ⟨hu, hv, hw, rfl⟩
  | text => rw [look, if_pos (by rfl)]; exact ⟨hu, hv, hw, rfl⟩
  | none => rw [look, if_pos (by rfl)]; exact ⟨hu, hv, hw, rfl⟩
/-- the number of a value of `-b`, `-h`, `-f` -/
def styleNum : List UInt8 → UInt64
  | [] => 4
  | b :: r => if b = 112 then 3 else if r ≠ [] then 4 else if b = 97 then 2 else if b = 116 then 1 else if b = 110 then 0 else 4
/-- what the buffer `g` of the program says -/
structure Says (x : List UInt8) (g : Buf) (c : Cfg) : Prop where
  w : (bget g 0).toNat = c.w
  wle : c.w ≤ 4096
  step : (bget g 1).toNat = c.step
  stle : c.step ≤ 2 ^ 30
  start : bget g 2 = u c.start
  sle : -1099511627776 ≤ c.start ∧ c.start ≤ 1099511627776
  l : (bget g 3).toNat = c.l
  types : ∀ s : Nat, s < 3 → (bget g 4 >>> (s.toUInt64 + s.toUInt64)) &&& 3 = styleCode (kindOf c s)
  f : (bget g 5).toNat = c.f
  fle : c.f < 3
  p : (bget g 6 = 0) ↔ c.p = false
  sep : (bget g 7 = 0 ∧ c.sep = [9]) ∨ (bget g 7 ≠ 0 ∧ Seg x (bget g 7) (bget g 8) c.sep)
  one : bget g 9 = c.one.toUInt64
  two : bget g 10 = c.two.toUInt64
theorem pair_eq {x g c} (s : Says x g c) {i a b} (h1 : rd x i = (a : UInt8).toUInt64) (h2 : rd x (i + 1) = (b : UInt8).toUInt64) :
    pair x i g = if a = c.one ∧ b = c.two then 1 else 0 := by
  have e : ∀ u v : UInt8, (u.toUInt64 == v.toUInt64) = decide (u = v) := fun u v => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]⟩
  rw [pair, h1, h2, s.one, s.two, e, e]
  by_cases p : a = c.one <;> by_cases q : b = c.two <;> simp [p, q]
theorem mark_eq {x g c} (s : Says x g c) {i j a} (h : Seg x i j a) : mark x i j g = match starts c a with | some m => m.toUInt64 | none => 3 := by
  have sz := h.size
  have len : ∀ n : UInt64, (j - i == n) = decide (a.length = n.toNat) := fun n => by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, sz]
  rw [mark, starts]
  simp only [len, UInt64.reduceToNat, decide_eq_true_eq]
  have two : ∀ {i j : UInt64} {u v : UInt8} {t}, Seg x i j (u :: v :: t) → rd x i = u.toUInt64 ∧ rd x (i + 1) = v.toUInt64 ∧ Seg x (i + 2) j t := by
    intro i j u v t h
    obtain ⟨_, a1, b1, _⟩ := h.cons
    obtain ⟨_, a2, b2, _⟩ := b1.cons
    have e : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
    rw [e] at b2; exact ⟨a1, a2, b2⟩
  have four : i + 2 + 2 = i + 4 := by rw [UInt64.add_assoc]; rfl
  match a, h with
  | [], _ => simp
  | [_], _ => simp
  | [u0, u1], h =>
    obtain ⟨a1, a2, _⟩ := two h
    rw [pair_eq s a1 a2]
    by_cases q : u0 = c.one ∧ u1 = c.two
    · obtain ⟨q1, q2⟩ := q; subst q1; subst q2; simp
    · rw [if_neg q]; simp [q]
  | [_, _, _], _ => simp
  | [u0, u1, u2, u3], h =>
    obtain ⟨a1, a2, r⟩ := two h
    obtain ⟨a3, a4, _⟩ := two r
    rw [pair_eq s a1 a2, pair_eq s a3 a4]
    by_cases q : u0 = c.one ∧ u1 = c.two
    · by_cases q' : u2 = c.one ∧ u3 = c.two
      · obtain ⟨q1, q2⟩ := q; obtain ⟨q3, q4⟩ := q'; subst q1; subst q2; subst q3; subst q4; simp
      · rw [if_pos q, if_neg q']; simp [q']
    · rw [if_neg q]; simp only [List.cons.injEq, and_true]
      have : ¬ (u0 = c.one ∧ u1 = c.two ∧ u2 = c.one ∧ u3 = c.two) := fun w => q ⟨w.1, w.2.1⟩
      simp [this]
  | [_, _, _, _, _], _ => simp
  | [u0, u1, u2, u3, u4, u5], h =>
    obtain ⟨a1, a2, r⟩ := two h
    obtain ⟨a3, a4, r'⟩ := two r
    rw [four] at r'
    obtain ⟨a5, a6, _⟩ := two r'
    rw [pair_eq s a1 a2, pair_eq s a3 a4, pair_eq s a5 a6]
    by_cases q : u0 = c.one ∧ u1 = c.two
    · by_cases q' : u2 = c.one ∧ u3 = c.two
      · by_cases q'' : u4 = c.one ∧ u5 = c.two
        · obtain ⟨q1, q2⟩ := q; obtain ⟨q3, q4⟩ := q'; obtain ⟨q5, q6⟩ := q''; subst q1; subst q2; subst q3; subst q4; subst q5; subst q6; simp
        · rw [if_pos q, if_pos q', if_neg q'']; simp [q'']
      · rw [if_pos q, if_neg q']
        have : ¬ (u2 = c.one ∧ u3 = c.two ∧ u4 = c.one ∧ u5 = c.two) := fun w => q' ⟨w.1, w.2.1⟩
        simp [this]
    · rw [if_neg q]
      have : ¬ (u0 = c.one ∧ u1 = c.two ∧ u2 = c.one ∧ u3 = c.two ∧ u4 = c.one ∧ u5 = c.two) := fun w => q ⟨w.1, w.2.1⟩
      simp [this]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: t, _ => simp
theorem numOut_eq {x g c} (s : Says x g c) (K : Int) (hK : -6917529027641081856 < K ∧ K < 6917529027641081856) (o : List UInt8) :
    numOut x (u K) g o = o ++ numberText c.f c.w K := by
  have wle := s.wle
  have f0 : (bget g 5 == 0) = decide (c.f = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, s.f]; rfl
  have f1 : (bget g 5 == 1) = decide (c.f = 1) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, s.f]; rfl
  have hu := u_nat K
  have ng : (9223372036854775808 ≤ u K) = (K < 0) := by
    rw [UInt64.le_iff_toNat_le, hu]; simp only [UInt64.reduceToNat]; exact propext (by omega)
  have neg : (if 9223372036854775808 ≤ u K then (1 : UInt64) else 0) = if K < 0 then 1 else 0 := by simp only [ng]
  have mag : (if ((if K < 0 then (1 : UInt64) else 0) == 1) = true then 0 - u K else u K).toNat = K.natAbs := by
    by_cases q : K < 0
    · rw [if_pos q, if_pos (by rfl), UInt64.toNat_sub, hu]; simp only [UInt64.reduceToNat]; omega
    · rw [if_neg q, if_neg (by decide), hu]; omega
  have sg : ∀ o : List UInt8, minus x (if K < 0 then 1 else 0) o = o ++ (if K < 0 then [45] else []) := by
    intro o; by_cases q : K < 0
    · rw [if_pos q, if_pos q, minus, if_pos (by rfl)]; rfl
    · rw [if_neg q, if_neg q, minus, if_neg (by decide)]; simp
  rw [numOut, numberText]
  simp only [neg, f0, f1, decide_eq_true_eq]
  generalize (if ((if K < 0 then (1 : UInt64) else 0) == 1) = true then 0 - u K else u K) = a at mag ⊢
  have len1 : (if K < 0 then (1 : UInt64) else 0).toNat = (if K < 0 then [45] else [] : List UInt8).length := by split <;> rfl
  have dc : (digitCount 20 a).toNat = (digits K.natAbs).length := by
    rw [digitCount_eq 20 a (Nat.lt_trans (UInt64.toNat_lt a) (by decide)) (by decide) (by decide), mag]
  have dl : (digits K.natAbs).length ≤ 20 := by
    rw [← dc]
    have : ∀ (n : Nat) (v : UInt64), n ≤ 20 → (digitCount n v).toNat ≤ n := by
      intro n; induction n with
      | zero => intro v _; simp [digitCount]
      | succ n ih =>
        intro v h; rw [digitCount]
        split
        · simp
        · have := ih (v / 10) (by omega); rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
    exact this 20 a (by omega)
  have sl : (if K < 0 then [45] else [] : List UInt8).length ≤ 1 := by split <;> simp
  have cn : (digitCount 20 a + (if K < 0 then 1 else 0)).toNat = (if K < 0 then [45] else [] : List UInt8).length + (digits K.natAbs).length := by
    rw [UInt64.toNat_add, dc, len1]; omega
  generalize digitCount 20 a + (if K < 0 then 1 else 0) = cc at cn ⊢
  have z : (if cc < bget g 0 then bget g 0 - cc else 0).toNat = c.w - ((if K < 0 then [45] else [] : List UInt8).length + (digits K.natAbs).length) := by
    by_cases r : cc < bget g 0
    · rw [if_pos r]; rw [lt64] at r
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), s.w, cn]
    · rw [if_neg r]; rw [lt64, s.w, cn] at r; simp; omega
  have z4 : (if cc < bget g 0 then bget g 0 - cc else 0).toNat ≤ 4096 := by rw [z]; omega
  by_cases q : c.f = 0
  · rw [if_pos q, if_pos q, dec20, sg, fill_eq _ x 32 _ _ z4, z, mag, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  rw [if_neg q, if_neg q]
  by_cases q1 : c.f = 1
  · rw [if_pos q1, if_pos q1, fill_eq _ x 32 _ _ z4, dec20, sg, z, mag, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
  · rw [if_neg q1, if_neg q1, dec20, fill_eq _ x 48 _ _ z4, sg, z, mag, List.append_assoc, List.append_assoc, List.append_assoc]; rfl
theorem sep_eq {x g c} (s : Says x g c) (o : List UInt8) : sep x g o = o ++ c.sep := by
  rw [sep]
  rcases s.sep with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos (by simpa using a), b]; rfl
  · rw [if_neg (by simpa using a), copy_all b]
theorem go_eq {x g c} (s : Says x g c) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (i m : UInt64) (K : Int) (b : UInt64) (p1 p2 p3 : Buf) (o : List UInt8), Seg x i e l → l.length ≤ n → l.length < len' x → m.toNat < 3 → -1099511627776 ≤ K → K + l.length * 1073741824 < 6917529027641081856 → b.toNat + l.length < 2 ^ 63 →
    Holds (kindOf c 0) p1 → Holds (kindOf c 1) p2 → Holds (kindOf c 2) p3 →
    go n x i e m (u K) b g p1 p2 p3 o = o ++ numbered c m.toNat K b.toNat (lines l) := by
  induction l using byLines with
  | nil => intro n i m K b p1 p2 p3 o h _ _ _ _ _ _ _ _ _; cases n <;> simp [go, h.nil, lines_nil, numbered]
  | more l hl ih =>
    intro n i m K b p1 p2 p3 o h hn hx hm hK hk hb hu hv hw
    have small := h.le
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, r, h1, _, h3, h4, h5, h6⟩ := line_step h hl
      have part : a.length ≤ l.length := by
        rcases h6 with ⟨rfl, _⟩ | q
        · exact Nat.le_refl _
        · rw [q]; simp
      have lp : 0 < l.length := List.length_pos_iff.2 hl
      have rl : r.length + 1 ≤ l.length := h3
      have km : r.length * 2 ^ 30 + 2 ^ 30 ≤ l.length * 2 ^ 30 := by omega
      have hne : i < lineEnd (len' x) x i e ↔ a ≠ [] := by have := h4.le; rw [lt64]; cases a <;> simp at this ⊢ <;> omega
      rw [go, if_pos (h.pos hl)]
      simp only [mark_eq s h4]
      rw [h1, numbered]
      cases st : starts c a with
      | some m' =>
        have m3 : m' < 3 := by
          unfold starts at st; split at st
          · simp at st; omega
          split at st
          · simp at st; omega
          split at st
          · simp at st; omega
          · simp at st
        have mn : (m'.toUInt64).toNat = m' := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
        have m0 : (m'.toUInt64 == 0) = decide (m' = 0) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, mn]; rfl
        have m4 : (m'.toUInt64 != 3) = true := by
          simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, mn, UInt64.reduceToNat]; omega
        have p0 : (bget g 6 == 0) = decide (c.p = false) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, s.p]
        have kk : (if (m'.toUInt64 == 0 && bget g 6 == 0) = true then bget g 2 else u K) = u (if m' = 0 ∧ c.p = false then c.start else K) := by
          rw [m0, p0]
          by_cases q : m' = 0 ∧ c.p = false
          · rw [if_pos (by simp [q]), if_pos q, s.start]
          · rw [if_neg (by simpa using q), if_neg q]
        have kl : -1099511627776 ≤ (if m' = 0 ∧ c.p = false then c.start else K) := by
          have := s.sle.1; split <;> omega
        have kb : (if m' = 0 ∧ c.p = false then c.start else K) + r.length * 1073741824 < 6917529027641081856 := by
          have := s.sle.2
          have : r.length ≤ 2 ^ 32 := by omega
          split <;> omega
        simp only [m4, if_true]
        rw [kk, ih r h3 n _ _ _ 0 p1 p2 p3 _ h5 (by omega) (by omega) (by rw [mn]; exact m3) kl kb (by simp; omega) hu hv hw, mn]
        simp [put]
      | none =>
        have t := s.types m.toNat hm
        have mm : m.toNat.toUInt64 = m := by apply UInt64.toNat_inj.1; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
        rw [mm] at t
        simp only [show ((3 : UInt64) != 3) = false from rfl, Bool.false_eq_true, if_false, t]
        have b1 : (b + 1).toNat = b.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        have av : (if i < lineEnd (len' x) x i e then (0 : UInt64) else b + 1).toNat = if a = [] then b.toNat + 1 else 0 := by
          by_cases q : a = []
          · rw [if_neg (fun w => hne.1 w q), if_pos q, b1]
          · rw [if_pos (hne.2 q), if_neg q]; rfl
        have al : a.length < len' x := by omega
        have lk := look_eq h4 al (kindOf c) p1 p2 p3 hu hv hw m hm
        simp only [] at lk
        obtain ⟨lu, lv, lw, lok⟩ := lk
        generalize look x i (lineEnd (len' x) x i e) (styleCode (kindOf c m.toNat)) m p1 p2 p3 = sn at lu lv lw lok ⊢
        have cond : ((styleCode (kindOf c m.toNat) == 2 && (decide (i < lineEnd (len' x) x i e) || decide (bget g 3 ≤ (if i < lineEnd (len' x) x i e then (0 : UInt64) else b + 1))))
              || styleCode (kindOf c m.toNat) == 1 && decide (i < lineEnd (len' x) x i e) || sn.ok == 1) = true ↔
            wants (kindOf c m.toNat) c.l (if a = [] then b.toNat + 1 else 0) a = true := by
          have le : (bget g 3 ≤ (if a ≠ [] then (0 : UInt64) else b + 1)) ↔ c.l ≤ if a = [] then b.toNat + 1 else 0 := by
            rw [UInt64.le_iff_toNat_le, s.l]
            by_cases q : a = []
            · rw [if_neg (fun w => w q), if_pos q, b1]
            · rw [if_pos q, if_neg q]; rfl
          rw [lok]
          cases kindOf c m.toNat with
          | all => simp only [styleCode, wants, oneIf, hne, le, show ((2 : UInt64) == 2) = true from rfl, show ((2 : UInt64) == 1) = false from rfl,
              Bool.true_and, Bool.false_and, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false]
          | text => simp only [styleCode, wants, oneIf, hne, show ((1 : UInt64) == 2) = false from rfl, show ((1 : UInt64) == 1) = true from rfl,
              Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, decide_eq_true_eq, show ((0 : UInt64) == 1) = false from rfl, Bool.false_eq_true, if_false]
          | none => simp [styleCode, wants, oneIf]
          | pat p => cases q : decide (Contains p a) <;> simp [styleCode, wants, oneIf, q]
        have next : K + r.length * 1073741824 < 6917529027641081856 := by omega
        have st' := s.stle
        have kd : u K + bget g 1 = u (K + c.step) := by
          apply UInt64.toNat_inj.1
          rw [UInt64.toNat_add, s.step, u_nat, u_nat]; omega
        have ks : K < 6917529027641081856 := by omega
        by_cases q : wants (kindOf c m.toNat) c.l (if a = [] then b.toNat + 1 else 0) a = true
        · rw [if_pos (cond.2 q), if_pos q, kd, ih r h3 n _ m _ 0 sn.u sn.v sn.w _ h5 (by omega) (by omega) hm (by omega) (by omega) (by simp; omega) lu lv lw]
          simp [copy_all h4, sep_eq s, numOut_eq s K ⟨by omega, ks⟩, put]
        · rw [if_neg (fun w => q (cond.1 w)), if_neg q, ih r h3 n _ m K _ sn.u sn.v sn.w _ h5 (by omega) (by omega) hm hK next (by rw [av]; split <;> omega) lu lv lw, av]
          simp [copy_all h4, put]
/-- the last value of the letter `q` -/
theorem placeOf_eq {x F} (q : UInt8) (hq : q ∉ F) (l : List (UInt8 × List UInt8)) : ∀ (n : Nat) (k r : UInt64) (s t : Buf), Listed x F l t → k.toNat = s.length → (s ++ t).length < 2 ^ 60 → l.length < n →
    match valueOf q l with
    | none => placeOf n q.toUInt64 k r (s ++ t) = r
    | some a => placeOf n q.toUInt64 k r (s ++ t) ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x (placeOf n q.toUInt64 k r (s ++ t)) j a ∧ rd x j = 0 := by
  induction l with
  | nil =>
    intro n k r s t h hk hl hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have : t = [] := h
    subst this; simp only [valueOf]; rw [placeOf, if_neg (by rw [lt64, size_at _ hl, hk]; simp)]
  | cons o l ih =>
    intro n k r s t h hk hl hn
    obtain ⟨d, a⟩ := o
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨p, t', rfl, hp, h'⟩ := h
    have l2 : s.length + 2 ≤ (s ++ d.toUInt64 :: p :: t').length := by simp
    have k1 : (k + 1).toNat = (s ++ [d.toUInt64]).length := by rw [add_nat _ _ (by simp; omega)]; simp [hk]
    have g1 : bget (s ++ d.toUInt64 :: p :: t') k = d.toUInt64 := bget_at s _ _ rfl hk
    have g2 : bget (s ++ d.toUInt64 :: p :: t') (k + 1) = p := bget_at (b := s ++ d.toUInt64 :: p :: t') (i := k + 1) (s ++ [d.toUInt64]) p t' (by simp) k1
    have e : (d.toUInt64 == q.toUInt64) = decide (d = q) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]⟩
    have rest := ih n (k + 2) (if (d.toUInt64 == q.toUInt64) = true then p else r) (s ++ [d.toUInt64, p]) t' h'
      (by simp at hl; rw [add_nat _ _ (by simp; omega)]; simp [hk]) (by simpa using hl) (by simpa using hn)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at rest
    rw [placeOf, if_pos (by rw [lt64, size_at _ hl, hk]; simp), g1, g2, valueOf]
    cases hv : valueOf q l with
    | some a' => rw [hv] at rest; exact rest
    | none =>
      rw [hv] at rest
      simp only []
      rw [rest, e]
      by_cases c : d = q
      · subst c
        obtain ⟨p0, a0, j, sj, z⟩ := hp hq
        rw [if_pos rfl, if_pos (by simp)]
        exact ⟨fun w => by rw [w] at p0; simp at p0, a0, j, sj, z⟩
      · rw [if_neg c, if_neg (by simpa using c)]
set_option maxHeartbeats 1000000 in
theorem nl_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have hg := all_eq (f := 0x1000000000000) (w := 0xc8535400000000) (F := [112]) (W := [98, 104, 102, 100, 108, 110, 119, 115, 118, 105]) h (masked _ _ (by decide)) (masked _ _ (by decide))
  have hi := stdin_at hf h
  have hb := (block_at h).1
  have hc := options_count [112] [98, 104, 102, 100, 108, 110, 119, 115, 118, 105] [] args
  generalize block args fs inp = x at *
  have hx := hb.le
  simp only [UInt64.reduceToNat] at hx
  rw [m, spec]
  simp only []
  generalize getAll (len' x) x 1 (argsEnd x) 281474976710656 56386615584489472 0 bnew = g at *
  match ho : options [112] [98, 104, 102, 100, 108, 110, 119, 115, 118, 105] [] args with
  | none =>
    rw [ho] at hg; have hg : g.ops = 0 := hg
    have : ¬ argsEnd x = 0 := fun q => by rw [q] at hx; simp at hx
    rw [if_pos (by rw [hg]; simpa using Ne.symm this)]; rfl
  | some (l, o :: ops) =>
    rw [ho] at hg
    have : g.ops ≠ argsEnd x := fun q => by simpa using (ops_end hg.2.1).1 q
    rw [if_pos (by simpa using this)]; rfl
  | some (l, []) =>
    rw [ho] at hg
    obtain ⟨_, g2, _, t, t1, t2⟩ := hg
    have ge : g.ops = argsEnd x := g2.nil_eq
    have hl : l.length ≤ (words args).length := by have := hc l [] ho; simpa using this
    have tl := listed_len l t t2
    have tb : g.b = t := by rw [t1]; rfl
    have tlen : t.length < 2 ^ 60 := by have := hx.2.2; have := hx.2.1; omega
    have ln : l.length < len' x := by unfold len'; have := hx.2.1; omega
    have pl : ∀ (q : UInt8), q ∉ ([112] : List UInt8) → match valueOf q l with
        | none => placeOf (len' x) q.toUInt64 0 0 g.b = 0
        | some a => placeOf (len' x) q.toUInt64 0 0 g.b ≠ 0 ∧ 0 ∉ a ∧ ∃ j, Seg x (placeOf (len' x) q.toUInt64 0 0 g.b) j a ∧ rd x j = 0 := by
      intro q hq
      have := placeOf_eq q hq l (len' x) 0 0 [] t t2 rfl (by simpa using tlen) ln
      rw [tb]; simpa using this
    have numv : ∀ (q : UInt8) (d : UInt64), q ∉ ([112] : List UInt8) → (value x q.toUInt64 d g.b).toNat = (numberOr d.toNat (valueOf q l)).getD 2199023255552 := by
      intro q d hq
      have p := pl q hq
      rw [value]
      cases v : valueOf q l with
      | none => rw [v] at p; simp only [] at p; rw [if_pos (by simpa using p)]; rfl
      | some a =>
        rw [v] at p; obtain ⟨p0, a0, j, sj, z⟩ := p
        rw [if_neg (by simpa using p0), num_eq a0 sj z]; rfl
    have sgn : ∃ (neg : Bool) (mv : UInt64) (mag : Option Nat),
        (if (placeOf (len' x) 118 0 0 g.b == 0) = true then (0 : UInt64) else if (rd x (placeOf (len' x) 118 0 0 g.b) == 45) = true then 1 else 0) = (if neg then 1 else 0) ∧
        (if neg then num x (placeOf (len' x) 118 0 0 g.b + 1) else value x 118 1 g.b) = mv ∧ mv.toNat = mag.getD 2199023255552 ∧
        startOf (valueOf 118 l) = mag.map (fun n => if neg then -(n : Int) else (n : Int)) := by
      have p := pl 118 (by decide)
      have hv := numv 118 1 (by decide)
      simp only [show UInt8.toUInt64 118 = 118 from rfl, show UInt64.toNat 1 = 1 from rfl] at p hv
      have plain : ∀ w : Option (List UInt8), (∀ r, w ≠ some (45 :: r)) → startOf w = (numberOr 1 w).map (fun n => (n : Int)) := by
        intro w h; unfold startOf; split
        · exact absurd rfl (h _)
        · rfl
      cases v : valueOf 118 l with
      | none =>
        rw [v] at p hv; simp only [] at p
        exact ⟨false, _, numberOr 1 none, by rw [p]; rfl, rfl, hv, plain none (by simp)⟩
      | some a =>
        rw [v] at p hv; obtain ⟨p0, a0, j, sj, z⟩ := p
        have e45 : ∀ c : UInt8, (c.toUInt64 = 45) = (c = 45) := fun c =>
          propext ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]; rfl⟩
        have first : (rd x (placeOf (len' x) 118 0 0 g.b) == 45) = true ↔ ∃ r, a = 45 :: r := by
          generalize placeOf (len' x) 118 0 0 g.b = pp at sj ⊢
          cases a with
          | nil => cases sj.nil_eq; simp [z]
          | cons c r =>
            obtain ⟨_, g1, _, _⟩ := sj.cons
            rw [g1]; simp [e45]
        have pz : ¬ (placeOf (len' x) 118 0 0 g.b == 0) = true := by simpa using p0
        by_cases q : ∃ r, a = 45 :: r
        · obtain ⟨r, rfl⟩ := q
          have q1 := first.2 ⟨r, rfl⟩
          generalize placeOf (len' x) 118 0 0 g.b = pp at sj pz q1 ⊢
          obtain ⟨_, _, g2, _⟩ := sj.cons
          have r0 : 0 ∉ r := fun w => a0 (List.mem_cons_of_mem _ w)
          exact ⟨true, _, numberOr 1 (some r), by rw [if_neg pz, if_pos q1]; rfl, rfl, num_eq r0 g2 z, rfl⟩
        · exact ⟨false, _, numberOr 1 (some a), by rw [if_neg pz, if_neg (fun w => q (first.1 w))]; rfl, rfl, hv,
            plain (some a) (fun r w => q ⟨r, by injection w⟩)⟩
    have kindv : ∀ (q : UInt8) (d : UInt8) (dd : UInt64), q ∉ ([112] : List UInt8) → d ∈ ([97, 116, 110] : List UInt8) → (∀ t, styleOf (some [d]) 0 = some t → dd = styleCode t) →
        match styleOf (valueOf q l) d with
        | some t => style x q.toUInt64 dd g.b = styleCode t ∧ wrong (styleCode t) (pattern x q.toUInt64 g.b) = 0 ∧ Holds t (pattern x q.toUInt64 g.b)
        | Option.none => style x q.toUInt64 dd g.b = 4 ∨ wrong (style x q.toUInt64 dd g.b) (pattern x q.toUInt64 g.b) = 1 := by
      intro q d dd hq hd hdd
      have p := pl q hq
      have dv : styleOf (some [d]) 0 = styleOf Option.none d := rfl
      cases v : valueOf q l with
      | none =>
        rw [v] at p; simp only [] at p
        have st : style x q.toUInt64 dd g.b = dd := by rw [style, p]; rfl
        have pt : pattern x q.toUInt64 g.b = bnew := by rw [pattern, p]; rfl
        obtain ⟨t, t1, t2⟩ : ∃ t, styleOf Option.none d = some t ∧ ∀ p, t ≠ .pat p := by
          simp at hd; rcases hd with rfl | rfl | rfl
          · exact ⟨.all, rfl, fun _ => by simp⟩
          · exact ⟨.text, rfl, fun _ => by simp⟩
          · exact ⟨Sty.none, rfl, fun _ => by simp⟩
        rw [t1]; simp only []
        have e := hdd t (dv.trans t1)
        refine ⟨by rw [st, e], ?_, fun p w => absurd w (t2 p)⟩
        have : (styleCode t == 3) = false := by cases t <;> first | rfl | exact absurd rfl (t2 _)
        rw [wrong, this]; rfl
      | some a =>
        rw [v] at p; obtain ⟨p0, a0, j, sj, z⟩ := p
        have st : style x q.toUInt64 dd g.b = styleNum a := by
          rw [style]; simp only [beq_iff_eq, p0, if_false]
          generalize placeOf (len' x) q.toUInt64 0 0 g.b = pp at sj ⊢
          match a, sj, a0 with
          | [], sj, _ => cases sj.nil_eq; simp [z, styleNum]
          | b :: r, sj, a0 =>
            obtain ⟨_, g2', g3, _⟩ := sj.cons
            have hb0 : b ≠ 0 := by simp at a0; exact Ne.symm a0.1
            have nz : ¬ b.toUInt64 = 0 := by simp [zero8, hb0]
            have e112 : (b.toUInt64 = 112) = (b = 112) := propext ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]; rfl⟩
            simp only [g2', nz, e112, styleNum]
            by_cases c : b = 112
            · simp [c]
            rw [if_neg c, if_neg c]
            cases r with
            | nil =>
              rw [show pp + 1 = j from g3.nil_eq, z]
              simp only [bne_self_eq_false, Bool.or_false, decide_false, Bool.false_eq_true, if_false, ne_eq, not_true_eq_false]
              by_cases b1 : b = 97
              · subst b1; rfl
              by_cases b2 : b = 116
              · subst b2; rfl
              by_cases b3 : b = 110
              · subst b3; rfl
              simp [eqn, b1, b2, b3]
            | cons c2 r =>
              obtain ⟨_, k1, _, _⟩ := g3.cons
              have hc0 : c2 ≠ 0 := by simp at a0; exact Ne.symm a0.2.1
              have : ¬ c2.toUInt64 = 0 := by simp [zero8, hc0]
              simp [k1, this]
        cases a with
        | nil => simp only [styleNum] at st; simp only [styleOf, Option.getD_some]; exact .inl st
        | cons b r =>
          simp only [styleNum] at st
          simp only [styleOf, Option.getD_some]
          by_cases c : b = 112
          case neg =>
            rw [if_neg c] at st ⊢
            have pt : pattern x q.toUInt64 g.b = bnew := by
              rw [pattern]; simp only [beq_iff_eq, p0, if_false]
              obtain ⟨_, g2', _, _⟩ := sj.cons
              rw [if_pos (by rw [g2', bne_iff_ne]; exact fun w => c (UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat w)))]
            by_cases r0 : r = []
            case neg => rw [if_pos r0] at st ⊢; exact .inl st
            rw [if_neg (by simpa using r0)] at st ⊢
            have plain : ∀ (t : Sty), (∀ p, t ≠ .pat p) → style x q.toUInt64 dd g.b = styleCode t →
                style x q.toUInt64 dd g.b = styleCode t ∧ wrong (styleCode t) (pattern x q.toUInt64 g.b) = 0 ∧ Holds t (pattern x q.toUInt64 g.b) := by
              intro t t2 e
              have : (styleCode t == 3) = false := by cases t <;> first | rfl | exact absurd rfl (t2 _)
              exact ⟨e, by rw [wrong, this]; rfl, fun p w => absurd w (t2 p)⟩
            by_cases b1 : b = 97
            · rw [if_pos b1] at st ⊢; exact plain .all (fun _ => by simp) st
            rw [if_neg b1] at st ⊢
            by_cases b2 : b = 116
            · rw [if_pos b2] at st ⊢; exact plain .text (fun _ => by simp) st
            rw [if_neg b2] at st ⊢
            by_cases b3 : b = 110
            · rw [if_pos b3] at st ⊢; exact plain Sty.none (fun _ => by simp) st
            rw [if_neg b3] at st ⊢; exact .inl st
          rw [if_pos c] at st ⊢
          -- the pattern behind the p
          obtain ⟨_, g2', g3, _⟩ := sj.cons
          have r0 : 0 ∉ r := fun w => a0 (List.mem_cons_of_mem _ w)
          have short : r.length ≤ x.length := by have := g3.size; have := g3.le; omega
          have xs : x.length < 2 ^ 32 := by have := hx.2.2; have := hx.2.1; omega
          have pat : pattern x q.toUInt64 g.b = readStyle1 x 0 0 (placeOf (len' x) q.toUInt64 0 0 g.b + 1) [7] := by
            rw [pattern]; simp only [beq_iff_eq, p0, if_false]
            rw [if_neg (by rw [g2', c]; decide)]; rfl
          have pos : 0 < (placeOf (len' x) q.toUInt64 0 0 g.b + 1).toNat := by
            have := g3.2.1; have := g3.le
            have e : (placeOf (len' x) q.toUInt64 0 0 g.b + 1).toNat = (placeOf (len' x) q.toUInt64 0 0 g.b).toNat + 1 := by
              have := sj.size; have := sj.le; simp at this; rw [add_nat _ _ (by simp; omega)]; rfl
            omega
          have rd := readStyle1_eq (x := x) (p := placeOf (len' x) q.toUInt64 0 0 g.b + 1) (j := j) (a := r) (pre := []) (b := [7]) (P := Pat.nothing) false .basic (2 ^ 57) ⟨by simp; omega, by omega, by omega⟩ pos g3 r0 z ⟨[7], num_nothing, rfl⟩
          rw [show Kind.code .basic = 0 from rfl, show oneIf false = 0 from rfl] at rd
          rw [← pat] at rd
          cases pr : patternOf .basic false r with
          | none =>
            rw [pr] at rd; have rd : _ = _ := rd
            simp only []; refine .inr ?_
            rw [st, rd]; rfl
          | some P =>
            rw [pr] at rd; simp only [Option.map_some] at rd; simp only []
            rcases rd with ⟨e, big⟩ | ⟨ml, lp, num, e⟩
            · simp only [room, List.length_nil] at big
              rw [if_pos (by omega)]; refine .inr ?_
              rw [st, e]; rfl
            have len := num.2; simp only [room] at len
            rw [List.nil_append] at e
            have sz : (bsize (pattern x q.toUInt64 g.b)).toNat = lp.length := by
              rw [e, size_at]
              rw [e] at ml; omega
            have sp : (bsize (pattern x q.toUInt64 g.b) == 0) = false := by
              rw [beq_eq_false_iff_ne, ne_eq, ← UInt64.toNat_inj, sz]; show ¬ _ = 0; have := num.2; simp only [room] at this; omega
            by_cases big : 65536 < 5 + room P
            · rw [if_pos big]; refine .inr ?_
              have : 65536 < bsize (pattern x q.toUInt64 g.b) + 4 := by
                rw [lt64, add_nat _ _ (by rw [sz]; have := congrArg List.length e; simp; omega), sz]; simp; omega
              rw [st, wrong, sp]; simp [this]
            rw [if_neg big]; simp only []
            have fit : ¬ 65536 < bsize (pattern x q.toUInt64 g.b) + 4 := by
              rw [lt64, add_nat _ _ (by rw [sz]; simp; omega), sz]; simp; omega
            refine ⟨st, by rw [wrong, sp]; simp [fit], fun P' w => ?_⟩
            cases w
            refine ⟨(Pat.alt .nothing P).build, ⟨⟨lp, num.1, by rw [e]; simp, by rw [sz]; simp, by omega⟩, by rw [e]; omega⟩, fun _ => rfl⟩
    have fmtv : format x g.b = match format? (valueOf 110 l) with | some f => f.toUInt64 | none => 3 := by
      have p := pl 110 (by decide)
      simp only [show UInt8.toUInt64 110 = 110 from rfl] at p
      rw [format, format?]
      cases v : valueOf 110 l with
      | none => rw [v] at p; simp only [] at p; rw [p]; rfl
      | some a =>
        rw [v] at p; obtain ⟨p0, a0, j, sj, z⟩ := p
        simp only [beq_iff_eq, p0, if_false, Option.getD_some]
        generalize placeOf (len' x) 110 0 0 g.b = pp at sj ⊢
        have e2 : pp + 1 + 1 = pp + 2 := by rw [UInt64.add_assoc]; rfl
        have eq8 : ∀ (u : UInt8) (w : UInt8), (u.toUInt64 = w.toUInt64) = (u = w) := fun u w => propext
          ⟨fun h => UInt8.toNat_inj.1 (by simpa using congrArg UInt64.toNat h), fun h => by rw [h]⟩
        match a, sj, a0 with
        | [], sj, _ => cases sj.nil_eq; simp [z]
        | [b], sj, a0 =>
          obtain ⟨_, g2', g3, _⟩ := sj.cons
          rw [g2', show pp + 1 = j from g3.nil_eq, z]; simp
        | [b, c], sj, a0 =>
          obtain ⟨_, k1, k2, _⟩ := sj.cons
          obtain ⟨_, k3, k4, _⟩ := k2.cons
          rw [e2] at k4
          have hb0 : ¬ b.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.1
          have hc0 : ¬ c.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.2
          rw [k1, k3, show pp + 2 = j from k4.nil_eq, z]
          simp only [hb0, hc0, bne_self_eq_false, Bool.or_false, decide_false, Bool.or_self, if_false, Bool.false_eq_true, List.cons.injEq, and_true]
          have f1 : (b.toUInt64 = 114) = (b = 114) := eq8 b 114
          have f2 : (b.toUInt64 = 108) = (b = 108) := eq8 b 108
          have f3 : (c.toUInt64 = 110) = (c = 110) := eq8 c 110
          have f4 : (c.toUInt64 = 122) = (c = 122) := eq8 c 122
          by_cases b1 : b = 114 <;> by_cases b2 : b = 108 <;> by_cases c1 : c = 110 <;> by_cases c2 : c = 122 <;>
            simp_all (config := { decide := true })
        | b :: c :: d :: rest, sj, a0 =>
          obtain ⟨_, k1, k2, _⟩ := sj.cons
          obtain ⟨_, k3, k4, _⟩ := k2.cons
          rw [e2] at k4
          have hd0 : ¬ d.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.2.2.1
          rw [if_pos (by rw [k4.cons.2.1]; simp [hd0])]
          simp
    have delv : delim x g.b = match delim? (valueOf 100 l) with | some (a, b) => a.toUInt64 + 256 * b.toUInt64 | none => 0 := by
      have p := pl 100 (by decide)
      simp only [show UInt8.toUInt64 100 = 100 from rfl] at p
      rw [delim, delim?]
      cases v : valueOf 100 l with
      | none => rw [v] at p; simp only [] at p; rw [p]; rfl
      | some a =>
        rw [v] at p; obtain ⟨p0, a0, j, sj, z⟩ := p
        simp only [beq_iff_eq, p0, if_false, Option.getD_some]
        generalize placeOf (len' x) 100 0 0 g.b = pp at sj ⊢
        have e2 : pp + 1 + 1 = pp + 2 := by rw [UInt64.add_assoc]; rfl
        match a, sj, a0 with
        | [], sj, _ => cases sj.nil_eq; simp [z]
        | [b], sj, a0 =>
          obtain ⟨_, g2', g3, _⟩ := sj.cons
          have hb0 : ¬ b.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0
          rw [g2', show pp + 1 = j from g3.nil_eq, z]; simp only [hb0, if_false, if_true]; rfl
        | [b, c], sj, a0 =>
          obtain ⟨_, k1, k2, _⟩ := sj.cons
          obtain ⟨_, k3, k4, _⟩ := k2.cons
          rw [e2] at k4
          have hb0 : ¬ b.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.1
          have hc0 : ¬ c.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.2
          rw [k1, k3, show pp + 2 = j from k4.nil_eq, z]; simp only [hb0, hc0, if_false, if_true]
        | b :: c :: d :: rest, sj, a0 =>
          obtain ⟨_, k1, k2, _⟩ := sj.cons
          obtain ⟨_, k3, k4, _⟩ := k2.cons
          rw [e2] at k4
          have hb0 : ¬ b.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.1
          have hc0 : ¬ c.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.2.1
          have hd0 : ¬ d.toUInt64 = 0 := by simp [zero8]; simp at a0; exact Ne.symm a0.2.2.1
          rw [k1, k3, k4.cons.2.1]; simp only [hb0, hc0, hd0, if_false]
    have kth := kindv 104 110 0 (by decide) (by decide) (fun t h => by cases h; rfl)
    have ktb := kindv 98 116 1 (by decide) (by decide) (fun t h => by cases h; rfl)
    have ktf := kindv 102 110 0 (by decide) (by decide) (fun t h => by cases h; rfl)
    have hw : (value x 119 6 g.b).toNat = _ := numv 119 6 (by decide)
    obtain ⟨neg, mv, mag, sg1, sg2, hv, sg3⟩ := sgn
    have hd : (value x 105 1 g.b).toNat = _ := numv 105 1 (by decide)
    have hlb : (value x 108 1 g.b).toNat = _ := numv 108 1 (by decide)
    simp only [show UInt8.toUInt64 104 = 104 from rfl, show UInt8.toUInt64 98 = 98 from rfl, show UInt8.toUInt64 102 = 102 from rfl] at kth ktb ktf
    simp only [show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 1 = 1 from rfl] at hw hd hlb
    have sp := pl 115 (by decide)
    simp only [show UInt8.toUInt64 115 = 115 from rfl] at sp
    have fp := flagIn_eq 112 l (len' x) 0 [] t t2 rfl (by simpa using tlen) ln
    simp only [List.nil_append, ← tb, show UInt8.toUInt64 112 = 112 from rfl] at fp
    have ne1 : ((if neg then (1 : UInt64) else 0) == 1) = neg := by cases neg <;> rfl
    rw [if_neg (by simp [ge]), fmtv, delv, fp]
    simp only [sg1, ne1, sg2]
    rw [sg3]
    generalize value x 119 6 g.b = w at *; generalize value x 105 1 g.b = d at *; generalize value x 108 1 g.b = lb at *
    -- a type, the format and the delimiter that are wrong
    have no : ∀ (t : UInt64) (p : Buf), (t = 4 ∨ wrong t p = 1) → t == 4 ∨ wrong t p == 1 := fun t p h =>
      h.imp (fun q => by simp [q]) (fun q => by simp [q])
    have code4 : ∀ t, (styleCode t == 4) = false := fun t => by cases t <;> rfl
    cases h1 : styleOf (valueOf 104 l) 110 with
    | none =>
      rw [h1] at kth; simp only [] at kth
      refine Eq.trans (b := put [] 1) ?_ (by cases styleOf (valueOf 98 l) 116 <;> cases styleOf (valueOf 102 l) 110 <;> cases format? (valueOf 110 l) <;> cases delim? (valueOf 100 l) <;> rfl)
      rcases kth with q | q
      · rw [if_pos (by simp [q])]
      · have both : ∀ (c d : Bool) (a b : List UInt8), d = true → (if c = true then a else if d = true then a else b) = a := by
          intro c d a b h; subst h; cases c <;> rfl
        exact both _ _ _ _ (by simp [q])
    | some th => ?_
    rw [h1] at kth; obtain ⟨k1, w1, o1⟩ := kth
    cases h2 : styleOf (valueOf 98 l) 116 with
    | none =>
      rw [h2] at ktb; simp only [] at ktb
      refine Eq.trans (b := put [] 1) ?_ (by cases styleOf (valueOf 98 l) 116 <;> cases styleOf (valueOf 102 l) 110 <;> cases format? (valueOf 110 l) <;> cases delim? (valueOf 100 l) <;> rfl)
      rcases ktb with q | q
      · rw [if_pos (by simp [q])]
      · have both : ∀ (c d : Bool) (a b : List UInt8), d = true → (if c = true then a else if d = true then a else b) = a := by
          intro c d a b h; subst h; cases c <;> rfl
        exact both _ _ _ _ (by simp [q])
    | some tyb => ?_
    rw [h2] at ktb; obtain ⟨k2, w2', o2⟩ := ktb
    cases h3 : styleOf (valueOf 102 l) 110 with
    | none =>
      rw [h3] at ktf; simp only [] at ktf
      refine Eq.trans (b := put [] 1) ?_ (by cases styleOf (valueOf 98 l) 116 <;> cases styleOf (valueOf 102 l) 110 <;> cases format? (valueOf 110 l) <;> cases delim? (valueOf 100 l) <;> rfl)
      rcases ktf with q | q
      · rw [if_pos (by simp [q])]
      · have both : ∀ (c d : Bool) (a b : List UInt8), d = true → (if c = true then a else if d = true then a else b) = a := by
          intro c d a b h; subst h; cases c <;> rfl
        exact both _ _ _ _ (by simp [q])
    | some tyf => ?_
    rw [h3] at ktf; obtain ⟨k3, w3, o3⟩ := ktf
    rw [k1, k2, k3]
    simp only [w1, w2', w3, show ((0 : UInt64) == 1) = false from rfl, Bool.or_false, Bool.false_eq_true, if_false]
    cases h4 : format? (valueOf 110 l) with
    | none => simp only [code4, beq_self_eq_true, Bool.true_or, Bool.or_true, if_true]; rfl
    | some f => ?_
    have f3 : f < 3 := by
      unfold format? at h4; simp only [] at h4; split at h4
      · simp at h4; omega
      split at h4
      · simp at h4; omega
      split at h4
      · simp at h4; omega
      · simp at h4
    have fn : (f.toUInt64).toNat = f := by rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
    have fne : (f.toUInt64 == 3) = false := by
      rw [beq_eq_false_iff_ne]; intro q; have := congrArg UInt64.toNat q; rw [fn] at this; simp at this; omega
    cases h5 : delim? (valueOf 100 l) with
    | none => simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, if_true]; rfl
    | some two => ?_
    obtain ⟨one, two⟩ := two
    -- the two delimiter characters are not 0
    have nz : one ≠ 0 := by
      unfold delim? at h5
      have p := pl 100 (by decide)
      cases v100 : valueOf 100 l with
      | none => rw [v100] at h5; simp at h5; rw [← h5.1]; decide
      | some a =>
        rw [v100] at h5 p; obtain ⟨_, a0, _⟩ := p
        simp only [Option.getD_some] at h5
        match a, a0, h5 with
        | [b], a0, h5 => simp at h5 a0; rw [← h5.1]; exact Ne.symm a0
        | [b, c], a0, h5 => simp at h5 a0; rw [← h5.1]; exact Ne.symm a0.1
    have one256 := one.toNat_lt; have two256 := two.toNat_lt
    have qn : (one.toUInt64 + 256 * two.toUInt64).toNat = one.toNat + 256 * two.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]; omega
    have o0 : 0 < one.toNat := Nat.pos_of_ne_zero fun q => nz (UInt8.toNat_inj.1 q)
    have qne : (one.toUInt64 + 256 * two.toUInt64 == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro q; have := congrArg UInt64.toNat q; rw [qn] at this; simp at this; omega
    have q1 : (one.toUInt64 + 256 * two.toUInt64) &&& 255 = one.toUInt64 := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_and, qn, show UInt64.toNat 255 = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, UInt8.toNat_toUInt64]; omega
    have q2 : (one.toUInt64 + 256 * two.toUInt64) >>> 8 = two.toUInt64 := by
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_shiftRight, qn, show UInt64.toNat 8 % 64 = 8 from rfl, Nat.shiftRight_eq_div_pow, UInt8.toNat_toUInt64]; omega
    simp only [code4, fne, qne, Bool.false_or, Bool.or_false]
    have w0 : (w = 0) ↔ w.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
    have l0 : (lb = 0) ↔ lb.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
    have nw := numberTo_eq (t := w) (M := 4096) (d := 6) (a := valueOf 119 l) (by decide) hw
    have nl := numberTo_eq (t := lb) (M := 1073741824) (d := 1) (a := valueOf 108 l) (by decide) hlb
    simp only [show UInt64.toNat 4096 = 4096 from rfl, show UInt64.toNat 1073741824 = 2 ^ 30 from rfl] at nw nl
    have bad : ∀ (c : Prop) [Decidable c] (P : Bool) (a b : List UInt8), P = true → (if P = true then a else b) = a := fun _ _ P a b h => by rw [if_pos h]
    have test : (w == 0 || decide (4096 < w) || decide (1099511627776 < mv) || decide (1073741824 < d) || lb == 0 || decide (1073741824 < lb)) =
        ((w == 0 || decide (4096 < w)) || decide (1099511627776 < mv) || decide (1073741824 < d) || (lb == 0 || decide (1073741824 < lb))) := by
      simp only [Bool.or_assoc]
    rw [test]
    rcases nw with ⟨nw, w1, w2, wf⟩ | ⟨nw, wf⟩
    case inr => rw [nw]; simp only [wf, Bool.true_or, if_true]; rfl
    rcases nl with ⟨nl, l1, l2, lf⟩ | ⟨nl, lf⟩
    case inr =>
      rw [nl]; simp only [lf, Bool.or_true, if_true]
      cases mag <;> cases numberOr 1 (valueOf 105 l) <;> simp [put]
    rw [nw, nl]
    simp only [wf, lf, Bool.false_or, Bool.or_false]
    cases n2 : mag with
    | none =>
      rw [n2] at hv; simp at hv
      rw [if_pos (by simp [lt64, hv])]; rfl
    | some k => ?_
    cases n3 : numberOr 1 (valueOf 105 l) with
    | none =>
      rw [n3] at hd; simp at hd
      rw [if_pos (by simp [lt64, hd])]; rfl
    | some step => ?_
    rw [n2] at hv; rw [n3] at hd; simp only [Option.getD_some] at hv hd
    have abs : (if neg then -(k : Int) else (k : Int)).natAbs = k := by cases neg <;> simp
    have spec_start : Option.map (fun n => if neg = true then -n else n) (do let a ← some k; pure (a : Int)) = some (if neg = true then -(k : Int) else (k : Int)) := by
      cases neg <;> rfl
    by_cases range : k ≤ 2 ^ 40 ∧ step ≤ 2 ^ 30
    case neg =>
      rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, lt64, hv, hd, UInt64.reduceToNat]; omega)]
      rw [spec_start]; simp only []; rw [abs, if_neg range]; rfl
    rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, lt64, hv, hd, UInt64.reduceToNat]; omega), spec_start]
    simp only []
    rw [abs, if_pos range]
    have start : (if neg = true then 0 - mv else mv) = u (if neg then -(k : Int) else (k : Int)) := by
      apply UInt64.toNat_inj.1
      rw [u_nat]
      cases neg
      · simp only [Bool.false_eq_true, if_false, hv]; omega
      · simp only [if_true, UInt64.toNat_sub, UInt64.reduceToNat, hv]; omega
    have kk : -1099511627776 ≤ (if neg then -(k : Int) else (k : Int)) ∧ (if neg then -(k : Int) else (k : Int)) ≤ 1099511627776 := by
      cases neg <;> simp <;> omega
    rw [start]
    generalize (if neg then -(k : Int) else (k : Int)) = K0 at kk ⊢
    have argp : (bget (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew w) (u K0)) d) lb) 0) 0) 0) 0) 0) 0) 0) 0) = w := rfl
    have e115 : (placeOf (len' x) 115 0 0 g.b = 0 ∧ (valueOf 115 l).getD [9] = [9]) ∨
        (placeOf (len' x) 115 0 0 g.b ≠ 0 ∧ Seg x (placeOf (len' x) 115 0 0 g.b) (argEnd (len' x) x (placeOf (len' x) 115 0 0 g.b)) ((valueOf 115 l).getD [9])) := by
      cases vs : valueOf 115 l with
      | none => rw [vs] at sp; exact .inl ⟨sp, rfl⟩
      | some a =>
        rw [vs] at sp; obtain ⟨p0, a0, j, sj, z⟩ := sp
        exact .inr ⟨p0, by rw [argEnd_eq a a0 (len' x) x _ j sj z sj.fuel]; exact sj⟩
    generalize placeOf (len' x) 115 0 0 g.b = spos at *
    have says : Says x (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew w) d) (u K0)) lb) (styleCode th + 4 * styleCode tyb + 16 * styleCode tyf)) f.toUInt64)
        (if has 112 l then 1 else 0)) spos) (argEnd (len' x) x spos)) one.toUInt64) two.toUInt64)
        ⟨w.toNat, step, K0, lb.toNat, th, tyb, tyf, f, has 112 l, (valueOf 115 l).getD [9], one, two⟩ := by
      refine ⟨rfl, w2, hd, range.2, rfl, kk, rfl, ?_, fn, f3, ?_, e115, rfl, rfl⟩
      · intro s hs
        show ((styleCode th + 4 * styleCode tyb + 16 * styleCode tyf) >>> (s.toUInt64 + s.toUInt64)) &&& 3 = styleCode (kindOf _ s)
        have cc : ∀ a b c : Sty, ((styleCode a + 4 * styleCode b + 16 * styleCode c) >>> ((0 : Nat).toUInt64 + (0 : Nat).toUInt64)) &&& 3 = styleCode a ∧
            ((styleCode a + 4 * styleCode b + 16 * styleCode c) >>> ((1 : Nat).toUInt64 + (1 : Nat).toUInt64)) &&& 3 = styleCode b ∧
            ((styleCode a + 4 * styleCode b + 16 * styleCode c) >>> ((2 : Nat).toUInt64 + (2 : Nat).toUInt64)) &&& 3 = styleCode c := by
          intro a b c
          have r : ∀ a : Sty, styleCode a = 0 ∨ styleCode a = 1 ∨ styleCode a = 2 ∨ styleCode a = 3 := fun a => by cases a <;> simp [styleCode]
          rcases r a with h1 | h1 | h1 | h1 <;> rcases r b with h2 | h2 | h2 | h2 <;> rcases r c with h3 | h3 | h3 | h3 <;> rw [h1, h2, h3] <;> decide
        obtain ⟨c0, c1, c2⟩ := cc th tyb tyf
        match s, hs with
        | 0, _ => exact c0
        | 1, _ => exact c1
        | 2, _ => exact c2
      · show ((if has 112 l then (1 : UInt64) else 0) = 0) ↔ has 112 l = false
        cases has 112 l <;> simp
    simp only [q1, q2]
    generalize pattern x 104 g.b = pu at o1 ⊢; generalize pattern x 98 g.b = pv at o2 ⊢; generalize pattern x 102 g.b = pw at o3 ⊢
    have := go_eq says (len x) inp (len' x) (argsEnd x) 1 K0 0 pu pv pw (put [] 0) hi hi.fuel (by have := hi.le; have := hi.2.1; unfold len'; omega) (by decide) kk.1 (by have := hi.le; have := kk.2; omega) (by have := hi.le; simp; omega) o1 o2 o3
    rw [this]; rfl
