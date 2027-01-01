-- uses: AllOpts Text NumOpt Print
/-- a number as `-n` says it: 0 `rn` (right), 1 `ln` (left), 2 `rz` (right with zeros), `w` wide -/
def numberText (f w k : Nat) : List UInt8 :=
  if f = 0 then padded w k else if f = 1 then digits k ++ List.replicate (w - (digits k).length) 32
  else List.replicate (w - (digits k).length) 48 ++ digits k
/-- `th tb tf`: the lines to number in header, body and footer (97 `a`: all, 116 `t`: those with text, 110 `n`: none);
`one two`: the delimiter characters -/
structure Cfg where
  w : Nat
  step : Nat
  start : Nat
  l : Nat
  th : UInt8
  tb : UInt8
  tf : UInt8
  f : Nat
  p : Bool
  sep : List UInt8
  one : UInt8
  two : UInt8
/-- the section that a line starts: 0 header (the delimiter three times), 1 body (twice), 2 footer (once) -/
def starts (c : Cfg) (a : List UInt8) : Option Nat :=
  if a = [c.one, c.two, c.one, c.two, c.one, c.two] then some 0 else if a = [c.one, c.two, c.one, c.two] then some 1
  else if a = [c.one, c.two] then some 2 else none
def kindOf (c : Cfg) (s : Nat) : UInt8 := if s = 0 then c.th else if s = 1 then c.tb else c.tf
/-- the lines in section `s`, the next number `k`, `b` empty lines in a row without a number. A logical page begins with its
header, so there the numbers start anew (not with -p). A delimiter line gives an empty line. A line without number is written
alone: no number, no separator -/
def numbered (c : Cfg) : Nat → Nat → Nat → List (List UInt8) → List UInt8
  | _, _, _, [] => []
  | s, k, b, a :: t => match starts c a with
    | some s' => [10] ++ numbered c s' (if s' = 0 ∧ c.p = false then c.start else k) 0 t
    | none =>
      let b' := if a = [] then b + 1 else 0
      if kindOf c s = 97 ∧ (a ≠ [] ∨ c.l ≤ b') ∨ kindOf c s = 116 ∧ a ≠ [] then
        numberText c.f c.w k ++ c.sep ++ a ++ [10] ++ numbered c s (k + c.step) 0 t
      else a ++ [10] ++ numbered c s k b' t
def kind (v : Option (List UInt8)) (d : UInt8) : Option UInt8 :=
  match v.getD [d] with
  | [b] => if b ∈ [97, 116, 110] then some b else none
  | _ => none
def format? (v : Option (List UInt8)) : Option Nat :=
  let a := v.getD [114, 110]
  if a = [114, 110] then some 0 else if a = [108, 110] then some 1 else if a = [114, 122] then some 2 else none
def delim? (v : Option (List UInt8)) : Option (UInt8 × UInt8) :=
  match v.getD [92, 58] with
  | [a] => some (a, 58)
  | [a, b] => some (a, b)
  | _ => none
/-- 112 is `p`; 98 `b`, 104 `h`, 102 `f`, 100 `d`, 108 `l`, 110 `n`, 119 `w`, 115 `s`, 118 `v`, 105 `i` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [112] [98, 104, 102, 100, 108, 110, 119, 115, 118, 105] [] args with
  | some (l, []) =>
    match kind (valueOf 104 l) 110, kind (valueOf 98 l) 116, kind (valueOf 102 l) 110, format? (valueOf 110 l), delim? (valueOf 100 l) with
    | some th, some tb, some tf, some f, some (one, two) =>
      match numberTo 4096 6 (valueOf 119 l), numberOr 1 (valueOf 118 l), numberOr 1 (valueOf 105 l), numberTo (2 ^ 30) 1 (valueOf 108 l) with
      | some w, some k, some step, some lb =>
        if k ≤ 2 ^ 40 ∧ step ≤ 2 ^ 30 then
          (0, numbered ⟨w, step, k, lb, th, tb, tf, f, has 112 l, (valueOf 115 l).getD [9], one, two⟩ 1 k 0 (lines inp))
        else (1, [])
      | _, _, _, _ => (1, [])
    | _, _, _, _, _ => (1, [])
  | _ => (1, [])
/-- how the program says a type -/
def code (b : UInt8) : UInt64 := if b = 97 then 2 else if b = 116 then 1 else 0
/-- what the buffer `g` of the program says -/
structure Says (x : List UInt8) (g : Buf) (c : Cfg) : Prop where
  w : (bget g 0).toNat = c.w
  wle : c.w ≤ 4096
  step : (bget g 1).toNat = c.step
  stle : c.step ≤ 2 ^ 30
  start : (bget g 2).toNat = c.start
  sle : c.start ≤ 2 ^ 40
  l : (bget g 3).toNat = c.l
  types : ∀ s : Nat, s < 3 → (bget g 4 >>> (s.toUInt64 + s.toUInt64)) &&& 3 = code (kindOf c s)
  kinds : ∀ s : Nat, kindOf c s = 97 ∨ kindOf c s = 116 ∨ kindOf c s = 110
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
theorem numOut_eq {x g c} (s : Says x g c) (k : UInt64) (o : List UInt8) : numOut x k g o = o ++ numberText c.f c.w k.toNat := by
  have wle := s.wle
  have w4 : (bget g 0).toNat ≤ 4096 := by rw [s.w]; exact wle
  have f0 : (bget g 5 == 0) = decide (c.f = 0) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, s.f]; rfl
  have f1 : (bget g 5 == 1) = decide (c.f = 1) := by
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, s.f]; rfl
  rw [numOut, numberText]
  simp only [f0, f1, decide_eq_true_eq]
  by_cases q : c.f = 0
  · rw [if_pos q, if_pos q, decPad_eq x k _ o w4, s.w]
  rw [if_neg q, if_neg q]
  have dc : (digitCount 20 k).toNat = (digits k.toNat).length := digitCount_eq 20 k (Nat.lt_trans (UInt64.toNat_lt k) (by decide)) (by decide) (by decide)
  have z : (if digitCount 20 k < bget g 0 then bget g 0 - digitCount 20 k else 0).toNat = c.w - (digits k.toNat).length := by
    by_cases r : digitCount 20 k < bget g 0
    · rw [if_pos r]; rw [lt64] at r
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega)), s.w, dc]
    · rw [if_neg r]; rw [lt64, s.w, dc] at r; simp; omega
  have z4 : (if digitCount 20 k < bget g 0 then bget g 0 - digitCount 20 k else 0).toNat ≤ 4096 := by rw [z]; omega
  by_cases q1 : c.f = 1
  · rw [if_pos q1, if_pos q1, dec20, fill_eq _ x 32 _ _ z4, z, List.append_assoc]; rfl
  · rw [if_neg q1, if_neg q1, dec20, fill_eq _ x 48 _ _ z4, z, List.append_assoc]; rfl
theorem sep_eq {x g c} (s : Says x g c) (o : List UInt8) : sep x g o = o ++ c.sep := by
  rw [sep]
  rcases s.sep with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_pos (by simpa using a), b]; rfl
  · rw [if_neg (by simpa using a), copy_all b]
theorem go_eq {x g c} (s : Says x g c) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (i m k b : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → m.toNat < 3 → k.toNat + l.length * 2 ^ 30 < 2 ^ 63 → b.toNat + l.length < 2 ^ 63 →
    go n x i e m k b g o = o ++ numbered c m.toNat k.toNat b.toNat (lines l) := by
  induction l using byLines with
  | nil => intro n i m k b o h _ _ _ _; cases n <;> simp [go, h.nil, lines_nil, numbered]
  | more l hl ih =>
    intro n i m k b o h hn hm hk hb
    have small := h.le
    cases n with
    | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hl
    | succ n =>
      obtain ⟨a, r, h1, _, h3, h4, h5, _⟩ := line_step h hl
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
        have kk : (if (m'.toUInt64 == 0 && bget g 6 == 0) = true then bget g 2 else k).toNat = if m' = 0 ∧ c.p = false then c.start else k.toNat := by
          rw [m0, p0]
          by_cases q : m' = 0 ∧ c.p = false
          · rw [if_pos (by simp [q]), if_pos q, s.start]
          · rw [if_neg (by simpa using q), if_neg q]
        have kb : (if (m'.toUInt64 == 0 && bget g 6 == 0) = true then bget g 2 else k).toNat + r.length * 2 ^ 30 < 2 ^ 63 := by
          rw [kk]
          have r30 : r.length * 2 ^ 30 ≤ 2 ^ 62 := by
            have : r.length ≤ 2 ^ 32 := by omega
            exact Nat.le_trans (Nat.mul_le_mul_right _ this) (by decide)
          by_cases q : m' = 0 ∧ c.p = false
          · rw [if_pos q]; exact Nat.lt_of_le_of_lt (Nat.add_le_add s.sle r30) (by decide)
          · rw [if_neg q]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hk
        simp only [m4, if_true]
        rw [ih r h3 n _ _ _ 0 _ h5 (by omega) (by rw [mn]; exact m3) kb (by simp; omega), mn, kk]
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
        have cond : ((code (kindOf c m.toNat) == 2 && (decide (i < lineEnd (len' x) x i e) || decide (bget g 3 ≤ (if i < lineEnd (len' x) x i e then (0 : UInt64) else b + 1))))
              || code (kindOf c m.toNat) == 1 && decide (i < lineEnd (len' x) x i e)) = true ↔
            kindOf c m.toNat = 97 ∧ (a ≠ [] ∨ c.l ≤ if a = [] then b.toNat + 1 else 0) ∨ kindOf c m.toNat = 116 ∧ a ≠ [] := by
          have le : (bget g 3 ≤ (if a ≠ [] then (0 : UInt64) else b + 1)) ↔ c.l ≤ if a = [] then b.toNat + 1 else 0 := by
            rw [UInt64.le_iff_toNat_le, s.l]
            by_cases q : a = []
            · rw [if_neg (fun w => w q), if_pos q, b1]
            · rw [if_pos q, if_neg q]; rfl
          have c2 : (code (kindOf c m.toNat) == 2) = decide (kindOf c m.toNat = 97) := by
            rcases s.kinds m.toNat with q | q | q <;> rw [q] <;> decide
          have c1 : (code (kindOf c m.toNat) == 1) = decide (kindOf c m.toNat = 116) := by
            rcases s.kinds m.toNat with q | q | q <;> rw [q] <;> decide
          simp only [c1, c2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hne, le]
        have next : k.toNat + r.length * 2 ^ 30 < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) hk
        have kd : (k + bget g 1).toNat = k.toNat + c.step := by
          have := s.stle; rw [UInt64.toNat_add, s.step]; omega
        by_cases q : kindOf c m.toNat = 97 ∧ (a ≠ [] ∨ c.l ≤ if a = [] then b.toNat + 1 else 0) ∨ kindOf c m.toNat = 116 ∧ a ≠ []
        · rw [if_pos (cond.2 q), if_pos q, ih r h3 n _ m _ 0 _ h5 (by omega) hm (by rw [kd]; have := s.stle; omega) (by simp; omega), kd]
          simp [copy_all h4, sep_eq s, numOut_eq s, put]
        · rw [if_neg (fun w => q (cond.1 w)), if_neg q, ih r h3 n _ m k _ _ h5 (by omega) hm next (by rw [av]; split <;> omega), av]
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
    have kindv : ∀ (q : UInt8) (d : UInt8) (dd : UInt64), q ∉ ([112] : List UInt8) → d ∈ ([97, 116, 110] : List UInt8) → dd = code d →
        style x q.toUInt64 dd g.b = match kind (valueOf q l) d with | some b => code b | none => 3 := by
      intro q d dd hq hd hdd
      have p := pl q hq
      rw [style, kind]
      cases v : valueOf q l with
      | none =>
        rw [v] at p; simp only [] at p
        rw [p]; simp only [beq_self_eq_true, if_true, Option.getD_none, if_pos hd, hdd]
      | some a =>
        rw [v] at p; obtain ⟨p0, a0, j, sj, z⟩ := p
        simp only [beq_iff_eq, p0, if_false, Option.getD_some]
        generalize placeOf (len' x) q.toUInt64 0 0 g.b = pp at sj ⊢
        match a, sj, a0 with
        | [], sj, _ => cases sj.nil_eq; simp [z]
        | [b], sj, a0 =>
          obtain ⟨_, g2', g3, _⟩ := sj.cons
          have hb0 : b ≠ 0 := by simp at a0; exact Ne.symm a0
          have nz : ¬ b.toUInt64 = 0 := by simp [zero8, hb0]
          rw [g2', show pp + 1 = j from g3.nil_eq, z]
          simp only [nz, bne_self_eq_false, Bool.or_false, decide_false, if_false]
          by_cases b1 : b = 97
          · subst b1; rfl
          by_cases b2 : b = 116
          · subst b2; rfl
          by_cases b3 : b = 110
          · subst b3; rfl
          simp [eqn, b1, b2, b3]
        | b :: c :: rest, sj, a0 =>
          obtain ⟨_, _, g3, _⟩ := sj.cons
          have hc0 : c ≠ 0 := by simp at a0; exact Ne.symm a0.2.1
          rw [if_pos (by rw [g3.cons.2.1]; simp [zero8, hc0])]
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
    have kth := kindv 104 110 0 (by decide) (by decide) rfl
    have ktb := kindv 98 116 1 (by decide) (by decide) rfl
    have ktf := kindv 102 110 0 (by decide) (by decide) rfl
    have hw : (value x 119 6 g.b).toNat = _ := numv 119 6 (by decide)
    have hv : (value x 118 1 g.b).toNat = _ := numv 118 1 (by decide)
    have hd : (value x 105 1 g.b).toNat = _ := numv 105 1 (by decide)
    have hlb : (value x 108 1 g.b).toNat = _ := numv 108 1 (by decide)
    simp only [show UInt8.toUInt64 104 = 104 from rfl, show UInt8.toUInt64 98 = 98 from rfl, show UInt8.toUInt64 102 = 102 from rfl] at kth ktb ktf
    simp only [show UInt64.toNat 6 = 6 from rfl, show UInt64.toNat 1 = 1 from rfl] at hw hv hd hlb
    have sp := pl 115 (by decide)
    simp only [show UInt8.toUInt64 115 = 115 from rfl] at sp
    have fp := flagIn_eq 112 l (len' x) 0 [] t t2 rfl (by simpa using tlen) ln
    simp only [List.nil_append, ← tb, show UInt8.toUInt64 112 = 112 from rfl] at fp
    rw [if_neg (by simp [ge]), kth, ktb, ktf, fmtv, delv, fp]
    generalize value x 119 6 g.b = w at *; generalize value x 118 1 g.b = v at *; generalize value x 105 1 g.b = d at *; generalize value x 108 1 g.b = lb at *
    -- a type, the format and the delimiter that are wrong
    simp only [only]
    have code3 : ∀ b, (code b == 3) = false := fun b => by unfold code; split <;> (try split) <;> rfl
    cases h1 : kind (valueOf 104 l) 110 with
    | none => simp only [beq_self_eq_true, Bool.true_or, if_true]; rfl
    | some th => ?_
    cases h2 : kind (valueOf 98 l) 116 with
    | none => simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, if_true]; rfl
    | some tyb => ?_
    cases h3 : kind (valueOf 102 l) 110 with
    | none => simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, if_true]; rfl
    | some tyf => ?_
    cases h4 : format? (valueOf 110 l) with
    | none => simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, if_true]; rfl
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
    simp only [code3, fne, qne, Bool.false_or, Bool.or_false]
    have w0 : (w = 0) ↔ w.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
    have l0 : (lb = 0) ↔ lb.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
    have nw := numberTo_eq (t := w) (M := 4096) (d := 6) (a := valueOf 119 l) (by decide) hw
    have nl := numberTo_eq (t := lb) (M := 1073741824) (d := 1) (a := valueOf 108 l) (by decide) hlb
    simp only [show UInt64.toNat 4096 = 4096 from rfl, show UInt64.toNat 1073741824 = 2 ^ 30 from rfl] at nw nl
    have bad : ∀ (c : Prop) [Decidable c] (P : Bool) (a b : List UInt8), P = true → (if P = true then a else b) = a := fun _ _ P a b h => by rw [if_pos h]
    have test : (w == 0 || decide (4096 < w) || decide (1099511627776 < v) || decide (1073741824 < d) || lb == 0 || decide (1073741824 < lb)) =
        ((w == 0 || decide (4096 < w)) || decide (1099511627776 < v) || decide (1073741824 < d) || (lb == 0 || decide (1073741824 < lb))) := by
      simp only [Bool.or_assoc]
    rw [test]
    rcases nw with ⟨nw, w1, w2, wf⟩ | ⟨nw, wf⟩
    case inr => rw [nw]; simp only [wf, Bool.true_or, if_true]; rfl
    rcases nl with ⟨nl, l1, l2, lf⟩ | ⟨nl, lf⟩
    case inr =>
      rw [nl]; simp only [lf, Bool.or_true, if_true]
      cases numberOr 1 (valueOf 118 l) <;> cases numberOr 1 (valueOf 105 l) <;> simp [put]
    rw [nw, nl]
    simp only [wf, lf, Bool.false_or, Bool.or_false]
    cases n2 : numberOr 1 (valueOf 118 l) with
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
    by_cases range : k ≤ 2 ^ 40 ∧ step ≤ 2 ^ 30
    case neg =>
      simp only []
      rw [if_pos (by simp only [Bool.or_eq_true, decide_eq_true_eq, lt64, hv, hd, UInt64.reduceToNat]; omega), if_neg range]; rfl
    simp only []
    rw [if_neg (by simp only [Bool.or_eq_true, decide_eq_true_eq, lt64, hv, hd, UInt64.reduceToNat]; omega), if_pos range]
    have kindIn : ∀ v d b, kind v d = some b → b = 97 ∨ b = 116 ∨ b = 110 := by
      intro v d b h
      unfold kind at h
      split at h
      · split at h
        · rename_i m; injection h with h; subst h; simpa using m
        · simp at h
      · simp at h
    have argp : (bget (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew w) v) d) lb) 0) 0) 0) 0) 0) 0) 0) 0) = w := rfl
    have e115 : (placeOf (len' x) 115 0 0 g.b = 0 ∧ (valueOf 115 l).getD [9] = [9]) ∨
        (placeOf (len' x) 115 0 0 g.b ≠ 0 ∧ Seg x (placeOf (len' x) 115 0 0 g.b) (argEnd (len' x) x (placeOf (len' x) 115 0 0 g.b)) ((valueOf 115 l).getD [9])) := by
      cases vs : valueOf 115 l with
      | none => rw [vs] at sp; exact .inl ⟨sp, rfl⟩
      | some a =>
        rw [vs] at sp; obtain ⟨p0, a0, j, sj, z⟩ := sp
        exact .inr ⟨p0, by rw [argEnd_eq a a0 (len' x) x _ j sj z sj.fuel]; exact sj⟩
    generalize placeOf (len' x) 115 0 0 g.b = spos at *
    have says : Says x (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew w) d) v) lb) (code th + 4 * code tyb + 16 * code tyf)) f.toUInt64)
        (if has 112 l then 1 else 0)) spos) (argEnd (len' x) x spos)) one.toUInt64) two.toUInt64)
        ⟨w.toNat, step, k, lb.toNat, th, tyb, tyf, f, has 112 l, (valueOf 115 l).getD [9], one, two⟩ := by
      refine ⟨rfl, w2, hd, range.2, hv, range.1, rfl, ?_, ?_, fn, f3, ?_, e115, rfl, rfl⟩
      · intro s hs
        show ((code th + 4 * code tyb + 16 * code tyf) >>> (s.toUInt64 + s.toUInt64)) &&& 3 = code (kindOf _ s)
        have cc : ∀ a b c : UInt8, ((code a + 4 * code b + 16 * code c) >>> ((0 : Nat).toUInt64 + (0 : Nat).toUInt64)) &&& 3 = code a ∧
            ((code a + 4 * code b + 16 * code c) >>> ((1 : Nat).toUInt64 + (1 : Nat).toUInt64)) &&& 3 = code b ∧
            ((code a + 4 * code b + 16 * code c) >>> ((2 : Nat).toUInt64 + (2 : Nat).toUInt64)) &&& 3 = code c := by
          intro a b c
          have r : ∀ a : UInt8, code a = 0 ∨ code a = 1 ∨ code a = 2 := fun a => by unfold code; split <;> (try split) <;> simp
          rcases r a with h1 | h1 | h1 <;> rcases r b with h2 | h2 | h2 <;> rcases r c with h3 | h3 | h3 <;> rw [h1, h2, h3] <;> decide
        obtain ⟨c0, c1, c2⟩ := cc th tyb tyf
        match s, hs with
        | 0, _ => exact c0
        | 1, _ => exact c1
        | 2, _ => exact c2
      · intro s
        unfold kindOf; split
        · exact kindIn _ _ _ h1
        split
        · exact kindIn _ _ _ h2
        · exact kindIn _ _ _ h3
      · show ((if has 112 l then (1 : UInt64) else 0) = 0) ↔ has 112 l = false
        cases has 112 l <;> simp
    simp only [q1, q2]
    have := go_eq says (len x) inp (len' x) (argsEnd x) 1 v 0 (put [] 0) hi hi.fuel (by decide) (by rw [hv]; have := hi.le; have := range.1; omega) (by have := hi.le; simp; omega)
    rw [this, hv]; rfl
