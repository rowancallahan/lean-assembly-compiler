-- uses: Print Num Say
def monthNames : List (List UInt8) := ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"].map text
/-- up to 1752 every fourth year is a leap year -/
def leapYear (y : Nat) : Prop := y % 4 = 0 ∧ (y ≤ 1752 ∨ y % 100 ≠ 0 ∨ y % 400 = 0)
instance (y) : Decidable (leapYear y) := inferInstanceAs (Decidable (_ ∧ _))
def lastDay (t y : Nat) : Nat := if t = 2 then (if leapYear y then 29 else 28) else if t = 4 ∨ t = 6 ∨ t = 9 ∨ t = 11 then 30 else 31
/-- the days of a month: after the 2nd of September 1752 came the 14th -/
def days (t y : Nat) : List Nat := (List.range' 1 (lastDay t y)).filter fun d => ¬ (t = 9 ∧ y = 1752 ∧ 2 < d ∧ d < 14)
/-- the number of days in the months before `t` of the year `y`, and in the years 1 .. y -/
def monthsBefore (t y : Nat) : Nat := ((List.range' 1 (t - 1)).map fun u => (days u y).length).sum
def years : Nat → Nat | 0 => 0 | y + 1 => years y + if y + 1 = 1752 then 355 else if leapYear (y + 1) then 366 else 365
/-- the first of January of the year 1 was a Saturday (6) -/
def firstDay (t y : Nat) : Nat := (6 + years (y - 1) + monthsBefore t y) % 7
/-- the 6 rows with 7 places each: empty ones up to the first day, then the days -/
def places (w : Nat) (l : List Nat) : List UInt8 :=
  (List.range 42).flatMap fun k => (match (List.replicate w none ++ l.map some)[k]? with | some (some d) => padded 2 d | _ => [32, 32]) ++ [32] ++ (if k % 7 = 6 then [32, 10] else [])
/-- the title is in the middle of 20 places -/
def title (l : List UInt8) : List UInt8 := List.replicate ((20 - l.length) / 2) 32 ++ l ++ List.replicate (20 - l.length - (20 - l.length) / 2 + 2) 32 ++ [10]
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match args.map number with
  | [some t, some y] =>
    if 1 ≤ t ∧ t ≤ 12 ∧ 1 ≤ y ∧ y ≤ 9999 then (0, title (monthNames.getD (t - 1) [] ++ [32] ++ digits y) ++ text "Su Mo Tu We Th Fr Sa  \n" ++ places (firstDay t y) (days t y)) else (64, [])
  | _ => (64, [])
theorem leap_eq (y : UInt64) : leap y = if leapYear y.toNat then 1 else 0 := by
  have h4 : (y % 4 = 0) = (y.toNat % 4 = 0) := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
  have h1 : (y % 100 = 0) = (y.toNat % 100 = 0) := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
  have h2 : (y % 400 = 0) = (y.toNat % 400 = 0) := by rw [← UInt64.toNat_inj, UInt64.toNat_mod]; rfl
  have h3 : (1752 < y) = (1752 < y.toNat) := by rw [lt64]; rfl
  simp only [leap, bne_iff_ne, ne_eq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, h1, h2, h3, h4, leapYear]
  by_cases a : y.toNat % 4 = 0 <;> by_cases b : 1752 < y.toNat <;> by_cases c : y.toNat % 100 = 0 <;> by_cases d : y.toNat % 400 = 0 <;> simp [a, b, c, d] <;> omega
/-- all months of one year; only the leap day and the year 1752 make a difference -/
theorem months (t : Fin 12) (y : UInt64) : monthLen (UInt64.ofNat (t.val + 1)) y = (lastDay (t.val + 1) y.toNat).toUInt64 ∧ lastDay (t.val + 1) y.toNat ≤ 31 ∧ (before 12 (UInt64.ofNat (t.val + 1)) y 0) = (monthsBefore (t.val + 1) y.toNat).toUInt64 ∧ monthsBefore (t.val + 1) y.toNat < 400 := by
  have hy : (y == 1752) = decide (y.toNat = 1752) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  simp only [monthLen, before, monthsBefore, days, lastDay, leap_eq, hy]
  by_cases a : leapYear y.toNat <;> by_cases b : y.toNat = 1752 <;> simp only [a, b, if_true, if_false, decide_true, decide_false, true_and, false_and, and_false, not_false_eq_true] <;> revert t <;> decide
theorem years_eq (y : Nat) : years y = if y < 1752 then y * 365 + y / 4 else y * 365 + y / 4 + 2 + y / 400 - y / 100 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    rw [years, ih]; clear ih
    have up4 : (y + 1) / 4 = y / 4 + if (y + 1) % 4 = 0 then 1 else 0 := by split <;> omega
    by_cases b : y + 1 = 1752
    · obtain rfl : y = 1751 := by omega
      decide
    · rw [if_neg b]
      by_cases a : y < 1752
      · rw [if_pos a, if_pos (show y + 1 < 1752 by omega), up4]
        by_cases c : (y + 1) % 4 = 0
        · rw [if_pos (show leapYear (y + 1) from ⟨c, .inl (by omega)⟩), if_pos c]; omega
        · rw [if_neg (show ¬ leapYear (y + 1) from fun q => c q.1), if_neg c]; omega
      · have up1 : (y + 1) / 100 = y / 100 + if (y + 1) % 100 = 0 then 1 else 0 := by split <;> omega
        have up2 : (y + 1) / 400 = y / 400 + if (y + 1) % 400 = 0 then 1 else 0 := by split <;> omega
        have l1 : y / 100 ≤ y / 4 := by omega
        have m1 : (y + 1) % 400 = 0 → (y + 1) % 100 = 0 := by omega
        have m2 : (y + 1) % 100 = 0 → (y + 1) % 4 = 0 := by omega
        have big : ¬ y + 1 ≤ 1752 := by omega
        have lp : leapYear (y + 1) = ((y + 1) % 4 = 0 ∧ ((y + 1) % 100 ≠ 0 ∨ (y + 1) % 400 = 0)) := by simp only [leapYear, big, false_or]
        rw [if_neg a, if_neg (show ¬ y + 1 < 1752 by omega), up4, up1, up2]
        generalize y / 100 = q1 at *; generalize y / 4 = q4 at *; generalize y / 400 = q2 at *
        by_cases c : (y + 1) % 4 = 0 <;> by_cases d : (y + 1) % 100 = 0 <;> by_cases e : (y + 1) % 400 = 0 <;>
          simp only [lp, c, d, e, if_true, if_false, true_and, false_and, false_or, or_true, or_false, ne_eq, not_true_eq_false, not_false_eq_true, true_implies, false_implies] at m1 m2 ⊢ <;> omega
theorem no_wrap (s m : Nat) (h : s < 2 ^ 32) (h' : m < 400) : ((6 + s) % 2 ^ 64 + m) % 2 ^ 64 % 7 = (6 + s + m) % 7 := by
  rw [Nat.mod_eq_of_lt (show 6 + s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 6 + s + m < 2 ^ 64 by omega)]
theorem weekday_eq (t : Fin 12) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) : (weekday (UInt64.ofNat (t.val + 1)) y).toNat = firstDay (t.val + 1) y.toNat := by
  obtain ⟨_, _, h3, h4⟩ := months t y
  have k : (y - 1).toNat = y.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; exact h1)]; rfl
  have e : (y < 1753) = (y.toNat < 1753) := by rw [lt64]; rfl
  have m : (monthsBefore (t.val + 1) y.toNat).toUInt64.toNat = monthsBefore (t.val + 1) y.toNat := by simp; omega
  have a1 : ((y - 1) * 365).toNat = (y.toNat - 1) * 365 := by rw [UInt64.toNat_mul, k]; simp only [UInt64.reduceToNat]; omega
  have a2 : ((y - 1) / 4).toNat = (y.toNat - 1) / 4 := by rw [UInt64.toNat_div, k]; rfl
  have a3 : ((y - 1) / 400).toNat = (y.toNat - 1) / 400 := by rw [UInt64.toNat_div, k]; rfl
  have a4 : ((y - 1) / 100).toNat = (y.toNat - 1) / 100 := by rw [UInt64.toNat_div, k]; rfl
  have a5 : ((y - 1) * 365 + (y - 1) / 4).toNat = (y.toNat - 1) * 365 + (y.toNat - 1) / 4 := by rw [UInt64.toNat_add, a1, a2]; omega
  have a6 : ((y - 1) * 365 + (y - 1) / 4 + 2).toNat = (y.toNat - 1) * 365 + (y.toNat - 1) / 4 + 2 := by rw [UInt64.toNat_add, a5]; simp only [UInt64.reduceToNat]; omega
  have a7 : ((y - 1) * 365 + (y - 1) / 4 + 2 + (y - 1) / 400).toNat = (y.toNat - 1) * 365 + (y.toNat - 1) / 4 + 2 + (y.toNat - 1) / 400 := by rw [UInt64.toNat_add, a6, a3]; omega
  have a8 : ((y - 1) * 365 + (y - 1) / 4 + 2 + (y - 1) / 400 - (y - 1) / 100).toNat = (y.toNat - 1) * 365 + (y.toNat - 1) / 4 + 2 + (y.toNat - 1) / 400 - (y.toNat - 1) / 100 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, a7, a4]; omega), a7, a4]
  simp only [weekday, h3, e, firstDay, years_eq]
  rw [UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_add, m]
  by_cases q : y.toNat < 1753
  · rw [if_pos q, if_pos (by omega), a5]; exact no_wrap _ _ (by omega) h4
  · rw [if_neg q, if_neg (by omega), a8]; exact no_wrap _ _ (by omega) h4
/-- the five kinds of months: the last day, and is it September 1752 -/
def kinds : List (Nat × Bool) := [(28, false), (29, false), (30, false), (31, false), (30, true)]
def daysOf (r : Nat × Bool) : List Nat := (List.range' 1 r.1).filter fun d => ¬ (r.2 ∧ 2 < d ∧ d < 14)
/-- the day that the program finds for the place k -/
def dayAt (k w g : UInt64) : UInt64 := if k < w then 100 else if g == 1 && w + 2 ≤ k then k + 12 - w else k + 1 - w
theorem day_eq : ∀ r ∈ kinds, ∀ w : Fin 7, ∀ k : Fin 42, (List.replicate w.val none ++ (daysOf r).map some)[k.val]?.join =
    if r.1.toUInt64 < dayAt (UInt64.ofNat k.val) (UInt64.ofNat w.val) (if r.2 then 1 else 0) then none else some (dayAt (UInt64.ofNat k.val) (UInt64.ofNat w.val) (if r.2 then 1 else 0)).toNat := by decide
def cell (w : Nat) (l : List Nat) (k : Nat) : List UInt8 := (match (List.replicate w none ++ l.map some)[k]? with | some (some d) => padded 2 d | _ => [32, 32]) ++ [32] ++ (if k % 7 = 6 then [32, 10] else [])
theorem grid_eq (r : Nat × Bool) (hr : r ∈ kinds) (w : Fin 7) (x : List UInt8) (n : Nat) : ∀ (k : Nat) (o : List UInt8), k + n = 42 →
    grid n x (UInt64.ofNat k) (UInt64.ofNat w.val) r.1.toUInt64 (if r.2 then 1 else 0) o = o ++ (List.range' k n).flatMap (cell w.val (daysOf r)) := by
  induction n with
  | zero => intro k o _; simp [grid]
  | succ n ih =>
    intro k o hk
    have hd := day_eq r hr w ⟨k, by omega⟩
    have h6 : (UInt64.ofNat k % 7 == 6) = decide (k % 7 = 6) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj, UInt64.toNat_mod, Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega)]
    have hs : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by simp
    have hc : put (if r.1.toUInt64 < dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0) then put (put o 32) 32 else decPad x (dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0)) 2 o) 32 =
        o ++ (match (List.replicate w.val none ++ (daysOf r).map some)[k]? with | some (some d) => padded 2 d | _ => [32, 32]) ++ [32] := by
      simp only at hd
      generalize dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0) = D at *
      by_cases q : r.1.toUInt64 < D
      · rw [if_pos q] at hd ⊢; split
        · rename_i d hd'; rw [hd'] at hd; simp at hd
        · simp [put]
      · rw [if_neg q] at hd ⊢; rw [decPad_eq _ _ _ _ (by decide)]; split
        · rename_i d hd'; rw [hd'] at hd; simp only [Option.join_some, Option.some.injEq] at hd; rw [hd]; rfl
        · rename_i no; exfalso; cases hv : (List.replicate w.val none ++ (daysOf r).map some)[k]? with
          | none => rw [hv] at hd; simp at hd
          | some v => cases v with
            | none => rw [hv] at hd; simp at hd
            | some d => exact no d hv
    rw [grid, List.range'_succ, List.flatMap_cons]
    simp only [h6]
    refine (congrArg (fun i => grid n x i _ _ _ _) hs).trans ((ih (k + 1) _ (by omega)).trans ?_)
    rw [← List.append_assoc]; congr 1
    show (if decide (k % 7 = 6) then put (put (put (if r.1.toUInt64 < dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0) then put (put o 32) 32 else decPad x (dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0)) 2 o) 32) 32) 10 else put (if r.1.toUInt64 < dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0) then put (put o 32) 32 else decPad x (dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0)) 2 o) 32) = _
    rw [hc, cell]; by_cases q : k % 7 = 6 <;> simp [q, put]
theorem kind_eq (t : Fin 12) (y : Nat) : (lastDay (t.val + 1) y, decide (t.val + 1 = 9 ∧ y = 1752)) ∈ kinds := by
  by_cases a : leapYear y <;> by_cases b : y = 1752 <;> simp only [lastDay, a, b, if_true, if_false, and_true, and_false, decide_false] <;> (try rw [b] at a) <;> (try simp only [a, if_true, if_false]) <;> clear a b <;> revert t <;> decide
theorem name_eq : ∀ t : Fin 12, unpack 8 (name1 (UInt64.ofNat (t.val + 1))) ++ unpack 8 (name2 (UInt64.ofNat (t.val + 1))) = monthNames.getD t.val [] ∧ (nameLen (UInt64.ofNat (t.val + 1))).toNat = (monthNames.getD t.val []).length ∧ (monthNames.getD t.val []).length ≤ 9 := by decide
theorem month_eq (x : List UInt8) (t : Fin 12) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) :
    month x (UInt64.ofNat (t.val + 1)) y = 0 :: (title (monthNames.getD t.val [] ++ [32] ++ digits y.toNat) ++ text "Su Mo Tu We Th Fr Sa  \n" ++ places (firstDay (t.val + 1) y.toNat) (days (t.val + 1) y.toNat)) := by
  obtain ⟨n1, n2, n3⟩ := name_eq t
  have dl := digits_len 4 y.toNat (by omega)
  have dc := digitCount_eq 20 y (Nat.lt_trans (UInt64.toNat_lt y) (by decide)) (by decide) (by decide)
  obtain ⟨m1, m2, _, _⟩ := months t y
  have wd := weekday_eq t y h1 h2
  have wlt : firstDay (t.val + 1) y.toNat < 7 := Nat.mod_lt _ (by decide)
  have we : weekday (UInt64.ofNat (t.val + 1)) y = UInt64.ofNat (firstDay (t.val + 1) y.toNat) := UInt64.toNat_inj.1 (by rw [wd]; simp; omega)
  have g : (UInt64.ofNat (t.val + 1) == 9 && y == 1752) = decide (t.val + 1 = 9 ∧ y.toNat = 1752) := by
    have a : (UInt64.ofNat (t.val + 1) = 9) = (t.val + 1 = 9) := by have := t.isLt; rw [← UInt64.toNat_inj]; simp; omega
    have b : (y = 1752) = (y.toNat = 1752) := by rw [← UInt64.toNat_inj]; rfl
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, a, b, decide_eq_true_eq]
  have kd := kind_eq t y.toNat
  have de : days (t.val + 1) y.toNat = daysOf (lastDay (t.val + 1) y.toNat, decide (t.val + 1 = 9 ∧ y.toNat = 1752)) := by
    simp only [days, daysOf, decide_eq_true_eq]; congr 1; funext d; simp only [and_assoc]
  have gr : ∀ o, grid 42 x 0 (UInt64.ofNat (firstDay (t.val + 1) y.toNat)) (lastDay (t.val + 1) y.toNat).toUInt64 (if decide (t.val + 1 = 9 ∧ y.toNat = 1752) then 1 else 0) o =
      o ++ (List.range' 0 42).flatMap (cell (firstDay (t.val + 1) y.toNat) (daysOf (lastDay (t.val + 1) y.toNat, decide (t.val + 1 = 9 ∧ y.toNat = 1752)))) := fun o => grid_eq _ kd ⟨_, wlt⟩ x 42 0 o rfl
  have hl : (monthNames.getD t.val [] ++ [32] ++ digits y.toNat).length = (monthNames.getD t.val []).length + 1 + (digits y.toNat).length := by simp; omega
  have c1 : (20 - (nameLen (UInt64.ofNat (t.val + 1)) + 1 + digitCount 20 y)).toNat = 20 - ((monthNames.getD t.val []).length + 1 + (digits y.toNat).length) := by
    have e : (nameLen (UInt64.ofNat (t.val + 1)) + 1 + digitCount 20 y).toNat = (monthNames.getD t.val []).length + 1 + (digits y.toNat).length := by
      rw [UInt64.toNat_add, UInt64.toNat_add, n2, dc]; simp only [UInt64.reduceToNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp only [UInt64.reduceToNat]; omega), e]; rfl
  have w1 : unpack 8 0x206f4d207553 ++ (unpack 8 0x206557207554 ++ (unpack 8 0x207246206854 ++ unpack 8 0x20206153)) ++ [10] = text "Su Mo Tu We Th Fr Sa  \n" := by decide
  simp only [month, g, we, m1]
  simp only [decide_eq_true_eq] at gr
  simp only [decide_eq_true_eq, gr, dec20, say_eq, put_eq]
  generalize hC : 20 - (nameLen (UInt64.ofNat (t.val + 1)) + 1 + digitCount 20 y) = C at *
  have c2 : (C / 2).toNat = C.toNat / 2 := UInt64.toNat_div ..
  have c3 : (C - C / 2 + 2).toNat = C.toNat - C.toNat / 2 + 2 := by rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c2]; omega), c2]; simp; omega
  rw [fill_eq _ _ _ _ _ (by rw [c3]; omega), fill_eq _ _ _ _ _ (by rw [c2]; omega), c2, c3, c1, title, hl, ← w1, de, places, ← n1, List.range_eq_range']
  have hc : (cell (firstDay (t.val + 1) y.toNat) (daysOf (lastDay (t.val + 1) y.toNat, decide (t.val + 1 = 9 ∧ y.toNat = 1752)))) = fun k => (match (List.replicate (firstDay (t.val + 1) y.toNat) none ++ (daysOf (lastDay (t.val + 1) y.toNat, decide (t.val + 1 = 9 ∧ y.toNat = 1752))).map some)[k]? with | some (some d) => padded 2 d | _ => [32, 32]) ++ [32] ++ (if k % 7 = 6 then [32, 10] else []) := rfl
  rw [← hc]
  simp only [List.append_assoc, List.nil_append, List.cons_append, List.append_nil, show (0 : UInt64).toUInt8 = 0 from rfl, show (32 : UInt64).toUInt8 = 32 from rfl, show (10 : UInt64).toUInt8 = 10 from rfl]
theorem cal_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have hz := h.zero
  generalize block args fs inp = x at *
  have no : args.length ≠ 2 → m x = [64] := fun hn => by rw [m, if_pos (by simp; intro q; rw [q] at h3; exact hn h3.symm)]; rfl
  match args, h1, h3, hz, no with
  | [], _, _, _, no => rw [no (by simp)]; rfl
  | [a], _, _, _, no => rw [no (by simp)]; simp only [spec, List.map]; split <;> simp_all
  | a :: b :: c :: t, _, _, _, no => rw [no (by simp)]; simp only [spec, List.map]; split <;> simp_all
  | [a, b], h1, h3, hz, _ =>
    obtain ⟨g1, g2, g3, _⟩ := arg_step h1 (hz a (by simp))
    obtain ⟨k1, k2, _, _⟩ := arg_step g3 (hz b (by simp))
    have e1 := num_eq (hz a (by simp)) g1 g2
    have e2 := num_eq (hz b (by simp)) k1 k2
    have h3 : rd x 0 = 2 := UInt64.toNat_inj.1 (by simpa using h3)
    rw [m, if_neg (by simp [h3])]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, lt64, e1, e2, UInt64.reduceToNat, spec, List.map]
    cases v1 : number a with
    | none => rw [if_pos (by simp)]; rfl
    | some t => cases v2 : number b with
      | none => rw [if_pos (by simp)]; rfl
      | some y =>
        simp only [Option.getD_some]
        by_cases q : 1 ≤ t ∧ t ≤ 12 ∧ 1 ≤ y ∧ y ≤ 9999
        · rw [v1] at e1; rw [v2] at e2; simp only [Option.getD_some] at e1 e2
          rw [if_neg (by omega), if_pos q]
          have : num x 1 = UInt64.ofNat ((⟨t - 1, by omega⟩ : Fin 12).val + 1) := UInt64.toNat_inj.1 (by simp only [e1]; simp; omega)
          rw [this, month_eq x _ _ (by omega) (by omega), e2]; simp only [show t - 1 + 1 = t by omega]
        · rw [if_pos (by omega), if_neg q]; rfl
