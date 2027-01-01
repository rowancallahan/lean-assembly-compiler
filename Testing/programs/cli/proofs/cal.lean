-- uses: Print Num Say Lit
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
/-- the three bytes of the place `k` -/
def placeAt (w : Nat) (l : List Nat) (k : Nat) : List UInt8 := (match (List.replicate w none ++ l.map some)[k]? with | some (some d) => padded 2 d | _ => [32, 32]) ++ [32]
/-- the row `r` of the month, without the newline -/
def weekOf (t y r : Nat) : List UInt8 := (List.range' (r * 7) 7).flatMap (placeAt (firstDay t y) (days t y)) ++ [32]
/-- a name in the middle of 20 places, and 2 more -/
def centred (l : List UInt8) : List UInt8 := List.replicate ((20 - l.length) / 2) 32 ++ l ++ List.replicate (20 - l.length - (20 - l.length) / 2 + 2) 32
/-- the three months from `t` on, side by side -/
def quarter (y t : Nat) : List UInt8 :=
  (List.range' t 3).flatMap (fun u => centred (monthNames.getD (u - 1) [])) ++ [10] ++ text "Su Mo Tu We Th Fr Sa  Su Mo Tu We Th Fr Sa  Su Mo Tu We Th Fr Sa  " ++ [10] ++
    (List.range' 0 6).flatMap fun r => (List.range' t 3).flatMap (fun u => weekOf u y r) ++ [10]
def yearText (y : Nat) : List UInt8 :=
  List.replicate ((60 - (digits y).length) / 2) 32 ++ digits y ++ [10] ++ quarter y 1 ++ [10] ++ quarter y 4 ++ [10] ++ quarter y 7 ++ [10] ++ quarter y 10
/-- a first `--` is dropped. One number is a year, two are a month and a year -/
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match (if args.head? = some (text "--") then args.tail else args).map number with
  | [some y] => if 1 ≤ y ∧ y ≤ 9999 then (0, yearText y) else (64, [])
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
def cell (w : Nat) (l : List Nat) (k : Nat) : List UInt8 := placeAt w l k ++ (if k % 7 = 6 then [32, 10] else [])
theorem cellAt_eq (r : Nat × Bool) (hr : r ∈ kinds) (w : Fin 7) (x : List UInt8) (k : Nat) (hk : k < 42) (o : List UInt8) :
    cellAt x (UInt64.ofNat k) (UInt64.ofNat w.val) r.1.toUInt64 (if r.2 then 1 else 0) o = o ++ placeAt w.val (daysOf r) k := by
  have hd := day_eq r hr w ⟨k, hk⟩
  show put (if r.1.toUInt64 < dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0) then put (put o 32) 32 else decPad x (dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0)) 2 o) 32 = _
  rw [placeAt, ← List.append_assoc]
  simp only at hd
  generalize dayAt (UInt64.ofNat k) (UInt64.ofNat w.val) (if r.2 then 1 else 0) = D at *
  by_cases q : r.1.toUInt64 < D
  · rw [if_pos q] at hd ⊢; split
    · rename_i d hd'; rw [hd'] at hd; simp at hd
    · simp [put]
  · rw [if_neg q] at hd ⊢; rw [decPad_eq _ _ _ _ (by decide)]; split
    · rename_i d hd'; rw [hd'] at hd; simp only [Option.join_some, Option.some.injEq] at hd; rw [hd]; simp [put]
    · rename_i no; exfalso; cases hv : (List.replicate w.val none ++ (daysOf r).map some)[k]? with
      | none => rw [hv] at hd; simp at hd
      | some v => cases v with
        | none => rw [hv] at hd; simp at hd
        | some d => exact no d hv
theorem ofNat_succ (k : Nat) : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by simp
theorem grid_eq (r : Nat × Bool) (hr : r ∈ kinds) (w : Fin 7) (x : List UInt8) (n : Nat) : ∀ (k : Nat) (o : List UInt8), k + n = 42 →
    grid n x (UInt64.ofNat k) (UInt64.ofNat w.val) r.1.toUInt64 (if r.2 then 1 else 0) o = o ++ (List.range' k n).flatMap (cell w.val (daysOf r)) := by
  induction n with
  | zero => intro k o _; simp [grid]
  | succ n ih =>
    intro k o hk
    have h6 : (UInt64.ofNat k % 7 == 6) = decide (k % 7 = 6) := by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj, UInt64.toNat_mod, Nat.mod_eq_of_lt (show k < 18446744073709551616 by omega)]
    rw [grid, List.range'_succ, List.flatMap_cons]
    simp only [cellAt_eq r hr w x k (by omega), h6, ofNat_succ]
    rw [ih (k + 1) _ (by omega), ← List.append_assoc]; congr 1
    rw [cell]; by_cases q : k % 7 = 6 <;> simp [q, put]
theorem week_eq (r : Nat × Bool) (hr : r ∈ kinds) (w : Fin 7) (x : List UInt8) (n : Nat) : ∀ (k : Nat) (o : List UInt8), k + n ≤ 42 →
    week n x (UInt64.ofNat k) (UInt64.ofNat w.val) r.1.toUInt64 (if r.2 then 1 else 0) o = o ++ (List.range' k n).flatMap (placeAt w.val (daysOf r)) := by
  induction n with
  | zero => intro k o _; simp [week]
  | succ n ih =>
    intro k o hk
    rw [week, List.range'_succ, List.flatMap_cons, cellAt_eq r hr w x k (by omega), ofNat_succ, ih (k + 1) _ (by omega), List.append_assoc]
theorem kind_eq (t : Fin 12) (y : Nat) : (lastDay (t.val + 1) y, decide (t.val + 1 = 9 ∧ y = 1752)) ∈ kinds := by
  by_cases a : leapYear y <;> by_cases b : y = 1752 <;> simp only [lastDay, a, b, if_true, if_false, and_true, and_false, decide_false] <;> (try rw [b] at a) <;> (try simp only [a, if_true, if_false]) <;> clear a b <;> revert t <;> decide
theorem name_eq : ∀ t : Fin 12, unpack 8 (name1 (UInt64.ofNat (t.val + 1))) ++ unpack 8 (name2 (UInt64.ofNat (t.val + 1))) = monthNames.getD t.val [] ∧ (nameLen (UInt64.ofNat (t.val + 1))).toNat = (monthNames.getD t.val []).length ∧ (monthNames.getD t.val []).length ≤ 9 := by decide
/-- what the program computes for a month -/
theorem month_facts (t : Fin 12) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) :
    ∃ (r : Nat × Bool) (w : Fin 7), r ∈ kinds ∧ weekday (UInt64.ofNat (t.val + 1)) y = UInt64.ofNat w.val ∧ monthLen (UInt64.ofNat (t.val + 1)) y = r.1.toUInt64 ∧
      (if UInt64.ofNat (t.val + 1) == 9 && y == 1752 then 1 else 0 : UInt64) = (if r.2 then 1 else 0) ∧ w.val = firstDay (t.val + 1) y.toNat ∧ daysOf r = days (t.val + 1) y.toNat := by
  obtain ⟨m1, _, _, _⟩ := months t y
  have wlt : firstDay (t.val + 1) y.toNat < 7 := Nat.mod_lt _ (by decide)
  have we : weekday (UInt64.ofNat (t.val + 1)) y = UInt64.ofNat (firstDay (t.val + 1) y.toNat) := UInt64.toNat_inj.1 (by rw [weekday_eq t y h1 h2]; simp; omega)
  have g : (UInt64.ofNat (t.val + 1) == 9 && y == 1752) = decide (t.val + 1 = 9 ∧ y.toNat = 1752) := by
    have a : (UInt64.ofNat (t.val + 1) = 9) = (t.val + 1 = 9) := by have := t.isLt; rw [← UInt64.toNat_inj]; simp; omega
    have b : (y = 1752) = (y.toNat = 1752) := by rw [← UInt64.toNat_inj]; rfl
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, beq_iff_eq, a, b, decide_eq_true_eq]
  refine ⟨_, ⟨_, wlt⟩, kind_eq t y.toNat, we, m1, by rw [g], rfl, ?_⟩
  simp only [days, daysOf, decide_eq_true_eq]; congr 1; funext d; simp only [and_assoc]
theorem month_eq (x : List UInt8) (t : Fin 12) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) :
    month x (UInt64.ofNat (t.val + 1)) y = 0 :: (title (monthNames.getD t.val [] ++ [32] ++ digits y.toNat) ++ text "Su Mo Tu We Th Fr Sa  \n" ++ places (firstDay (t.val + 1) y.toNat) (days (t.val + 1) y.toNat)) := by
  obtain ⟨n1, n2, n3⟩ := name_eq t
  have dl := digits_len 4 y.toNat (by omega)
  have dc := digitCount_eq 20 y (Nat.lt_trans (UInt64.toNat_lt y) (by decide)) (by decide) (by decide)
  obtain ⟨r, w, kd, we, m1, g, fd, de⟩ := month_facts t y h1 h2
  have gr : ∀ o, grid 42 x 0 (UInt64.ofNat w.val) r.1.toUInt64 (if r.2 then 1 else 0) o = o ++ (List.range' 0 42).flatMap (cell w.val (daysOf r)) := fun o => grid_eq r kd w x 42 0 o rfl
  have hl : (monthNames.getD t.val [] ++ [32] ++ digits y.toNat).length = (monthNames.getD t.val []).length + 1 + (digits y.toNat).length := by simp; omega
  have c1 : (20 - (nameLen (UInt64.ofNat (t.val + 1)) + 1 + digitCount 20 y)).toNat = 20 - ((monthNames.getD t.val []).length + 1 + (digits y.toNat).length) := by
    have e : (nameLen (UInt64.ofNat (t.val + 1)) + 1 + digitCount 20 y).toNat = (monthNames.getD t.val []).length + 1 + (digits y.toNat).length := by
      rw [UInt64.toNat_add, UInt64.toNat_add, n2, dc]; simp only [UInt64.reduceToNat]; omega
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp only [UInt64.reduceToNat]; omega), e]; rfl
  have w1 : unpack 8 0x206f4d207553 ++ (unpack 8 0x206557207554 ++ (unpack 8 0x207246206854 ++ unpack 8 0x20206153)) ++ [10] = text "Su Mo Tu We Th Fr Sa  \n" := by decide
  simp only [month, we, m1, g, gr, dec20, say_eq, put_eq]
  generalize hC : 20 - (nameLen (UInt64.ofNat (t.val + 1)) + 1 + digitCount 20 y) = C at *
  have c2 : (C / 2).toNat = C.toNat / 2 := UInt64.toNat_div ..
  have c3 : (C - C / 2 + 2).toNat = C.toNat - C.toNat / 2 + 2 := by rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c2]; omega), c2]; simp; omega
  rw [fill_eq _ _ _ _ _ (by rw [c3]; omega), fill_eq _ _ _ _ _ (by rw [c2]; omega), c2, c3, c1, title, hl, ← w1, ← fd, ← de, places, ← n1, List.range_eq_range']
  have hc : cell w.val (daysOf r) = fun k => (match (List.replicate w.val none ++ (daysOf r).map some)[k]? with | some (some d) => padded 2 d | _ => [32, 32]) ++ [32] ++ (if k % 7 = 6 then [32, 10] else []) := rfl
  rw [← hc]
  simp only [List.append_assoc, List.nil_append, List.cons_append, List.append_nil, show (0 : UInt64).toUInt8 = 0 from rfl, show (32 : UInt64).toUInt8 = 32 from rfl, show (10 : UInt64).toUInt8 = 10 from rfl]
theorem across_eq (x : List UInt8) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) (r : Nat) (hr : r < 6) (n : Nat) : ∀ (t : Nat) (o : List UInt8), 1 ≤ t → t + n ≤ 13 →
    across n x (UInt64.ofNat t) y (UInt64.ofNat r) o = o ++ (List.range' t n).flatMap (fun u => weekOf u y.toNat r) := by
  induction n with
  | zero => intro t o _ _; simp [across]
  | succ n ih =>
    intro t o t1 t13
    obtain ⟨k, w, kd, we, m1, g, fd, de⟩ := month_facts ⟨t - 1, by omega⟩ y h1 h2
    simp only [show t - 1 + 1 = t by omega] at we m1 g fd de
    have r7 : UInt64.ofNat r * 7 = UInt64.ofNat (r * 7) := by simp
    rw [across, List.range'_succ, List.flatMap_cons, we, m1, g, r7, week_eq k kd w x 7 (r * 7) o (by omega), ofNat_succ, ih (t + 1) _ (by omega) (by omega), weekOf, fd, de]
    simp [put]
theorem rows_eq (x : List UInt8) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) (t : Nat) (t1 : 1 ≤ t) (t13 : t + 3 ≤ 13) (n : Nat) : ∀ (r : Nat) (o : List UInt8), r + n ≤ 6 →
    rows n x (UInt64.ofNat t) y (UInt64.ofNat r) o = o ++ (List.range' r n).flatMap (fun r => (List.range' t 3).flatMap (fun u => weekOf u y.toNat r) ++ [10]) := by
  induction n with
  | zero => intro r o _; simp [rows]
  | succ n ih =>
    intro r o h
    rw [rows, List.range'_succ (s := r), List.flatMap_cons, across_eq x y h1 h2 r (by omega) 3 t o t1 t13, ofNat_succ, ih (r + 1) _ (by omega)]
    simp [put]
theorem names_eq (x : List UInt8) (n : Nat) : ∀ (t : Nat) (o : List UInt8), 1 ≤ t → t + n ≤ 13 →
    names n x (UInt64.ofNat t) o = o ++ (List.range' t n).flatMap (fun u => centred (monthNames.getD (u - 1) [])) := by
  induction n with
  | zero => intro t o _ _; simp [names]
  | succ n ih =>
    intro t o t1 t13
    obtain ⟨n1, n2, n3⟩ := name_eq ⟨t - 1, by omega⟩
    simp only [show t - 1 + 1 = t by omega] at n1 n2 n3
    have e : (20 - nameLen (UInt64.ofNat t)).toNat = 20 - (monthNames.getD (t - 1) []).length := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, n2]; simp only [UInt64.reduceToNat]; omega), n2]; rfl
    rw [names, List.range'_succ, List.flatMap_cons]
    simp only [say_eq, ofNat_succ]
    generalize hC : 20 - nameLen (UInt64.ofNat t) = C at *
    have c2 : (C / 2).toNat = C.toNat / 2 := UInt64.toNat_div ..
    have c3 : (C - C / 2 + 2).toNat = C.toNat - C.toNat / 2 + 2 := by rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, c2]; omega), c2]; simp; omega
    rw [ih (t + 1) _ (by omega) (by omega), fill_eq _ _ _ _ _ (by rw [c3]; omega), fill_eq _ _ _ _ _ (by rw [c2]; omega), c2, c3, e, centred, ← n1]
    simp only [List.append_assoc, show (32 : UInt64).toUInt8 = 32 from rfl]
theorem header_eq (x : List UInt8) (o : List UInt8) : say 8 x 0x2020 (say 8 x 0x6153207246206854 (say 8 x 0x206557207554206f (say 8 x 0x4d20755320206153 (say 8 x 0x2072462068542065 (say 8 x 0x57207554206f4d20 (say 8 x 0x7553202061532072 (say 8 x 0x4620685420655720 (say 8 x 0x7554206f4d207553 o)))))))) = o ++ text "Su Mo Tu We Th Fr Sa  Su Mo Tu We Th Fr Sa  Su Mo Tu We Th Fr Sa  " := by
  simp only [say_eq, List.append_assoc]
  congr 1
theorem quarters_eq (x : List UInt8) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) (o : List UInt8) :
    quarters 4 x 1 y o = o ++ quarter y.toNat 1 ++ [10] ++ quarter y.toNat 4 ++ [10] ++ quarter y.toNat 7 ++ [10] ++ quarter y.toNat 10 := by
  have step : ∀ (n : Nat) (t : Nat) (o : List UInt8), 1 ≤ t → t + 3 ≤ 13 →
      quarters (n + 1) x (UInt64.ofNat t) y o = quarters n x (UInt64.ofNat (t + 3)) y (o ++ quarter y.toNat t ++ if t = 10 then [] else [10]) := by
    intro n t o t1 t13
    have t3 : UInt64.ofNat t + 3 = UInt64.ofNat (t + 3) := by simp
    have t10 : (UInt64.ofNat t == 10) = decide (t = 10) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj]; simp; omega
    rw [quarters]
    simp only [header_eq, t3, t10, decide_eq_true_eq]
    rw [show (0 : UInt64) = UInt64.ofNat 0 from rfl, rows_eq x y h1 h2 t t1 t13 6 0 _ (by omega), names_eq x 3 t o t1 t13, quarter]
    congr 1
    split <;> simp [put]
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, step 3 1 o (by omega) (by omega), step 2 4 _ (by omega) (by omega), step 1 7 _ (by omega) (by omega), step 0 10 _ (by omega) (by omega)]
  simp [quarters]
theorem year_eq (x : List UInt8) (y : UInt64) (h1 : 1 ≤ y.toNat) (h2 : y.toNat ≤ 9999) : year x y = 0 :: yearText y.toNat := by
  have dl := digits_len 4 y.toNat (by omega)
  have dc := digitCount_eq 20 y (Nat.lt_trans (UInt64.toNat_lt y) (by decide)) (by decide) (by decide)
  have c : ((60 - digitCount 20 y) / 2).toNat = (60 - (digits y.toNat).length) / 2 := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, dc]; simp only [UInt64.reduceToNat]; omega), dc]; rfl
  rw [year, quarters_eq x y h1 h2, dec20, fill_eq _ _ _ _ _ (by rw [c]; omega), c, yearText]
  simp only [put, List.append_assoc, List.nil_append, List.cons_append, show (0 : UInt64).toUInt8 = 0 from rfl, show (32 : UInt64).toUInt8 = 32 from rfl, show (10 : UInt64).toUInt8 = 10 from rfl]
theorem cal_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have hz := h.zero
  have hc := h.count
  generalize block args fs inp = x at *
  -- the first `--`
  have skip : ∃ ws, (if args.head? = some (text "--") then args.tail else args) = ws ∧
      (if 0 < rd x 0 && isArg 8 x 1 0x2d2d == 1 then 1 else 0 : UInt64) = (if args.head? = some (text "--") then 1 else 0) ∧
      Seg x (if args.head? = some (text "--") then 4 else 1) (argsEnd x) (words ws) ∧ (∀ a ∈ ws, 0 ∉ a) ∧ (rd x 0 - (if args.head? = some (text "--") then 1 else 0)).toNat = ws.length := by
    cases args with
    | nil =>
      have : ¬ 0 < rd x 0 := by rw [lt64, h3]; simp
      have e : rd x 0 = 0 := UInt64.toNat_inj.1 (by simpa using h3)
      exact ⟨[], rfl, by simp [this], h1, by simp, by simp [e]⟩
    | cons a as =>
      have ha : 0 ∉ a := hz a (by simp)
      obtain ⟨at1, rest⟩ := atArg h1 ha
      have s := arg_step h1 ha
      have k := at1.word 0x2d2d (text "--") (by decide)
      have pos : 0 < rd x 0 := by rw [lt64, h3]; simp
      simp only [pos, decide_true, Bool.true_and, k, decide_eq_true_eq, List.head?_cons, Option.some.injEq, List.tail_cons]
      by_cases p : a = text "--"
      · simp only [if_pos p]
        have e4 : argEnd (len' x) x 1 + 1 = 4 := by
          have len2 : a.length = 2 := by rw [p]; rfl
          have := s.1.le
          exact UInt64.toNat_inj.1 (by
            have h1 : (argEnd (len' x) x 1).toNat = 3 := by rw [show (1 : UInt64).toNat = 1 from rfl] at this; omega
            rw [UInt64.toNat_add, h1]; rfl)
        refine ⟨as, rfl, trivial, e4 ▸ rest, fun b hb => hz b (by simp [hb]), ?_⟩
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [h3]; simp)), h3]; simp
      · simp only [if_neg p]
        exact ⟨a :: as, rfl, trivial, h1, hz, by rw [UInt64.sub_zero]; exact h3⟩
  obtain ⟨ws, e1, e2, e3, e4, e5⟩ := skip
  have pe : (if (if args.head? = some (text "--") then 1 else 0 : UInt64) == 1 then 4 else 1 : UInt64) = (if args.head? = some (text "--") then 4 else 1) := by
    split <;> rfl
  rw [m, spec, e1]
  simp only [e2, pe]
  generalize (if args.head? = some (text "--") then 4 else 1 : UInt64) = p at e3 ⊢
  generalize rd x 0 - (if args.head? = some (text "--") then 1 else 0 : UInt64) = n at e5 ⊢
  have n1 : (n == 1) = decide (ws.length = 1) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, e5]; rfl
  have n2 : (n != 2) = decide (ws.length ≠ 2) := by rw [Bool.eq_iff_iff, bne_iff_ne, ne_eq, ← UInt64.toNat_inj, e5, decide_eq_true_eq]; rfl
  simp only [n1, n2, decide_eq_true_eq]
  match ws, e3, e4 with
  | [], _, _ => rw [if_neg (by simp), if_pos (by simp)]; rfl
  | a :: b :: c :: t, _, _ => rw [if_neg (by simp), if_pos (by simp)]; simp only [List.map]; split <;> simp_all [put]
  | [a], e3, e4 =>
    obtain ⟨g1, g2, _, _⟩ := arg_step e3 (e4 a (by simp))
    have v := num_eq (e4 a (by simp)) g1 g2
    rw [if_pos (by simp)]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, lt64, v, UInt64.reduceToNat, List.map]
    cases v1 : number a with
    | none => rw [if_pos (by simp)]; rfl
    | some y =>
      simp only [Option.getD_some]
      by_cases q : 1 ≤ y ∧ y ≤ 9999
      · rw [v1] at v; simp only [Option.getD_some] at v
        rw [if_neg (by omega), if_pos q, year_eq x _ (by omega) (by omega), v]
      · rw [if_pos (by omega), if_neg q]; rfl
  | [a, b], e3, e4 =>
    obtain ⟨g1, g2, g3, _⟩ := arg_step e3 (e4 a (by simp))
    obtain ⟨k1, k2, _, _⟩ := arg_step g3 (e4 b (by simp))
    have v1' := num_eq (e4 a (by simp)) g1 g2
    have v2' := num_eq (e4 b (by simp)) k1 k2
    rw [if_neg (by simp), if_neg (by simp)]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, lt64, v1', v2', UInt64.reduceToNat, List.map]
    cases v1 : number a with
    | none => rw [if_pos (by simp)]; rfl
    | some t => cases v2 : number b with
      | none => rw [if_pos (by simp)]; rfl
      | some y =>
        simp only [Option.getD_some]
        by_cases q : 1 ≤ t ∧ t ≤ 12 ∧ 1 ≤ y ∧ y ≤ 9999
        · rw [v1] at v1'; rw [v2] at v2'; simp only [Option.getD_some] at v1' v2'
          rw [if_neg (by omega), if_pos q]
          have : num x p = UInt64.ofNat ((⟨t - 1, by omega⟩ : Fin 12).val + 1) := UInt64.toNat_inj.1 (by simp only [v1']; simp; omega)
          rw [this, month_eq x _ _ (by omega) (by omega), v2']; simp only [show t - 1 + 1 = t by omega]
        · rw [if_pos (by omega), if_neg q]; rfl
