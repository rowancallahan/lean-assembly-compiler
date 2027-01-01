-- cal [MONTH] YEAR: one month, 1 to 12, or all twelve of one of the years 1 to 9999, with the change of September 1752. Not the
-- month of today.
-- lib: Text Args Print Num Say Lit
-- stdin: no
-- args: count
-- status: first
-- the name of month t, its first 8 characters and the others, and its length
def name1 (t : UInt64) : UInt64 := if t == 1 then 0x797261756e614a else if t == 2 then 0x7972617572626546 else if t == 3 then 0x686372614d else if t == 4 then 0x6c69727041 else if t == 5 then 0x79614d else if t == 6 then 0x656e754a else if t == 7 then 0x796c754a else if t == 8 then 0x747375677541 else if t == 9 then 0x65626d6574706553 else if t == 10 then 0x7265626f74634f else if t == 11 then 0x7265626d65766f4e else 0x7265626d65636544
def name2 (t : UInt64) : UInt64 := if t == 9 then 0x72 else 0
def nameLen (t : UInt64) : UInt64 := if t == 1 then 7 else if t == 2 then 8 else if t == 3 then 5 else if t == 4 then 5 else if t == 5 then 3 else if t == 6 then 4 else if t == 7 then 4 else if t == 8 then 6 else if t == 9 then 9 else if t == 10 then 7 else if t == 11 then 8 else 8
def leap (y : UInt64) : UInt64 := if y % 4 != 0 then 0 else if 1752 < y && y % 100 == 0 && y % 400 != 0 then 0 else 1
def monthLen (t y : UInt64) : UInt64 := if t == 2 then 28 + leap y else if t == 4 || t == 6 || t == 9 || t == 11 then 30 else 31
-- the days of the months before t in the year y
def before : Nat → UInt64 → UInt64 → UInt64 → UInt64
  | 0, t, y, d => d
  | n + 1, t, y, d => if t < 2 then d else before n (t - 1) y (d + monthLen (t - 1) y - (if t == 10 && y == 1752 then 11 else 0))
-- the day of the week of the first of the month, 0 Sunday; k is the last year
def weekday (t y : UInt64) : UInt64 :=
  let k : UInt64 := y - 1
  (6 + (if y < 1753 then k * 365 + k / 4 else k * 365 + k / 4 + 2 + k / 400 - k / 100) + before 12 t y 0) % 7
-- the place k of a month: three bytes; w is the first day of the week, l the last day of the month, g is 1 in September 1752
def cellAt (x : List UInt8) (k w l g : UInt64) (o : List UInt8) : List UInt8 :=
  let d : UInt64 := if k < w then 100 else if g == 1 && w + 2 ≤ k then k + 12 - w else k + 1 - w
  put (if l < d then put (put o 32) 32 else decPad x d 2 o) 32
-- the 42 places of the month, from place k on
def grid : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, w, l, g, o => o
  | n + 1, x, k, w, l, g, o =>
    let o1 := cellAt x k w l g o
    grid n x (k + 1) w l g (if k % 7 == 6 then put (put o1 32) 10 else o1)
def week : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, k, w, l, g, o => o
  | n + 1, x, k, w, l, g, o => week n x (k + 1) w l g (cellAt x k w l g o)
-- row r of the n months from t on, side by side
def across : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, y, r, o => o
  | n + 1, x, t, y, r, o =>
    across n x (t + 1) y r (put (week 7 x (r * 7) (weekday t y) (monthLen t y) (if t == 9 && y == 1752 then 1 else 0) o) 32)
def rows : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, y, r, o => o
  | n + 1, x, t, y, r, o => rows n x t y (r + 1) (put (across 3 x t y r o) 10)
-- the names of the n months from t on, each in the middle of 20 places
def names : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, o => o
  | n + 1, x, t, o =>
    let c : UInt64 := 20 - nameLen t
    names n x (t + 1) (fill 4096 x (c - c / 2 + 2) 32 (say 8 x (name2 t) (say 8 x (name1 t) (fill 4096 x (c / 2) 32 o))))
def month (x : List UInt8) (t y : UInt64) : List UInt8 :=
  let c : UInt64 := 20 - (nameLen t + 1 + digitCount 20 y)
  let o1 := dec 20 x y (put (say 8 x (name2 t) (say 8 x (name1 t) (fill 4096 x (c / 2) 32 (put [] 0)))) 32)
  let o2 := put (fill 4096 x (c - c / 2 + 2) 32 o1) 10
  let o3 := put (say 8 x 0x20206153 (say 8 x 0x207246206854 (say 8 x 0x206557207554 (say 8 x 0x206f4d207553 o2)))) 10
  grid 42 x 0 (weekday t y) (monthLen t y) (if t == 9 && y == 1752 then 1 else 0) o3
-- the months from t on, three side by side
def quarters : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, t, y, o => o
  | n + 1, x, t, y, o =>
    let o1 := put (names 3 x t o) 10
    let o2 := put (say 8 x 0x2020 (say 8 x 0x6153207246206854 (say 8 x 0x206557207554206f (say 8 x 0x4d20755320206153 (say 8 x 0x2072462068542065 (say 8 x 0x57207554206f4d20 (say 8 x 0x7553202061532072 (say 8 x 0x4620685420655720 (say 8 x 0x7554206f4d207553 (o1)))))))))) 10
    let o3 := rows 6 x t y 0 o2
    quarters n x (t + 3) y (if t == 10 then o3 else put o3 10)
def year (x : List UInt8) (y : UInt64) : List UInt8 :=
  quarters 4 x 1 y (put (dec 20 x y (fill 4096 x ((60 - digitCount 20 y) / 2) 32 (put [] 0))) 10)
def m (x : List UInt8) : List UInt8 :=
  let s : UInt64 := if 0 < rd x 0 && isArg 8 x 1 0x2d2d == 1 then 1 else 0
  let p : UInt64 := if s == 1 then 4 else 1
  let n : UInt64 := rd x 0 - s
  if n == 1 then
    let y : UInt64 := num x p
    if y == 0 || 9999 < y then put [] 64 else year x y
  else
    if n != 2 then put [] 64 else
    let t : UInt64 := num x p
    let y : UInt64 := num x (argEnd (len' x) x p + 1)
    if t == 0 || 12 < t || y == 0 || 9999 < y then put [] 64 else month x t y
