-- uses: Number Text Print Lit Matched
/-! ## What `expr` means
`[--] ARG ..` is one expression. From the weakest binding: `|`, `&`, the comparisons, `+ -`, `* / %`, `:`, each from left to right; `( )` round any expression.
A value is a word of the command line or a number that was calculated. Status 2: not an expression, not a number where one is needed, division by 0.
Status 3: a number outside -2^63 .. 2^63 - 1. Where `|` or `&` do not look at their right side, nothing fails there.
`s : p`: the basic regular expression `p` is matched at the start of `s`. Status 2 for a wrong expression, one that takes too much
room, one that is a calculated number, and for `\( \)` with a calculated number as `s`. -/
inductive Val where
  | word (a : List UInt8)
  | num (k : Int)
/-- the number that digits mean; nothing if there are none or something else -/
def natural (a : List UInt8) : Option Nat := if a ≠ [] ∧ a.all digit? then some (a.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) else none
/-- a word is a number if it is digits, maybe with a `-` (45) in front -/
def Val.int : Val → Option Int
  | .word a => if a.head? = some 45 then (natural (a.drop 1)).map (fun (n : Nat) => -(n : Int)) else (natural a).map (fun (n : Nat) => (n : Int))
  | .num k => some k
def Val.text : Val → List UInt8
  | .word a => a
  | .num k => (if k < 0 then [45] else []) ++ digits k.natAbs
/-- a number that was calculated, not a word -/
def Val.calculated : Val → Bool
  | .num _ => true
  | .word _ => false
def inRange (k : Int) : Bool := -9223372036854775808 ≤ k && k ≤ 9223372036854775807
/-- empty or 0 -/
def Val.null (a : Val) : Bool := a.text == [] || a.int == some 0
def result (k : Int) : Except UInt8 Val := if inRange k then .ok (.num k) else .error 3
/-- as numbers if both are numbers, else as in a dictionary -/
def compared (a b : Val) : Except UInt8 Ordering :=
  match a.int, b.int with
  | some m, some n => if inRange m && inRange n then .ok (if m = n then .eq else if m < n then .lt else .gt) else .error 3
  | _, _ => .ok (if a.text = b.text then .eq else if a.text < b.text then .lt else .gt)
/-- the operators, numbered from the weakest -/
def operators : List (List UInt8 × Nat) :=
  [(text "|", 1), (text "&", 2), (text "<", 3), (text "=", 4), (text "<=", 5), (text ">", 6), (text "!=", 7), (text ">=", 8), (text "+", 9), (text "-", 10), (text "*", 11), (text "/", 12), (text "%", 13), (text ":", 14)]
def opOf (w : List UInt8) : Nat := (operators.lookup w).getD 0
def level (o : Nat) : Nat := if o = 0 then 9 else if o = 1 then 0 else if o = 2 then 1 else if o ≤ 8 then 2 else if o ≤ 10 then 3 else if o ≤ 13 then 4 else 5
/-- `/` and `%` round towards 0 -/
def arithmetic (o : Nat) (a b : Val) : Except UInt8 Val :=
  match a.int, b.int with
  | some m, some n =>
    if !(inRange m && inRange n) then .error 3 else
    if o = 9 then result (m + n) else if o = 10 then result (m - n) else if o = 11 then result (m * n) else
    if n = 0 then .error 2 else if o = 12 then result (m.tdiv n) else result (m.tmod n)
  | _, _ => .error 2
/-- the orders for which a comparison says 1 -/
def ordersOf (o : Nat) : List Ordering := if o = 3 then [.lt] else if o = 4 then [.eq] else if o = 5 then [.lt, .eq] else if o = 6 then [.gt] else if o = 7 then [.lt, .gt] else [.eq, .gt]
/-- the bytes r.1 .. r.2 - 1 -/
def piece (w : List UInt8) (r : Nat × Nat) : List UInt8 := (w.drop r.1).take (r.2 - r.1)
/-- `a : b`: the number of bytes matched at the start of `a`, or what the first group matched -/
def matched (a b : Val) : Except UInt8 Val :=
  match b with
  | .num _ => .error 2
  | .word p => match patternOf .basic false p true with
    | none => .error 2
    | some P =>
      if 65536 < room P then .error 2 else
      if P.markOf 1 ≠ 0 ∧ a.calculated = true then .error 2 else
      match firstMatch P a.text 0 with
      | some (0, y) => .ok (if P.markOf 1 = 0 then .num y else .word (piece a.text (P.group a.text 1 0 y)))
      | _ => .ok (if P.markOf 1 = 0 then .num 0 else .word [])
-- a repeated group and the empty text (XBD 9.3.6)
#guard match matched (.word (text "11a")) (.word (text "[0-9]\\(1*\\)\\{1,2\\}a")) with | .ok (.word r) => r == text "1" | _ => false
#guard match matched (.word (text "bc")) (.word (text "\\(a*\\)*")) with | .ok (.word r) => r == text "" | _ => false
#guard match matched (.word (text "a")) (.word (text "\\(a*\\)\\{2\\}")) with | .ok (.word r) => r == text "" | _ => false
#guard match matched (.word (text "a")) (.word (text "\\(a*\\)\\{0,2\\}")) with | .ok (.word r) => r == text "a" | _ => false
def applyOp (o : Nat) (a b : Val) : Except UInt8 Val :=
  if o = 1 then .ok (if !a.null then a else if !b.null then b else .num 0) else
  if o = 2 then .ok (if !a.null && !b.null then a else .num 0) else
  if o ≤ 8 then (compared a b).bind fun c => .ok (.num (if c ∈ ordersOf o then 1 else 0)) else if o = 14 then matched a b else arithmetic o a b
/-- `|` behind something, `&` behind nothing: the right side is not looked at -/
def skips (o : Nat) (a : Val) : Bool := o == 1 && !a.null || o == 2 && a.null
/-- `g` below 6: an expression of level `g` at the front of the words; 6: a word or `( expression )`; `g` from 10: operators of level `g - 10` behind the value `v`.
`q`: the value is not looked at. The first number bounds the depth; no command line reaches it. -/
def parse : Nat → Bool → Nat → Val → List (List UInt8) → Except UInt8 (Val × List (List UInt8))
  | 0, _, _, _, _ => .error 2
  | n + 1, q, g, v, ws =>
    if g = 6 then
      match ws with
      | [] => .error 2
      | w :: t =>
        if w = text "(" then (parse n q 0 v t).bind fun r => if r.2.head? = some (text ")") then .ok (r.1, r.2.tail) else .error 2
        else if w = text ")" || w = text "+" then .error 2 else .ok (.word w, t)
    else if g < 6 then (parse n q (g + 1) v ws).bind fun r => parse n q (g + 10) r.1 r.2
    else
      match ws with
      | [] => .ok (v, [])
      | w :: t =>
        if level (opOf w) ≠ g - 10 then .ok (v, w :: t) else
        (parse n (q || skips (opOf w) v) (g - 9) v t).bind fun r =>
        (if q then .ok (.num 0) else applyOp (opOf w) v r.1).bind fun s => parse n q g s r.2
def spec (args _files : List (List UInt8)) (_inp : List UInt8) : UInt8 × List UInt8 :=
  match parse 1099511627776 false 0 (.num 0) (if args.head? = some (text "--") then args.tail else args) with
  | .error s => (s, [])
  | .ok (a, []) => (if a.null then 1 else 0, a.text ++ [10])
  | .ok _ => (2, [])
/-! ## The program's values -/
/-- the number that the program's 64 bits mean -/
def signed (a : UInt64) : Int := if a.toNat < 9223372036854775808 then a.toNat else (a.toNat : Int) - 18446744073709551616
def Rep (x : List UInt8) (k v : UInt64) : Val → Prop
  -- a word of the command line, or a piece `p .. q` of one: behind it stands `r` and the 0 byte
  | .word a => ∃ p q r j, (k = 0 ∧ v = p ∧ r = [] ∨ k = 2 ∧ v.toNat = p.toNat * 4294967296 + q.toNat) ∧ Seg x p q a ∧ Seg x q j r ∧ rd x j = 0 ∧ 0 ∉ a ++ r ∧ 0 < p.toNat
  | .num m => k = 1 ∧ signed v = m ∧ inRange m = true
theorem signed_zero (v : UInt64) : signed v = 0 ↔ v = 0 := by
  rw [← UInt64.toNat_inj]; have := v.toNat_lt; simp only [signed, UInt64.toNat_zero]; split <;> omega
theorem signed_inj {a b} (h : signed a = signed b) : a = b := by
  rw [← UInt64.toNat_inj]; have := a.toNat_lt; have := b.toNat_lt; simp only [signed] at h; split at h <;> split at h <;> omega
theorem fits_signed (a : UInt64) : inRange (signed a) = true := by
  have := a.toNat_lt; simp only [inRange, signed, Bool.and_eq_true, decide_eq_true_eq]; constructor <;> split <;> exact decide_eq_true (by omega)
theorem rep_num (x : List UInt8) {m : Int} {v : UInt64} (h : signed v = m) : Rep x 1 v (.num m) := ⟨rfl, h, h ▸ fits_signed v⟩
def OkR (x : List UInt8) (i : UInt64) (r : R) : Except UInt8 Val → Prop
  | .ok c => r.st = 0 ∧ Rep x r.k r.v c ∧ r.i = i
  | .error s => r.st.toUInt8 = s ∧ r.st ≠ 0
theorem ok_stop (x : List UInt8) (i : UInt64) (s : UInt64) (h : s ≠ 0) : OkR x i (stop s) (.error s.toUInt8) := ⟨rfl, h⟩
theorem ok_count (x : List UInt8) (i v : UInt64) {m : Int} (h : signed v = m) : OkR x i (count v i) (.ok (.num m)) := ⟨rfl, rep_num x h, rfl⟩
/-! ### reading digits -/
def enc (t : Nat) : UInt64 := if t ≤ 9223372036854775808 then t.toUInt64 else 18446744073709551614
theorem fold_ge (a : List UInt8) : ∀ t, t ≤ a.foldl (fun n d => n * 10 + (d.toNat - 48)) t := by
  induction a with
  | nil => intro t; exact Nat.le_refl t
  | cons d a ih => intro t; exact Nat.le_trans (show t ≤ t * 10 + (d.toNat - 48) by omega) (ih _)
theorem magnitude_eq (a : List UInt8) (ha : 0 ∉ a) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (t : Nat), Seg x i j a → rd x j = 0 → a.length ≤ n →
    magnitude n x i (enc t) = if a.all digit? then enc (a.foldl (fun n d => n * 10 + (d.toNat - 48)) t) else 18446744073709551615 := by
  induction a with
  | nil => intro n x i j t h h0 _; cases h.nil_eq; cases n <;> simp [magnitude, h0]
  | cons d a ih =>
    intro n x i j t h h0 hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons; simp only [List.mem_cons, not_or] at ha
    cases n with
    | zero => simp at hn
    | succ n =>
      have hd : ¬ d = 0 := Ne.symm ha.1
      rw [magnitude, h2, if_neg (by simp [zero8, hd])]
      by_cases hg : digit? d
      · have hg' : 48 ≤ d.toNat ∧ d.toNat ≤ 57 := by simpa [digit?, UInt8.le_iff_toNat_le] using hg
        rw [if_neg (by simp [UInt64.lt_iff_toNat_lt]; omega)]
        have e : (d.toUInt64 - 48).toNat = d.toNat - 48 := by
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
        have next : (if 922337203685477580 < enc t then (18446744073709551614 : UInt64) else
            if 9223372036854775808 < enc t * 10 + (d.toUInt64 - 48) then 18446744073709551614 else enc t * 10 + (d.toUInt64 - 48)) = enc (t * 10 + (d.toNat - 48)) := by
          by_cases q : t ≤ 922337203685477580
          · have et : enc t = t.toUInt64 := if_pos (by omega)
            have tn : t.toUInt64.toNat = t := by simp; omega
            have s : (t.toUInt64 * 10 + (d.toUInt64 - 48)).toNat = t * 10 + (d.toNat - 48) := by
              rw [UInt64.toNat_add, UInt64.toNat_mul, e, tn]; simp; omega
            rw [et, if_neg (by rw [lt64, tn]; simp; omega)]
            by_cases r : t * 10 + (d.toNat - 48) ≤ 9223372036854775808
            · rw [if_neg (by rw [lt64, s]; simp; omega), enc, if_pos r]
              exact UInt64.toNat_inj.1 (by rw [s]; simp; omega)
            · rw [if_pos (by rw [lt64, s]; simp; omega), enc, if_neg r]
          · have big : 922337203685477580 < enc t := by
              rw [lt64, enc]; split
              · simp; omega
              · decide
            rw [if_pos big, enc, if_neg (by omega)]
        simp only []
        rw [next, ih ha.2 n x (i + 1) j _ h3 h0 (by simpa using hn)]
        simp [hg]
      · rw [if_pos (by simp [digit?, UInt8.le_iff_toNat_le] at hg; simp [UInt64.lt_iff_toNat_lt]; omega)]
        simp [hg]
/-- what `asNumber` says about a value -/
def Says (n : N) : Option Int → Prop
  | none => n.f = 0
  | some m => if inRange m then n.f = 1 ∧ signed n.v = m else n.f = 2
theorem digits_not_max (a : List UInt8) : enc (a.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) ≠ 18446744073709551615 := by
  intro h; have := congrArg UInt64.toNat h; revert this; unfold enc; split
  · simp; omega
  · decide
theorem says_mag (a : List UInt8) (neg : Bool) (m : UInt64) (ha : a ≠ []) (hm : m = if a.all digit? then enc (a.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) else 18446744073709551615) :
    Says (if m == 18446744073709551615 then { f := 0, v := 0 } else
      if neg then (if m ≤ 9223372036854775808 then { f := 1, v := 0 - m } else { f := 2, v := 0 }) else
      if m < 9223372036854775808 then { f := 1, v := m } else { f := 2, v := 0 })
      (if neg then (natural a).map (fun (n : Nat) => -(n : Int)) else (natural a).map (fun (n : Nat) => (n : Int))) := by
  by_cases q : a.all digit?
  · rw [if_pos q] at hm
    have hn : natural a = some (a.foldl (fun n d => n * 10 + (d.toNat - 48)) 0) := if_pos ⟨ha, q⟩
    have nm := digits_not_max a
    rw [← hm] at nm
    rw [if_neg (by simpa using nm), hn]
    generalize a.foldl (fun n d => n * 10 + (d.toNat - 48)) 0 = t at *
    have mt : m.toNat = if t ≤ 9223372036854775808 then t else 18446744073709551614 := by
      rw [hm, enc]; split
      · simp; omega
      · rfl
    cases neg
    · simp only [Bool.false_eq_true, if_false, Option.map_some, Says]
      by_cases r : t < 9223372036854775808
      · have mv : m.toNat = t := by rw [mt, if_pos (by omega)]
        rw [if_pos (show inRange (t : Int) = true by simp [inRange]; omega), if_pos (by rw [lt64, mv]; simpa using r)]
        exact ⟨rfl, by simp only [signed, mv, if_pos r]⟩
      · have : ¬ m < 9223372036854775808 := by rw [lt64, mt]; split <;> simp <;> omega
        rw [if_neg (show ¬ inRange (t : Int) = true by simp [inRange]; omega), if_neg this]
    · simp only [if_true, Option.map_some, Says]
      by_cases r : t ≤ 9223372036854775808
      · have mv : m.toNat = t := by rw [mt, if_pos r]
        have sv : signed (0 - m) = -(t : Int) := by
          have e : (0 - m).toNat = (18446744073709551616 - t) % 18446744073709551616 := by rw [UInt64.toNat_sub, mv]; simp
          simp only [signed, e]; split <;> omega
        rw [if_pos (show inRange (-(t : Int)) = true by simp [inRange]; omega), if_pos (by rw [UInt64.le_iff_toNat_le, mv]; simpa using r)]
        exact ⟨rfl, sv⟩
      · have : ¬ m ≤ 9223372036854775808 := by rw [UInt64.le_iff_toNat_le, mt, if_neg r]; decide
        rw [if_neg (show ¬ inRange (-(t : Int)) = true by simp [inRange]; omega), if_neg this]
  · rw [if_neg q] at hm
    have hn : natural a = none := if_neg (fun r => q r.2)
    rw [if_pos (by simp [hm]), hn]; cases neg <;> exact rfl
theorem asNumber_word {x : List UInt8} {v j a} (h0 : 0 ∉ a) (h1 : Seg x v j a) (h2 : rd x j = 0) : Says (asNumber x 0 v) (Val.word a).int := by
  have key : ∀ (b : List UInt8) (p : UInt64) (neg : Bool), 0 ∉ b → Seg x p j b →
      Says (if rd x p == 0 then { f := 0, v := 0 } else
        if magnitude (len' x) x p 0 == 18446744073709551615 then { f := 0, v := 0 } else
        if neg then (if magnitude (len' x) x p 0 ≤ 9223372036854775808 then { f := 1, v := 0 - magnitude (len' x) x p 0 } else { f := 2, v := 0 }) else
        if magnitude (len' x) x p 0 < 9223372036854775808 then { f := 1, v := magnitude (len' x) x p 0 } else { f := 2, v := 0 })
        (if neg then (natural b).map (fun (n : Nat) => -(n : Int)) else (natural b).map (fun (n : Nat) => (n : Int))) := by
    intro b p neg hb hp
    cases b with
    | nil =>
      cases hp.nil_eq; rw [if_pos (by simp [h2])]
      cases neg <;> exact rfl
    | cons c b =>
      have hc : ¬ c = 0 := by simp at hb; exact Ne.symm hb.1
      rw [if_neg (by simp [hp.cons.2.1, zero8, hc])]
      exact says_mag (c :: b) neg _ (by simp) (magnitude_eq _ hb _ x p j 0 hp h2 hp.fuel)
  have e1 : ((1 : UInt64) == 0) = false := rfl
  have sign : (rd x v == 45) = decide (a.head? = some 45) := by
    cases a with
    | nil => cases h1.nil_eq; simp [h2]
    | cons c a => rw [h1.cons.2.1, Bool.eq_iff_iff]; simp [eqn]
  have z : ((0 : UInt64) == 1) = false := rfl
  simp only [asNumber, z, Bool.false_eq_true, if_false, sign, Val.int]
  by_cases s : a.head? = some 45
  · simp only [s, decide_true, if_true]
    cases a with
    | nil => simp at s
    | cons c a =>
      simp at h0
      have := key a (v + 1) true (by simp [h0.2]) h1.cons.2.2.1
      simpa only [if_true, beq_self_eq_true, List.drop_one, List.tail_cons] using this
  · simp only [s, decide_false, Bool.false_eq_true, if_false, UInt64.add_zero]
    have := key a v false h0 h1
    simpa only [Bool.false_eq_true, if_false, show ((0 : UInt64) == 1) = false from rfl] using this
theorem magnitudeB_eq (n : Nat) (t : List UInt8) : ∀ i a, magnitudeB n t i a = magnitude n t i a := by
  induction n with
  | zero => intros; rfl
  | succ n ih => intro i a; simp only [magnitudeB, magnitude, ih]
theorem asText_eq (t : List UInt8) : asText t = asNumber t 0 0 := by
  have z : ((0 : UInt64) == 1) = false := rfl
  simp only [asText, asNumber, z, Bool.false_eq_true, if_false, UInt64.zero_add, magnitudeB_eq]
/-- the numbers of a piece: where it starts and ends -/
theorem piece_bounds {x p q a} (h : Seg x p q a) {v : UInt64} (hv : v.toNat = p.toNat * 4294967296 + q.toNat) : v / 4294967296 = p ∧ v % 4294967296 = q := by
  have := h.le; have := p.toNat_lt; have := q.toNat_lt
  constructor <;> apply UInt64.toNat_inj.1
  · rw [UInt64.toNat_div, hv]; simp only [UInt64.reduceToNat]; omega
  · rw [UInt64.toNat_mod, hv]; simp only [UInt64.reduceToNat]; omega
theorem textOf_eq {x k v a} (h : Rep x k v a) : textOf x k v = a.text := by
  cases a with
  | word a =>
    obtain ⟨p, q, r, j, hk, h1, h2, h3, h0, _⟩ := h
    rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hv⟩
    · have e : q = j := h2.nil_eq
      subst e
      rw [textOf, if_pos (by rfl), argEnd_eq a (by simpa using h0) _ x v q h1 h3 h1.fuel, copy_all h1]; rfl
    · obtain ⟨e1, e2⟩ := piece_bounds h1 hv
      rw [textOf, if_neg (by decide), if_pos (by rfl), e1, e2, copy_all h1]; rfl
  | num m =>
    obtain ⟨rfl, h1, _⟩ := h
    rw [textOf, if_neg (by decide), if_neg (by decide), numText, isNeg, Val.text]
    have := v.toNat_lt
    by_cases r : v < 9223372036854775808
    · rw [lt64] at r; simp only [UInt64.reduceToNat] at r
      simp only [signed, if_pos r] at h1
      have c : v < 9223372036854775808 := by rw [lt64]; simpa using r
      have f : ((0 : UInt64) == 1) = false := rfl
      have m0 : ¬ m < 0 := by omega
      simp only [if_pos c, f, Bool.false_eq_true, if_false, dec20, if_neg m0, show m.natAbs = v.toNat by omega]
    · rw [lt64] at r; simp only [UInt64.reduceToNat] at r
      simp only [signed, if_neg r] at h1
      have e : (0 - v).toNat = m.natAbs := by rw [UInt64.toNat_sub]; simp; omega
      have c : ¬ v < 9223372036854775808 := by rw [lt64]; simpa using r
      have m0 : m < 0 := by have := v.toNat_lt; omega
      simp only [if_neg c, beq_self_eq_true, if_true, dec20, if_pos m0, e]; rfl
theorem text_short {x k v a} (h : Rep x k v a) : a.text.length < 2 ^ 32 := by
  cases a with
  | word a => obtain ⟨p, q, r, j, _, h1, _⟩ := h; have := h1.le; simp only [Val.text]; omega
  | num m =>
    obtain ⟨_, _, h2⟩ := h
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at h2
    have := digits_len 19 m.natAbs (by omega)
    simp only [Val.text, List.length_append]; split <;> simp <;> omega
theorem numberOf_eq {x k v a} (h : Rep x k v a) : Says (numberOf x k v) a.int := by
  cases a with
  | num m => obtain ⟨rfl, h1, h2⟩ := h; rw [numberOf, if_neg (by decide)]; simp only [asNumber, beq_self_eq_true, if_true, Val.int, Says, h2, if_true]; exact ⟨trivial, h1⟩
  | word a =>
    have ht := textOf_eq h
    have hs := text_short h
    obtain ⟨p, q, r, j, hk, h1, h2, h3, h0, _⟩ := h
    rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hv⟩
    · have e : q = j := h2.nil_eq
      subst e
      rw [numberOf, if_neg (by decide)]; exact asNumber_word (by simpa using h0) h1 h3
    · rw [numberOf, if_pos (by rfl), ht, asText_eq]
      simp only [Val.text] at hs
      have z : rd a (len a) = 0 := by
        unfold rd len; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; simp [List.getD_eq_getElem?_getD]
      exact asNumber_word (fun c => h0 (List.mem_append_left _ c)) (Seg.all a hs) z
/-! ### the operators -/
theorem text_empty {x k v a} (h : Rep x k v a) : ((k == 0 && rd x v == 0) || (k == 2 && v / 4294967296 == v % 4294967296)) = (a.text == []) := by
  cases a with
  | word a =>
    obtain ⟨p, q, r, j, hk, h1, h2, h3, h0, _⟩ := h
    rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hv⟩
    · have e : q = j := h2.nil_eq
      subst e
      have c2 : ((0 : UInt64) == 2) = false := rfl
      simp only [c2, Bool.false_and, Bool.or_false, beq_self_eq_true, Bool.true_and, Val.text]
      cases a with
      | nil => cases h1.nil_eq; simp [h3]
      | cons c a =>
        have hc : ¬ c = 0 := by simp at h0; exact Ne.symm h0.1
        simp [h1.cons.2.1, zero8, hc]
    · obtain ⟨e1, e2⟩ := piece_bounds h1 hv
      have c0 : ((2 : UInt64) == 0) = false := rfl
      simp only [c0, Bool.false_and, Bool.false_or, beq_self_eq_true, Bool.true_and, e1, e2, Val.text]
      have := h1.size
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro c; subst c; cases a with
        | nil => rfl
        | cons b a => have := h1.size; simp at this
      · intro c; subst c; exact h1.nil_eq
  | num m =>
    obtain ⟨rfl, _, _⟩ := h
    have : digits m.natAbs ≠ [] := by rw [digits]; split <;> simp
    have c0 : ((1 : UInt64) == 0) = false := rfl
    have c2 : ((1 : UInt64) == 2) = false := rfl
    simp [c0, c2, Val.text, this]
theorem null_eq {x k v a} (h : Rep x k v a) : null x k v = if a.null then 1 else 0 := by
  have hs := numberOf_eq h
  have e := text_empty h
  have z : ((numberOf x k v).f == 1 && (numberOf x k v).v == 0) = (a.int == some 0) := by
    cases q : a.int with
    | none => rw [q] at hs; simp only [Says] at hs; simp [hs]
    | some m =>
      rw [q] at hs; simp only [Says] at hs
      split at hs
      · obtain ⟨h1, h2⟩ := hs
        have : ((numberOf x k v).v == 0) = (m == 0) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← signed_zero, h2]
        rw [h1, this]; rfl
      · rename_i r
        have : m ≠ 0 := fun c => r (by subst c; decide)
        simp [hs, this]
  rw [null]; simp only [z, Val.null, ← e]
  cases (k == 0 && rd x v == 0) <;> cases (k == 2 && v / 4294967296 == v % 4294967296) <;> cases (a.int == some 0) <;> simp
theorem null_zero {x k v a} (h : Rep x k v a) : (null x k v == 0) = !a.null := by rw [null_eq h]; cases a.null <;> rfl
theorem null_one {x k v a} (h : Rep x k v a) : (null x k v == 1) = a.null := by rw [null_eq h]; cases a.null <;> rfl
theorem decided_eq {x k v a} (h : Rep x k v a) (o : UInt64) : decided x o k v = if skips o.toNat a then 1 else 0 := by
  have e : ∀ c : UInt64, (o == c) = (o.toNat == c.toNat) := fun c => by rw [Bool.eq_iff_iff]; simp [← UInt64.toNat_inj]
  rw [decided, skips, null_zero h, null_one h, e 1, e 2]; rfl
theorem cmpText_eq (a b : List UInt8) (ha : a.length < 2 ^ 32) (hb : b.length < 2 ^ 32) : ∀ (n : Nat) (i : UInt64) (l r : List UInt8), Seg a i (len a) l → Seg b i (len b) r → l.length < n →
    cmpText n a b i = if l = r then 1 else if l < r then 0 else 2 := by
  intro n
  induction n with
  | zero => intro i l r _ _ h; omega
  | succ n ih =>
    intro i l r h1 h2 hn
    rw [cmpText]
    cases l with
    | nil =>
      have na := h1.nil
      cases r with
      | nil => simp [na, h2.nil]
      | cons d r => simp [na, h2.cons.1]
    | cons c l =>
      obtain ⟨g1, g2, g3, _⟩ := h1.cons
      cases r with
      | nil => simp [g1, h2.nil]
      | cons d r =>
        obtain ⟨f1, f2, f3, _⟩ := h2.cons
        rw [if_pos (by simp [g1, f1]), g2, f2, ih _ l r g3 f3 (by simpa using hn)]
        simp only [lt8, List.cons_lt_cons_iff, List.cons.injEq]
        by_cases q1 : c < d
        · have : c ≠ d := fun q => by subst q; exact absurd q1 (UInt8.lt_irrefl c)
          simp [q1, this]
        · by_cases q2 : d < c
          · have : c ≠ d := fun q => by subst q; exact absurd q2 (UInt8.lt_irrefl c)
            simp [q1, q2, this]
          · have : c = d := UInt8.le_antisymm (UInt8.not_lt.1 q2) (UInt8.not_lt.1 q1)
            simp [this, UInt8.lt_irrefl]
def bit3 : Ordering → UInt64 | .lt => 0 | .eq => 1 | .gt => 2
theorem order_bit (o : UInt64) (h1 : 3 ≤ o.toNat) (h2 : o.toNat ≤ 8) (c : Ordering) :
    ((if o = 3 then 1 else if o = 4 then 2 else if o = 5 then 3 else if o = 6 then 4 else if o = 7 then 5 else 6 : UInt64) >>> bit3 c) &&& 1 = if c ∈ ordersOf o.toNat then 1 else 0 := by
  have : ∀ k : Fin 9, 3 ≤ k.val → ∀ c ∈ [Ordering.lt, .eq, .gt],
      ((if UInt64.ofNat k.val = 3 then 1 else if UInt64.ofNat k.val = 4 then 2 else if UInt64.ofNat k.val = 5 then 3 else if UInt64.ofNat k.val = 6 then 4 else if UInt64.ofNat k.val = 7 then 5 else 6 : UInt64) >>> bit3 c) &&& 1 = if c ∈ ordersOf k.val then 1 else 0 := by decide
  have := this ⟨o.toNat, by omega⟩ h1 c (by cases c <;> simp)
  simpa using this
theorem compare_eq {x k v j w a b} (ha : Rep x k v a) (hb : Rep x j w b) (o i : UInt64) (o1 : 3 ≤ o.toNat) (o2 : o.toNat ≤ 8) :
    OkR x i (compareOp x o k v j w i) ((compared a b).bind fun c => .ok (.num (if c ∈ ordersOf o.toNat then 1 else 0))) := by
  have sa := numberOf_eq ha; have sb := numberOf_eq hb
  have ta := textOf_eq ha; have tb := textOf_eq hb
  have la := text_short ha; have lb := text_short hb
  have words : cmpText 1099511627776 (textOf x k v) (textOf x j w) 0 = bit3 (if a.text = b.text then .eq else if a.text < b.text then .lt else .gt) := by
    have z : ∀ l : List UInt8, l.length < 2 ^ 32 → Seg l 0 (len l) l := fun l hl => Seg.all l hl
    rw [ta, tb, cmpText_eq _ _ la lb _ 0 _ _ (z _ la) (z _ lb) (by omega)]
    split
    · rfl
    · split <;> rfl
  have last : ∀ c : Ordering, OkR x i (count (((if o = 3 then 1 else if o = 4 then 2 else if o = 5 then 3 else if o = 6 then 4 else if o = 7 then 5 else 6 : UInt64) >>> bit3 c) &&& 1) i)
      (.ok (.num (if c ∈ ordersOf o.toNat then 1 else 0))) := fun c => by
    rw [order_bit o o1 o2]; exact ok_count x i _ (by split <;> rfl)
  simp only [compareOp, compared]
  cases qa : a.int with
  | none =>
    rw [qa] at sa; simp only [Says] at sa
    simp only [sa, beq_self_eq_true, Bool.true_or, if_true, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, words, beq_iff_eq]
    exact last _
  | some m => cases qb : b.int with
    | none =>
      rw [qb] at sb; simp only [Says] at sb
      simp only [sb, beq_self_eq_true, Bool.or_true, if_true, bne_self_eq_false, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, words, beq_iff_eq]
      exact last _
    | some n =>
      rw [qa] at sa; rw [qb] at sb; simp only [Says] at sa sb
      by_cases fa : inRange m = true
      · by_cases fb : inRange n = true
        · rw [if_pos fa] at sa; rw [if_pos fb] at sb
          obtain ⟨a1, a2⟩ := sa; obtain ⟨b1, b2⟩ := sb
          have e1 : ((numberOf x k v).v = (numberOf x j w).v) = (m = n) := propext ⟨fun q => by rw [← a2, ← b2, q], fun q => signed_inj (by rw [a2, b2, q])⟩
          have e2 : ((numberOf x k v).v + 9223372036854775808 < (numberOf x j w).v + 9223372036854775808) = (m < n) := by
            rw [lt64, UInt64.toNat_add, UInt64.toNat_add, ← a2, ← b2]
            have := (numberOf x k v).v.toNat_lt; have := (numberOf x j w).v.toNat_lt
            simp only [UInt64.reduceToNat, signed]
            exact propext ⟨fun q => by split <;> split <;> omega, fun q => by split at q <;> split at q <;> omega⟩
          have f0 : ((1 : UInt64) == 0) = false := rfl
          have f2 : ((1 : UInt64) == 2) = false := rfl
          simp only [a1, b1, f0, f2, Bool.or_self, Bool.and_false, Bool.false_eq_true, if_false, fa, fb, Bool.and_self, if_true, beq_iff_eq, e1, e2]
          have c : (if m = n then 1 else if m < n then 0 else 2 : UInt64) = bit3 (if m = n then .eq else if m < n then .lt else .gt) := by
            split
            · rfl
            · split <;> rfl
          rw [c]; exact last _
        · rw [if_pos fa] at sa; rw [if_neg fb] at sb
          have nb : inRange n = false := by simpa using fb
          have g : ((numberOf x k v).f != 0 && (numberOf x j w).f != 0 && ((numberOf x k v).f == 2 || (numberOf x j w).f == 2)) = true := by rw [sa.1, sb]; rfl
          simp only [g, if_true, nb, Bool.and_false, Bool.false_eq_true, if_false]
          exact ok_stop x i 3 (by decide)
      · rw [if_neg fa] at sa
        have na : inRange m = false := by simpa using fa
        have g : ((numberOf x k v).f != 0 && (numberOf x j w).f != 0 && ((numberOf x k v).f == 2 || (numberOf x j w).f == 2)) = true := by
          split at sb
          · rw [sa, sb.1]; rfl
          · rw [sa, sb]; rfl
        simp only [g, if_true, na, Bool.false_and, Bool.false_eq_true, if_false]
        exact ok_stop x i 3 (by decide)
/-! ### arithmetic -/
theorem isNeg_eq (a : UInt64) : isNeg a = if signed a < 0 then 1 else 0 := by
  have := a.toNat_lt
  have e : (a < 9223372036854775808) = ¬ signed a < 0 := by
    rw [lt64]; simp only [UInt64.reduceToNat, signed]; exact propext ⟨fun q => by rw [if_pos q]; omega, fun q => by split at q <;> omega⟩
  simp only [isNeg, e]; by_cases q : signed a < 0 <;> simp [q]
def magOf (a : UInt64) : UInt64 := if isNeg a == 1 then 0 - a else a
theorem mag_eq (a : UInt64) : (magOf a).toNat = (signed a).natAbs := by
  have := a.toNat_lt
  rw [magOf, isNeg_eq]
  by_cases q : signed a < 0
  · rw [if_pos q, if_pos (by rfl), UInt64.toNat_sub]
    simp only [signed] at q ⊢; simp only [UInt64.toNat_zero]; split at q <;> split <;> omega
  · rw [if_neg q, if_neg (by decide)]
    simp only [signed] at q ⊢; split at q <;> split <;> omega
theorem signed_of (r : UInt64) (neg : Bool) (t : Nat) (h : r.toNat = t) (ht : t < 9223372036854775808 ∨ neg = true ∧ t ≤ 9223372036854775808) :
    signed (if neg then 0 - r else r) = if neg then -(t : Int) else t := by
  have := r.toNat_lt
  cases neg
  · simp only [Bool.false_eq_true, false_and, or_false] at ht ⊢
    simp only [Bool.false_eq_true, if_false, signed, h, if_pos ht]
  · simp only [if_true]
    have e : (0 - r).toNat = (18446744073709551616 - t) % 18446744073709551616 := by rw [UInt64.toNat_sub, h]; simp
    have : t ≤ 9223372036854775808 := by rcases ht with q | q <;> omega
    simp only [signed, e]; split <;> omega
theorem differ (a b : UInt64) : (isNeg a != isNeg b) = (decide (signed a < 0) != decide (signed b < 0)) ∧ (isNeg a == isNeg b) = (decide (signed a < 0) == decide (signed b < 0)) := by
  rw [isNeg_eq, isNeg_eq]; by_cases p : signed a < 0 <;> by_cases q : signed b < 0 <;> simp [p, q]
theorem result_ok (x : List UInt8) (i v : UInt64) (m : Int) (h : inRange m = true → signed v = m) (r : R) (hr : r = if inRange m then count v i else stop 3) : OkR x i r (result m) := by
  subst hr; rw [result]
  by_cases q : inRange m = true
  · rw [if_pos q, if_pos q]; exact ok_count x i v (h q)
  · rw [if_neg q, if_neg q]; exact ok_stop x i 3 (by decide)
/-- the 64 bits of a sum or difference mean the right number, or one 2^64 away -/
theorem add_wraps (a b : UInt64) :
    (inRange (signed a + signed b) = true ∧ signed (a + b) = signed a + signed b) ∨
    (inRange (signed a + signed b) = false ∧ (9223372036854775807 < signed a + signed b ∧ signed (a + b) = signed a + signed b - 18446744073709551616 ∨
      signed a + signed b < -9223372036854775808 ∧ signed (a + b) = signed a + signed b + 18446744073709551616)) := by
  have := a.toNat_lt; have := b.toNat_lt
  have k : (-9223372036854775808 ≤ signed a + signed b ∧ signed a + signed b ≤ 9223372036854775807) ∧ signed (a + b) = signed a + signed b ∨
      9223372036854775807 < signed a + signed b ∧ signed (a + b) = signed a + signed b - 18446744073709551616 ∨
      signed a + signed b < -9223372036854775808 ∧ signed (a + b) = signed a + signed b + 18446744073709551616 := by
    simp only [signed, UInt64.toNat_add]
    repeat' split
    all_goals omega
  rcases k with ⟨h, e⟩ | h | h
  · exact .inl ⟨by simp [inRange, h.1, h.2], e⟩
  · refine .inr ⟨?_, .inl h⟩; have := h.1; simp [inRange]; omega
  · refine .inr ⟨?_, .inr h⟩; have := h.1; simp [inRange]; omega
theorem add_eq (x : List UInt8) (a b i : UInt64) :
    OkR x i (let s : UInt64 := a + b; if isNeg a == isNeg b && isNeg s != isNeg a then stop 3 else count s i) (result (signed a + signed b)) := by
  have w := add_wraps a b
  refine result_ok x i (a + b) _ ?_ _ ?_
  · intro h
    rcases w with ⟨_, e⟩ | ⟨f, _⟩
    · exact e
    · rw [f] at h; exact absurd h (by decide)
  · have c : (isNeg a == isNeg b && isNeg (a + b) != isNeg a) = !inRange (signed a + signed b) := by
      have fa := fits_signed a; have fb := fits_signed b; have fr := fits_signed (a + b)
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at fa fb fr
      rw [(differ a b).2, (differ (a + b) a).1]
      have sa : ∀ c d : Bool, (c = true ↔ d = true) → c = d := fun c d h => by cases c <;> cases d <;> simp at h <;> rfl
      generalize signed a = m at *; generalize signed b = n at *; generalize signed (a + b) = r at *
      have fa' : -9223372036854775808 ≤ m ∧ m ≤ 9223372036854775807 := by simpa using fa
      have fb' : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := by simpa using fb
      have fr' : -9223372036854775808 ≤ r ∧ r ≤ 9223372036854775807 := by simpa using fr
      rcases w with ⟨f, e⟩ | ⟨f, e⟩
      · rw [f]
        by_cases p : m < 0 <;> by_cases q : n < 0 <;> by_cases t : r < 0 <;> simp [p, q, t] <;> omega
      · rw [f]
        by_cases p : m < 0 <;> by_cases q : n < 0 <;> by_cases t : r < 0 <;> simp [p, q, t] <;> omega
    simp only []
    rw [c]; cases inRange (signed a + signed b) <;> rfl
/-- the 64 bits of a sum or difference mean the right number, or one 2^64 away -/
theorem sub_wraps (a b : UInt64) :
    (inRange (signed a - signed b) = true ∧ signed (a - b) = signed a - signed b) ∨
    (inRange (signed a - signed b) = false ∧ (9223372036854775807 < signed a - signed b ∧ signed (a - b) = signed a - signed b - 18446744073709551616 ∨
      signed a - signed b < -9223372036854775808 ∧ signed (a - b) = signed a - signed b + 18446744073709551616)) := by
  have := a.toNat_lt; have := b.toNat_lt
  have k : (-9223372036854775808 ≤ signed a - signed b ∧ signed a - signed b ≤ 9223372036854775807) ∧ signed (a - b) = signed a - signed b ∨
      9223372036854775807 < signed a - signed b ∧ signed (a - b) = signed a - signed b - 18446744073709551616 ∨
      signed a - signed b < -9223372036854775808 ∧ signed (a - b) = signed a - signed b + 18446744073709551616 := by
    simp only [signed, UInt64.toNat_sub]
    repeat' split
    all_goals omega
  rcases k with ⟨h, e⟩ | h | h
  · exact .inl ⟨by simp [inRange, h.1, h.2], e⟩
  · refine .inr ⟨?_, .inl h⟩; have := h.1; simp [inRange]; omega
  · refine .inr ⟨?_, .inr h⟩; have := h.1; simp [inRange]; omega
theorem sub_eq (x : List UInt8) (a b i : UInt64) :
    OkR x i (let s : UInt64 := a - b; if isNeg a != isNeg b && isNeg s != isNeg a then stop 3 else count s i) (result (signed a - signed b)) := by
  have w := sub_wraps a b
  refine result_ok x i (a - b) _ ?_ _ ?_
  · intro h
    rcases w with ⟨_, e⟩ | ⟨f, _⟩
    · exact e
    · rw [f] at h; exact absurd h (by decide)
  · have c : (isNeg a != isNeg b && isNeg (a - b) != isNeg a) = !inRange (signed a - signed b) := by
      have fa := fits_signed a; have fb := fits_signed b; have fr := fits_signed (a - b)
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at fa fb fr
      rw [(differ a b).1, (differ (a - b) a).1]
      have sa : ∀ c d : Bool, (c = true ↔ d = true) → c = d := fun c d h => by cases c <;> cases d <;> simp at h <;> rfl
      generalize signed a = m at *; generalize signed b = n at *; generalize signed (a - b) = r at *
      have fa' : -9223372036854775808 ≤ m ∧ m ≤ 9223372036854775807 := by simpa using fa
      have fb' : -9223372036854775808 ≤ n ∧ n ≤ 9223372036854775807 := by simpa using fb
      have fr' : -9223372036854775808 ≤ r ∧ r ≤ 9223372036854775807 := by simpa using fr
      rcases w with ⟨f, e⟩ | ⟨f, e⟩
      · rw [f]
        by_cases p : m < 0 <;> by_cases q : n < 0 <;> by_cases t : r < 0 <;> simp [p, q, t] <;> omega
      · rw [f]
        by_cases p : m < 0 <;> by_cases q : n < 0 <;> by_cases t : r < 0 <;> simp [p, q, t] <;> omega
    simp only []
    rw [c]; cases inRange (signed a - signed b) <;> rfl
/-- a sign and a magnitude -/
def withSign (neg : Bool) (t : Nat) : Int := if neg then -(t : Int) else t
theorem split_sign (m : Int) : m = withSign (decide (m < 0)) m.natAbs := by unfold withSign; by_cases q : m < 0 <;> simp [q] <;> omega
theorem mul_sign (m n : Int) : m * n = withSign (decide (m < 0) != decide (n < 0)) (m.natAbs * n.natAbs) := by
  conv => lhs; rw [split_sign m, split_sign n]
  unfold withSign; cases decide (m < 0) <;> cases decide (n < 0) <;> simp [Int.neg_mul, Int.mul_neg]
theorem tdiv_sign (m n : Int) : m.tdiv n = withSign (decide (m < 0) != decide (n < 0)) (m.natAbs / n.natAbs) := by
  conv => lhs; rw [split_sign m, split_sign n]
  have k : ∀ a b : Nat, (a : Int).tdiv (b : Int) = ((a / b : Nat) : Int) := fun _ _ => rfl
  unfold withSign; cases decide (m < 0) <;> cases decide (n < 0) <;> simp only [Bool.false_eq_true, if_false, if_true, Int.neg_tdiv, Int.tdiv_neg, Int.neg_neg, k, bne_self_eq_false, Bool.bne_false, Bool.bne_true, Bool.not_false, Bool.not_true]
theorem tmod_sign (m n : Int) : m.tmod n = withSign (decide (m < 0)) (m.natAbs % n.natAbs) := by
  have k : ∀ a b : Nat, (a : Int).tmod (b : Int) = ((a % b : Nat) : Int) := fun _ _ => rfl
  conv => lhs; rw [split_sign m, split_sign n]
  unfold withSign; cases decide (m < 0) <;> cases decide (n < 0) <;> simp only [Bool.false_eq_true, if_false, if_true, Int.neg_tmod, Int.tmod_neg, k]
theorem product_eq (x : List UInt8) (a b i : UInt64) : OkR x i (product a b i) (result (signed a * signed b)) := by
  have ma := mag_eq a; have mb := mag_eq b
  have hs : (if isNeg a == isNeg b then (0 : UInt64) else 1) = if (decide (signed a < 0) != decide (signed b < 0)) then 1 else 0 := by
    rw [(differ a b).2]; cases decide (signed a < 0) <;> cases decide (signed b < 0) <;> rfl
  have e : product a b i = (let m := magOf a; let n := magOf b
      let s : UInt64 := if isNeg a == isNeg b then 0 else 1
      let l : UInt64 := if s == 1 then 9223372036854775808 else 9223372036854775807
      if m == 0 then count 0 i else if l / m < n then stop 3 else count (if s == 1 then 0 - m * n else m * n) i) := rfl
  rw [e, mul_sign]; simp only [hs]
  generalize (decide (signed a < 0) != decide (signed b < 0)) = s
  generalize magOf a = p at *; generalize magOf b = r at *
  rw [← ma, ← mb]
  have sv : ((if s then (1 : UInt64) else 0) == 1) = s := by cases s <;> rfl
  simp only [sv]
  have lim : (if s then (9223372036854775808 : UInt64) else 9223372036854775807).toNat = if s then 9223372036854775808 else 9223372036854775807 := by cases s <;> rfl
  have ft : inRange (withSign s (p.toNat * r.toNat)) = decide (p.toNat * r.toNat ≤ if s then 9223372036854775808 else 9223372036854775807) := by
    generalize p.toNat * r.toNat = t
    rw [Bool.eq_iff_iff]; cases s <;> simp [inRange, withSign] <;> omega
  by_cases z : p = 0
  · have zn : p.toNat = 0 := by rw [z]; rfl
    rw [if_pos (by simp [z]), zn, Nat.zero_mul]
    have w : withSign s 0 = 0 := by cases s <;> rfl
    rw [w, result, if_pos (by decide)]; exact ok_count x i 0 rfl
  · have pp : 0 < p.toNat := Nat.pos_of_ne_zero fun q => z (UInt64.toNat_inj.1 q)
    rw [if_neg (by simpa using z)]
    have test : ((if s then (9223372036854775808 : UInt64) else 9223372036854775807) / p < r) = ¬ p.toNat * r.toNat ≤ (if s then 9223372036854775808 else 9223372036854775807) := by
      rw [lt64, UInt64.toNat_div, lim, Nat.div_lt_iff_lt_mul pp, Nat.mul_comm r.toNat]
      exact propext ⟨fun q => by omega, fun q => by omega⟩
    simp only [test]
    by_cases f : p.toNat * r.toNat ≤ (if s then 9223372036854775808 else 9223372036854775807)
    · rw [if_neg (not_not_intro f), result, if_pos (show inRange (withSign s (p.toNat * r.toNat)) = true by rw [ft]; simpa using f)]
      have pr : (p * r).toNat = p.toNat * r.toNat := by
        rw [UInt64.toNat_mul, Nat.mod_eq_of_lt]; revert f; cases s <;> simp <;> omega
      have := signed_of (p * r) s _ pr (by revert f; cases s <;> simp <;> omega)
      exact ok_count x i _ this
    · rw [if_pos f, result, if_neg (show ¬ inRange (withSign s (p.toNat * r.toNat)) = true by rw [ft]; simpa using f)]; exact ok_stop x i 3 (by decide)
theorem divide_eq (x : List UInt8) (o a b i : UInt64) :
    OkR x i (divide o a b i) (if signed b = 0 then .error 2 else if o = 13 then result ((signed a).tmod (signed b)) else result ((signed a).tdiv (signed b))) := by
  have e : divide o a b i = (if b == 0 then stop 2 else
      let q : UInt64 := magOf a / magOf b
      if o == 13 then count (if isNeg a == 1 then 0 - (magOf a % magOf b) else magOf a % magOf b) i else
      if isNeg a != isNeg b then count (0 - q) i else if q == 9223372036854775808 then stop 3 else count q i) := rfl
  rw [e]
  by_cases z : b = 0
  · rw [if_pos (by simp [z]), if_pos ((signed_zero b).2 z)]; exact ok_stop x i 2 (by decide)
  · rw [if_neg (by simpa using z), if_neg (mt (signed_zero b).1 z)]
    have ma := mag_eq a; have mb := mag_eq b
    have bz : (signed b).natAbs ≠ 0 := by have := mt (signed_zero b).1 z; omega
    have al : (signed a).natAbs ≤ 9223372036854775808 := by
      have := fits_signed a; simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at this; omega
    have q : (magOf a / magOf b).toNat = (signed a).natAbs / (signed b).natAbs := by rw [UInt64.toNat_div, ma, mb]
    have r : (magOf a % magOf b).toNat = (signed a).natAbs % (signed b).natAbs := by rw [UInt64.toNat_mod, ma, mb]
    have ql : (signed a).natAbs / (signed b).natAbs ≤ 9223372036854775808 := Nat.le_trans (Nat.div_le_self _ _) al
    have rl : (signed a).natAbs % (signed b).natAbs < 9223372036854775808 := by
      have h1 := Nat.mod_lt (signed a).natAbs (Nat.pos_of_ne_zero bz)
      have h2 : (signed b).natAbs ≤ 9223372036854775808 := by
        have := fits_signed b; simp only [inRange, Bool.and_eq_true, decide_eq_true_eq] at this; omega
      omega
    have na : (isNeg a == 1) = decide (signed a < 0) := by rw [isNeg_eq]; by_cases p : signed a < 0 <;> simp [p]
    simp only [na, (differ a b).1]
    by_cases m : o = 13
    · rw [if_pos (by simp [m]), if_pos m, tmod_sign]
      have := signed_of (magOf a % magOf b) (decide (signed a < 0)) _ r (.inl rl)
      have f : inRange (withSign (decide (signed a < 0)) ((signed a).natAbs % (signed b).natAbs)) = true := by
        unfold withSign; cases decide (signed a < 0) <;> simp [inRange] <;> omega
      rw [result, if_pos f]; exact ok_count x i _ this
    · rw [if_neg (by simpa using m), if_neg m, tdiv_sign]
      generalize (decide (signed a < 0) != decide (signed b < 0)) = s
      cases s
      · simp only [Bool.false_eq_true, if_false, withSign]
        by_cases big : (signed a).natAbs / (signed b).natAbs = 9223372036854775808
        · have : magOf a / magOf b = 9223372036854775808 := UInt64.toNat_inj.1 (by rw [q, big]; rfl)
          rw [if_pos (by simp [this]), result, if_neg (show ¬ inRange (((signed a).natAbs / (signed b).natAbs : Nat) : Int) = true by rw [big]; decide)]
          exact ok_stop x i 3 (by decide)
        · have : ¬ magOf a / magOf b = 9223372036854775808 := fun c => big (by rw [← q, c]; rfl)
          rw [if_neg (by simpa using this), result, if_pos (show inRange (((signed a).natAbs / (signed b).natAbs : Nat) : Int) = true by simp [inRange]; omega)]
          exact ok_count x i _ (signed_of _ false _ q (.inl (by omega)))
      · simp only [if_true, withSign]
        rw [result, if_pos (show inRange (-(((signed a).natAbs / (signed b).natAbs : Nat) : Int)) = true by simp [inRange]; omega)]
        exact ok_count x i _ (signed_of _ true _ q (.inr ⟨rfl, ql⟩))
theorem math_eq {x k v j w a b} (ha : Rep x k v a) (hb : Rep x j w b) (o i : UInt64) (o1 : 9 ≤ o.toNat) (o2 : o.toNat ≤ 13) :
    OkR x i (math x o k v j w i) (arithmetic o.toNat a b) := by
  have sa := numberOf_eq ha; have sb := numberOf_eq hb
  have eq : ∀ c : UInt64, (o = c) = (o.toNat = c.toNat) := fun c => by rw [← UInt64.toNat_inj]
  simp only [math, arithmetic]
  cases qa : a.int with
  | none =>
    rw [qa] at sa; simp only [Says] at sa
    simp only [sa, beq_self_eq_true, Bool.true_or, if_true]; exact ok_stop x i 2 (by decide)
  | some m => cases qb : b.int with
    | none =>
      rw [qb] at sb; simp only [Says] at sb
      simp only [sb, beq_self_eq_true, Bool.or_true, if_true]; exact ok_stop x i 2 (by decide)
    | some n =>
      rw [qa] at sa; rw [qb] at sb; simp only [Says] at sa sb
      have f10 : ((1 : UInt64) == 0) = false := rfl
      have f12 : ((1 : UInt64) == 2) = false := rfl
      have f20 : ((2 : UInt64) == 0) = false := rfl
      by_cases fa : inRange m = true
      · by_cases fb : inRange n = true
        · rw [if_pos fa] at sa; rw [if_pos fb] at sb
          obtain ⟨a1, a2⟩ := sa; obtain ⟨b1, b2⟩ := sb
          simp only [a1, b1, f10, f12, Bool.or_self, Bool.false_eq_true, if_false, fa, fb, Bool.and_self, Bool.not_true, beq_iff_eq, eq 9, eq 10, eq 11, UInt64.reduceToNat]
          rw [← a2, ← b2]
          by_cases p9 : o.toNat = 9
          · simp only [if_pos p9]; exact add_eq x _ _ i
          · by_cases p10 : o.toNat = 10
            · simp only [if_neg p9, if_pos p10]; exact sub_eq x _ _ i
            · by_cases p11 : o.toNat = 11
              · simp only [if_neg p9, if_neg p10, if_pos p11]; exact product_eq x _ _ i
              · simp only [if_neg p9, if_neg p10, if_neg p11]
                have := divide_eq x o (numberOf x k v).v (numberOf x j w).v i
                have e12 : (o.toNat = 12) = ¬ o = 13 := by rw [eq 13]; simp only [UInt64.reduceToNat]; exact propext ⟨fun h => by omega, fun h => by omega⟩
                simp only [e12, ite_not]; exact this
        · rw [if_pos fa] at sa; rw [if_neg fb] at sb
          have nb : inRange n = false := by simpa using fb
          simp only [sa.1, sb, f10, f20, f12, Bool.or_self, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.or_true, if_true, nb, Bool.and_false, Bool.not_false]
          exact ok_stop x i 3 (by decide)
      · rw [if_neg fa] at sa
        have na : inRange m = false := by simpa using fa
        have g : ((2 : UInt64) == 0 || (numberOf x j w).f == 0) = false := by
          split at sb
          · rw [sb.1]; rfl
          · rw [sb]; rfl
        simp only [sa, g, Bool.false_eq_true, if_false, beq_self_eq_true, Bool.true_or, if_true, na, Bool.false_and, Bool.not_false]
        exact ok_stop x i 3 (by decide)
theorem bytesOf_eq (t : List UInt8) (ht : t.length < 2 ^ 32) (n : Nat) : ∀ (i : UInt64) (b : Buf), i.toNat ≤ t.length → t.length - i.toNat < n →
    bytesOf n t i b = b ++ (t.drop i.toNat).map UInt8.toUInt64 := by
  induction n with
  | zero => intro i b _ h; omega
  | succ n ih =>
    intro i b hi hn
    have lt : (i < len t) = (i.toNat < t.length) := by
      rw [lt64]; unfold len; rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [bytesOf]
    by_cases c : i.toNat < t.length
    · have i1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have r : rd t i = t[i.toNat].toUInt64 := by unfold rd; simp [List.getD_eq_getElem?_getD, c]
      rw [if_pos (by rw [lt]; exact c), ih _ _ (by omega) (by omega), i1, r, List.drop_eq_getElem_cons c]; simp [bpush]; rw [List.drop_eq_getElem_cons (show i.toNat < (t.map UInt8.toUInt64).length by simpa using c), List.getElem_map]
    · rw [if_neg (by rw [lt]; exact c), List.drop_eq_nil_of_le (by omega)]; simp
theorem colon_eq {x k v j w a b} (ha : Rep x k v a) (hb : Rep x j w b) (i : UInt64) : OkR x i (colon x k v j w i) (matched a b) := by
  have bad : OkR x i (stop 2) (.error 2) := ok_stop x i 2 (by decide)
  cases b with
  | num m =>
    obtain ⟨rfl, _, _⟩ := hb
    rw [colon, if_pos (by rfl)]; exact bad
  | word pat =>
    have hp := hb
    obtain ⟨p, q, r, jj, hk, h1, h2, h3, h0, hpos⟩ := hp
    have j1 : ¬ (j == 1) = true := by rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
    have pe : (if (j == 0) = true then w else w / 4294967296) = p ∧ (if (j == 0) = true then argEnd (len' x) x w else w % 4294967296) = q := by
      rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hv⟩
      · have e : q = jj := h2.nil_eq
        subst e
        exact ⟨rfl, argEnd_eq pat (by simpa using h0) _ x w q h1 h3 h1.fuel⟩
      · have c : ((2 : UInt64) == 0) = false := rfl
        simp only [c, Bool.false_eq_true, if_false]; exact piece_bounds h1 hv
    have hx : x.length < 2 ^ 32 := h1.le.2.2
    have pl : pat.length < len' x := by have := h1.le; unfold len'; omega
    have wi : Within x p q pat r := ⟨h1, ⟨jj, h2, h3⟩, h0, hpos⟩
    have plen : pat.length < 2 ^ 32 := by have := h1.le; omega
    have rd := reads_eq (M := 2 ^ 57) (z := 65536) (by show 65536 + _ ≤ _ ∧ _; omega) true false .basic (len' x) (pat.length + 1) 0 2 p 1 2 0 _ _ _ pat [] [7] [6] [6] (bpush (bpush (bpush bnew 7) 6) 6) wi pl (by omega) rfl (by omega)
      num_nothing num_empty num_empty rfl rfl rfl (by simp [bpush, bnew]; omega) (by show 65536 ≤ _; omega)
    rw [show (2 : UInt64).toNat = 2 from rfl, show (65536 : UInt64).toNat = 65536 from rfl, show oneIf true = 1 from rfl, show oneIf false = 0 from rfl, show Kind.code .basic = 0 from rfl] at rd
    rw [colon, if_neg j1]
    simp only [pe.1, pe.2, matched, patternOf]
    generalize reads (len' x) x 0 1 0 65536 0 2 1 2 p q (bpush (bpush (bpush bnew 7) 6) 6) = g at rd ⊢
    cases q2 : readPat .basic true false (pat.length + 1) 0 2 .nothing .empty .empty pat with
    | none =>
      rw [q2] at rd; have rd : g.i = 0 := rd
      rw [if_pos (by simp [rd])]; exact bad
    | some pr =>
      obtain ⟨P, l'⟩ := pr
      rw [q2] at rd
      simp only [Option.map_some]
      rcases rd with ⟨k1, k2⟩ | ⟨k1, _, _, k2, lg, k3, k4⟩
      · simp only [List.length_nil] at k2
        rw [if_pos (by simp [k1]), if_pos (by omega)]; exact bad
      have len := k3.2
      rw [List.nil_append] at k4
      have small : lg.length ≤ 2 ^ 57 + 8 := by rw [← k4]; omega
      have sz : (bsize g.b).toNat = lg.length := by rw [k4, size_at _ (by omega)]
      rw [if_neg (show ¬ (g.i == 0) = true by simpa using k1)]
      have big : (65536 < bsize g.b + 4) = (65536 < room P) := by
        rw [lt64, UInt64.toNat_add, sz]; simp only [UInt64.reduceToNat]; exact propext (by omega)
      simp only [big]
      by_cases tb : 65536 < room P
      · simp only [if_pos tb]; exact bad
      simp only [if_neg tb]
      have pats : Pats 0 g.b [(bsize g.b, P)] := by
        rw [k4]; exact Pats.snoc _ k3 [] 0 [] rfl (by rw [← k4, sz]; simp [k4])
      have bl : g.b.length ≤ 65536 := by rw [k4]; omega
      have dbl := Dbl.of pats bl
      have two : dup 65536 0 (bsize g.b) g.b = g.b ++ g.b := by
        have := dup_eq g.b 65536 [] [] 0 (bsize g.b) rfl (by simpa using size_at g.b (by omega)) bl (by simp; omega)
        simpa using this
      have mk : (markOf 10 g.b (bsize g.b) 1 1099511627776).toNat = P.markOf 1 := by
        have bld : P.build.len ≤ 65536 := by have := pats.len (List.mem_singleton.2 rfl); rw [sz] at this; rw [← k4] at this; omega
        have st := Pats.stands (N := g.b.length) (by omega) (show (bsize g.b, P) ∈ [(bsize g.b, P)] from List.mem_singleton.2 rfl) bld
        exact markOf_eq (G := fun b => b.length = g.b.length ∧ Pats 0 b [(bsize g.b, P)]) ⟨rfl, pats⟩ P.build (bsize g.b) st 10 1 1099511627776 (by decide)
      have g0 : (markOf 10 g.b (bsize g.b) 1 1099511627776 != 0) = decide (P.markOf 1 ≠ 0) := by
        rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ne_eq, ← UInt64.toNat_inj, mk]; rfl
      have g0' : (markOf 10 g.b (bsize g.b) 1 1099511627776 == 0) = decide (P.markOf 1 = 0) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, mk]; rfl
      have numk : (k == 1) = a.calculated := by
        cases a with
        | num m => obtain ⟨rfl, _, _⟩ := ha; rfl
        | word t => obtain ⟨_, _, _, _, hk', _⟩ := ha; rcases hk' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      simp only [g0, g0', numk, two, Bool.and_eq_true, decide_eq_true_eq]
      by_cases nn : P.markOf 1 ≠ 0 ∧ a.calculated = true
      · simp only [if_pos nn]; exact bad
      simp only [if_neg nn]
      have al := text_short ha
      have sub : subject x k v = a.text.map UInt8.toUInt64 := by
        rw [subject, textOf_eq ha, bytesOf_eq _ al _ 0 bnew (by simp) (by simp; omega)]; simp [bnew]
      have se : (bsize (a.text.map UInt8.toUInt64)).toNat = a.text.length := by rw [size_at _ (by simp; omega)]; simp
      have tx : Text (a.text.map UInt8.toUInt64) 0 (bsize (a.text.map UInt8.toUInt64)) a.text :=
        text_of (r := []) (by simp) se (by simp; omega)
      rw [sub]
      generalize bsize (a.text.map UInt8.toUInt64) = e at se tx ⊢
      obtain ⟨d1, d2, d3⟩ := dbl.first (j := 0) (a := 0) (List.mem_singleton.2 rfl) tx (by simp) (Nat.zero_le _) (by omega)
      generalize first (a.text.map UInt8.toUInt64) (bsize g.b) 0 0 e (g.b ++ g.b) = f at d1 d2 d3 ⊢
      have e1 : (e + 1).toNat = a.text.length + 1 := by rw [UInt64.toNat_add, se]; simp only [UInt64.reduceToNat]; omega
      -- where the value starts, if it is a piece
      have start : P.markOf 1 ≠ 0 → ∃ p' q' r' j', Seg x p' q' a.text ∧ Seg x q' j' r' ∧ rd x j' = 0 ∧ 0 ∉ a.text ++ r' ∧ 0 < p'.toNat ∧
          (if (k == 0) = true then v else v / 4294967296) = p' := by
        intro m1
        cases a with
        | num m => exact absurd ⟨m1, rfl⟩ nn
        | word t =>
          obtain ⟨p', q', r', j', hk', a1, a2, a3, a4, a5⟩ := ha
          refine ⟨p', q', r', j', a1, a2, a3, a4, a5, ?_⟩
          rcases hk' with ⟨rfl, rfl, _⟩ | ⟨rfl, hv⟩
          · rfl
          · have c : ((2 : UInt64) == 0) = false := rfl
            simp only [c, Bool.false_eq_true, if_false]; exact (piece_bounds a1 hv).1
      generalize (if (k == 0) = true then v else v / 4294967296) = c at start ⊢
      -- a piece of the value
      have part : P.markOf 1 ≠ 0 → ∀ (s t : UInt64) (lo hi : Nat), s.toNat = lo → t.toNat = hi → lo ≤ hi → hi ≤ a.text.length →
          Rep x 2 ((c + s) * 4294967296 + (c + t)) (.word (piece a.text (lo, hi))) := by
        intro m1 s t lo hi es et l1 l2
        obtain ⟨p', q', r', j', a1, a2, a3, a4, a5, a6⟩ := start m1
        subst a6
        have le := a1.le
        have cs : (c + s).toNat = c.toNat + lo := by rw [UInt64.toNat_add, es]; omega
        have ct : (c + t).toNat = c.toNat + hi := by rw [UInt64.toNat_add, et]; omega
        have w1 := a1.skip s (by omega)
        rw [es] at w1
        have split : a.text.drop lo = piece a.text (lo, hi) ++ a.text.drop hi := by
          simp only [piece]
          conv => lhs; rw [← List.take_append_drop (hi - lo) (a.text.drop lo)]
          rw [List.drop_drop, show lo + (hi - lo) = hi by omega]
        rw [split] at w1
        obtain ⟨m, m1', m2⟩ := Seg.append w1
        have em : m = c + t := UInt64.toNat_inj.1 (by
          have := m1'.size; have := m1'.le; have := m2.le
          have pl : (piece a.text (lo, hi)).length = hi - lo := by simp [piece]; omega
          rw [ct]; omega)
        rw [em] at m1' m2
        refine ⟨c + s, c + t, a.text.drop hi ++ r', j', .inr ⟨rfl, ?_⟩, m1', Seg.join m2 a2, a3, ?_, by omega⟩
        · rw [UInt64.toNat_add, UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
        · intro z
          simp only [List.mem_append] at z a4
          apply a4
          rcases z with z | z | z
          · exact .inl (List.mem_of_mem_drop (List.mem_of_mem_take z))
          · exact .inl (List.mem_of_mem_drop z)
          · exact .inr z
      have num0 : ∀ y : UInt64, y.toNat < 2 ^ 32 → OkR x i (count y i) (.ok (.num y.toNat)) := fun y hy =>
        ok_count x i y (by unfold signed; rw [if_pos (by omega)])
      have empty : P.markOf 1 ≠ 0 → OkR x i { k := 2, v := c * 4294967296 + c, i := i, st := 0 } (.ok (.word [])) := by
        intro m1
        have := part m1 0 0 0 0 rfl rfl (Nat.le_refl _) (Nat.zero_le _)
        simp only [UInt64.add_zero] at this
        exact ⟨rfl, by simpa [piece] using this, rfl⟩
      have miss : f.k ≠ e + 1 → (∀ y, firstMatch P a.text 0 ≠ some (0, y)) →
          OkR x i (if P.markOf 1 = 0 then count 0 i else { k := 2, v := c * 4294967296 + c, i := i, st := 0 })
            (.ok (if P.markOf 1 = 0 then .num 0 else .word [])) := by
        intro _ _
        by_cases m0 : P.markOf 1 = 0
        · simp only [if_pos m0]; exact num0 0 (by decide)
        · simp only [if_neg m0]; exact empty m0
      have cnt : ∀ (hit : UInt64) (y : UInt64), (if (hit == 1) = true then y else 0) = (if (hit == 1) = true then y else 0) := fun _ _ => rfl
      have hitv : ∀ h : Bool, (((if h then 1 else 0 : UInt64) == 1) = h) ∧ (((if h then 1 else 0 : UInt64) == 0) = !h) := fun h => by cases h <;> exact ⟨rfl, rfl⟩
      have hd : (if f.k = e + 1 then (1 : UInt64) else 0) = if decide (f.k = e + 1) then 1 else 0 := by simp
      have hd2 : (if (f.k == e + 1) = true then (1 : UInt64) else 0) = if decide (f.k = e + 1) then 1 else 0 := by simp
      simp only [hd2, (hitv _).1, (hitv _).2]
      cases fm : firstMatch P a.text 0 with
      | none =>
        rw [fm] at d3; have d3 : f.k = 0 := d3
        have no : ¬ f.k = e + 1 := by rw [d3, ← UInt64.toNat_inj, e1]; simp
        simp only [no, decide_false, Bool.false_eq_true, if_false, Bool.not_false, if_true]
        have := miss no (fun y => by rw [fm]; simp)
        by_cases m0 : P.markOf 1 = 0
        · simpa only [if_pos m0] using this
        · simpa only [if_neg m0] using this
      | some xy =>
        obtain ⟨x0, y⟩ := xy
        rw [fm] at d3
        obtain ⟨f1, f2, f3, f4, f5, f6⟩ := d3
        simp only [show (0 : UInt64).toNat = 0 from rfl, Nat.zero_add] at f2 f3
        have hit : (f.k = e + 1) ↔ x0 = 0 := by
          constructor
          · intro h; rw [h] at f2; simp at f2; omega
          · intro h
            subst h
            have z : e + 1 - f.k = 0 := UInt64.toNat_inj.1 f2
            have : e + 1 - f.k + f.k = e + 1 := UInt64.sub_add_cancel _ _
            rw [z, UInt64.zero_add] at this; exact this
        by_cases x00 : x0 = 0
        case neg =>
          have no : ¬ f.k = e + 1 := fun h => x00 (hit.1 h)
          simp only [no, decide_false, Bool.false_eq_true, if_false, Bool.not_false, if_true]
          have nm : (match (some (x0, y) : Option (Nat × Nat)) with
              | some (0, y) => (.ok (if P.markOf 1 = 0 then .num y else .word (piece a.text (P.group a.text 1 0 y))) : Except UInt8 Val)
              | _ => .ok (if P.markOf 1 = 0 then .num 0 else .word [])) = .ok (if P.markOf 1 = 0 then .num 0 else .word []) := by
            cases x0 with
            | zero => exact absurd rfl x00
            | succ n => rfl
          rw [nm]
          have := miss no (fun y' => by rw [fm]; simp [x00])
          by_cases m0 : P.markOf 1 = 0
          · simpa only [if_pos m0] using this
          · simpa only [if_neg m0] using this
        subst x00
        have yes : f.k = e + 1 := hit.2 rfl
        simp only [yes, decide_true, if_true, Bool.not_true, Bool.false_eq_true, if_false]
        by_cases m0 : P.markOf 1 = 0
        · simp only [if_pos m0]
          have := num0 f.t (by omega)
          rwa [f3] at this
        · simp only [if_neg m0]
          have best := (firstMatch_some P a.text 0 0 y (by omega) (Nat.zero_le _)).1 fm
          have hon : P.build.on a.text 0 y := ((build_on a.text P 0 y).1 best.2.2.1).2
          obtain ⟨_, _, gp, gi⟩ := d1.group (k := 1) (i := 0) (j := f.t) (List.mem_singleton.2 rfl) tx (by omega) (by decide) (by simp) (by omega) (by rw [f3]; exact hon)
          rw [f3] at gp
          simp only [show (1 : UInt64).toNat = 1 from rfl, show (0 : UInt64).toNat = 0 from rfl] at gp
          generalize group (a.text.map UInt8.toUInt64) e (bsize f.b / 2) (bsize g.b) 1 0 f.t f.b = m at gp gi ⊢
          obtain ⟨i1, i2⟩ := gi
          rw [← gp]
          exact ⟨rfl, part m0 m.p m.q _ _ rfl rfl i1 i2, rfl⟩
theorem apply_eq {x k v j w a b} (ha : Rep x k v a) (hb : Rep x j w b) (o i : UInt64) (o1 : 1 ≤ o.toNat) (o2 : o.toNat ≤ 14) :
    OkR x i (apply x o k v j w i) (applyOp o.toNat a b) := by
  have eq : ∀ c : UInt64, (o = c) = (o.toNat = c.toNat) := fun c => by rw [← UInt64.toNat_inj]
  have le : (o ≤ 8) = (o.toNat ≤ 8) := by rw [UInt64.le_iff_toNat_le]; rfl
  have z : OkR x i (count 0 i) (.ok (.num 0)) := ok_count x i 0 rfl
  have keep : ∀ (k v : UInt64) (c : Val), Rep x k v c → OkR x i { k := k, v := v, i := i, st := 0 } (.ok c) := fun _ _ _ h => ⟨rfl, h, rfl⟩
  simp only [apply, applyOp, null_zero ha, null_zero hb, beq_iff_eq, eq 1, eq 2, le, UInt64.reduceToNat]
  by_cases p1 : o.toNat = 1
  · simp only [if_pos p1]
    cases a.null
    · simp only [Bool.not_false, if_true]; exact keep _ _ _ ha
    · cases b.null
      · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true]; exact keep _ _ _ hb
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]; exact z
  · simp only [if_neg p1]
    by_cases p2 : o.toNat = 2
    · simp only [if_pos p2]
      cases (!a.null && !b.null)
      · simp only [Bool.false_eq_true, if_false]; exact z
      · simp only [if_true]; exact keep _ _ _ ha
    · simp only [if_neg p2]
      by_cases p8 : o.toNat ≤ 8
      · simp only [if_pos p8]; exact compare_eq ha hb o i (by omega) p8
      · simp only [if_neg p8, eq 14, UInt64.reduceToNat]
        by_cases p14 : o.toNat = 14
        · simp only [if_pos p14]; exact colon_eq ha hb i
        · simp only [if_neg p14]; exact math_eq ha hb o i (by omega) (by omega)
/-! ### operators and words -/
theorem opAt_eq {x p a} (h : IsAt x p a) : (opAt x p).toNat = opOf a ∧ opOf a ≤ 14 := by
  have k := fun s w hs => h.word s w hs
  simp only [opAt, k 0x7c (text "|") (by decide), k 0x26 (text "&") (by decide), k 0x3c (text "<") (by decide), k 0x3d (text "=") (by decide), k 0x3d3c (text "<=") (by decide), k 0x3e (text ">") (by decide), k 0x3d21 (text "!=") (by decide),
    k 0x3d3e (text ">=") (by decide), k 0x2b (text "+") (by decide), k 0x2d (text "-") (by decide), k 0x2a (text "*") (by decide), k 0x2f (text "/") (by decide), k 0x25 (text "%") (by decide), k 0x3a (text ":") (by decide), decide_eq_true_eq]
  by_cases m : a ∈ operators.map Prod.fst
  · simp only [operators, List.map, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [operators, List.map, List.mem_cons, List.not_mem_nil, or_false, not_or] at m
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13, m14⟩ := m
    have z : opOf a = 0 := by
      have f : ∀ w : List UInt8, a ≠ w → (a == w) = false := fun w => beq_eq_false_iff_ne.2
      simp only [opOf, operators, List.lookup, f _ m1, f _ m2, f _ m3, f _ m4, f _ m5, f _ m6, f _ m7, f _ m8, f _ m9, f _ m10, f _ m11, f _ m12, f _ m13, f _ m14]; rfl
    simp only [z, if_neg m1, if_neg m2, if_neg m3, if_neg m4, if_neg m5, if_neg m6, if_neg m7, if_neg m8, if_neg m9, if_neg m10, if_neg m11, if_neg m12, if_neg m13, if_neg m14]
    exact ⟨rfl, by decide⟩
theorem level_eq (o : UInt64) : (levelOf o).toNat = level o.toNat := by
  have eq : ∀ c : UInt64, (o = c) = (o.toNat = c.toNat) := fun c => by rw [← UInt64.toNat_inj]
  have le : ∀ c : UInt64, (o ≤ c) = (o.toNat ≤ c.toNat) := fun c => by rw [UInt64.le_iff_toNat_le]
  simp only [levelOf, level, beq_iff_eq, eq 0, eq 1, eq 2, le 8, le 10, le 13, UInt64.reduceToNat]
  repeat' split
  all_goals rfl
/-! ### the whole expression -/
def Out (x : List UInt8) (e : UInt64) (r : R) : Except UInt8 (Val × List (List UInt8)) → Prop
  | .ok c => r.st = 0 ∧ Rep x r.k r.v c.1 ∧ Seg x r.i e (words c.2) ∧ (∀ a ∈ c.2, 0 ∉ a) ∧ 0 < r.i.toNat
  | .error s => r.st.toUInt8 = s ∧ r.st ≠ 0
theorem out_stop (x : List UInt8) (e : UInt64) : Out x e (stop 2) (.error 2) := ⟨rfl, by decide⟩
theorem seg_words {x i e ws} (h : Seg x i e (words ws)) (h0 : ∀ a ∈ ws, 0 ∉ a) : (i < e) = (ws ≠ []) := by
  cases ws with
  | nil => simp [h.nil]
  | cons w t => have := (arg_step h (h0 w (by simp))).2.2.2; simp [this]
theorem eval_eq (x : List UInt8) (e : UInt64) : ∀ (n : Nat) (q : Bool) (g k v i : UInt64) (acc : Val) (ws : List (List UInt8)), Seg x i e (words ws) → (∀ a ∈ ws, 0 ∉ a) → (g.toNat ≤ 6 ∨ 10 ≤ g.toNat ∧ g.toNat ≤ 15) → (7 ≤ g.toNat → Rep x k v acc) → 0 < i.toNat →
    Out x e (eval n x e (if q then 1 else 0) g k v i) (parse n q g.toNat acc ws) := by
  intro n
  induction n with
  | zero => intro q g k v i acc ws _ _ _ _ _; exact out_stop x e
  | succ n ih =>
    intro q g k v i acc ws h h0 hg hr hi
    have forward : ∀ (i : UInt64) (w : List UInt8) (t : List (List UInt8)), Seg x i e (words (w :: t)) → 0 ∉ w → 0 < i.toNat → 0 < (argEnd (len' x) x i + 1).toNat := by
      intro i w t h hw hi
      have s := arg_step h hw
      have := s.1.le; have := s.2.2.1.le
      have : (argEnd (len' x) x i + 1).toNat = (argEnd (len' x) x i).toNat + 1 := by
        have := (argEnd (len' x) x i).toNat_lt
        rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      omega
    have eq : ∀ c : UInt64, (g = c) = (g.toNat = c.toNat) := fun c => by rw [← UInt64.toNat_inj]
    have lt5 : (g < 6) = (g.toNat < 6) := by rw [lt64]; rfl
    rw [eval, parse.eq_def]
    have c5 : (g == 6) = decide (g.toNat = 6) := by rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, eq 6]; rfl
    simp only [c5, lt5, decide_eq_true_eq]
    by_cases g5 : g.toNat = 6
    · simp only [if_pos g5, seg_words h h0]
      cases ws with
      | nil => simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_false, if_true]; exact out_stop x e
      | cons w t =>
        have hw : 0 ∉ w := h0 w (by simp)
        have ht : ∀ a ∈ t, 0 ∉ a := fun a ha => h0 a (by simp [ha])
        obtain ⟨at1, rest⟩ := atArg h hw
        simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
        have k1 := at1.word 0x28 (text "(") (by decide); have k2 := at1.word 0x29 (text ")") (by decide); have k3 := at1.word 0x2b (text "+") (by decide)
        simp only [k1, k2, k3, decide_eq_true_eq]
        by_cases p : w = text "("
        · simp only [if_pos p]
          have two : i + 2 = argEnd (len' x) x i + 1 := by
            have s := arg_step h hw
            have len1 : w.length = 1 := by rw [p]; rfl
            have := s.1.le
            exact UInt64.toNat_inj.1 (by
              have h1 : (argEnd (len' x) x i).toNat = i.toNat + 1 := by omega
              have h2 := this.2.1; have h3 := this.2.2
              rw [UInt64.toNat_add, UInt64.toNat_add, h1]; simp <;> omega)
          have inner := ih q 0 0 0 (i + 2) acc t (two ▸ rest) ht (.inl (by decide)) (fun h => absurd h (by decide)) (two ▸ forward i w t h hw hi)
          simp only [show (0 : UInt64).toNat = 0 from rfl] at inner
          generalize parse n q 0 acc t = s at inner ⊢
          generalize eval n x e (if q then 1 else 0) 0 0 0 (i + 2) = r at inner ⊢
          cases s with
          | error c =>
            obtain ⟨c1, c2⟩ := inner
            rw [if_pos (by simpa using c2)]; exact ⟨c1, c2⟩
          | ok c =>
            obtain ⟨c1, c2, c3, c4, c5'⟩ := inner
            simp only [c1, bne_self_eq_false, Bool.false_eq_true, if_false, seg_words c3 c4, Except.bind]
            obtain ⟨v1, rs⟩ := c
            simp only at c2 c3 c4 ⊢
            cases rs with
            | nil => simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, if_false, List.head?_nil, reduceCtorEq]; exact out_stop x e
            | cons w' t' =>
              have hw' : 0 ∉ w' := c4 w' (by simp)
              obtain ⟨at2, rest2⟩ := atArg c3 hw'
              have k4 := at2.word 0x29 (text ")") (by decide)
              simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, Bool.true_and, k4, decide_eq_true_eq, List.head?_cons, Option.some.injEq, List.tail_cons]
              by_cases p' : w' = text ")"
              · simp only [if_pos p']
                have two' : r.i + 2 = argEnd (len' x) x r.i + 1 := by
                  have s := arg_step c3 hw'
                  have len1 : w'.length = 1 := by rw [p']; rfl
                  have := s.1.le
                  exact UInt64.toNat_inj.1 (by
                    have h1 : (argEnd (len' x) x r.i).toNat = r.i.toNat + 1 := by omega
                    have h2 := this.2.1; have h3 := this.2.2
                    rw [UInt64.toNat_add, UInt64.toNat_add, h1]; simp <;> omega)
                exact ⟨rfl, c2, two' ▸ rest2, fun a ha => c4 a (by simp [ha]), two' ▸ forward r.i w' t' c3 hw' c5'⟩
              · simp only [if_neg p']; exact out_stop x e
        · simp only [if_neg p, Bool.or_eq_true, decide_eq_true_eq]
          by_cases p2 : w = text ")" ∨ w = text "+"
          · simp only [if_pos p2]; exact out_stop x e
          · simp only [if_neg p2]
            obtain ⟨at0, jj, a1, a2⟩ := at1
            exact ⟨rfl, ⟨i, jj, [], jj, .inl ⟨rfl, rfl, rfl⟩, a1, Seg.none a1.le.2.2 a1.le.2.1, a2, by simpa using at0, hi⟩, rest, ht, forward i w t h hw hi⟩
    · simp only [if_neg g5]
      by_cases gl : g.toNat < 6
      · simp only [if_pos gl]
        have g1 : (g + 1).toNat = g.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
        have g10 : (g + 10).toNat = g.toNat + 10 := by rw [UInt64.toNat_add]; simp; omega
        have first := ih q (g + 1) 0 0 i acc ws h h0 (.inl (by omega)) (fun h => by omega) hi
        rw [g1] at first
        generalize parse n q (g.toNat + 1) acc ws = s at first ⊢
        generalize eval n x e (if q then 1 else 0) (g + 1) 0 0 i = r at first ⊢
        cases s with
        | error c =>
          obtain ⟨c1, c2⟩ := first
          rw [if_pos (by simpa using c2)]; exact ⟨c1, c2⟩
        | ok c =>
          obtain ⟨c1, c2, c3, c4, c5'⟩ := first
          simp only [c1, bne_self_eq_false, Bool.false_eq_true, if_false, Except.bind]
          rw [← g10]; exact ih q (g + 10) r.k r.v r.i c.1 c.2 c3 c4 (.inr (by omega)) (fun _ => c2) c5'
      · simp only [if_neg gl]
        have ge : 7 ≤ g.toNat := by omega
        have g10 : 10 ≤ g.toNat ∧ g.toNat ≤ 15 := by omega
        have acc_rep := hr ge
        have sub : ∀ c : UInt64, c.toNat ≤ g.toNat → (g - c).toNat = g.toNat - c.toNat := fun c hc => UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 hc)
        cases ws with
        | nil =>
          have ni : ¬ i < e := h.nil
          have l0 : levelOf 0 = 9 := rfl
          have ne : (9 != g - 10) = true := by
            rw [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, UInt64.toNat_sub]; simp; omega
          simp only [if_neg ni, l0, ne, if_true]
          exact ⟨rfl, acc_rep, h, h0, hi⟩
        | cons w t =>
          have hw : 0 ∉ w := h0 w (by simp)
          have ht : ∀ a ∈ t, 0 ∉ a := fun a ha => h0 a (by simp [ha])
          obtain ⟨at1, rest⟩ := atArg h hw
          have il : i < e := by rw [seg_words h h0]; simp
          obtain ⟨o1, o13⟩ := opAt_eq at1
          simp only [if_pos il]
          have s10 := sub 10 (by simp; omega)
          simp only [UInt64.reduceToNat] at s10
          have cond : (levelOf (opAt x i) != g - 10) = decide (level (opOf w) ≠ g.toNat - 10) := by
            rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, ne_eq, ← UInt64.toNat_inj, level_eq, s10, o1]
          rw [cond]
          by_cases lv : level (opOf w) ≠ g.toNat - 10
          · simp only [decide_eq_true_eq, if_pos lv]; exact ⟨rfl, acc_rep, h, h0, hi⟩
          · simp only [decide_eq_true_eq, if_neg lv]
            have lv' : level (opOf w) = g.toNat - 10 := Classical.not_not.1 lv
            have opos : 1 ≤ opOf w := by
              rcases Nat.eq_zero_or_pos (opOf w) with z | z
              · rw [z] at lv'; simp [level] at lv'; omega
              · exact z
            have s9 := sub 9 (by simp; omega)
            simp only [UInt64.reduceToNat] at s9
            have skipw : skip x i = argEnd (len' x) x i + 1 := rfl
            have dq : (if (if q then 1 else 0 : UInt64) == 1 then 1 else decided x (opAt x i) k v : UInt64) = if (q || skips (opOf w) acc) then 1 else 0 := by
              cases q
              · rw [show ((if false = true then 1 else 0 : UInt64) == 1) = false from rfl, if_neg (by decide), decided_eq acc_rep, o1]; rfl
              · rfl
            simp only [dq]
            have second := ih (q || skips (opOf w) acc) (g - 9) 0 0 (skip x i) acc t (skipw ▸ rest) ht (.inl (by omega)) (fun h => by omega) (skipw ▸ forward i w t h hw hi)
            rw [s9] at second
            generalize parse n (q || skips (opOf w) acc) (g.toNat - 9) acc t = sp at second ⊢
            generalize eval n x e (if (q || skips (opOf w) acc) then 1 else 0) (g - 9) 0 0 (skip x i) = r at second ⊢
            cases sp with
            | error c =>
              obtain ⟨c1, c2⟩ := second
              rw [if_pos (by simpa using c2)]; exact ⟨c1, c2⟩
            | ok c =>
              obtain ⟨c1, c2, c3, c4, c5'⟩ := second
              simp only [c1, bne_self_eq_false, Bool.false_eq_true, if_false, Except.bind]
              have done : OkR x r.i (if (if q then 1 else 0 : UInt64) == 1 then count 0 r.i else apply x (opAt x i) k v r.k r.v r.i)
                  (if q then .ok (.num 0) else applyOp (opOf w) acc c.1) := by
                cases q
                · rw [show ((if false = true then 1 else 0 : UInt64) == 1) = false from rfl]
                  simp only [Bool.false_eq_true, if_false]
                  rw [← o1]; exact apply_eq acc_rep c2 _ _ (by omega) (by omega)
                · exact ok_count x r.i 0 rfl
              generalize (if q then .ok (.num 0) else applyOp (opOf w) acc c.1 : Except UInt8 Val) = sa at done ⊢
              generalize (if (if q then 1 else 0 : UInt64) == 1 then count 0 r.i else apply x (opAt x i) k v r.k r.v r.i) = s at done ⊢
              cases sa with
              | error d =>
                obtain ⟨d1, d2⟩ := done
                rw [if_pos (by simpa using d2)]; exact ⟨d1, d2⟩
              | ok d =>
                obtain ⟨d1, d2, d3⟩ := done
                simp only [d1, bne_self_eq_false, Bool.false_eq_true, if_false]
                exact ih q g s.k s.v s.i d c.2 (d3 ▸ c3) c4 hg (fun _ => d2) (d3 ▸ c5')
def out (r : UInt8 × List UInt8) : List UInt8 := r.1 :: r.2
theorem answer_eq {x} {r : R} {a : Val} (h : Rep x r.k r.v a) : answer x r = out (if a.null then 1 else 0, a.text ++ [10]) := by
  have s : (null x r.k r.v).toUInt8 = if a.null then 1 else 0 := by rw [null_eq h]; cases a.null <;> rfl
  have t := textOf_eq h
  have body : ∀ o : List UInt8, (if r.k == 2 then copy (len' x) x (r.v / 4294967296) (r.v % 4294967296) o else
      if r.k == 0 then copy (len' x) x r.v (argEnd (len' x) x r.v) o else if isNeg r.v == 1 then dec 20 x (0 - r.v) (put o 45) else dec 20 x r.v o) = o ++ a.text := by
    intro o
    cases a with
    | word a =>
      obtain ⟨p, q, rr, j, hk, h1, h2, h3, h0, _⟩ := h
      rcases hk with ⟨k0, ev, rfl⟩ | ⟨k2, hv⟩
      · have e : q = j := h2.nil_eq
        subst e; subst ev
        rw [k0, if_neg (by decide), if_pos (by rfl), argEnd_eq a (by simpa using h0) _ x r.v q h1 h3 h1.fuel, copy_all h1]; rfl
      · obtain ⟨e1, e2⟩ := piece_bounds h1 hv
        rw [k2, if_pos (by rfl), e1, e2, copy_all h1]; rfl
    | num m =>
      have k1 : r.k = 1 := h.1
      rw [← t, textOf, k1]
      have f : ((1 : UInt64) == 0) = false := rfl
      have f2 : ((1 : UInt64) == 2) = false := rfl
      simp only [f, f2, Bool.false_eq_true, if_false, numText, dec20, put]
      split <;> simp
  simp only [answer, body]
  simp [put, out, s]
theorem expr_correct : Correct m spec 0 := by
  intro args fs inp hf h
  obtain ⟨h1, _, h3⟩ := block_at h
  have h0 := h.zero
  generalize block args fs inp = x at *
  have skip1 : ∃ ws, (if args.head? = some (text "--") then args.tail else args) = ws ∧
      (if 1 < argsEnd x && isArg 8 x 1 0x2d2d == 1 then (4 : UInt64) else 1) = (if args.head? = some (text "--") then 4 else 1) ∧
      Seg x (if args.head? = some (text "--") then 4 else 1) (argsEnd x) (words ws) ∧ ∀ a ∈ ws, 0 ∉ a := by
    cases args with
    | nil =>
      have : ¬ 1 < argsEnd x := h1.nil
      exact ⟨[], rfl, by simp [this], h1, by simp⟩
    | cons a as =>
      have ha : 0 ∉ a := h0 a (by simp)
      obtain ⟨at1, rest⟩ := atArg h1 ha
      have s := arg_step h1 ha
      have k := at1.word 0x2d2d (text "--") (by decide)
      simp only [s.2.2.2, decide_true, Bool.true_and, k, decide_eq_true_eq, List.head?_cons, Option.some.injEq, List.tail_cons]
      by_cases p : a = text "--"
      · simp only [if_pos p]
        have e4 : argEnd (len' x) x 1 + 1 = 4 := by
          have len2 : a.length = 2 := by rw [p]; rfl
          have := s.1.le
          exact UInt64.toNat_inj.1 (by
            have h1 : (argEnd (len' x) x 1).toNat = 3 := by rw [show (1 : UInt64).toNat = 1 from rfl] at this; omega
            rw [UInt64.toNat_add, h1]; rfl)
        exact ⟨as, rfl, trivial, e4 ▸ rest, fun b hb => h0 b (by simp [hb])⟩
      · simp only [if_neg p]
        exact ⟨a :: as, rfl, trivial, h1, h0⟩
  obtain ⟨ws, e1, e2, e3, e4⟩ := skip1
  have main := eval_eq x (argsEnd x) 1099511627776 false 0 0 0 _ (.num 0) ws e3 e4 (.inl (by decide)) (fun h => absurd h (by decide)) (by split <;> decide)
  simp only [show (0 : UInt64).toNat = 0 from rfl, Bool.false_eq_true, if_false] at main
  rw [m]
  simp only [e2]
  unfold spec
  rw [e1]
  generalize eval 1099511627776 x (argsEnd x) 0 0 0 0 (if args.head? = some (text "--") then 4 else 1) = r at main ⊢
  generalize parse 1099511627776 false 0 (.num 0) ws = s at main ⊢
  cases s with
  | error c =>
    obtain ⟨c1, c2⟩ := main
    rw [if_pos (by simpa using c2)]
    simp [put, c1]
  | ok c =>
    obtain ⟨a, rest⟩ := c
    obtain ⟨c1, c2, c3, c4, _⟩ := main
    simp only [c1, bne_self_eq_false, Bool.false_eq_true, if_false, seg_words c3 c4]
    cases rest with
    | nil => simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]; exact answer_eq c2
    | cons w t => simp only [ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true]; rfl
