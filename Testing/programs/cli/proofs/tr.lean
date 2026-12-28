-- uses: Text Opts Lit Slice
/-- the character behind a backslash: 97 `a`, 98 `b`, 102 `f`, 110 `n`, 114 `r`, 116 `t`, 118 `v`; every other is itself -/
def escaped (c : UInt8) : UInt8 := if c = 110 then 10 else if c = 116 then 9 else if c = 97 then 7 else if c = 98 then 8 else if c = 102 then 12 else if c = 114 then 13 else if c = 118 then 11 else c
def octal? (c : UInt8) : Bool := 48 ≤ c && c ≤ 55
/-- the first character of a SET and the rest: 92 is a backslash; after it up to three octal digits, below 256 -/
def oneOf : List UInt8 → UInt8 × List UInt8
  | [] => (0, [])
  | c :: [] => (c, [])
  | c :: a :: l =>
    if c ≠ 92 then (c, a :: l) else if !octal? a then (escaped a, l) else match l with
    | [] => (a - 48, [])
    | b :: l => if !octal? b then (a - 48, b :: l) else match l with
      | [] => ((a - 48) * 8 + (b - 48), [])
      | d :: l => if !octal? d || 51 < a then ((a - 48) * 8 + (b - 48), d :: l) else (((a - 48) * 8 + (b - 48)) * 8 + (d - 48), l)
def digitC (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def upperC (c : UInt8) : Bool := 65 ≤ c && c ≤ 90
def lowerC (c : UInt8) : Bool := 97 ≤ c && c ≤ 122
def graphC (c : UInt8) : Bool := 33 ≤ c && c ≤ 126
def spaceC (c : UInt8) : Bool := c == 32 || 9 ≤ c && c ≤ 13
def classes : List (List UInt8 × (UInt8 → Bool)) :=
  [(text "[:alpha:]", fun c => upperC c || lowerC c), (text "[:digit:]", digitC), (text "[:alnum:]", fun c => upperC c || lowerC c || digitC c), (text "[:upper:]", upperC), (text "[:lower:]", lowerC),
   (text "[:space:]", spaceC), (text "[:blank:]", fun c => c == 32 || c == 9), (text "[:punct:]", fun c => graphC c && !(upperC c || lowerC c || digitC c)), (text "[:print:]", fun c => c == 32 || graphC c),
   (text "[:graph:]", graphC), (text "[:cntrl:]", fun c => c < 32 || c == 127), (text "[:xdigit:]", fun c => digitC c || 65 ≤ c && c ≤ 70 || 97 ≤ c && c ≤ 102)]
/-- the characters from `c` on, `n` of them; all 256 -/
def upFrom : Nat → UInt8 → List UInt8
  | 0, _ => []
  | n + 1, c => c :: upFrom n (c + 1)
def allChars : List UInt8 := upFrom 256 0
/-- what stands behind a `-` (45), if that is not the end -/
def behindMinus : List UInt8 → Option (List UInt8)
  | b :: d :: r => if b = 45 then some (d :: r) else none
  | _ => none
/-- the characters of a SET. `none`: a range like c-a. `n` is at least the length of the text -/
def chars : Nat → List UInt8 → Option (List UInt8)
  | _, [] => some []
  | 0, _ => some []
  | n + 1, l =>
    match classes.find? fun k => k.1.isPrefixOf l with
    | some k => (chars n (l.drop k.1.length)).map (allChars.filter k.2 ++ ·)
    | none =>
      let (c, r) := oneOf l
      match behindMinus r with
      | some r => let (e, r) := oneOf r; if e < c then none else (chars n r).map (upFrom (e.toNat + 1 - c.toNat) c ++ ·)
      | none => (chars n r).map (c :: ·)
/-- what `b` becomes: the character of `B` at the last place where `b` is in `A`; the last one of `B`, if `B` is too short -/
def changed (A B : List UInt8) (b : UInt8) : UInt8 := A.zipIdx.foldl (fun r p => if p.1 = b then B.getD p.2 (B.getLastD 0) else r) b
/-- the text without the characters `gone`, changed by `to`; equal ones of `twin` in a row become one (`p` is the one before) -/
def run (gone : UInt8 → Bool) (to : UInt8 → UInt8) (twin : UInt8 → Bool) (p : Option UInt8) : List UInt8 → List UInt8
  | [] => []
  | b :: l => if gone b then run gone to twin p l else if some (to b) = p ∧ twin (to b) then run gone to twin p l else to b :: run gone to twin (some (to b)) l
/-- 99 is `c`, 67 `C`, 100 `d`, 115 `s`. One SET with -d or -s, two without -d or with both -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [99, 67, 100, 115] [] [] args with
  | some (l, v :: ws) =>
    let d := has 100 l
    let s := has 115 l
    if 1 < ws.length ∨ (ws = [] ∧ d = s) ∨ (ws ≠ [] ∧ d ∧ !s) then (1, []) else
    match chars v.length v, chars (ws.headD []).length (ws.headD []) with
    | some A, some B =>
      if 65536 < A.length ∨ 65536 < B.length ∨ (ws ≠ [] ∧ !d ∧ B = []) then (1, []) else
      let A := if has 99 l || has 67 l then allChars.filter (· ∉ A) else A
      (0, run (fun b => d && b ∈ A) (if ws ≠ [] ∧ !d then changed A B else id) (fun b => s && b ∈ (if ws = [] then A else B)) none inp)
    | _, _ => (1, [])
  | _ => (1, [])
/-! ## The SETs -/
theorem text_classes : classes.map (·.1) = (([0x5d3a6168706c61, 0x5d3a7469676964, 0x5d3a6d756e6c61, 0x5d3a7265707075, 0x5d3a7265776f6c, 0x5d3a6563617073, 0x5d3a6b6e616c62, 0x5d3a74636e7570, 0x5d3a746e697270, 0x5d3a6870617267, 0x5d3a6c72746e63, 0x5d3a746967696478] : List UInt64).map fun s => 91 :: 58 :: unpack 8 s) := by decide
theorem octal_eq : ∀ a : UInt8, (octal a.toUInt64 == 0) = !octal? a := allBytes (by decide)
theorem named_eq : ∀ a : UInt8, named a.toUInt64 = (escaped a).toUInt64 := allBytes (by decide)
theorem step2 (i : UInt64) : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
theorem step3 (i : UInt64) : i + 2 + 1 = i + 3 := by rw [UInt64.add_assoc]; rfl
theorem step4 (i : UInt64) : i + 3 + 1 = i + 4 := by rw [UInt64.add_assoc]; rfl
theorem oct2 (a b : UInt8) (ha : octal? a) (hb : octal? b) : (a.toUInt64 - 48) * 8 + (b.toUInt64 - 48) = ((a - 48) * 8 + (b - 48)).toUInt64 := by
  simp [octal?, UInt8.le_iff_toNat_le] at ha hb
  apply UInt64.toNat_inj.1
  have h1 : (a.toUInt64 - 48).toNat = a.toNat - 48 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  have h2 : (b.toUInt64 - 48).toNat = b.toNat - 48 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; simp
  have h3 : (a - 48).toNat = a.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  have h4 : (b - 48).toNat = b.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  rw [UInt64.toNat_add, UInt64.toNat_mul, h1, h2, UInt8.toNat_toUInt64, UInt8.toNat_add, UInt8.toNat_mul, h3, h4]; simp; omega
theorem oct1 (a : UInt8) (ha : octal? a) : a.toUInt64 - 48 = (a - 48).toUInt64 := by
  simp [octal?, UInt8.le_iff_toNat_le] at ha
  have h3 : (a - 48).toNat = a.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, h3]; simp
theorem oct3 (e d : UInt8) (he : e.toNat < 32) (hd : octal? d) : e.toUInt64 * 8 + (d.toUInt64 - 48) = (e * 8 + (d - 48)).toUInt64 := by
  rw [oct1 d hd]; simp [octal?, UInt8.le_iff_toNat_le] at hd
  have h3 : (d - 48).toNat = d.toNat - 48 := by rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp
  apply UInt64.toNat_inj.1
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_toUInt64, UInt8.toNat_add, UInt8.toNat_mul, h3]; simp; omega
theorem one_eq {x i j l} (hl : l ≠ []) (h0 : 0 ∉ l) (h : Seg x i j l) (hj : rd x j = 0) : (one x i).c = (oneOf l).1.toUInt64 ∧ Seg x (one x i).to j (oneOf l).2 ∧ 0 ∉ (oneOf l).2 ∧ (oneOf l).2.length < l.length := by
  match l, hl with
  | [c], _ =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    have : rd x (i + 1) = 0 := by rw [g3.nil_eq]; exact hj
    simp only [one, this, beq_self_eq_true, Bool.or_true, if_true, oneOf]; exact ⟨g2, g3, by simp, by simp⟩
  | c :: a :: l, _ =>
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    obtain ⟨k1, k2, k3, _⟩ := g3.cons
    simp only [List.mem_cons, not_or] at h0
    rw [step2] at k3
    have ha : (a.toUInt64 == 0) = false := by simp [zero8, Ne.symm h0.2.1]
    simp only [one, g2, k2, ha, Bool.or_false]
    by_cases hc : c = 92
    · subst hc
      rw [if_neg (by decide), octal_eq]
      cases o1 : octal? a
      · simp only [oneOf, o1, ne_eq, not_true_eq_false, if_false, Bool.not_false, if_true, named_eq]; exact ⟨trivial, k3, h0.2.2, by simp; omega⟩
      · cases l with
        | nil =>
          have : rd x (i + 2) = 0 := by rw [k3.nil_eq]; exact hj
          simp only [oneOf, o1, this, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, show (octal 0 == 0) = true from rfl, if_true, oct1 a o1]
          exact ⟨trivial, k3, by simp, by simp⟩
        | cons b l =>
          obtain ⟨m1, m2, m3, _⟩ := k3.cons
          simp only [List.mem_cons, not_or] at h0
          rw [step3] at m3
          rw [m2, octal_eq]
          cases o2 : octal? b
          · simp only [oneOf, o1, o2, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, oct1 a o1]
            exact ⟨trivial, k3, by simp only [List.mem_cons, not_or]; exact h0.2.2, by simp⟩
          · cases l with
            | nil =>
              have : rd x (i + 3) = 0 := by rw [m3.nil_eq]; exact hj
              simp only [oneOf, o1, o2, this, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, show (octal 0 == 0) = true from rfl, Bool.true_or, if_true, oct2 a b o1 o2]
              exact ⟨trivial, m3, by simp, by simp⟩
            | cons d l =>
              obtain ⟨n1, n2, n3, _⟩ := m3.cons
              simp only [List.mem_cons, not_or] at h0
              rw [step4] at n3
              rw [n2, octal_eq]
              have hd : decide ((51 : UInt64) < a.toUInt64) = decide (51 < a) := by simp [UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt]
              rw [hd]
              by_cases q : (!octal? d || decide (51 < a)) = true
              · simp only [oneOf, o1, o2, q, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, if_true, oct2 a b o1 o2]
                exact ⟨trivial, m3, by simp only [List.mem_cons, not_or]; exact h0.2.2.2, by simp⟩
              · have q' := q; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at q'
                have small : ((a - 48) * 8 + (b - 48)).toNat < 32 := by
                  have h := oct2 a b o1 o2
                  have hv := congrArg UInt64.toNat h
                  have e1 := oct1 a o1; have e2 := oct1 b o2
                  simp [octal?, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at o1 o2 q'
                  rw [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega)), UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.2 (by simp; omega))]; simp; omega
                simp only [oneOf, o1, o2, q, ne_eq, not_true_eq_false, if_false, Bool.not_true, Bool.false_eq_true, oct2 a b o1 o2, oct3 _ d small q'.1]
                exact ⟨trivial, n3, h0.2.2.2.2, by simp; omega⟩
    · rw [if_pos (by simp [eqn, hc])]
      simp only [oneOf, ne_eq, hc, not_false_eq_true, if_true]; exact ⟨trivial, g3, by simp only [List.mem_cons, not_or]; exact h0.2, by simp⟩
theorem class_eq (c : UInt8) : (inClass 1 c.toUInt64 == 1) = (upperC c || lowerC c) ∧ (inClass 2 c.toUInt64 == 1) = digitC c ∧ (inClass 3 c.toUInt64 == 1) = (upperC c || lowerC c || digitC c) ∧ (inClass 4 c.toUInt64 == 1) = upperC c ∧
    (inClass 5 c.toUInt64 == 1) = lowerC c ∧ (inClass 6 c.toUInt64 == 1) = spaceC c ∧ (inClass 7 c.toUInt64 == 1) = (c == 32 || c == 9) ∧ (inClass 8 c.toUInt64 == 1) = (graphC c && !(upperC c || lowerC c || digitC c)) ∧
    (inClass 9 c.toUInt64 == 1) = (c == 32 || graphC c) ∧ (inClass 10 c.toUInt64 == 1) = graphC c ∧ (inClass 11 c.toUInt64 == 1) = (decide (c < 32) || c == 127) ∧
    (inClass 12 c.toUInt64 == 1) = (digitC c || decide (65 ≤ c) && decide (c ≤ 70) || decide (97 ≤ c) && decide (c ≤ 102)) := by
  revert c; exact allBytes (by decide)
/-- the class number `k` is the entry `e` of the table -/
def Entry (k : UInt64) (e : List UInt8 × (UInt8 → Bool)) : Prop := (∀ c : UInt8, (inClass k c.toUInt64 == 1) = e.2 c) ∧ e.1.length = if k == 12 then 10 else 9
theorem classAt_eq {x i j l} (h0 : 0 ∉ l) (h : Seg x i j l) (hj : rd x j = 0) :
    match classes.find? (fun k => k.1.isPrefixOf l) with | none => classAt x i = 0 | some e => classAt x i ≠ 0 ∧ Entry (classAt x i) e := by
  have c0 := lit_eq 8 x i j 0x3a5b l h0 (by decide) h hj
  have two : unpack 8 0x3a5b = [91, 58] := by decide
  rw [two] at c0
  by_cases hp : [91, 58].isPrefixOf l
  · rw [if_pos hp] at c0
    obtain ⟨r, rfl⟩ := List.isPrefixOf_iff_prefix.1 hp
    have h2 : Seg x (i + 2) j r := by have := h.cons.2.2.1.cons.2.2.1; rwa [step2] at this
    have hr : 0 ∉ r := by intro q; exact h0 (by simp [q])
    have key : ∀ (s : UInt64) (w : List UInt8), w = 91 :: 58 :: unpack 8 s → 0 ∉ unpack 8 s → (lit 8 x (i + 2) s == 1) = w.isPrefixOf ([91, 58] ++ r) := by
      intro s w hw hs; rw [hw, lit_eq 8 x _ j s r hr hs h2 hj]; cases q : (unpack 8 s).isPrefixOf r <;> simp [List.isPrefixOf, q]
    have k1 := key 0x5d3a6168706c61 (text "[:alpha:]") (by decide) (by decide)
    have k2 := key 0x5d3a7469676964 (text "[:digit:]") (by decide) (by decide)
    have k3 := key 0x5d3a6d756e6c61 (text "[:alnum:]") (by decide) (by decide)
    have k4 := key 0x5d3a7265707075 (text "[:upper:]") (by decide) (by decide)
    have k5 := key 0x5d3a7265776f6c (text "[:lower:]") (by decide) (by decide)
    have k6 := key 0x5d3a6563617073 (text "[:space:]") (by decide) (by decide)
    have k7 := key 0x5d3a6b6e616c62 (text "[:blank:]") (by decide) (by decide)
    have k8 := key 0x5d3a74636e7570 (text "[:punct:]") (by decide) (by decide)
    have k9 := key 0x5d3a746e697270 (text "[:print:]") (by decide) (by decide)
    have k10 := key 0x5d3a6870617267 (text "[:graph:]") (by decide) (by decide)
    have k11 := key 0x5d3a6c72746e63 (text "[:cntrl:]") (by decide) (by decide)
    have k12 := key 0x5d3a746967696478 (text "[:xdigit:]") (by decide) (by decide)
    simp only [classAt, c0, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, classes, List.find?]
    generalize [91, 58] ++ r = l
    cases (text "[:alpha:]").isPrefixOf l
    · cases (text "[:digit:]").isPrefixOf l
      · cases (text "[:alnum:]").isPrefixOf l
        · cases (text "[:upper:]").isPrefixOf l
          · cases (text "[:lower:]").isPrefixOf l
            · cases (text "[:space:]").isPrefixOf l
              · cases (text "[:blank:]").isPrefixOf l
                · cases (text "[:punct:]").isPrefixOf l
                  · cases (text "[:print:]").isPrefixOf l
                    · cases (text "[:graph:]").isPrefixOf l
                      · cases (text "[:cntrl:]").isPrefixOf l
                        · cases (text "[:xdigit:]").isPrefixOf l
                          · simp
                          · exact ⟨(by decide : (12 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.2.2.2.2.2.2, (by decide : (text "[:xdigit:]").length = if (12 : UInt64) == 12 then 10 else 9)⟩
                        · exact ⟨(by decide : (11 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.2.2.2.2.2.1, (by decide : (text "[:cntrl:]").length = if (11 : UInt64) == 12 then 10 else 9)⟩
                      · exact ⟨(by decide : (10 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.2.2.2.2.1, (by decide : (text "[:graph:]").length = if (10 : UInt64) == 12 then 10 else 9)⟩
                    · exact ⟨(by decide : (9 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.2.2.2.1, (by decide : (text "[:print:]").length = if (9 : UInt64) == 12 then 10 else 9)⟩
                  · exact ⟨(by decide : (8 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.2.2.1, (by decide : (text "[:punct:]").length = if (8 : UInt64) == 12 then 10 else 9)⟩
                · exact ⟨(by decide : (7 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.2.1, (by decide : (text "[:blank:]").length = if (7 : UInt64) == 12 then 10 else 9)⟩
              · exact ⟨(by decide : (6 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.2.1, (by decide : (text "[:space:]").length = if (6 : UInt64) == 12 then 10 else 9)⟩
            · exact ⟨(by decide : (5 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.2.1, (by decide : (text "[:lower:]").length = if (5 : UInt64) == 12 then 10 else 9)⟩
          · exact ⟨(by decide : (4 : UInt64) ≠ 0), fun c => (class_eq c).2.2.2.1, (by decide : (text "[:upper:]").length = if (4 : UInt64) == 12 then 10 else 9)⟩
        · exact ⟨(by decide : (3 : UInt64) ≠ 0), fun c => (class_eq c).2.2.1, (by decide : (text "[:alnum:]").length = if (3 : UInt64) == 12 then 10 else 9)⟩
      · exact ⟨(by decide : (2 : UInt64) ≠ 0), fun c => (class_eq c).2.1, (by decide : (text "[:digit:]").length = if (2 : UInt64) == 12 then 10 else 9)⟩
    · exact ⟨(by decide : (1 : UInt64) ≠ 0), fun c => (class_eq c).1, (by decide : (text "[:alpha:]").length = if (1 : UInt64) == 12 then 10 else 9)⟩
  · rw [if_neg hp] at c0
    have : classes.find? (fun k => k.1.isPrefixOf l) = none := by
      rw [List.find?_eq_none]; intro e he q
      have h1 : ∀ e ∈ classes, [91, 58].isPrefixOf e.1 := by intro e he; simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact hp (List.isPrefixOf_iff_prefix.2 ((List.isPrefixOf_iff_prefix.1 (h1 e he)).trans (List.isPrefixOf_iff_prefix.1 q)))
    rw [this]; simp [classAt, c0]
/-- characters as numbers in a buffer -/
def nums (l : List UInt8) : Buf := l.map UInt8.toUInt64
theorem next_char (c : UInt8) (h : c ≠ 255) : c.toUInt64 + 1 = (c + 1).toUInt64 := by revert h; revert c; exact allBytes (by decide)
theorem classAll_eq {k : UInt64} {p : UInt8 → Bool} (hp : ∀ c : UInt8, (inClass k c.toUInt64 == 1) = p c) (n : Nat) : ∀ (c : UInt8) (b : Buf), c.toNat + n ≤ 256 → classAll n k c.toUInt64 b = b ++ nums ((upFrom n c).filter p) := by
  induction n with
  | zero => intro c b _; simp [classAll, upFrom, nums]
  | succ n ih =>
    intro c b hc
    have next : ∀ b, classAll n k (c.toUInt64 + 1) b = b ++ nums ((upFrom n (c + 1)).filter p) := by
      intro b; cases n with
      | zero => simp [classAll, upFrom, nums]
      | succ n =>
        have : c ≠ 255 := fun q => by subst q; have : UInt8.toNat 255 = 255 := rfl; omega
        rw [next_char c this]; refine ih (c + 1) b ?_
        rw [UInt8.toNat_add]; simp; omega
    rw [classAll, upFrom, hp, next, next, List.filter_cons]; cases p c <;> simp [nums, bpush]
theorem range_eq (d : UInt8) (n : Nat) : ∀ (c : UInt8) (b : Buf), d.toNat + 1 - c.toNat ≤ n → range n c.toUInt64 d.toUInt64 b = b ++ nums (upFrom (d.toNat + 1 - c.toNat) c) := by
  induction n with
  | zero => intro c b h; rw [show d.toNat + 1 - c.toNat = 0 by omega]; simp [range, upFrom, nums]
  | succ n ih =>
    intro c b hc
    rw [range]
    by_cases h : c ≤ d
    · rw [if_pos (by rw [le8]; exact h)]; rw [UInt8.le_iff_toNat_le] at h
      rw [show d.toNat + 1 - c.toNat = (d.toNat - c.toNat) + 1 by omega, upFrom]
      by_cases q : c = 255
      · subst q
        have hd := d.toNat_lt
        have : ∀ b, range n (UInt8.toUInt64 255 + 1) d.toUInt64 b = b := by
          intro b; cases n with
          | zero => rfl
          | succ n => rw [range, if_neg (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
        rw [this, show d.toNat - UInt8.toNat 255 = 0 by simp at h ⊢; omega]; simp [upFrom, nums, bpush]
      · have e1 : (c + 1).toNat = c.toNat + 1 := by
          have : c.toNat ≠ 255 := fun r => q (UInt8.toNat_inj.1 r)
          have := c.toNat_lt; rw [UInt8.toNat_add]; simp; omega
        rw [next_char c q, ih (c + 1) _ (by omega), show d.toNat + 1 - (c + 1).toNat = d.toNat - c.toNat by omega]; simp [nums, bpush]
    · rw [if_neg (by rw [le8]; exact h)]; rw [UInt8.le_iff_toNat_le] at h; rw [show d.toNat + 1 - c.toNat = 0 by omega]; simp [upFrom, nums]
theorem upFrom_length (n : Nat) : ∀ c, (upFrom n c).length = n := by induction n with
  | zero => intro c; rfl
  | succ n ih => intro c; simp [upFrom, ih]
/-- `expand` appends the characters of the SET, or something with 999 at the end -/
theorem expand_eq (N : Nat) : ∀ (l : List UInt8), l.length ≤ N → ∀ (n : Nat) (x : List UInt8) (i j : UInt64) (b : Buf), 0 ∉ l → Seg x i j l → rd x j = 0 → l.length ≤ n →
    match chars N l with
    | some A => expand n x i b = b ++ nums A ∧ A.length ≤ 256 * l.length
    | none => ∃ E, expand n x i b = b ++ E ++ [999] ∧ E.length ≤ 256 * l.length := by
  induction N with
  | zero => intro l hl n x i j b _ h hj _; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rw [chars]; cases n <;> simp [expand, nums, h.nil_eq, hj]
  | succ N ih =>
    intro l hl n x i j b h0 h hj hn
    match l, hl, h0, h, hn with
    | [], _, _, h, _ => rw [chars]; cases n <;> simp [expand, nums, h.nil_eq, hj]
    | c :: t, hl, h0, h, hn =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
      have hc : ¬ (rd x i == 0) = true := by rw [h.cons.2.1]; simp only [List.mem_cons, not_or] at h0; simp [zero8, Ne.symm h0.1]
      have hk := classAt_eq h0 h hj
      -- one more piece `P`, and then the rest `r`
      have more : ∀ (P r : List UInt8) (k : UInt64), 0 ∉ r → Seg x k j r → r.length < (c :: t).length → P.length ≤ 256 * ((c :: t).length - r.length) → expand (n + 1) x i b = expand n x k (b ++ nums P) →
          match (chars N r).map (P ++ ·) with
          | some A => expand (n + 1) x i b = b ++ nums A ∧ A.length ≤ 256 * (c :: t).length
          | none => ∃ E, expand (n + 1) x i b = b ++ E ++ [999] ∧ E.length ≤ 256 * (c :: t).length := by
        intro P r k r0 hr hlt hP he
        have := ih r (by omega) n x k j (b ++ nums P) r0 hr hj (by omega)
        simp only [List.length_cons] at hlt hP ⊢
        cases hA : chars N r with
        | none =>
          rw [hA] at this; obtain ⟨E, e1, e2⟩ := this
          exact ⟨nums P ++ E, by rw [he, e1]; simp, by simp [nums]; omega⟩
        | some A =>
          rw [hA] at this; obtain ⟨e1, e2⟩ := this
          exact ⟨by rw [he, e1]; simp [nums], by simp; omega⟩
      rw [chars.eq_def]
      simp only []
      cases hf : classes.find? (fun k => k.1.isPrefixOf (c :: t)) with
      | some e =>
        rw [hf] at hk; obtain ⟨k1, k2, k3⟩ := hk
        have hpre := List.isPrefixOf_iff_prefix.1 (by have := List.find?_some hf; exact this)
        obtain ⟨r, hr⟩ := hpre
        have hdrop : (c :: t).drop e.1.length = r := by rw [← hr]; simp
        simp only [hdrop]
        obtain ⟨m, m1, m2⟩ := (h.of_eq hr.symm).append
        have hlen := congrArg List.length hr; rw [List.length_append] at hlen
        have hm : (if classAt x i == 12 then i + 10 else i + 9) = m := by
          have l1 := m1.le
          apply UInt64.toNat_inj.1
          rw [← l1.1, k3]; split <;> rw [UInt64.toNat_add] <;> simp <;> split at k3 <;> simp_all <;> omega
        refine more _ r m (fun q => h0 (by rw [← hr]; simp [q])) m2 (by split at k3 <;> omega) ?_ ?_
        · have : (allChars.filter e.2).length ≤ 256 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (upFrom_length 256 0))
          split at k3 <;> omega
        · rw [expand, if_neg hc]; simp only [bne_iff_ne, ne_eq, k1, not_false_eq_true, if_true, hm]
          rw [show (0 : UInt64) = UInt8.toUInt64 0 from rfl, classAll_eq k2 256 0 b (by decide)]; rfl
      | none =>
        rw [hf] at hk; simp only []
        obtain ⟨a1, a2, a3, a4⟩ := one_eq (by simp) h0 h hj
        have go1 : expand (n + 1) x i b = if rd x (one x i).to == 45 && rd x ((one x i).to + 1) != 0 then
            (if (one x ((one x i).to + 1)).c < (one x i).c then bpush b 999 else expand n x (one x ((one x i).to + 1)).to (range 256 (one x i).c (one x ((one x i).to + 1)).c b))
            else expand n x (one x i).to (bpush b (one x i).c) := by
          rw [expand, if_neg hc]; simp only [show (classAt x i != 0) = false by simpa using hk, Bool.false_eq_true, if_false]
        have plain : (rd x (one x i).to == 45 && rd x ((one x i).to + 1) != 0) = false → match (chars N (oneOf (c :: t)).2).map ((oneOf (c :: t)).1 :: ·) with
          | some A => expand (n + 1) x i b = b ++ nums A ∧ A.length ≤ 256 * (c :: t).length
          | none => ∃ E, expand (n + 1) x i b = b ++ E ++ [999] ∧ E.length ≤ 256 * (c :: t).length := fun q =>
          more [(oneOf (c :: t)).1] _ _ a3 a2 a4 (by simp only [List.length_cons, List.length_nil] at a4 ⊢; omega) (by rw [go1, q, a1]; rfl)
        generalize oneOf (c :: t) = o at *
        obtain ⟨f, r⟩ := o
        simp only at a1 a2 a3 a4 plain
        match r, a2, a3, a4, plain with
        | [], a2, _, _, plain => exact plain (by rw [a2.nil_eq, hj]; rfl)
        | [b1], a2, _, _, plain =>
          have hb : rd x ((one x i).to + 1) = 0 := by rw [a2.cons.2.2.1.nil_eq]; exact hj
          exact plain (by rw [hb]; simp)
        | b1 :: d :: r, a2, a3, a4, plain =>
          obtain ⟨_, u2, u3, _⟩ := a2.cons
          obtain ⟨_, w2, w3, _⟩ := u3.cons
          simp only [List.mem_cons, not_or] at a3
          by_cases q : b1 = 45
          · subst q
            obtain ⟨z1, z2, z3, z4⟩ := one_eq (l := d :: r) (by simp) (by simp only [List.mem_cons, not_or]; exact a3.2) u3 hj
            rw [if_pos (by rw [u2, w2]; simp [zero8, Ne.symm a3.2.1]), z1, a1] at go1
            simp only [behindMinus, if_true]
            by_cases lt : (oneOf (d :: r)).1 < f
            · rw [if_pos (by rw [lt8]; exact lt)] at go1; rw [if_pos lt]; exact ⟨[], by rw [go1]; simp [bpush], by simp⟩
            · rw [if_neg (by rw [lt8]; exact lt)] at go1; rw [if_neg lt]
              have hd := (oneOf (d :: r)).1.toNat_lt
              rw [range_eq _ 256 f b (by omega)] at go1
              simp only [List.length_cons] at a4 z4
              exact more _ _ _ z3 z2 (by simp only [List.length_cons]; omega) (by rw [upFrom_length]; simp only [List.length_cons]; omega) go1
          · have := plain (by rw [u2]; simp [eqn, q])
            simp only [behindMinus, if_neg q]; exact this
/-! ## The characters of the text -/
theorem has1_eq (a : List UInt8) (c : UInt8) (N : Nat) (x : List UInt8) (hN : (nums a).length < 2 ^ 60) : ∀ (n : Nat) (k : UInt64) (l : List UInt8), Slice (nums a) k (bsize (nums a)) (nums l) → l.length ≤ n →
    has1 n x c.toUInt64 k (nums a) = if c ∈ l then 1 else 0 := by
  intro n; induction n with
  | zero => intro k l _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro k l h hn
    rw [has1]
    cases l with
    | nil => rw [if_neg (Slice.nil h).1]; rfl
    | cons b l =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons h
      rw [if_pos g1, g2, ih _ l g3 (by simpa using hn)]
      by_cases q : c = b
      · subst q; simp
      · simp [u8c, q, Ne.symm q]
theorem member {x : List UInt8} (a : List UInt8) (c : UInt8) (h : a.length ≤ 65536) : (has1 65536 x c.toUInt64 0 (nums a) == 1) = decide (c ∈ a) := by
  have hN : (nums a).length < 2 ^ 60 := by simp [nums]; omega
  rw [has1_eq a c 0 x hN 65536 0 a (Slice.all _ hN) h]; by_cases q : c ∈ a <;> simp [q]
theorem others_eq (x : List UInt8) (a : List UInt8) (h : a.length ≤ 65536) (n : Nat) : ∀ (c : UInt8) (b : Buf), c.toNat + n ≤ 256 → others n x c.toUInt64 (nums a) b = b ++ nums ((upFrom n c).filter (· ∉ a)) := by
  induction n with
  | zero => intro c b _; simp [others, upFrom, nums]
  | succ n ih =>
    intro c b hc
    have next : ∀ b, others n x (c.toUInt64 + 1) (nums a) b = b ++ nums ((upFrom n (c + 1)).filter (· ∉ a)) := by
      intro b; cases n with
      | zero => simp [others, upFrom, nums]
      | succ n =>
        have : c ≠ 255 := fun q => by subst q; have : UInt8.toNat 255 = 255 := rfl; omega
        rw [next_char c this]; refine ih (c + 1) b ?_
        rw [UInt8.toNat_add]; simp; omega
    rw [others, upFrom, member a c h, next, next, List.filter_cons]; by_cases q : c ∈ a <;> simp [q, nums, bpush]
theorem change_eq (x : List UInt8) (a B : List UInt8) (c : UInt8) (hB : B ≠ []) (hBl : B.length ≤ 65536) (ha : a.length ≤ 65536) : ∀ (n : Nat) (k : UInt64) (l : List UInt8) (r : UInt8), Slice (nums a) k (bsize (nums a)) (nums l) → l.length ≤ n →
    change n x c.toUInt64 k (nums a) (nums B) r.toUInt64 = ((l.zipIdx k.toNat).foldl (fun r p => if p.1 = c then B.getD p.2 (B.getLastD 0) else r) r).toUInt64 := by
  have hs : (bsize (nums B)).toNat = B.length := by rw [bsize_eq _ (by simp [nums]; omega)]; simp [nums]
  have hBp := List.length_pos_iff.2 hB
  intro n; induction n with
  | zero => intro k l r _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; rfl
  | succ n ih =>
    intro k l r h hn
    rw [change]
    cases l with
    | nil => rw [if_neg (Slice.nil h).1]; rfl
    | cons b l =>
      obtain ⟨g1, g2, g3⟩ := Slice.cons h
      have hk : (k + 1).toNat = k.toNat + 1 := by have := h.len; exact num_succ k (by omega)
      have hget : bget (nums B) (if k < bsize (nums B) then k else bsize (nums B) - 1) = (B.getD k.toNat (B.getLastD 0)).toUInt64 := by
        unfold bget nums
        by_cases q : k.toNat < B.length
        · rw [if_pos (by rw [lt64, show (bsize (List.map UInt8.toUInt64 B)) = bsize (nums B) from rfl, hs]; exact q)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem q]
        · rw [if_neg (by rw [lt64, show (bsize (List.map UInt8.toUInt64 B)) = bsize (nums B) from rfl, hs]; exact q)]
          have e : (bsize (List.map UInt8.toUInt64 B) - 1).toNat = B.length - 1 := by
            rw [show (bsize (List.map UInt8.toUInt64 B)) = bsize (nums B) from rfl, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; exact hBp)), hs]; rfl
          rw [e]
          have e2 : B.getLastD 0 = B[B.length - 1]'(by omega) := by
            rw [← List.getLast_eq_getElem hB, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hB]; rfl
          have e3 : B.getD k.toNat (B.getLastD 0) = B[B.length - 1]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt q)]; exact e2
          rw [e3]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show B.length - 1 < B.length by omega)]
      rw [if_pos g1, g2, hget, List.zipIdx_cons, List.foldl_cons, ← hk, ← ih _ l _ g3 (by simpa using hn)]
      by_cases q : b = c <;> simp [u8c, q]
/-- the character before, as `go` has it: 256 if there is none -/
def prev : Option UInt8 → UInt64 | none => 256 | some c => c.toUInt64
theorem prev_eq (c : UInt8) (p : Option UInt8) : (c.toUInt64 = prev p) ↔ some c = p := by
  cases p with
  | none => simp [prev]; intro q; have := congrArg UInt64.toNat q; have h := c.toNat_lt; simp at this; omega
  | some b => simp [prev, u8c]
/-- what `s` means: 0 nothing, 1 the characters of B, 2 those of A -/
def twins (s : UInt64) (A B : List UInt8) (b : UInt8) : Bool := s != 0 && (if s = 1 then b ∈ B else b ∈ A)
theorem go_eq (d t : Bool) (s : UInt64) (A B : List UInt8) (hA : A.length ≤ 65536) (hB : B.length ≤ 65536) (ht : t = true → B ≠ []) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (p : Option UInt8) (o : List UInt8), Seg x i e l → l.length ≤ n →
    go n x (if d then 1 else 0) (if t then 1 else 0) s (nums A) (nums B) i e (prev p) o = o ++ run (fun b => d && b ∈ A) (if t then changed A B else id) (twins s A B) p l := by
  induction l with
  | nil => intro n x i e p o h _; cases n <;> simp [go, h.nil, run]
  | cons b l ih =>
    intro n x i e p o h hn
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    cases n with
    | zero => simp at hn
    | succ n =>
      have hNA : (nums A).length < 2 ^ 60 := by simp [nums]; omega
      have hc : (if t then change 65536 x b.toUInt64 0 (nums A) (nums B) b.toUInt64 else b.toUInt64) = ((if t then changed A B else id) b).toUInt64 := by
        cases t with
        | false => rfl
        | true => exact change_eq x A B b (ht rfl) hB hA 65536 0 A b (Slice.all _ hNA) hA
      have next := fun p o => ih n x (i + 1) e p o g3 (by simpa using hn)
      rw [go, if_pos g1, run]
      simp only [g2, member A b hA, bit, hc]
      by_cases q : (d && decide (b ∈ A)) = true
      · rw [if_pos q, if_pos q, next]
      · rw [if_neg q, if_neg q]
        generalize (if t then changed A B else id) b = c at *
        have hm : (s != 0 && c.toUInt64 == prev p && (if s == 1 then has1 65536 x c.toUInt64 0 (nums B) else has1 65536 x c.toUInt64 0 (nums A)) == 1) = decide (some c = p ∧ twins s A B c) := by
          have h1 : (c.toUInt64 == prev p) = decide (some c = p) := by rw [Bool.eq_iff_iff]; simp [prev_eq]
          have h2 : ((if s == 1 then has1 65536 x c.toUInt64 0 (nums B) else has1 65536 x c.toUInt64 0 (nums A)) == 1) = (if s = 1 then decide (c ∈ B) else decide (c ∈ A)) := by
            by_cases r : s = 1
            · simp only [r, beq_self_eq_true, if_true, member B c hB]
            · simp only [beq_iff_eq, r, if_false, member A c hA]
          rw [h1, h2, twins]; cases (s != 0) <;> by_cases r : some c = p <;> by_cases r' : s = 1 <;> simp [r, r']
        rw [hm]
        by_cases r : some c = p ∧ twins s A B c
        · rw [if_pos (by simpa using r), if_pos r, next]
        · have h3 := next (some c) (put o c.toUInt64)
          simp only [prev] at h3
          rw [if_neg (by simpa using r), if_neg r, h3]; simp [put]
theorem wrong1_ok (A : List UInt8) (h : A.length < 2 ^ 60) : wrong1 (nums A) = 0 := by
  have hN : (nums A).length < 2 ^ 60 := by simpa [nums] using h
  have hs := bsize_eq _ hN
  rw [wrong1]
  by_cases h0 : A = []
  · subst h0; rfl
  · have hp : 0 < (nums A).length := by simp [nums]; exact List.length_pos_iff.2 h0
    have e : (bsize (nums A) - 1).toNat = (nums A).length - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; exact hp)), hs]; rfl
    have : bget (nums A) (bsize (nums A) - 1) ≠ 999 := by
      unfold bget; rw [e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp only [nums, List.getElem_map, Option.getD_some]
      intro q; have q := congrArg UInt64.toNat q; have := (A[(List.map UInt8.toUInt64 A).length - 1]'(by simp [nums] at hp ⊢; omega)).toNat_lt; simp at q this; omega
    split
    · rfl
    · rw [if_neg (by simpa using this)]
theorem wrong1_bad (E : Buf) (h : E.length + 1 < 2 ^ 60) : wrong1 (E ++ [999]) = 1 := by
  have hN : (E ++ [999]).length < 2 ^ 60 := by simpa using h
  have hs := bsize_eq _ hN; simp at hs
  have e : (bsize (E ++ [999]) - 1).toNat = E.length := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by rw [hs]; simp)), hs]; rfl
  have h0 : ¬ bsize (E ++ [999]) = 0 := fun q => by rw [q] at hs; simp at hs
  rw [wrong1, if_neg (by simpa using h0)]; unfold bget; rw [e]; simp [List.getD_eq_getElem?_getD]
/-- a SET of the block: right, or wrong -/
theorem set_eq {x i j w} (h0 : 0 ∉ w) (h : Seg x i j w) (hj : rd x j = 0) :
    match chars w.length w with
    | some A => expand (len' x) x i bnew = nums A ∧ wrong1 (nums A) = 0 ∧ A.length < 2 ^ 41
    | none => wrong1 (expand (len' x) x i bnew) = 1 := by
  have := expand_eq w.length w (Nat.le_refl _) (len' x) x i j bnew h0 h hj h.fuel
  have hl := h.le
  cases hA : chars w.length w with
  | some A => rw [hA] at this; exact ⟨by rw [this.1]; rfl, wrong1_ok A (by omega), by omega⟩
  | none => rw [hA] at this; obtain ⟨E, e1, e2⟩ := this; rw [e1]; exact wrong1_bad E (by omega)
theorem tr_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x73644363) (w := 0) (F := [99, 67, 100, 115]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  have h0 := op 0
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  rw [m, spec]
  match ho : options [99, 67, 100, 115] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x73644363 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, v :: ws) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 v (by simp))
    have f1 : flag x 100 = if has 100 l then 1 else 0 := (op 100).flag
    have f2 : flag x 115 = if has 115 l then 1 else 0 := (op 115).flag
    have f3 : flag x 99 = if has 99 l then 1 else 0 := (op 99).flag
    have f4 : flag x 67 = if has 67 l then 1 else 0 := (op 67).flag
    have hp : ¬ ((optOf x 0x73644363 0 0).ops == 0 || (optOf x 0x73644363 0 0).ops == argsEnd x) = true := by simp [k0]; rw [ops_end k1]; simp
    have hq := ops_end g3
    have sA := set_eq (k2 v (by simp)) g1 g2
    simp only [if_neg hp, f1, f2, f3, f4]
    generalize (optOf x 0x73644363 0 0).ops = p at *
    -- the end: both SETs are known
    have fin : ∀ (A B : List UInt8) (two : Bool), A.length ≤ 65536 → B.length ≤ 65536 → (two = true → has 100 l = false → B ≠ []) → (two = false → B = []) →
        go (len' x) x (if has 100 l then 1 else 0) (if two && !has 100 l then 1 else 0) (if has 115 l then 2 - (if two then 1 else 0) else 0) (turned x ((if has 99 l then 1 else 0) + (if has 67 l then 1 else 0)) (nums A) bnew) (nums B) (argsEnd x) (len x) 256 (put [] 0) =
        0 :: run (fun b => has 100 l && b ∈ (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A)) (if two && !has 100 l then changed (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) B else id)
          (fun b => has 115 l && b ∈ (if two then B else (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A))) none inp := by
      intro A B two hA hB hB1 hB2
      have ht : turned x ((if has 99 l then 1 else 0) + (if has 67 l then 1 else 0)) (nums A) bnew = nums (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) := by
        have ho : others 256 x 0 (nums A) bnew = nums (allChars.filter (· ∉ A)) := (others_eq x A hA 256 0 bnew (by decide)).trans (List.nil_append _)
        have hz : ∀ c k : Bool, (((if c then 1 else 0 : UInt64) + if k then 1 else 0) == 0) = !(c || k) := by decide
        rw [turned, hz]
        cases (has 99 l || has 67 l)
        · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, ho]
      have hA' : (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A).length ≤ 65536 := by
        split
        · exact Nat.le_trans (List.length_filter_le _ _) (by rw [allChars, upFrom_length]; decide)
        · exact hA
      rw [ht, show (256 : UInt64) = prev none from rfl, go_eq _ _ _ _ B hA' hB (by intro q; simp at q; exact hB1 q.1 q.2) inp _ x _ _ none _ hi hi.fuel]
      have hT : twins (if has 115 l then 2 - (if two then 1 else 0) else 0) (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A) B = fun b => has 115 l && b ∈ (if two then B else (if has 99 l || has 67 l then allChars.filter (· ∉ A) else A)) := by
        funext b; unfold twins; cases has 115 l <;> cases two <;> simp
      rw [hT, show put [] 0 = [0] from rfl, List.singleton_append]
    have big : ∀ A : List UInt8, A.length < 2 ^ 41 → decide (65536 < bsize (nums A)) = decide (65536 < A.length) := by
      intro A h; rw [decide_eq_decide, lt64, bsize_eq _ (by simp [nums]; omega)]; simp [nums]
    have beq : ∀ d s : Bool, ((if d then 1 else 0 : UInt64) == if s then 1 else 0) = (d == s) := by decide
    match ws, k2, g3, hq with
    | [], _, g3, hq =>
      have hq := hq.2 rfl
      simp only [hq, beq_self_eq_true, if_true, second, show ((0 : UInt64) == 1) = false from rfl, Bool.false_and, Bool.false_or, Bool.or_false, Bool.true_and, Bool.false_eq_true, if_false, beq, List.length_nil, Nat.not_lt_zero, ne_eq, not_true_eq_false, false_and, or_false, true_and, false_or, List.headD_nil,
        show wrong1 bnew = 0 from rfl, show bsize bnew = 0 from rfl, show decide ((65536 : UInt64) < 0) = false from rfl, chars]
      by_cases hds : has 100 l = has 115 l
      · rw [if_pos (by simpa using hds), if_pos hds]; rfl
      · rw [if_neg (by simpa using hds), if_neg hds]
        cases hA : chars v.length v with
        | none => rw [hA] at sA; simp [sA, put]
        | some A =>
          rw [hA] at sA; obtain ⟨a1, a2, a3⟩ := sA
          rw [a1, a2, big A a3]
          by_cases hl : 65536 < A.length
          · simp [hl, put]
          · have := fin A [] false (by omega) (by simp) (by simp) (by simp)
            simp only [Bool.false_and, Bool.false_eq_true, if_false, UInt64.sub_zero] at this
            simp only [hl, decide_false, show ((0 : UInt64) == 1) = false from rfl, Bool.or_self, Bool.false_eq_true, if_false, List.length_nil, Nat.not_lt_zero, or_self]
            have hs0 : (if (if has 115 l then 1 else 0 : UInt64) == 0 then 0 else 2 - 0 : UInt64) = if has 115 l then 2 else 0 := by cases has 115 l <;> rfl
            rw [hs0]; exact this
    | [w], k2, g3, hq =>
      have hq : ¬ argEnd (len' x) x p + 1 = argsEnd x := fun q => by simpa using hq.1 q
      obtain ⟨m1, m2, m3, m4⟩ := arg_step g3 (k2 w (by simp))
      have sB := set_eq (k2 w (by simp)) m1 m2
      have he := m3.nil_eq
      simp only [show (argEnd (len' x) x p + 1 == argsEnd x) = false by simpa using hq, Bool.false_eq_true, if_false, he, bne_self_eq_false, Bool.and_false, second, beq_self_eq_true, if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_and, Bool.false_or, Bool.true_and,
        List.length_cons, List.length_nil, Nat.lt_irrefl, Nat.zero_add, reduceCtorEq, ne_eq, not_false_eq_true, false_and, true_and, false_or, List.headD_cons]
      cases hd : has 100 l <;> cases hs : has 115 l
      case true.false => rfl
      all_goals
        simp only [hd, hs] at fin ⊢
        cases hA : chars v.length v with
        | none => rw [hA] at sA; simp [sA, put]
        | some A =>
          rw [hA] at sA; obtain ⟨a1, a2, a3⟩ := sA
          rw [a1, a2, big A a3]
          cases hB : chars w.length w with
          | none => rw [hB] at sB; simp [sB, put]
          | some B =>
            rw [hB] at sB; obtain ⟨b1, b2, b3⟩ := sB
            rw [b1, b2, big B b3]
            have hz : (bsize (nums B) == 0) = decide (B = []) := by
              rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, bsize_eq _ (show (nums B).length < 2 ^ 60 by simp [nums]; omega)]; simp [nums]
            rw [hz]
            by_cases h1 : 65536 < A.length
            · simp [h1, put]
            · by_cases h2 : 65536 < B.length
              · simp [h2, put]
              · by_cases h3 : B = []
                · subst h3; first
                  | (simp [h1, put]; done)
                  | (have := fin A [] true (by omega) (by simp) (by simp) (by simp); simpa [h1] using this)
                · have := fin A B true (by omega) (by omega) (fun _ _ => h3) (by simp)
                  simpa [h1, h2, h3] using this
    | w :: w' :: ws, k2, g3, hq =>
      have hq : ¬ argEnd (len' x) x p + 1 = argsEnd x := fun q => by simpa using hq.1 q
      obtain ⟨m1, m2, m3, m4⟩ := arg_step g3 (k2 w (by simp))
      have := ops_end m3
      rw [if_pos (by simp [hq, this])]; simp [put]
