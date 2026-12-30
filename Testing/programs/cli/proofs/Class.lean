-- uses: Lit
/-! The classes `[:alpha:]` and so on, for lib/Class.lean. -/
def digitC (c : UInt8) : Bool := 48 ≤ c && c ≤ 57
def upperC (c : UInt8) : Bool := 65 ≤ c && c ≤ 90
def lowerC (c : UInt8) : Bool := 97 ≤ c && c ≤ 122
def graphC (c : UInt8) : Bool := 33 ≤ c && c ≤ 126
def spaceC (c : UInt8) : Bool := c == 32 || 9 ≤ c && c ≤ 13
def classes : List (List UInt8 × (UInt8 → Bool)) :=
  [(text "[:alpha:]", fun c => upperC c || lowerC c), (text "[:digit:]", digitC), (text "[:alnum:]", fun c => upperC c || lowerC c || digitC c), (text "[:upper:]", upperC), (text "[:lower:]", lowerC),
   (text "[:space:]", spaceC), (text "[:blank:]", fun c => c == 32 || c == 9), (text "[:punct:]", fun c => graphC c && !(upperC c || lowerC c || digitC c)), (text "[:print:]", fun c => c == 32 || graphC c),
   (text "[:graph:]", graphC), (text "[:cntrl:]", fun c => c < 32 || c == 127), (text "[:xdigit:]", fun c => digitC c || 65 ≤ c && c ≤ 70 || 97 ≤ c && c ≤ 102)]
theorem text_classes : classes.map (·.1) = (([0x5d3a6168706c61, 0x5d3a7469676964, 0x5d3a6d756e6c61, 0x5d3a7265707075, 0x5d3a7265776f6c, 0x5d3a6563617073, 0x5d3a6b6e616c62, 0x5d3a74636e7570, 0x5d3a746e697270, 0x5d3a6870617267, 0x5d3a6c72746e63, 0x5d3a746967696478] : List UInt64).map fun s => 91 :: 58 :: unpack 8 s) := by decide
theorem step2 (i : UInt64) : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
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
