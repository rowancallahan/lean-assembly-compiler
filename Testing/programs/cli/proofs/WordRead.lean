-- uses: ReadNum
/-! ## Reading words (lib/AwkWords.lean) is `wordsOf` of the specification
### Names -/
def shortCodes : List (String × UInt64) := [("BEGIN", 17), ("END", 18), ("if", 19), ("else", 20), ("while", 21), ("do", 22), ("for", 23), ("in", 24), ("break", 25), ("continue", 26), ("next", 27), ("exit", 28), ("delete", 29), ("print", 30), ("printf", 31), ("length", 64), ("substr", 65), ("index", 66), ("split", 74), ("sub", 71), ("gsub", 72), ("match", 70), ("tolower", 67), ("toupper", 68), ("sprintf", 73), ("int", 69), ("function", 1), ("func", 1), ("getline", 1), ("nextfile", 1), ("system", 1), ("close", 1), ("fflush", 1), ("rand", 1), ("srand", 1), ("sin", 1), ("cos", 1), ("atan2", 1), ("exp", 1), ("log", 1), ("sqrt", 1), ("return", 1), ("ENVIRON", 1), ("ARGC", 1), ("ARGV", 1), ("RS", 1), ("RT", 1), ("FPAT", 1), ("BINMODE", 1), ("LINT", 1), ("PROCINFO", 1), ("SYMTAB", 1), ("FUNCTAB", 1), ("ERRNO", 1), ("ARGIND", 1), ("switch", 1), ("case", 1), ("default", 1), ("and", 1), ("or", 1), ("xor", 1), ("compl", 1), ("lshift", 1), ("rshift", 1), ("gensub", 1), ("asort", 1), ("asorti", 1), ("strftime", 1), ("systime", 1), ("mktime", 1), ("strtonum", 1), ("patsplit", 1), ("typeof", 1), ("isarray", 1), ("include", 1), ("load", 1), ("NF", 100), ("NR", 101), ("FNR", 102), ("FS", 103), ("OFS", 104), ("ORS", 105), ("SUBSEP", 106), ("FILENAME", 107), ("RSTART", 108), ("RLENGTH", 109), ("CONVFMT", 110), ("OFMT", 111)]
def longCodes : List (String × UInt64) := [("FIELDWIDTHS", 1), ("IGNORECASE", 1), ("TEXTDOMAIN", 1), ("dcgettext", 1), ("dcngettext", 1), ("bindtextdomain", 1), ("namespace", 1)]
def signCodes : List (String × UInt64) := [("&&", 33), ("||", 34), ("++", 35), ("--", 36), ("+=", 37), ("-=", 38), ("*=", 39), ("/=", 40), ("%=", 41), ("^=", 42), ("==", 43), ("<=", 44), (">=", 45), ("!=", 46), ("{", 47), ("}", 48), ("(", 49), (")", 50), ("[", 51), ("]", 52), (";", 53), (",", 54), ("+", 55), ("-", 56), ("*", 57), ("/", 58), ("%", 59), ("^", 60), ("!", 61), ("<", 62), (">", 63), ("|", 66), ("?", 67), (":", 68), ("$", 70), ("=", 71), ("!~", 65), ("~", 69)]
theorem fromBack {P : Bytes → Prop} (nil : P []) (snoc : ∀ l c, P l → P (l ++ [c])) (l : Bytes) : P l := by
  rw [← List.reverse_reverse l]; induction l.reverse with
  | nil => exact nil
  | cons c l ih => rw [List.reverse_cons]; exact snoc _ _ ih
/-- up to 8 bytes as a number -/
def key (l : Bytes) : Nat := l.foldl (fun n c => n * 256 + c.toNat) 0
theorem key_snoc (l c) : key (l ++ [c]) = key l * 256 + c.toNat := by simp [key]
theorem key_lt (l : Bytes) : key l < 256 ^ l.length := by
  induction l using fromBack with
  | nil => decide
  | snoc l c ih => rw [key_snoc, List.length_append, List.length_singleton, Nat.pow_succ]; have := UInt8.toNat_lt c; omega
theorem key_inj (a : Bytes) : ∀ b : Bytes, 0 ∉ a → 0 ∉ b → key a = key b → a = b := by
  have pos : ∀ (l : Bytes) (c : UInt8), 0 ∉ l ++ [c] → key (l ++ [c]) ≠ 0 := by
    intro l c h q; rw [key_snoc] at q; have : c = 0 := UInt8.toNat_inj.1 (by show c.toNat = 0; omega)
    subst this; simp at h
  induction a using fromBack with
  | nil =>
    intro b _ hb q; rcases List.eq_nil_or_concat b with rfl | ⟨b, c, rfl⟩
    · rfl
    · rw [List.concat_eq_append] at hb q; exact absurd q.symm (pos b c hb)
  | snoc a c ih =>
    intro b ha hb q; rcases List.eq_nil_or_concat b with rfl | ⟨b, d, rfl⟩
    · exact absurd q (pos a c ha)
    · rw [List.concat_eq_append] at hb q ⊢
      rw [key_snoc, key_snoc] at q
      have := UInt8.toNat_lt c; have := UInt8.toNat_lt d
      have e : c = d := UInt8.toNat_inj.1 (by omega)
      rw [e, ih b (by intro h; exact ha (by simp [h])) (by intro h; exact hb (by simp [h])) (by omega)]
theorem packName_eq {h : Buf} {e : UInt64} (l : Bytes) : ∀ (n : Nat) (i a : UInt64) (p : Bytes), Str h i e l → l.length ≤ n → p.length + l.length ≤ 8 → a.toNat = key p → (packName n h i e a).toNat = key (p ++ l) := by
  induction l with
  | nil =>
    intro n i a p s _ _ ha
    have : packName n h i e a = a := by cases n with | zero => rfl | succ n => rw [packName, if_neg s.nil.2]
    rw [this, ha, List.append_nil]
  | cons c l ih =>
    intro n i a p s hn h8 ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by simp at hn; omega)
    obtain ⟨h1, h2, h3, _⟩ := s.cons
    simp only [List.length_cons] at hn h8
    rw [packName, if_pos h1, h2]
    have := ih n (i + 1) (a * 256 + c.toUInt64) (p ++ [c]) h3 (by omega) (by simp; omega) ?_
    · simpa using this
    · rw [key_snoc, UInt64.toNat_add, UInt64.toNat_mul, ha]; simp only [UInt64.reduceToNat, UInt8.toNat_toUInt64]
      have k := key_lt p
      have : 256 ^ p.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
      have := UInt8.toNat_lt c
      have : (256 : Nat) ^ 7 = 72057594037927936 := by decide
      omega
def wordCodeOf (w : Bytes) (l : List (String × UInt64)) : UInt64 := ((l.find? fun p => decide (txt p.1 = w)).map (·.2)).getD 0
theorem codeOf_cons (w p l) : wordCodeOf w (p :: l) = if txt p.1 = w then p.2 else wordCodeOf w l := by rw [wordCodeOf, List.find?_cons]; split <;> simp_all [wordCodeOf]
theorem key8 (w : Bytes) (a : UInt64) (hw : a.toNat = key w) (h0 : 0 ∉ w) (s : String) (k : UInt64) (hk : k.toNat = key (txt s)) (hs : 0 ∉ txt s) : (a == k) = decide (txt s = w) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, hw, hk]; exact ⟨fun q => (key_inj _ _ h0 hs q).symm, fun q => by rw [q]⟩
theorem shortWord_eq (w : Bytes) (a : UInt64) (hw : a.toNat = key w) (h0 : 0 ∉ w) : shortWord a = wordCodeOf w shortCodes := by
  have K := key8 w a hw h0
  rw [shortWord, shortCodes]
  have step : ∀ (s : String) (c k X : UInt64) (L : List (String × UInt64)), k.toNat = key (txt s) → 0 ∉ txt s → X = wordCodeOf w L → (if a == k then c else X) = wordCodeOf w ((s, c) :: L) := by
    intro s c k X L h1 h2 h3; rw [codeOf_cons, K s k h1 h2, h3]; simp
  repeat' (refine step _ _ _ _ _ (by decide) (by decide) ?_)
  rfl
theorem longWord_eq (w : Bytes) (a b : UInt64) (ha : a.toNat = key (w.take 8)) (hb : b.toNat = key (w.drop 8)) (h0 : 0 ∉ w) : longWord a b = wordCodeOf w longCodes := by
  have K := key8 (w.take 8) a ha (fun h => h0 (List.mem_of_mem_take h))
  have K' := key8 (w.drop 8) b hb (fun h => h0 (List.mem_of_mem_drop h))
  have both : ∀ (s s1 s2 : String), txt s1 = (txt s).take 8 → txt s2 = (txt s).drop 8 → (decide (txt s1 = w.take 8) && decide (txt s2 = w.drop 8)) = decide (txt s = w) := by
    intro s s1 s2 h1 h2; rw [h1, h2, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨p, q⟩ => by rw [← List.take_append_drop 8 (txt s), p, q, List.take_append_drop], fun p => by rw [p]; exact ⟨rfl, rfl⟩⟩
  have step : ∀ (s : String) (c k k' X : UInt64) (L : List (String × UInt64)), k.toNat = key ((txt s).take 8) → k'.toNat = key ((txt s).drop 8) → 0 ∉ txt s → X = wordCodeOf w L → (if a == k && b == k' then c else X) = wordCodeOf w ((s, c) :: L) := by
    intro s c k k' X L h1 h2 h0' h3
    have e : (a == k && b == k') = decide (txt s = w) := by
      rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, ← UInt64.toNat_inj, ha, hb, h1, h2]
      constructor
      · rintro ⟨p, q⟩
        have p := key_inj _ _ (fun h => h0 (List.mem_of_mem_take h)) (fun h => h0' (List.mem_of_mem_take h)) p
        have q := key_inj _ _ (fun h => h0 (List.mem_of_mem_drop h)) (fun h => h0' (List.mem_of_mem_drop h)) q
        rw [← List.take_append_drop 8 w, ← List.take_append_drop 8 (txt s), p, q]
      · intro p; rw [p]; exact ⟨rfl, rfl⟩
    rw [codeOf_cons, e, h3]; simp
  rw [longWord, longCodes]
  repeat' (refine step _ _ _ _ _ _ (by decide) (by decide) (by decide) ?_)
  rfl
def allCodes : List (String × UInt64) := shortCodes ++ longCodes
def ownVars : List Bytes := ["NF", "NR", "FNR", "FS", "OFS", "ORS", "SUBSEP", "FILENAME", "RSTART", "RLENGTH", "CONVFMT", "OFMT"].map txt
/-- the functions that are there, by number -/
def fnCodes : List String := ["length", "substr", "index", "tolower", "toupper", "int", "match", "sub", "gsub", "sprintf", "split"]
/-- the words of the language that are there, by number -/
def wordCodes : List (String × UInt64) := [("BEGIN", 17), ("END", 18), ("if", 19), ("else", 20), ("while", 21), ("do", 22), ("for", 23), ("in", 24), ("break", 25), ("continue", 26), ("next", 27), ("exit", 28), ("delete", 29), ("print", 30), ("printf", 31)]
/-- what a name is for the specification -/
def specName (w : Bytes) : Option (Option Word) := match functions.find? (txt · = w) with
  | some f => some (some (.fn f))
  | none => match keywords.find? (txt · = w) with
    | some k => some (some (.op k))
    | none => if missing.any (txt · = w) then some none else none
/-- the number c says that -/
def NameOk (w : Bytes) (c : UInt64) : Prop := match specName w with
  | some none => c = 1
  | some (some (.fn f)) => fnCodes[c.toNat - 64]? = some f ∧ 64 ≤ c.toNat ∧ c.toNat < 75
  | some (some (.op k)) => (k, c) ∈ wordCodes ∧ 16 < c.toNat ∧ c.toNat < 64
  | some (some _) => False
  | none => (c = 0 ∧ w ∉ ownVars) ∨ ownVars[c.toNat - 100]? = some w ∧ 100 ≤ c.toNat ∧ c.toNat < 112
instance (w c) : Decidable (NameOk w c) := by unfold NameOk; split <;> infer_instance
theorem nameOk_all : ∀ p ∈ allCodes, NameOk (txt p.1) (wordCodeOf (txt p.1) allCodes) := by decide
theorem codeOf_none {w : Bytes} {l : List (String × UInt64)} (h : ∀ p ∈ l, txt p.1 ≠ w) : wordCodeOf w l = 0 := by
  rw [wordCodeOf, List.find?_eq_none.2]; rfl
  intro p hp; simpa using h p hp
theorem codeOf_append (w a b) (h : ∀ p ∈ a, p.2 ≠ 0) : wordCodeOf w (a ++ b) = if wordCodeOf w a = 0 then wordCodeOf w b else wordCodeOf w a := by
  induction a with
  | nil => simp [wordCodeOf]
  | cons p a ih =>
    rw [List.cons_append, codeOf_cons, codeOf_cons, ih fun q hq => h q (by simp [hq])]
    by_cases q : txt p.1 = w
    · rw [if_pos q, if_pos q, if_neg (h p (by simp))]
    · rw [if_neg q, if_neg q]
theorem known : (functions ++ keywords ++ missing).all (fun s => allCodes.any (·.1 == s)) = true := by decide
theorem nameOk (w : Bytes) : NameOk w (wordCodeOf w allCodes) := by
  by_cases h : ∃ p ∈ allCodes, txt p.1 = w
  · obtain ⟨p, hp, rfl⟩ := h; exact nameOk_all p hp
  · have no : ∀ p ∈ allCodes, txt p.1 ≠ w := fun p hp q => h ⟨p, hp, q⟩
    rw [codeOf_none no]
    have un : ∀ s ∈ functions ++ keywords ++ missing, ¬ txt s = w := by
      intro s hs q; have := List.all_eq_true.1 known s hs
      obtain ⟨p, hp, e⟩ := List.any_eq_true.1 this
      rw [beq_iff_eq] at e; exact no p hp (by rw [e]; exact q)
    have sp : specName w = none := by
      rw [specName, List.find?_eq_none.2 fun s hs => by simpa using un s (by simp [hs]), List.find?_eq_none.2 fun s hs => by simpa using un s (by simp [hs])]
      simp only; rw [if_neg]; intro q; obtain ⟨s, hs, e⟩ := List.any_eq_true.1 q; exact un s (by simp [hs]) (by simpa using e)
    rw [NameOk, sp]; refine .inl ⟨rfl, fun q => ?_⟩
    have own : ∀ v ∈ ownVars, ∃ p ∈ allCodes, txt p.1 = v := by decide
    obtain ⟨p, hp, e⟩ := own w q; exact no p hp e
theorem nameChar_zero {w : Bytes} (h : ∀ c ∈ w, nameChar c = true) : 0 ∉ w := fun q => absurd (h 0 q) (by decide)
theorem nameCode_eq {h i e w} (s : Str h i e w) (hw : ∀ c ∈ w, nameChar c = true) : NameOk w (nameCode h i e) := by
  have h0 := nameChar_zero hw
  have l0 := s.le; have ln := s.len
  have e1 : nameCode h i e = wordCodeOf w allCodes := by
    have short : ∀ p ∈ shortCodes, (txt p.1).length ≤ 8 ∧ p.2 ≠ 0 := by decide
    have long : ∀ p ∈ longCodes, 8 < (txt p.1).length ∧ (txt p.1).length ≤ 16 := by decide
    rw [nameCode, allCodes, codeOf_append _ _ _ fun p hp => (short p hp).2]
    by_cases q : 16 < w.length
    · rw [if_pos (by rw [lt64, ln]; exact q), codeOf_none fun p hp r => (by have := (short p hp).1; rw [r] at this; omega), if_pos rfl, codeOf_none fun p hp r => (by have := (long p hp).2; rw [r] at this; omega)]
    rw [if_neg (by rw [lt64, ln]; exact q)]
    by_cases q8 : 8 < w.length
    · rw [if_pos (by rw [lt64, ln]; exact q8), codeOf_none fun p hp r => (by have := (short p hp).1; rw [r] at this; omega), if_pos rfl]
      have i8 : (i + 8).toNat = i.toNat + 8 := by rw [add_nat _ _ (by have := UInt64.toNat_lt e; simp only [UInt64.reduceToNat]; omega)]; rfl
      have a := s.piece i (i + 8) 0 8 rfl i8 (by omega) (by omega)
      have b := s.piece (i + 8) e 8 w.length i8 (by omega) (by omega) (by omega)
      simp only [List.drop_zero, Nat.sub_zero] at a
      rw [List.take_of_length_le (l := w.drop 8) (by simp)] at b
      exact longWord_eq w _ _ (packName_eq _ 8 i 0 [] a (by simp; omega) (by simp; omega) rfl) (packName_eq _ 8 _ 0 [] b (by simp; omega) (by simp; omega) rfl) h0
    · have : wordCodeOf w longCodes = 0 := codeOf_none fun p hp r => (by have := (long p hp).1; rw [r] at this; omega)
      rw [if_neg (by rw [lt64, ln]; exact q8), this, shortWord_eq w _ (packName_eq w 8 i 0 [] s (by omega) (by simp; omega) rfl) h0]; split <;> simp_all
  rw [e1]; exact nameOk w
