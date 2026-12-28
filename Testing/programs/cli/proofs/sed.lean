-- uses: Text Opts Number
/-- which lines: 36 is `$`, 44 the comma. `span 2 none` is 2,$ -/
inductive Which where | last | span (a : Nat) (b : Option Nat)
inductive Command where | delete | print | change (old new : List UInt8) (all : Bool)
/-- characters that mean something in a pattern or in NEW: newline & $ ^ * [ . \ -/
def special? (b : UInt8) : Bool := [10, 38, 36, 94, 42, 91, 46, 92].contains b
/-- 100 is `d`, 112 `p`, 115 `s`, 47 the slash, 103 `g` -/
def command? : List UInt8 → Option Command
  | [100] => some .delete
  | [112] => some .print
  | 115 :: 47 :: t =>
    let old := t.takeWhile (· != 47)
    match t.dropWhile (· != 47) with
    | _ :: u =>
      let new := u.takeWhile (· != 47)
      match u.dropWhile (· != 47) with
      | _ :: g => if old = [] ∨ old.any special? ∨ new.any special? ∨ ¬ (g = [] ∨ g = [103]) then none else some (.change old new (g = [103]))
      | [] => none
    | [] => none
  | _ => none
/-- the command behind the number `a`, which may have a comma and a second number after it -/
def behind (a : Nat) : List UInt8 → Option (Which × Command)
  | 44 :: r =>
    if r.head? = some 36 then (command? (r.drop 1)).map (.span a none, ·) else
    match number (r.takeWhile digit?) with | none => none | some b => (command? (r.dropWhile digit?)).map (.span a (some b), ·)
  | r => (command? r).map (.span a (some a), ·)
def script? (l : List UInt8) : Option (Which × Command) :=
  if l.head? = some 36 then (command? (l.drop 1)).map (.last, ·) else
  match number (l.takeWhile digit?) with
  | none => (command? l).map (.span 1 none, ·)
  | some a => if a = 0 then none else behind a (l.dropWhile digit?)
/-- is it for line `k` of `n`? If the second number is smaller, only for the first line -/
def Which.is : Which → Nat → Nat → Bool 
  | .last, k, n => k = n | .span a none, k, _ => k = a ∨ a < k | .span a (some b), k, _ => k = a ∨ a < k ∧ k ≤ b
/-- from left to right the first `old`, or all, become `new` -/
def replace (old new : List UInt8) (all : Bool) (l : List UInt8) : List UInt8 :=
  match l with
  | [] => []
  | b :: t => if h : old ≠ [] ∧ old.isPrefixOf (b :: t) then new ++ (if all then replace old new all ((b :: t).drop old.length) else (b :: t).drop old.length) else b :: replace old new all t
termination_by l.length
decreasing_by all_goals (first | (have := List.length_pos_iff.2 h.1; simp; omega) | simp)
/-- the lines written for one line; `quiet` is -n -/
def written (quiet yes : Bool) (c : Command) (l : List UInt8) : List (List UInt8) :=
  match yes, c with
  | true, .delete => []
  | true, .print => if quiet then [l] else [l, l]
  | true, .change old new all => if quiet then [] else [replace old new all l]
  | false, _ => if quiet then [] else [l]
/-- the whole output. A last line without newline is written without one -/
def edited (quiet : Bool) (w : Which) (c : Command) (n k : Nat) (inp : List UInt8) : List UInt8 :=
  let parts := ((lines inp).zipIdx k).map fun p => written quiet (w.is p.2 n) c p.1
  let out := parts.flatten.flatMap (· ++ [10])
  if inp.getLast? ≠ some 10 ∧ parts.getLast? ≠ some [] then out.dropLast else out
/-- 110 is `n` -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [110] [] [] args with
  | none => (1, [])
  | some (_, []) => (1, [])
  | some (l, [s]) => match script? s with | some (w, c) => (0, edited (has 110 l) w c (lines inp).length 1 inp) | none => (1, [])
  | some _ => (2, [])
theorem digit_eq (b : UInt8) : digit b.toUInt64 = if digit? b then 1 else 0 := allBytes (P := fun b => digit b.toUInt64 = if digit? b then 1 else 0) (by decide) b
/-- a loop that stops at the first byte that is not `p` -/
theorem while_eq (f : Nat → List UInt8 → UInt64 → UInt64) (p : UInt8 → Bool) (z : ∀ x i, f 0 x i = i) (stop : ∀ n x i, rd x i = 0 → f (n + 1) x i = i)
    (step : ∀ n x i (b : UInt8), b ≠ 0 → rd x i = b.toUInt64 → f (n + 1) x i = if p b then f n x (i + 1) else i) (l : List UInt8) : ∀ (n : Nat) (x : List UInt8) (i j : UInt64), Seg x i j l → 0 ∉ l → rd x j = 0 → l.length ≤ n →
    Seg x i (f n x i) (l.takeWhile p) ∧ Seg x (f n x i) j (l.dropWhile p) := by
  induction l with
  | nil => intro n x i j h _ h0 _
           have : f n x i = i := by cases n with | zero => exact z _ _ | succ n => exact stop _ _ _ (by rw [h.nil_eq]; exact h0)
           rw [this]; exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
  | cons b l ih =>
    intro n x i j h hz h0 hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at hz
    rw [step n x i b (Ne.symm hz.1) g2, List.takeWhile_cons, List.dropWhile_cons]
    cases p b with
    | false => exact ⟨Seg.none h.1 (by have := h.le; omega), h⟩
    | true =>
      obtain ⟨k1, k2⟩ := ih n x _ j g3 hz.2 h0 (by simpa using hn)
      exact ⟨Seg.join (a := [b]) ⟨h.1, h.2.1.trans (by rw [g3.2.1]; simp), h.cons.2.2.2.symm, by have := g3.le; omega⟩ k1, k2⟩
theorem pastNum_eq {x i j l} (h : Seg x i j l) (hz : 0 ∉ l) (h0 : rd x j = 0) : Seg x i (pastNum (len' x) x i) (l.takeWhile digit?) ∧ Seg x (pastNum (len' x) x i) j (l.dropWhile digit?) :=
  while_eq pastNum digit? (fun _ _ => rfl) (fun n x i h => by rw [pastNum, h]; rfl) (fun n x i b _ h => by rw [pastNum, h, digit_eq]; cases digit? b <;> rfl) l _ x i j h hz h0 h.fuel
theorem slash_eq {x i j l} (h : Seg x i j l) (hz : 0 ∉ l) (h0 : rd x j = 0) : Seg x i (slash (len' x) x i) (l.takeWhile (· != 47)) ∧ Seg x (slash (len' x) x i) j (l.dropWhile (· != 47)) :=
  while_eq slash (· != 47) (fun _ _ => rfl) (fun n x i h => by rw [slash, h]; rfl) (fun n x i b hb h => by
    rw [slash, h]; have e : (b.toUInt64 == 47) = (b == 47) := by rw [Bool.eq_iff_iff]; simp [eqn]
    rw [e, show (b.toUInt64 == 0) = false by rw [Bool.eq_false_iff]; simpa [zero8] using hb]; cases hq : b == 47 <;> simp [bne, hq]) l _ x i j h hz h0 h.fuel
theorem value_eq (d : List UInt8) (hd : ∀ b ∈ d, digit? b) : ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e d → d.length ≤ n → a.toNat ≤ 1099511627776 →
    (value n x i e a).toNat = min (d.foldl (fun n d => n * 10 + (d.toNat - 48)) a.toNat) 1099511627776 := by
  induction d with
  | nil => intro n x i e a h _ ha; cases n <;> simp [value, h.nil] <;> omega
  | cons b d ih =>
    intro n x i e a h hn ha
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    have hb : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by have := hd b (by simp); simp only [digit?, Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at this; simpa using this
    have e1 : (a * 10 + (b.toUInt64 - 48)).toNat = a.toNat * 10 + (b.toNat - 48) := by
      rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hb.1)]; simp; omega
    rw [value, if_neg (by simp [g1])]; simp only [g2]
    have e2 : (if a * 10 + (b.toUInt64 - 48) < 1099511627776 then a * 10 + (b.toUInt64 - 48) else 1099511627776).toNat = min (a.toNat * 10 + (b.toNat - 48)) 1099511627776 := by
      split <;> rename_i q <;> rw [lt64, e1] at q <;> simp only [UInt64.reduceToNat] at q
      · rw [e1]; omega
      · simp only [UInt64.reduceToNat]; omega
    rw [ih (fun c hc => hd c (by simp [hc])) n x _ e _ g3 (by simpa using hn) (by rw [e2]; omega), e2, fold_min]; rfl
theorem value_number {x i e d} (h : Seg x i e d) (hd : ∀ b ∈ d, digit? b) (h0 : d ≠ []) : number d = some (value (len' x) x i e 0).toNat := by
  rw [value_eq d hd _ x i e 0 h h.fuel (by simp), number, if_pos ⟨h0, List.all_eq_true.2 hd⟩]; rfl
theorem bad_eq (b : UInt8) (h : b ≠ 0) : (inSet 8 0x5c2e5b2a5e24260a b.toUInt64 == 1) = special? b :=
  allBytes (P := fun b => b ≠ 0 → (inSet 8 0x5c2e5b2a5e24260a b.toUInt64 == 1) = special? b) (by decide) b h
theorem special_eq (l : List UInt8) (hz : 0 ∉ l) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64), Seg x i e l → l.length ≤ n → special n x i e = if l.any special? then 1 else 0 := by
  induction l with
  | nil => intro n x i e h _; cases n <;> simp [special, h.nil]
  | cons b l ih =>
    intro n x i e h hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    obtain ⟨g1, g2, g3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at hz
    rw [special, if_neg (by simp [g1]), g2, bad_eq b (Ne.symm hz.1), ih hz.2 n x _ e g3 (by simpa using hn), List.any_cons]
    cases special? b <;> simp
/-- what the program keeps of a command -/
def Means (x : List UInt8) (t : Script) : Option Command → Prop
  | none => t.cmd = 0
  | some .delete => t.cmd = 100
  | some .print => t.cmd = 112
  | some (.change old new all) => t.cmd = 115 ∧ old ≠ [] ∧ Seg x t.word t.mid old ∧ Seg x (t.mid + 1) t.tail new ∧ t.every = if all then 1 else 0
theorem command_eq {x i j l} (a b : UInt64) (ha : a ≠ 0) (h : Seg x i j l) (hz : 0 ∉ l) (h0 : rd x j = 0) : (command x a b i).first = a ∧ (command x a b i).last = b ∧ Means x (command x a b i) (command? l) := by
  refine ⟨rfl, rfl, ?_⟩
  have a1 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
  match l, h, hz with
  | [], h, _ => have : rd x i = 0 := by rw [h.nil_eq, h0]
                simp [Means, command?, command, this]
  | [c], h, hz =>
    obtain ⟨_, g2, g3, _⟩ := h.cons
    have g4 : rd x (i + 1) = 0 := by rw [g3.nil_eq, h0]
    by_cases c1 : c = 100
    · subst c1; simp [Means, command?, command, g2, g4, ha]
    · by_cases c2 : c = 112
      · subst c2; simp [Means, command?, command, g2, g4, ha]
      · have : command? [c] = none := by simp [command?]; split <;> simp_all
        simp [this, Means, command, g2, g4, eqn, c1, c2]
  | c :: d :: t, h, hz =>
    obtain ⟨_, g2, g3, _⟩ := h.cons
    obtain ⟨_, k2, k3, _⟩ := g3.cons
    rw [a1] at k3
    simp only [List.mem_cons, not_or] at hz
    have d0 : ¬ d = 0 := Ne.symm hz.2.1
    by_cases q : c = 115 ∧ d = 47
    · obtain ⟨rfl, rfl⟩ := q
      obtain ⟨s1, s2⟩ := slash_eq k3 hz.2.2 h0
      have sub : ∀ (p : UInt8 → Bool) (l : List UInt8), 0 ∉ l → 0 ∉ l.takeWhile p ∧ 0 ∉ l.dropWhile p := fun p l h => ⟨fun q => h ((List.takeWhile_prefix p).subset q), fun q => h ((List.dropWhile_suffix p).subset q)⟩
      obtain ⟨z1, z2⟩ := sub (· != 47) t hz.2.2
      have o0 := s1.empty_iff'
      simp only [command?, command, g2, k2]
      simp only [show (UInt8.toUInt64 115 == 100) = false from rfl, show (UInt8.toUInt64 115 == 112) = false from rfl, show (UInt8.toUInt64 115 != 115) = false from rfl, show (UInt8.toUInt64 47 != 47) = false from rfl, Bool.or_self, Bool.false_and, Bool.false_eq_true, if_false]
      generalize slash (len' x) x (i + 2) = q at *
      have head : ∀ (l : List UInt8) (c : UInt8) (t : List UInt8), l.dropWhile (· != 47) = c :: t → c = 47 := fun l c t h => by
        have := List.head?_dropWhile_not (· != 47) l; rw [h] at this; simpa using this
      cases hd : t.dropWhile (· != 47) with
      | nil => rw [hd] at s2; have : rd x q = 0 := by rw [s2.nil_eq, h0]
               simp [Means, this]
      | cons c1 u =>
        have := head _ _ _ hd; subst this
        rw [hd] at s2 z2; simp only [List.mem_cons, not_or] at z2
        obtain ⟨_, r2, r3, _⟩ := s2.cons
        obtain ⟨u1, u2⟩ := slash_eq r3 z2.2 h0
        obtain ⟨y1, y2⟩ := sub (· != 47) u z2.2
        generalize slash (len' x) x (q + 1) = r at *
        simp only []
        cases he : u.dropWhile (· != 47) with
        | nil => rw [he] at u2; have : rd x r = 0 := by rw [u2.nil_eq, h0]
                 simp [Means, this]
        | cons c2 g =>
          have := head _ _ _ he; subst this
          rw [he] at u2 y2; simp only [List.mem_cons, not_or] at y2
          obtain ⟨_, w2, w3, _⟩ := u2.cons
          have whole : Seg x (i + 2) r (t.takeWhile (· != 47) ++ 47 :: u.takeWhile (· != 47)) := s1.join (Seg.join (a := [47]) ⟨s2.1, s2.2.1.trans (by rw [r3.2.1]; simp), s2.cons.2.2.2.symm, by have := r3.le; omega⟩ u1)
          have sp := special_eq _ (by simp [z1, y1]) (len' x) x _ _ whole whole.fuel
          rw [List.any_append, List.any_cons, show special? 47 = false from rfl, Bool.false_or] at sp
          have gg : rd x (r + 1) = (g.getD 0 0).toUInt64 := by have := arg_rd g w3 h0 0 (by simp); simpa using this
          have g3' : (rd x (r + 1 + (if rd x (r + 1) == 103 then 1 else 0)) != 0) = !decide (g = [] ∨ g = [103]) := by
            rw [gg]
            match g, w3, y2 with
            | [], w3, _ => simp [w3.nil_eq, h0]
            | [c], w3, y2 =>
              simp only [List.mem_singleton] at y2
              obtain ⟨_, v2, v3, _⟩ := w3.cons
              by_cases c3 : c = 103
              · subst c3; simp [v3.nil_eq, h0]
              · simp [eqn, c3, v2, zero8, Ne.symm y2.2]
            | c :: d :: g, w3, y2 =>
              simp only [List.mem_cons, not_or] at y2
              obtain ⟨_, v2, v3, _⟩ := w3.cons
              by_cases c3 : c = 103
              · subst c3; simp [v3.cons.2.1, zero8, Ne.symm y2.2.2.1]
              · simp [eqn, c3, v2, zero8, Ne.symm y2.2.1]
          simp only [r2, w2, sp, g3', o0]
          generalize ((t.takeWhile (· != 47)).any special?) = A at *
          generalize ((u.takeWhile (· != 47)).any special?) = B at *
          by_cases k1 : t.takeWhile (· != 47) = []
          · simp [Means, k1, o0.2 k1]
          · have k1' : ¬ q = i + 2 := fun r => k1 (o0.1 r)
            cases A with
            | true => simp [Means]
            | false => cases B with
              | true => simp [Means]
              | false =>
                by_cases k5 : g = [] ∨ g = [103]
                · have e : (if t.takeWhile (· != 47) = [] ∨ false = true ∨ false = true ∨ ¬ (g = [] ∨ g = [103]) then none else some (Command.change (t.takeWhile (· != 47)) (u.takeWhile (· != 47)) (g = [103]))) = some (Command.change (t.takeWhile (· != 47)) (u.takeWhile (· != 47)) (g = [103])) :=
                    if_neg (fun r => r.elim k1 fun r => r.elim (by decide) fun r => r.elim (by decide) fun r => r k5)
                  rw [e]
                  refine ⟨by simp [k5, ha, k1', zero8], k1, s1, u1, ?_⟩
                  show (if rd x (r + 1) == 103 then 1 else 0 : UInt64) = _
                  rw [gg]; rcases k5 with rfl | rfl <;> rfl
                · simp [Means, k5]
    · have n1 : command? (c :: d :: t) = none := by
        unfold command?; split <;> simp_all
      rw [n1]
      have : (c.toUInt64 != 115 || d.toUInt64 != 47) = true := by simp [eqn]; by_cases c1 : c = 115 <;> simp_all
      simp [Means, command, g2, k2, zero8, d0, this]
/-- the lines that the program keeps are those of the script -/
def Lines (t : Script) : Which → Prop
  | .last => t.first = 2199023255552
  | .span a b => t.first.toNat = a ∧ a ≤ 1099511627776 ∧ (match b with | none => t.last = 2199023255552 | some b => t.last.toNat = b ∧ b ≤ 1099511627776)
theorem script_eq {x i j l} (h : Seg x i j l) (hz : 0 ∉ l) (h0 : rd x j = 0) :
    match script? l with | some (w, c) => Lines (script x i) w ∧ Means x (script x i) (some c) | none => (script x i).cmd = 0 := by
  have sub : ∀ (p : UInt8 → Bool) (l : List UInt8), 0 ∉ l → 0 ∉ l.takeWhile p ∧ 0 ∉ l.dropWhile p := fun p l h => ⟨fun q => h ((List.takeWhile_prefix p).subset q), fun q => h ((List.dropWhile_suffix p).subset q)⟩
  -- a command behind the numbers
  have put_ : ∀ (w : Which) (a b i : UInt64) (l : List UInt8), a ≠ 0 → Lines { first := a, last := b, cmd := 0, word := 0, mid := 0, tail := 0, every := 0 } w → Seg x i j l → 0 ∉ l →
      match (command? l).map (w, ·) with | some (w, c) => Lines (command x a b i) w ∧ Means x (command x a b i) (some c) | none => (command x a b i).cmd = 0 := by
    intro w a b i l ha hl h hz
    obtain ⟨c1, c2, c3⟩ := command_eq a b ha h hz h0
    cases hc : command? l with
    | none => rw [hc] at c3; exact c3
    | some c => rw [hc] at c3; refine ⟨?_, c3⟩; cases w with
      | last => exact hl
      | span a b => cases b <;> exact hl
  have zero : ∀ b i, (command x 0 b i).cmd = 0 := fun b i => by simp [command]
  have hd : ∀ {i l}, Seg x i j l → 0 ∉ l → rd x i = (l.getD 0 0).toUInt64 := fun {i l} h _ => by have := arg_rd l h h0 0 (by simp); simpa using this
  have h36 : ∀ {i l}, Seg x i j l → 0 ∉ l → (rd x i == 36) = decide (l.head? = some 36) := fun {i l} h hz => by
    rw [hd h hz, Bool.eq_iff_iff]; cases l <;> simp [eqn]
  rw [script, h36 h hz, script?]
  by_cases q : l.head? = some 36
  · rw [if_pos q, if_pos (by simpa using q)]
    cases l with
    | nil => simp at q
    | cons c l => simp only [List.mem_cons, not_or] at hz; exact put_ .last _ _ _ _ (by decide) rfl h.cons.2.2.1 hz.2
  · rw [if_neg q, if_neg (by simpa using q)]
    obtain ⟨p1, p2⟩ := pastNum_eq h hz h0
    obtain ⟨z1, z2⟩ := sub digit? l hz
    have dig : ∀ (l : List UInt8), ∀ b ∈ l.takeWhile digit?, digit? b := fun l b hb => List.all_eq_true.1 (List.all_takeWhile) b hb
    have nd : digit (rd x i) = 0 ↔ l.takeWhile digit? = [] := by
      rw [hd h hz]; cases l with
      | nil => simp [show digit 0 = 0 from rfl]
      | cons c l => simp only [List.getD_cons_zero, digit_eq, List.takeWhile_cons]; cases digit? c <;> simp
    by_cases n0 : l.takeWhile digit? = []
    · have dr : l.dropWhile digit? = l := by have := List.takeWhile_append_dropWhile (p := digit?) (l := l); rw [n0] at this; simpa using this
      rw [if_pos (by simpa using nd.2 n0), n0]
      exact put_ (.span 1 none) _ _ _ _ (by decide) ⟨rfl, by decide, rfl⟩ h hz
    · rw [if_neg (by simpa using mt nd.1 n0), value_number p1 (dig l) n0]
      have a1 := number_le (value_number p1 (dig l) n0)
      simp only
      generalize pastNum (len' x) x i = p at *
      generalize hA : value (len' x) x i p 0 = A at *
      generalize hr : l.dropWhile digit? = r at *
      by_cases A0 : A = 0
      · subst A0
        have : ∀ {i} {P : Prop} [Decidable P], (if P then command x 0 0 i else command x 0 0 i).cmd = 0 := fun {i P _} => by split <;> exact zero _ _
        simp only [UInt64.toNat_zero, if_true]
        repeat (first | exact zero _ _ | split)
      · have A1 : A.toNat ≠ 0 := fun r => A0 (UInt64.toNat_inj.1 (by simpa using r))
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero A1
        rw [hn] at a1 ⊢
        rw [if_neg (Nat.succ_ne_zero n)]
        have alone : ∀ l, Seg x p j l → 0 ∉ l → match (command? l).map ((.span n.succ (some n.succ) : Which), ·) with | some (w, c) => Lines (command x A A p) w ∧ Means x (command x A A p) (some c) | none => (command x A A p).cmd = 0 :=
          fun l hl hz => put_ (.span n.succ (some n.succ)) A A p l A0 ⟨hn, a1, hn, a1⟩ hl hz
        cases r with
        | nil => rw [if_pos (by rw [p2.nil_eq, h0]; decide)]; exact alone _ p2 z2
        | cons c r =>
          obtain ⟨_, c2, c3, _⟩ := p2.cons
          have z3 := z2; simp only [List.mem_cons, not_or] at z3
          by_cases k : c = 44
          · subst k
            rw [if_neg (by rw [c2]; decide), h36 c3 z3.2]
            simp only [behind]
            by_cases t0 : r.head? = some 36
            · rw [if_pos t0, if_pos (by simpa using t0)]
              cases r with
              | nil => simp at t0
              | cons d r => simp only [List.mem_cons, not_or] at z3; exact put_ (.span n.succ none) A _ _ _ A0 ⟨hn, a1, rfl⟩ (by have := c3.cons.2.2.1; rwa [UInt64.add_assoc] at this) z3.2.2
            · rw [if_neg t0, if_neg (by simpa using t0)]
              obtain ⟨v1, v2⟩ := pastNum_eq c3 z3.2 h0
              have ve := v1.empty_iff'
              by_cases m0 : r.takeWhile digit? = []
              · rw [if_pos (by simpa using ve.2 m0), m0]; exact zero _ _
              · rw [if_neg (by simpa using mt ve.1 m0), value_number v1 (dig r) m0]
                exact put_ (.span n.succ (some _)) A _ _ _ A0 ⟨hn, a1, rfl, number_le (value_number v1 (dig r) m0)⟩ v2 (sub digit? r z3.2).2
          · rw [if_pos (by rw [c2]; simp [eqn, k])]
            have : behind n.succ (c :: r) = (command? (c :: r)).map (.span n.succ (some n.succ), ·) := by unfold behind; split <;> simp_all
            rw [this]; exact alone _ p2 z2
theorem wordAt_eq (w : List UInt8) : ∀ (n : Nat) (x : List UInt8) (p q k e : UInt64) (l : List UInt8), Seg x p q w → Seg x k e l → w.length ≤ n → wordAt n x p q k e = if w.isPrefixOf l then 1 else 0 := by
  induction w with
  | nil => intro n x p q k e l h _ _; cases n <;> simp [wordAt, h.nil]
  | cons c w ih =>
    intro n x p q k e l h h' hn
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.succ_pos _) hn))
    rw [wordAt, if_pos h1]
    cases l with
    | nil => simp [h'.nil]
    | cons b l =>
      obtain ⟨g1, g2, g3, _⟩ := h'.cons
      rw [h2, g2, ih n x _ q _ e l h3 g3 (by simpa using hn)]
      by_cases hc : c = b <;> simp [g1, u8c, hc]
theorem replaced_eq (old new : List UInt8) (all : Bool) (ho : old ≠ []) {x p q r s} (h1 : Seg x p q old) (h2 : Seg x r s new) (n : Nat) : ∀ (i e : UInt64) (l o : List UInt8), Seg x i e l → l.length ≤ n →
    replaced n x p q r s (if all then 1 else 0) i e o = o ++ replace old new all l := by
  induction n with
  | zero => intro i e l o _ hn; have : l = [] := List.eq_nil_of_length_eq_zero (by omega); subst this; simp [replaced, replace]
  | succ n ih =>
    intro i e l o h hn
    cases l with
    | nil => rw [replaced, if_pos (by simp [h.nil]), replace]; simp
    | cons b t =>
      obtain ⟨g1, g2, g3, _⟩ := h.cons
      have op := List.length_pos_iff.2 ho
      rw [replaced, if_neg (by simp [g1]), wordAt_eq old _ x p q i e _ h1 h h1.fuel, replace]
      by_cases k : old.isPrefixOf (b :: t)
      · have kl : (q - p).toNat ≤ (b :: t).length := by rw [h1.size]; exact (List.isPrefixOf_iff_prefix.1 k).length_le
        have sk := h.skip (q - p) kl
        rw [h1.size] at sk
        rw [dif_pos ⟨ho, k⟩]
        simp only [k, if_true, beq_self_eq_true, copy_all h2, copy_all sk]
        cases all with
        | true => simp only [if_true, beq_self_eq_true] at ih ⊢; rw [ih _ e _ _ sk (by simp at hn ⊢; omega)]; simp
        | false => simp
      · rw [dif_neg (fun r => k r.2)]
        simp only [k, if_false, Bool.false_eq_true, show ((0 : UInt64) == 1) = false from rfl, g2]
        rw [ih _ e _ _ g3 (by simpa using hn)]; simp [put]
/-- the output for one line; `more`: it ends with a newline -/
def block1 (more : Bool) (l : List (List UInt8)) : List UInt8 := if more then l.flatMap (· ++ [10]) else (l.flatMap (· ++ [10])).dropLast
theorem edited_nil (quiet w c n k) : edited quiet w c n k [] = [] := by simp [edited, lines_nil]
/-- `edited` line by line -/
theorem edited_cons (quiet w c n k a b l) (hl : lines l = a :: lines b) (h10 : 10 ∉ a) (hc : (l = a ∧ b = []) ∨ l = a ++ 10 :: b) (l0 : l ≠ []) :
    edited quiet w c n k l = block1 (decide (l ≠ a)) (written quiet (w.is k n) c a) ++ edited quiet w c n (k + 1) b := by
  unfold edited
  rw [hl]; simp only [List.zipIdx_cons, List.map_cons, List.flatten_cons, List.flatMap_append]
  generalize written quiet (w.is k n) c a = pr
  by_cases hb : b = []
  · subst hb
    simp only [lines_nil, List.zipIdx_nil, List.map_nil, List.flatten_nil, List.flatMap_nil, List.append_nil, List.getLast?_singleton, Option.some.injEq, List.getLast?_nil, List.dropLast_nil, ite_self]
    rcases hc with ⟨rfl, _⟩ | hc
    · have : l.getLast? ≠ some 10 := fun q => h10 (List.mem_of_getLast? q)
      simp only [this, block1, ne_eq, not_true_eq_false, decide_false, not_false_eq_true, true_and, Bool.false_eq_true, if_false]
      by_cases p0 : pr = []
      · simp [p0]
      · rw [if_pos (by simpa using p0)]
    · have : l ≠ a := fun q => by rw [q] at hc; have := congrArg List.length hc; simp at this
      rw [hc]; simp [block1]
  · have hc : l = a ++ 10 :: b := by exact hc.elim (fun r => absurd r.2 hb) id
    have la : l ≠ a := fun q => by rw [q] at hc; have := congrArg List.length hc; simp at this
    have e1 : l.getLast? = b.getLast? := by rw [hc, List.getLast?_append, List.getLast?_cons]; cases hq : b.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hq) hb
      | some v => simp
    have pn : ((lines b).zipIdx (k + 1)).map (fun p => written quiet (w.is p.2 n) c p.1) ≠ [] := by simp [lines_ne hb]
    rw [e1]
    generalize ((lines b).zipIdx (k + 1)).map (fun p => written quiet (w.is p.2 n) c p.1) = parts at *
    have e2 : (pr :: parts).getLast? = parts.getLast? := by rw [List.getLast?_cons]; cases hq : parts.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hq) pn
      | some v => simp
    rw [e2]
    simp only [block1, ne_eq, la, not_false_eq_true, decide_true, if_true]
    split
    · rename_i q
      have : parts.flatten.flatMap (· ++ [10]) ≠ [] := by
        intro r
        obtain ⟨v, hv⟩ : ∃ v, parts.getLast? = some v := by cases hq : parts.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 hq) pn
          | some v => exact ⟨v, rfl⟩
        have v0 : v ≠ [] := fun r => q.2 (by rw [hv, r])
        have := List.mem_of_getLast? hv
        cases v with
        | nil => exact v0 rfl
        | cons u v => have := List.flatMap_eq_nil_iff.1 r u (List.mem_flatten.2 ⟨_, this, by simp⟩); simp at this
      rw [List.dropLast_append_of_ne_nil this]
    · rfl
theorem chosen_eq {t w} (hl : Lines t w) (k j e : UInt64) (n : Nat) (hk : k.toNat < 2 ^ 33) (hn : (j == e || j + 1 == e) = decide (k.toNat = n)) : (chosen t k j e == 1) = w.is k.toNat n := by
  cases w with
  | last => have hl : t.first = 2199023255552 := hl
            rw [chosen, if_pos (by simp [hl]), hn, Which.is]; by_cases q : k.toNat = n <;> simp [q]
  | span a b =>
    obtain ⟨h1, h2, h3⟩ := hl
    have : (t.first == 2199023255552) = false := by simp; intro q; rw [q] at h1; simp at h1; omega
    have e1 : (k = t.first) = (k.toNat = a) := by rw [← UInt64.toNat_inj, h1]
    have e2 : (t.first < k) = (a < k.toNat) := by rw [lt64, h1]
    rw [chosen, this]
    simp only [Bool.false_eq_true, if_false, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, e1, e2, UInt64.le_iff_toNat_le]
    cases b with
    | none => have h3 : t.last = 2199023255552 := h3
              rw [h3, Which.is]; simp only [UInt64.reduceToNat]
              by_cases p : k.toNat = a ∨ a < k.toNat
              · rw [if_pos (by omega)]; simp [p]
              · rw [if_neg (by omega)]; simp only [p, decide_false]; rfl
    | some b => rw [h3.1, Which.is]; by_cases p : k.toNat = a ∨ a < k.toNat ∧ k.toNat ≤ b
                · rw [if_pos p]; simp only [p, decide_true]; rfl
                · rw [if_neg p]; simp only [p, decide_false]; rfl
theorem go_eq (quiet : Bool) {t : Script} {w : Which} {c : Command} (hl : Lines t w) {x : List UInt8} (hm : Means x t (some c)) (n0 : Nat) (e : UInt64) (l : List UInt8) :
    ∀ (n : Nat) (k i : UInt64) (o : List UInt8), Seg x i e l → l.length ≤ n → (l ≠ [] → k.toNat + (lines l).length = n0 + 1) → k.toNat + l.length < 2 ^ 33 → go n x t (if quiet then 1 else 0) k i e o = o ++ edited quiet w c n0 k.toNat l := by
  induction l using byLines with
  | nil => intro n k i o h _ _ _; cases n <;> simp [go, h.nil, edited_nil]
  | more l l0 ih =>
    intro n k i o h hn hk hb
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_of_lt_of_le (List.length_pos_iff.2 l0) hn))
    obtain ⟨a, b, h1, h2, h3, h4, h5, h6⟩ := line_step h l0
    have k1 := num_succ k (by omega)
    have hk := hk l0; rw [h1, List.length_cons] at hk
    have next := fun o => ih b h3 n (k + 1) _ o h5 (by omega) (fun _ => by rw [k1]; omega) (by rw [k1]; omega)
    rw [edited_cons quiet w c n0 k.toNat a b l h1 h2 h6 l0, go, if_neg (by simp [h.pos l0])]
    have le4 := h4.le; have le := h.le
    -- does the line end with a newline, is it the last
    have je : (lineEnd (len' x) x i e < e) = (l ≠ a) := by
      rw [lt64]; rcases h6 with ⟨r, _⟩ | r
      · subst r; simp; omega
      · have : l.length = a.length + 1 + b.length := by rw [r]; simp; omega
        have la : l ≠ a := fun q => by rw [q] at this; omega
        simp only [ne_eq, la, not_false_eq_true, eq_iff_iff, iff_true]; omega
    have last : (lineEnd (len' x) x i e == e || lineEnd (len' x) x i e + 1 == e) = decide (k.toNat = n0) := by
      have p1 : (lineEnd (len' x) x i e + 1).toNat = (lineEnd (len' x) x i e).toNat + 1 := num_succ _ (by omega)
      have bl : (lines b).length = 0 ↔ b = [] := ⟨fun q => Decidable.byContradiction fun r => lines_ne r (List.eq_nil_of_length_eq_zero q), fun q => by rw [q]; rfl⟩
      have bl' : b.length = 0 ↔ b = [] := List.length_eq_zero_iff
      rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, p1]
      rcases h6 with ⟨r, r'⟩ | r
      · subst r; have := bl.2 r'; omega
      · have : l.length = a.length + 1 + b.length := by rw [r]; simp; omega
        constructor
        · intro q; have := bl.2 (bl'.1 (by omega)); omega
        · intro q; have := bl'.2 (bl.1 (by omega)); omega
    have ch := chosen_eq hl k _ e n0 (by omega) last
    have y : (if quiet then 1 else 0 : UInt64) = 0 ↔ quiet = false := by cases quiet <;> simp
    simp only [ch, next, close, je, copy_all h4, k1]
    cases hw : w.is k.toNat n0 with
    | false =>
      by_cases q : l = a <;> cases quiet <;> simp [written, block1, q, put]
    | true =>
      cases c with
      | delete => have hm : t.cmd = 100 := hm
                  simp only [hm]; by_cases q : l = a <;> cases quiet <;> simp [written, block1, q]
      | print => have hm : t.cmd = 112 := hm
                 simp only [hm]; by_cases q : l = a <;> cases quiet <;> simp [written, block1, q, put, show ∀ a : List UInt8, (10 :: (a ++ [10])).dropLast = 10 :: a from fun a => by rw [← List.cons_append, List.dropLast_concat]]
      | change old new all =>
        obtain ⟨m1, m2, m3, m4, m5⟩ := hm
        simp only [m1, m5, replaced_eq old new all m2 m3 m4 (len' x) i _ a _ h4 h4.fuel]
        by_cases q : l = a <;> cases quiet <;> simp [written, block1, q, put]
theorem sed_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x6e) (w := 0) (F := [110]) (W := []) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hi := stdin_at hf h
  generalize block args fs inp = x at *
  have h0 := op 0
  rw [m, spec]
  simp only [show UInt8.toUInt64 0 = 0 from rfl] at h0
  match ho : options [110] [] [] args with
  | none => rw [ho] at h0; have h0 : (optOf x 0x6e 0 0).ops = 0 := h0; rw [if_pos (by simp [h0])]; rfl
  | some (l, []) => rw [ho] at h0; rw [if_pos (by simp [(ops_end h0.2.1).2 rfl])]; rfl
  | some (l, s :: s' :: ws) =>
    rw [ho] at h0; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 s (by simp))
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_pos (by simp; rw [ops_end g3]; simp)]; rfl
  | some (l, [s]) =>
    rw [ho] at h0 op; obtain ⟨k0, k1, k2, _⟩ := h0
    obtain ⟨g1, g2, g3, g4⟩ := arg_step k1 (k2 s (by simp))
    have f1 : (if (optOf x 0x6e 0 110).val == 0 then 0 else 1 : UInt64) = if has 110 l then 1 else 0 := (op 110).flag
    have sc := script_eq g1 (k2 s (by simp)) g2
    rw [if_neg (by simp [k0]; rw [ops_end k1]; simp), if_neg (by simp [g3.nil_eq])]
    simp only
    cases hs : script? s with
    | none => rw [hs] at sc; rw [if_pos (by simpa using sc)]; rfl
    | some r =>
      obtain ⟨w, c⟩ := r
      rw [hs] at sc; obtain ⟨s1, s2⟩ := sc
      have cn : ¬ (script x (optOf x 0x6e 0 0).ops).cmd = 0 := by cases c with
        | delete => have s2 : _ = (100 : UInt64) := s2; rw [s2]; decide
        | print => have s2 : _ = (112 : UInt64) := s2; rw [s2]; decide
        | change => rw [s2.1]; decide
      have := lines_le inp; have := hi.le
      rw [if_neg (by simpa using cn), f1, go_eq (has 110 l) s1 s2 (lines inp).length (len x) inp (len' x) 1 _ _ hi hi.fuel (fun _ => by simp; omega) (by simp; omega)]; rfl
