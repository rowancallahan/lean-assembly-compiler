-- uses: PatchSpec Steps
/-! ## What diff writes, patch reads -/
/-- a line as `cuts` makes it -/
def Good (l : Line) : Prop := l ≠ [] ∧ (10 ∉ l ∨ ∃ u, l = u ++ [10] ∧ 10 ∉ u)
theorem cuts_good (l : List UInt8) : ∀ c ∈ cuts l, Good c := by
  induction l using byLines with
  | nil => intro c h; cases h
  | more l hl ih =>
    rcases lineCases l with h | ⟨a, b, rfl, h⟩
    · rw [cuts_last l h hl]; intro c hc; simp at hc; subst hc; exact ⟨hl, .inl h⟩
    · rw [cuts_line a b h]; intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · exact ⟨by simp, .inr ⟨a, rfl, h⟩⟩
      · exact ih b (by simp; omega) c hc
/-- a line that is followed by another one ends with its newline -/
theorem cuts_inner (l : List UInt8) : ∀ a c d b, cuts l = a ++ c :: d :: b → c.getLast? = some 10 := by
  induction l using byLines with
  | nil => intro a c d b h; simp [cuts] at h
  | more l hl ih =>
    intro a c d b h
    rcases lineCases l with h1 | ⟨a', b', rfl, h1⟩
    · rw [cuts_last l h1 hl] at h; have := congrArg List.length h; simp at this; omega
    · rw [cuts_line a' b' h1] at h
      cases a with
      | nil => simp at h; rw [← h.1]; simp
      | cons e a => simp at h; exact ih b' (by simp; omega) a c d b h.2
/-- after `o` the lines `L` can come, one after the other -/
def Fits' (o : List UInt8) (L : List Line) : Prop := ∀ a b, L = a ++ b → b ≠ [] → ¬ Open (o ++ a.flatten)
theorem fits_cuts (g : List UInt8) : Fits' [] (cuts g) := by
  intro a b h hb hO
  obtain ⟨d, b, rfl⟩ := List.exists_cons_of_ne_nil hb
  by_cases ha : a = []
  · subst ha; exact hO.1 rfl
  · obtain ⟨a', c, rfl⟩ : ∃ a' c, a = a' ++ [c] := ⟨_, _, (List.dropLast_concat_getLast ha).symm⟩
    have h1 := cuts_inner g a' c d b (by rw [h]; simp)
    have h2 := cuts_some g c (by rw [h]; simp)
    apply hO.2
    obtain ⟨w, z, rfl⟩ : ∃ w z, c = w ++ [z] := ⟨_, _, (List.dropLast_concat_getLast h2).symm⟩
    simp at h1; subst h1
    have : ([] : List UInt8) ++ (a' ++ [w ++ [10]]).flatten = (a'.flatten ++ w) ++ [10] := by simp
    rw [this, List.getLast?_concat]
theorem Fits'.app {o a b} (h : Fits' o (a ++ b)) : Fits' (o ++ a.flatten) b := by
  intro c d h1 h2; have := h (a ++ c) d (by rw [h1]; simp) h2; simpa using this
theorem Fits'.head {o l L} (h : Fits' o (l :: L)) : ¬ Open o := by have := h [] (l :: L) rfl (by simp); simpa using this
/-! ### The lines of the output -/
def pl (t : List UInt8) : List Line := joined (cuts t)
/-- no line `\` -/
def Clean (t : List UInt8) : Prop := t.head? ≠ some 92
theorem cuts_first {t m L} (h : cuts t = m :: L) : m.head? = t.head? := by
  cases t with
  | nil => cases h
  | cons c t => rw [cuts] at h; split at h
                · next q => simp at h; rw [← h.1, q]; rfl
                · split at h <;> simp at h <;> rw [← h.1] <;> rfl
theorem pl_line {h t : List UInt8} (h1 : 10 ∉ h) (ht : Clean t) : pl (h ++ 10 :: t) = (h ++ [10]) :: pl t := by
  rw [pl, cuts_line h t h1, pl]
  cases hc : cuts t with
  | nil => rfl
  | cons m L => rw [joined, if_neg (by rw [cuts_first hc]; exact ht)]
theorem noNewline_is : noNewline = 10 :: ([92] ++ text " No newline at end of file" ++ [10]) := by decide
theorem pl_shown {fr l t : List UInt8} (h1 : 10 ∉ fr) (hl : Good l) (ht : Clean t) : pl (shown fr l ++ t) = (fr ++ l) :: pl t := by
  rcases hl.2 with h | ⟨u, rfl, h⟩
  · have ll : l.getLast? ≠ some 10 := fun q => h (List.mem_of_getLast? q)
    rw [shown, if_neg ll, noNewline_is, pl, show fr ++ l ++ 10 :: ([92] ++ text " No newline at end of file" ++ [10]) ++ t = (fr ++ l) ++ 10 :: (([92] ++ text " No newline at end of file") ++ 10 :: t) by simp,
      cuts_line _ _ (by simp [h1, h]), cuts_line _ _ (by decide), joined, if_pos (by rfl)]
    simp [pl]
  · rw [shown, if_pos (by simp), show fr ++ (u ++ [10]) ++ [] ++ t = (fr ++ u) ++ 10 :: t by simp, pl_line (by simp [h1, h]) ht]; simp
theorem shown_head {fr l : List UInt8} (c : UInt8) (r) (h : fr = c :: r) (t) : (shown fr l ++ t).head? = some c := by rw [shown, h]; rfl
theorem pl_block {fr : List UInt8} (c : UInt8) (r) (h : fr = c :: r) (hc : c ≠ 92) (h1 : 10 ∉ fr) (d : List Line) {t} (hd : ∀ l ∈ d, Good l) (ht : Clean t) :
    pl (d.flatMap (shown fr) ++ t) = d.map (fr ++ ·) ++ pl t ∧ Clean (d.flatMap (shown fr) ++ t) := by
  induction d with
  | nil => exact ⟨rfl, ht⟩
  | cons l d ih =>
    have := ih fun l hl => hd l (List.mem_cons_of_mem _ hl)
    rw [List.flatMap_cons, List.append_assoc]
    refine ⟨by rw [pl_shown h1 (hd l List.mem_cons_self) this.2, this.1]; rfl, ?_⟩
    rw [Clean, shown_head c r h]; simpa using hc
/-! ### Going through a piece -/
theorem step_gone {u : Bool} {l' l : Line} (hs : signed u false l' = some (45, l)) (l0 : l ≠ []) (T F : List Line) (i g c : Nat) (S : Bool) (o : List UInt8) : applied u false false (l' :: T) (l :: F) i (g + 1) c S o = applied u false false T F (i + 1) g c S o := by
  rw [applied, if_neg (by simp), if_neg (by simp), hs]
  show (if l = [] then _ else if (45 : UInt8) = 43 then _ else if g + 1 = 0 ∨ (45 : UInt8) = 32 ∧ c = 0 ∨ (!u) = true ∧ false = true ∧ c ≠ 0 then _ else if (l :: F).head?.map (asRead false) ≠ some (asRead false l) ∨ (45 : UInt8) = 32 ∧ Open o then _ else _ : UInt8 × List UInt8) = _
  rw [if_neg l0, if_neg (by decide), if_neg (by simp), if_neg (by simp)]; rfl
theorem step_come {u : Bool} {l' l : Line} (hs : signed u false l' = some (43, l)) (l0 : l ≠ []) (T F : List Line) (i g c : Nat) (o : List UInt8) (hg : u = true ∨ g = 0) (ho : ¬ Open o) : applied u false false (l' :: T) F i g (c + 1) false o = applied u false false T F i g c false (o ++ l) := by
  rw [applied, if_neg (by simp), if_neg (by simp), hs]
  show (if l = [] then _ else if (43 : UInt8) = 43 then if c + 1 = 0 ∨ (!u) = true ∧ (!false) = true ∧ g ≠ 0 then _ else if Open o then _ else _ else _ : UInt8 × List UInt8) = _
  rw [if_neg l0, if_pos rfl, if_neg (by rcases hg with h | h <;> simp [h]), if_neg ho]; rfl
theorem step_keep (l : Line) (l0 : l ≠ []) (T F : List Line) (i g c : Nat) (o : List UInt8) (ho : ¬ Open o) : applied true false false ((32 :: l) :: T) (l :: F) i (g + 1) (c + 1) false o = applied true false false T F (i + 1) g c false (o ++ l) := by
  rw [applied, if_neg (by simp), if_neg (by simp), show signed true false (32 :: l) = some (32, l) from rfl]
  show (if l = [] then _ else if (32 : UInt8) = 43 then _ else if g + 1 = 0 ∨ (32 : UInt8) = 32 ∧ c + 1 = 0 ∨ (!true) = true ∧ false = true ∧ c + 1 ≠ 0 then _ else if (l :: F).head?.map (asRead false) ≠ some (asRead false l) ∨ (32 : UInt8) = 32 ∧ Open o then _ else _ : UInt8 × List UInt8) = _
  rw [if_neg l0, if_neg (by decide), if_neg (by simp), if_neg (by simpa using ho)]; rfl
theorem go_gone (u : Bool) (fr : List UInt8) (hs : ∀ l, signed u false (fr ++ l) = some (45, l)) (d : List Line) : (∀ l ∈ d, Good l) → ∀ (T F : List Line) (i g c : Nat) (S : Bool) (o : List UInt8),
    applied u false false (d.map (fr ++ ·) ++ T) (d ++ F) i (g + d.length) c S o = applied u false false T F (i + d.length) g c S o := by
  induction d with
  | nil => intro _ T F i g c S o; rfl
  | cons l d ih =>
    intro G T F i g c S o
    rw [List.map_cons, List.cons_append, List.cons_append, List.length_cons, ← Nat.add_assoc, step_gone (hs l) (G l List.mem_cons_self).1, ih (fun l h => G l (List.mem_cons_of_mem _ h)), show i + 1 + d.length = i + (d.length + 1) by omega]
theorem go_come (u : Bool) (fr : List UInt8) (hs : ∀ l, signed u false (fr ++ l) = some (43, l)) (a : List Line) : (∀ l ∈ a, Good l) → ∀ (T F N : List Line) (i g c : Nat) (o : List UInt8), (u = true ∨ g = 0) → Fits' o (a ++ N) →
    applied u false false (a.map (fr ++ ·) ++ T) F i g (c + a.length) false o = applied u false false T F i g c false (o ++ a.flatten) := by
  induction a with
  | nil => intro _ T F N i g c o _ _; simp
  | cons l a ih =>
    intro G T F N i g c o hg hf
    rw [List.map_cons, List.cons_append, List.length_cons, ← Nat.add_assoc, step_come (hs l) (G l List.mem_cons_self).1 _ _ _ _ _ _ hg hf.head, ih (fun l h => G l (List.mem_cons_of_mem _ h)) T F N i g c (o ++ l) hg (by have := Fits'.app (a := [l]) hf; simpa using this)]
    simp
/-- without -b the two lines of a step that stays are one line -/
theorem level_app (p r : List Step) : Level id (p ++ r) ↔ Level id p ∧ Level id r := by
  induction p with
  | nil => simp [Level]
  | cons c p ih => cases c <;> simp [Level, ih, and_assoc]
/-- a step as patch sees it -/
def stepLines : Step → List Line
  | .keep l _ => [32 :: l]
  | .swap d a => d.map ([45] ++ ·) ++ a.map ([43] ++ ·)
theorem go_piece (p : List Step) : Level id p → (∀ l ∈ old p, Good l) → (∀ l ∈ new p, Good l) → ∀ (T F N : List Line) (i : Nat) (o : List UInt8), Fits' o (new p ++ N) →
    applied true false false (p.flatMap stepLines ++ T) (old p ++ F) i (old p).length (new p).length false o = applied true false false T F (i + (old p).length) 0 0 false (o ++ (new p).flatten) := by
  induction p with
  | nil => intro _ _ _ T F N i o _; simp [old, new]
  | cons c p ih =>
    intro hl ho hn T F N i o hf
    cases c with
    | keep l m =>
      have lm : l = m := hl.1
      subst lm
      replace hl : Level id p := hl.2
      rw [List.flatMap_cons, stepLines]
      simp only [old, new, List.cons_append, List.nil_append, List.length_cons, List.mem_cons] at ho hn hf ⊢
      rw [step_keep _ (ho l (.inl rfl)).1 _ _ _ _ _ _ hf.head, ih hl (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h)) T F N (i + 1) (o ++ l) (by have := Fits'.app (a := [l]) hf; simpa using this)]
      simp [Nat.add_comm, Nat.add_left_comm]
    | swap d a =>
      replace hl : Level id p := hl
      rw [List.flatMap_cons, stepLines]
      simp only [old, new, List.append_assoc, List.length_append, List.mem_append] at ho hn hf ⊢
      rw [Nat.add_comm d.length, Nat.add_comm a.length, go_gone true [45] (fun _ => rfl) d (fun l h => ho l (.inl h)), go_come true [43] (fun _ => rfl) a (fun l h => hn l (.inl h)) _ _ (new p ++ N) _ _ _ _ (.inl rfl) hf, ih hl (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h)) T F N _ _ hf.app, show i + d.length + (old p).length = i + ((old p).length + d.length) by omega]
      simp
theorem pl_piece (p : List Step) {t} (ho : ∀ l ∈ old p, Good l) (hn : ∀ l ∈ new p, Good l) (ht : Clean t) : pl (p.flatMap Step.written ++ t) = p.flatMap stepLines ++ pl t ∧ Clean (p.flatMap Step.written ++ t) := by
  induction p with
  | nil => exact ⟨rfl, ht⟩
  | cons c p ih =>
    rw [List.flatMap_cons, List.append_assoc, List.flatMap_cons]
    cases c with
    | keep l m =>
      simp only [old, new, List.mem_cons] at ho hn
      have := ih (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h))
      rw [Step.written]
      exact ⟨by rw [pl_shown (by decide) (ho l (.inl rfl)) this.2, this.1]; rfl, by rw [Clean, shown_head 32 [] rfl]; decide⟩
    | swap d a =>
      simp only [old, new, List.mem_append] at ho hn
      have := ih (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h))
      have ha := pl_block 43 [] rfl (by decide) (by decide) a (fun l h => hn l (.inl h)) this.2
      have hd := pl_block 45 [] rfl (by decide) (by decide) d (fun l h => ho l (.inl h)) ha.2
      rw [Step.written, List.append_assoc, stepLines]
      exact ⟨by rw [hd.1, ha.1, this.1]; simp, hd.2⟩
/-! ### Numbers -/
theorem digits_all (k : Nat) : (digits k).all digit? = true ∧ digits k ≠ [] ∧ ∀ n, (digits k).foldl (fun n d => n * 10 + (d.toNat - 48)) n = n * 10 ^ (digits k).length + k := by
  have one : ∀ k, k < 10 → digit? (48 + k).toUInt8 = true ∧ (48 + k).toUInt8.toNat - 48 = k := by decide
  induction k using digits.induct with
  | case1 k h => rw [digits, if_pos h]; exact ⟨by rw [List.all_cons, (one k h).1]; rfl, by simp, fun n => by rw [List.foldl_cons, List.foldl_nil, (one k h).2]; rfl⟩
  | case2 k h ih =>
    rw [digits, if_neg h]
    refine ⟨by rw [List.all_append, ih.1, List.all_cons, (one (k % 10) (by omega)).1]; rfl, by simp, fun n => ?_⟩
    rw [List.foldl_append, ih.2.2, List.length_append, List.foldl_cons, List.foldl_nil, (one (k % 10) (by omega)).2, List.length_singleton, Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]; omega
theorem read_one {k : Nat} {r : List UInt8} (hk : k ≤ 1099511627776) (hr : ∀ c, r.head? = some c → digit? c = false) : oneNumber (digits k ++ r) = some (k, r) := by
  obtain ⟨h1, h2, h3⟩ := digits_all k
  have h1' := List.all_eq_true.1 h1
  have tw : (digits k ++ r).takeWhile digit? = digits k ∧ (digits k ++ r).dropWhile digit? = r := by
    have : r.takeWhile digit? = [] ∧ r.dropWhile digit? = r := by
      cases r with
      | nil => exact ⟨rfl, rfl⟩
      | cons c r => have := hr c rfl; exact ⟨by rw [List.takeWhile_cons_of_neg (by simp [this])], by rw [List.dropWhile_cons_of_neg (by simp [this])]⟩
    rw [List.takeWhile_append_of_pos h1', List.dropWhile_append_of_pos h1', this.1, this.2]; simp
  rw [oneNumber, tw.1, tw.2, number, if_pos ⟨h2, h1⟩, h3]; simp; omega
/-- the second number of a range, if there is one -/
def second : Option Nat → List UInt8
  | none => []
  | some c => [44] ++ digits c
theorem read_range {a : Nat} {b : Option Nat} {r : List UInt8} (ha : a ≤ 1099511627776) (hb : ∀ c, b = some c → c ≤ 1099511627776) (hr : ∀ c, r.head? = some c → digit? c = false ∧ c ≠ 44) :
    oneOrTwo (digits a ++ second b ++ r) = some (a, b, r) := by
  rw [oneOrTwo, List.append_assoc]
  cases b with
  | none =>
    rw [second, List.nil_append, read_one ha (fun c h => (hr c h).1)]
    simp only
    cases r with
    | nil => rfl
    | cons c r => rw [after, if_neg (hr c rfl).2]
  | some c =>
    rw [second, read_one ha (by intro c h; simp at h; subst h; decide)]
    simp only [List.cons_append, List.nil_append, after, if_true]
    rw [read_one (hb c rfl) (fun c h => (hr c h).1)]
theorem digits_nl (k : Nat) : ∀ c ∈ digits k, c ≠ 10 := fun c hc r => by subst r; have := List.all_eq_true.1 (digits_all k).1 _ hc; revert this; decide
theorem digits_front (k : Nat) (t : List UInt8) : ∃ c r, digits k ++ t = c :: r ∧ digit? c = true := by
  obtain ⟨h1, h2, _⟩ := digits_all k
  obtain ⟨c, r, h⟩ := List.exists_cons_of_ne_nil h2
  exact ⟨c, r ++ t, by rw [h]; rfl, List.all_eq_true.1 h1 c (by rw [h]; exact List.mem_cons_self)⟩
/-! ### The first line of a piece -/
theorem unifiedRange_is (i n : Nat) : unifiedRange i n = digits (if n = 0 then i else i + 1) ++ second (if n = 1 then none else some n) := by
  rw [unifiedRange]; by_cases h : n = 1
  · subst h; simp [second]
  · simp [h, second]
theorem lineRange_is (i n : Nat) : lineRange i n = digits (if n ≤ 1 then i + n else i + 1) ++ second (if n ≤ 1 then none else some (i + n)) := by
  rw [lineRange]; by_cases h : n ≤ 1 <;> simp [h, second]
theorem unified_head {i j n m : Nat} (h1 : i + n ≤ 1099511627776) (h2 : j + m ≤ 1099511627776) :
    unifiedLine false (text "@@ -" ++ unifiedRange i n ++ text " +" ++ unifiedRange j m ++ text " @@" ++ [10]) = some ⟨i, n, m, false⟩ := by
  have a1 : ∀ r, after (text "@@ -") (text "@@ -" ++ r) = some r := fun r => by rw [show text "@@ -" = [64, 64, 32, 45] by decide]; simp [after]
  have a2 : ∀ r, after (text " +") (text " +" ++ r) = some r := fun r => by rw [show text " +" = [32, 43] by decide]; simp [after]
  have a3 : ∀ r, after (text " @@") (text " @@" ++ r) = some r := fun r => by rw [show text " @@" = [32, 64, 64] by decide]; simp [after]
  rw [unifiedLine, show text "@@ -" ++ unifiedRange i n ++ text " +" ++ unifiedRange j m ++ text " @@" ++ [10] = text "@@ -" ++ (unifiedRange i n ++ (text " +" ++ (unifiedRange j m ++ (text " @@" ++ [10])))) by simp, a1, unifiedRange_is i, unifiedRange_is j, Option.bind_some,
    read_range (by split <;> omega) (by intro c h; split at h <;> simp at h; omega) (by intro c h; rw [show text " +" = [32, 43] by decide] at h; simp at h; subst h; decide)]
  simp only
  rw [a2, Option.bind_some, read_range (by split <;> omega) (by intro c h; split at h <;> simp at h; omega) (by intro c h; rw [show text " @@" = [32, 64, 64] by decide] at h; simp at h; subst h; decide)]
  simp only
  have g : ∀ n : Nat, (if n = 1 then none else some n : Option Nat).getD 1 = n := fun n => by split <;> simp [*]
  rw [if_neg (by rw [a3]; simp), g, g]
  by_cases h : n = 0
  · simp [h]
  · simp [h]
theorem normal_head {i j n m : Nat} (h1 : i + n ≤ 1099511627776) (h2 : j + m ≤ 1099511627776) (h : n ≠ 0 ∨ m ≠ 0) :
    normalLine false (lineRange i n ++ [if n = 0 then 97 else if m = 0 then 100 else 99] ++ lineRange j m ++ [10]) = some ⟨i, n, m, decide (n ≠ 0 ∧ m ≠ 0)⟩ := by
  rw [normalLine, List.append_assoc, List.append_assoc, lineRange_is i, lineRange_is j,
    read_range (by split <;> omega) (by intro c h; split at h <;> simp at h; omega) (by intro c h; simp at h; subst h; split <;> (try split) <;> decide)]
  simp only [List.cons_append, List.nil_append]
  rw [read_range (by split <;> omega) (by intro c h; split at h <;> simp at h; omega) (by intro c h; simp at h; subst h; decide)]
  simp only
  by_cases hn : n = 0
  · subst hn
    have : m ≠ 0 := by simpa using h
    by_cases m1 : m ≤ 1
    · have : m = 1 := by omega
      subst this; simp
    · simp [m1]; omega
  · by_cases hm : m = 0
    · subst hm
      by_cases n1 : n ≤ 1
      · have : n = 1 := by omega
        subst this; simp
      · simp [n1, hn]; omega
    · by_cases n1 : n ≤ 1 <;> by_cases m1 : m ≤ 1 <;> simp [n1, m1, hn, hm] <;> omega
/-! ### The normal form -/
theorem normalForm_head (s : List Step) : ∀ i j, normalForm i j s = [] ∨ ∃ c r, normalForm i j s = c :: r ∧ digit? c = true := by
  induction s with
  | nil => intro i j; exact .inl rfl
  | cons c s ih => intro i j; cases c with
    | keep l m => exact ih _ _
    | swap d a =>
      right; rw [normalForm, lineRange_is i]; simp only [List.append_assoc]; exact digits_front _ _
theorem digit_clean {t : List UInt8} (h : t = [] ∨ ∃ c r, t = c :: r ∧ digit? c = true) : Clean t := by
  rcases h with rfl | ⟨c, r, rfl, h⟩
  · simp [Clean]
  · intro q; simp at q; subst q; revert h; decide
theorem range_nl (i n : Nat) : 10 ∉ lineRange i n ∧ 10 ∉ unifiedRange i n := by
  have := digits_nl
  constructor
  · rw [lineRange]; split <;> (try simp) <;> (try constructor) <;> exact fun h => this _ _ h rfl
  · rw [unifiedRange]; split <;> (try simp) <;> (try constructor) <;> exact fun h => this _ _ h rfl
theorem undo_normal (s : List Step) : ∀ (K : List Line) (i' j : Nat) (o : List UInt8), tidy s → Level id s → (∀ l ∈ old s, Good l) → (∀ l ∈ new s, Good l) → Fits' o (K ++ new s) → i' + K.length + (old s).length ≤ 1099511627776 → j + (new s).length ≤ 1099511627776 →
    applied false false false (pl (normalForm (i' + K.length) j s)) (K ++ old s) i' 0 0 false o = (0, o ++ K.flatten ++ (new s).flatten) := by
  induction s with
  | nil =>
    intro K i' j o _ _ _ _ hf _ _
    rw [normalForm, show pl [] = [] from rfl, applied, if_neg (by simp), old, new, List.append_nil]
    rw [if_neg]
    · simp
    · intro q; exact hf [] K (by simp [new]) q.2 (by simpa using q.1)
  | cons c s ih =>
    intro K i' j o ht lv ho hn hf h1 h2
    cases c with
    | keep l m =>
      have lm : l = m := lv.1
      subst lm
      replace lv : Level id s := lv.2
      simp only [old, new, List.length_cons, List.mem_cons] at *
      have := ih (K ++ [l]) i' (j + 1) o ht lv (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h)) (by simpa using hf) (by simp; omega) (by omega)
      rw [normalForm]
      simpa [Nat.add_assoc] using this
    | swap d a =>
      replace lv : Level id s := lv
      simp only [old, new, List.length_append, List.mem_append] at *
      obtain ⟨t1, _, t3⟩ := ht
      have hnm : d.length ≠ 0 ∨ a.length ≠ 0 := by simpa using t1
      have cl := digit_clean (normalForm_head s (i' + K.length + d.length) (j + a.length))
      have pa := pl_block 62 [32] (by decide : text "> " = _) (by decide) (by decide) a (fun l h => hn l (.inl h)) cl
      -- the line between
      have pb : pl ((if d = [] ∨ a = [] then [] else text "---\n") ++ (a.flatMap (shown (text "> ")) ++ normalForm (i' + K.length + d.length) (j + a.length) s)) =
          (if d = [] ∨ a = [] then [] else [text "---\n"]) ++ pl (a.flatMap (shown (text "> ")) ++ normalForm (i' + K.length + d.length) (j + a.length) s) ∧
          Clean ((if d = [] ∨ a = [] then [] else text "---\n") ++ (a.flatMap (shown (text "> ")) ++ normalForm (i' + K.length + d.length) (j + a.length) s)) := by
        by_cases q : d = [] ∨ a = []
        · rw [if_pos q, if_pos q]; exact ⟨rfl, pa.2⟩
        · rw [if_neg q, if_neg q]
          have e : ∀ t, text "---\n" ++ t = [45, 45, 45] ++ 10 :: t := fun t => by rw [show text "---\n" = [45, 45, 45, 10] by decide]; rfl
          exact ⟨by rw [e, pl_line (by decide) pa.2]; rfl, by rw [e]; simp [Clean]⟩
      have pd := pl_block 60 [32] (by decide : text "< " = _) (by decide) (by decide) d (fun l h => ho l (.inl h)) pb.2
      rw [normalForm]
      have sg : (if d = [] then 97 else if a = [] then 100 else 99 : UInt8) = if d.length = 0 then 97 else if a.length = 0 then 100 else 99 := by simp
      have sg1 : (if d.length = 0 then 97 else if a.length = 0 then 100 else 99 : UInt8) ≠ 10 := by split <;> (try split) <;> decide
      rw [sg]
      have hh : ∀ (A B C D E F G : List UInt8), A ++ B ++ C ++ [10] ++ D ++ E ++ F ++ G = (A ++ B ++ C) ++ 10 :: (D ++ (E ++ (F ++ G))) := by intros; simp
      rw [hh, pl_line (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨(range_nl _ _).1, Ne.symm sg1⟩, (range_nl _ _).1⟩) pd.2, pd.1, pb.1, pa.1, applied, if_pos ⟨rfl, rfl⟩]
      rw [show pieceLine false false = normalLine false from rfl, normal_head (by omega) (by omega) hnm]
      simp only
      have e1 : i' + K.length - i' = K.length := by omega
      rw [if_neg, e1, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      · have f1 := hf.app
        have g1 := go_gone false (text "< ") (fun l => by rw [show text "< " = [60, 32] by decide]; simp [signed, turned, after, show text "< " = [60, 32] by decide]) d (fun l h => ho l (.inl h))
        have g2 := go_come false (text "> ") (fun l => by rw [show text "> " = [62, 32] by decide]; simp [signed, turned, after, show text "< " = [60, 32] by decide, show text "> " = [62, 32] by decide]) a (fun l h => hn l (.inl h))
        have g1' := g1 ((if d = [] ∨ a = [] then [] else [text "---\n"]) ++ (a.map (text "> " ++ ·) ++ pl (normalForm (i' + K.length + d.length) (j + a.length) s))) (old s) (i' + K.length) 0 a.length (decide (d.length ≠ 0 ∧ a.length ≠ 0)) (o ++ K.flatten)
        rw [Nat.zero_add] at g1'
        rw [g1']
        have mid : applied false false false ((if d = [] ∨ a = [] then [] else [text "---\n"]) ++ (a.map (text "> " ++ ·) ++ pl (normalForm (i' + K.length + d.length) (j + a.length) s))) (old s) (i' + K.length + d.length) 0 a.length (decide (d.length ≠ 0 ∧ a.length ≠ 0)) (o ++ K.flatten) =
            applied false false false (a.map (text "> " ++ ·) ++ pl (normalForm (i' + K.length + d.length) (j + a.length) s)) (old s) (i' + K.length + d.length) 0 a.length false (o ++ K.flatten) := by
          by_cases q : d = [] ∨ a = []
          · rw [if_pos q, show decide (d.length ≠ 0 ∧ a.length ≠ 0) = false by simp; intro h; rcases q with q | q; exact absurd q h; exact q]; rfl
          · simp only [not_or] at q
            rw [if_neg (by simpa using q), show decide (d.length ≠ 0 ∧ a.length ≠ 0) = true by simp [q.1, q.2], List.cons_append, applied, if_neg (by simp [q.2]), if_pos ⟨rfl, rfl⟩, if_neg (by decide)]; rfl
        rw [mid]
        have g2' := g2 (pl (normalForm (i' + K.length + d.length) (j + a.length) s)) (old s) (new s) (i' + K.length + d.length) 0 0 (o ++ K.flatten) (.inr rfl) f1
        rw [Nat.zero_add] at g2'
        rw [g2']
        have := ih [] (i' + K.length + d.length) (j + a.length) (o ++ K.flatten ++ a.flatten) t3 lv (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h)) (by simpa using f1.app) (by simp; omega) (by omega)
        simpa using this
      · rintro (q | q | q)
        · omega
        · rw [e1, List.length_append] at q; omega
        · have kn : K ≠ [] := fun r => by subst r; simp at q
          exact hf [] _ rfl (by simp [kn]) (by simpa using q.1)
/-! ### The unified form -/
theorem stays_same (t : List Step) (lv : Level id t) (h : ∀ c ∈ t, c.stays = true) : old t = new t := by
  induction t with
  | nil => rfl
  | cons c t ih => cases c with
    | keep l m =>
      have lm : l = m := lv.1
      rw [old, new, ih lv.2 (fun c hc => h c (List.mem_cons_of_mem _ hc)), lm]
    | swap d a => have := h _ List.mem_cons_self; cases this
theorem takeWhile_stays (s : List Step) : ∀ c ∈ s.takeWhile Step.stays, c.stays = true := by
  induction s with
  | nil => intro c h; cases h
  | cons a s ih =>
    intro c h; cases ha : a.stays with
    | true => rw [List.takeWhile_cons_of_pos ha] at h; rcases List.mem_cons.1 h with rfl | h; exact ha; exact ih c h
    | false => rw [List.takeWhile_cons_of_neg (by simp [ha])] at h; cases h
theorem dropWhile_first (s : List Step) (h : s.dropWhile Step.stays ≠ []) : ∃ d a t, s.dropWhile Step.stays = .swap d a :: t := by
  induction s with
  | nil => exact absurd rfl h
  | cons c s ih => cases c with
    | keep l m => exact ih h
    | swap d a => exact ⟨d, a, s, rfl⟩
/-- the form is empty, or a piece and a form -/
theorem unifiedForm_cases (c n i j : Nat) (s : List Step) : (s.dropWhile Step.stays = [] ∧ unifiedForm c (n + 1) i j s = []) ∨
    ∃ t pp r, s = t ++ (pp ++ r) ∧ (∀ x ∈ t, x.stays = true) ∧ r.length < s.length ∧ unifiedForm c (n + 1) i j s =
      (text "@@ -" ++ unifiedRange (i + t.length) (old pp).length ++ text " +" ++ unifiedRange (j + t.length) (new pp).length ++ text " @@") ++ 10 :: (pp.flatMap Step.written ++ unifiedForm c n (i + t.length + (old pp).length) (j + t.length + (new pp).length) r) := by
  by_cases h : s.dropWhile Step.stays = []
  · exact .inl ⟨h, by rw [unifiedForm]; simp [h]⟩
  · refine .inr ⟨(s.takeWhile Step.stays).take ((s.takeWhile Step.stays).length - c), (s.takeWhile Step.stays).drop ((s.takeWhile Step.stays).length - c) ++ (pieceOf c (s.dropWhile Step.stays)).1, (pieceOf c (s.dropWhile Step.stays)).2, ?_, ?_, ?_, ?_⟩
    · rw [List.append_assoc, pieceOf_app, ← List.append_assoc, List.take_append_drop, List.takeWhile_append_dropWhile]
    · exact fun x hx => takeWhile_stays s x (List.mem_of_mem_take hx)
    · obtain ⟨d, a, t, ht⟩ := dropWhile_first s h
      have h1 : (pieceOf c (s.dropWhile Step.stays)).1 ≠ [] := by rw [ht, pieceOf]; simp only; split <;> simp
      have h2 := congrArg List.length (pieceOf_app c (s.dropWhile Step.stays))
      have := List.length_pos_iff.2 h1; have := dropWhile_le Step.stays s
      rw [List.length_append] at h2; omega
    · rw [List.length_take, Nat.min_eq_left (Nat.sub_le _ _), unifiedForm]
      simp only
      rw [if_neg (by simpa using h), show text " @@\n" = text " @@" ++ [10] by decide]
      simp
theorem unified_clean (c n i j : Nat) (s : List Step) : Clean (unifiedForm c n i j s) := by
  cases n with
  | zero => simp [Clean, unifiedForm]
  | succ n =>
    rcases unifiedForm_cases c n i j s with ⟨_, h⟩ | ⟨t, pp, r, _, _, _, h⟩ <;> rw [h]
    · simp [Clean]
    · rw [show text "@@ -" = [64, 64, 32, 45] by decide]; simp [Clean]
theorem unified_nl (i j n m : Nat) : 10 ∉ text "@@ -" ++ unifiedRange i n ++ text " +" ++ unifiedRange j m ++ text " @@" := by
  simp only [List.mem_append, not_or]
  exact ⟨⟨⟨⟨by decide, (range_nl _ _).2⟩, by decide⟩, (range_nl _ _).2⟩, by decide⟩
theorem undo_unified (c n : Nat) : ∀ (s : List Step) (K : List Line) (i' j : Nat) (o : List UInt8), s.length < n → Level id s → (∀ l ∈ old s, Good l) → (∀ l ∈ new s, Good l) → Fits' o (K ++ new s) → i' + K.length + (old s).length ≤ 1099511627776 → j + (new s).length ≤ 1099511627776 →
    applied true false false (pl (unifiedForm c n (i' + K.length) j s)) (K ++ old s) i' 0 0 false o = (0, o ++ K.flatten ++ (new s).flatten) := by
  induction n with
  | zero => intro s K i' j o h; omega
  | succ n ih =>
    intro s K i' j o hs lv ho hn hf h1 h2
    rcases unifiedForm_cases c n (i' + K.length) j s with ⟨e, h⟩ | ⟨t, pp, r, e, ts, rl, h⟩
    · have on : old s = new s := stays_same s lv (by have := List.takeWhile_append_dropWhile (p := Step.stays) (l := s); rw [e, List.append_nil] at this; rw [← this]; exact takeWhile_stays s)
      rw [h, show pl [] = [] from rfl, applied, if_neg (by simp), on, if_neg]
      · simp
      · intro q; exact hf [] _ rfl q.2 (by simpa using q.1)
    · have tl := stays_len t ts
      subst e
      rw [level_app, level_app] at lv
      have ts' := stays_same t lv.1 ts
      rw [h]
      simp only [old_app, new_app, List.length_append, List.mem_append] at ho hn h1 h2 hf ⊢
      have pp1 := pl_piece pp (fun l h => ho l (.inr (.inl h))) (fun l h => hn l (.inr (.inl h))) (unified_clean c n (i' + K.length + t.length + (old pp).length) (j + t.length + (new pp).length) r)
      rw [pl_line (unified_nl _ _ _ _) pp1.2, pp1.1, applied, if_pos ⟨rfl, rfl⟩, show pieceLine true false = unifiedLine false from rfl, unified_head (by omega) (by omega)]
      simp only
      have e1 : i' + K.length + t.length - i' = (K ++ old t).length := by rw [List.length_append, tl.1]; omega
      rw [if_neg, e1, ← List.append_assoc K, List.drop_append_of_le_length (Nat.le_refl _), List.drop_length, List.nil_append, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
      · have f1 : Fits' (o ++ (K ++ old t).flatten) (new pp ++ new r) := by rw [ts']; exact Fits'.app (by simpa using hf)
        rw [go_piece pp lv.2.1 (fun l h => ho l (.inr (.inl h))) (fun l h => hn l (.inr (.inl h))) _ (old r) (new r) _ _ f1]
        have := ih r [] (i' + K.length + t.length + (old pp).length) (j + t.length + (new pp).length) (o ++ (K ++ old t).flatten ++ (new pp).flatten) (by omega) lv.2.2 (fun l h => ho l (.inr (.inr h))) (fun l h => hn l (.inr (.inr h))) (by simpa using f1.app) (by simp; omega) (by omega)
        simp only [List.length_nil, Nat.add_zero, List.nil_append] at this
        rw [this, ts']; simp
      · rintro (q | q | q)
        · omega
        · rw [e1] at q; simp only [List.length_append] at q; omega
        · have kn : K ++ new t ≠ [] := fun r => by have := congrArg List.length r; rw [List.length_append, tl.2, List.length_nil] at this; omega
          exact hf [] _ rfl (by simp at kn ⊢; intro a b; exact absurd b (kn a)) (by simpa using q.1)
/-! ### The first piece, and the last newline -/
def Ends (t : List UInt8) : Prop := t = [] ∨ t.getLast? = some 10
theorem Ends.app {a b} (ha : Ends a) (hb : Ends b) : Ends (a ++ b) := by
  rcases hb with rfl | hb
  · rw [List.append_nil]; exact ha
  · right; obtain ⟨w, rfl⟩ : ∃ w, b = w ++ [10] := by
      have hb0 : b ≠ [] := by rintro rfl; cases hb
      obtain ⟨w, z, rfl⟩ : ∃ w z, b = w ++ [z] := ⟨_, _, (List.dropLast_concat_getLast hb0).symm⟩
      simp at hb; exact ⟨w, by rw [hb]⟩
    rw [← List.append_assoc, List.getLast?_concat]
theorem Ends.line (a : List UInt8) : Ends (a ++ [10]) := .inr List.getLast?_concat
theorem ends_shown (fr l : List UInt8) : Ends (shown fr l) := by
  rw [shown]; by_cases h : l.getLast? = some 10
  · rw [if_pos h, List.append_nil]
    have hb0 : l ≠ [] := by rintro rfl; cases h
    exact .inr (by rw [List.getLast?_append]; simp [h])
  · rw [if_neg h, show noNewline = ([10, 92] ++ text " No newline at end of file") ++ [10] by decide, ← List.append_assoc]; exact .line _
theorem ends_block (fr : List UInt8) (d : List Line) : Ends (d.flatMap (shown fr)) := by
  induction d with | nil => exact .inl rfl | cons l d ih => exact (ends_shown fr l).app ih
theorem ends_normal (s : List Step) : ∀ i j, Ends (normalForm i j s) := by
  induction s with
  | nil => intro i j; exact .inl rfl
  | cons c s ih => intro i j; cases c with
    | keep l m => exact ih _ _
    | swap d a =>
      rw [normalForm]
      refine ((((Ends.line _).app (ends_block _ d)).app ?_).app (ends_block _ a)).app (ih _ _)
      split
      · exact .inl rfl
      · exact .inr (by decide)
theorem ends_written (p : List Step) : Ends (p.flatMap Step.written) := by
  induction p with
  | nil => exact .inl rfl
  | cons c p ih => rw [List.flatMap_cons]; refine Ends.app ?_ ih; cases c with
    | keep l m => exact ends_shown _ _
    | swap d a => exact (ends_block _ d).app (ends_block _ a)
theorem ends_unified (c n : Nat) : ∀ i j s, Ends (unifiedForm c n i j s) := by
  induction n with
  | zero => intro i j s; exact .inl rfl
  | succ n ih =>
    intro i j s; rcases unifiedForm_cases c n i j s with ⟨_, h⟩ | ⟨t, pp, r, _, _, _, h⟩ <;> rw [h]
    · exact .inl rfl
    · rw [← List.singleton_append, ← List.append_assoc]; exact (Ends.line _).app ((ends_written pp).app (ih _ _ _))
theorem sign_line {c : UInt8} {l : Line} (h : digit? c = false) : normalLine false (c :: l) = none := by
  rw [normalLine, oneOrTwo, oneNumber, List.takeWhile_cons_of_neg (by simp [h])]; rfl
theorem digit_line {c : UInt8} {l : Line} (h : digit? c = true) : unifiedLine false (c :: l) = none := by
  have : c ≠ 64 := fun r => by subst r; revert h; decide
  rw [unifiedLine, show text "@@ -" = [64, 64, 32, 45] by decide, after, if_neg this]; rfl
theorem first_normal (s : List Step) : ∀ i j, i + (old s).length ≤ 1099511627776 → j + (new s).length ≤ 1099511627776 → tidy s → Level id s → (∀ l ∈ old s, Good l) → (∀ l ∈ new s, Good l) →
    (normalForm i j s = [] ∧ old s = new s) ∨ (normalForm i j s ≠ [] ∧ firstPiece true true false (pl (normalForm i j s)) = some (false, pl (normalForm i j s))) := by
  induction s with
  | nil => intro i j _ _ _ _ _ _; exact .inl ⟨rfl, rfl⟩
  | cons c s ih =>
    intro i j h1 h2 ht lv ho hn
    cases c with
    | keep l m =>
      have lm : l = m := lv.1
      subst lm
      replace lv : Level id s := lv.2
      simp only [old, new, List.length_cons, List.mem_cons] at *
      rcases ih (i + 1) (j + 1) (by omega) (by omega) ht lv (fun l h => ho l (.inr h)) (fun l h => hn l (.inr h)) with ⟨a, b⟩ | h
      · exact .inl ⟨a, by rw [b]⟩
      · exact .inr h
    | swap d a =>
      right
      simp only [old, new, List.length_append, List.mem_append] at *
      have c1 := (pl_block 62 [32] (by decide : text "> " = _) (by decide) (by decide) a (fun l h => hn l (.inl h)) (digit_clean (normalForm_head s (i + d.length) (j + a.length)))).2
      have c2 : Clean ((if d = [] ∨ a = [] then [] else text "---\n") ++ (a.flatMap (shown (text "> ")) ++ normalForm (i + d.length) (j + a.length) s)) := by
        split
        · exact c1
        · rw [show text "---\n" = [45, 45, 45, 10] by decide]; simp [Clean]
      have c3 := (pl_block 60 [32] (by decide : text "< " = _) (by decide) (by decide) d (fun l h => ho l (.inl h)) c2).2
      have sg : (if d = [] then 97 else if a = [] then 100 else 99 : UInt8) = if d.length = 0 then 97 else if a.length = 0 then 100 else 99 := by simp
      have sg1 : (if d.length = 0 then 97 else if a.length = 0 then 100 else 99 : UInt8) ≠ 10 := by split <;> (try split) <;> decide
      have hh : ∀ (A B C D E F G : List UInt8), A ++ B ++ C ++ [10] ++ D ++ E ++ F ++ G = (A ++ B ++ C) ++ 10 :: (D ++ (E ++ (F ++ G))) := by intros; simp
      rw [normalForm, sg, hh, pl_line (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨⟨(range_nl _ _).1, Ne.symm sg1⟩, (range_nl _ _).1⟩) c3]
      refine ⟨by simp, ?_⟩
      have nh := normal_head (i := i) (j := j) (n := d.length) (m := a.length) (by omega) (by omega) (by simpa using ht.1)
      rw [firstPiece, nh]
      have u0 : unifiedLine false (lineRange i d.length ++ [if d.length = 0 then 97 else if a.length = 0 then 100 else 99] ++ lineRange j a.length ++ [10]) = none := by
        rw [lineRange_is i]; simp only [List.append_assoc]
        obtain ⟨c, r, h, hc⟩ := digits_front (if d.length ≤ 1 then i + d.length else i + 1) (second (if d.length ≤ 1 then none else some (i + d.length)) ++ ([if d.length = 0 then 97 else if a.length = 0 then 100 else 99] ++ (lineRange j a.length ++ [10])))
        rw [h]; exact digit_line hc
      rw [u0, if_neg (by simp), if_pos (by simp)]
theorem first_unified (c n : Nat) (s : List Step) (i j : Nat) (h1 : i + (old s).length ≤ 1099511627776) (h2 : j + (new s).length ≤ 1099511627776) (lv : Level id s) (ho : ∀ l ∈ old s, Good l) (hn : ∀ l ∈ new s, Good l) (ne : old s ≠ new s) :
    unifiedForm c (n + 1) i j s ≠ [] ∧ firstPiece true true false (pl (unifiedForm c (n + 1) i j s)) = some (true, pl (unifiedForm c (n + 1) i j s)) := by
  rcases unifiedForm_cases c n i j s with ⟨e, h⟩ | ⟨t, pp, r, e, ts, rl, h⟩
  · exact absurd (stays_same s lv (by have := List.takeWhile_append_dropWhile (p := Step.stays) (l := s); rw [e, List.append_nil] at this; rw [← this]; exact takeWhile_stays s)) ne
  · have tl := stays_len t ts
    subst e
    simp only [old_app, new_app, List.length_append, List.mem_append] at ho hn h1 h2
    have pp1 := pl_piece pp (fun l h => ho l (.inr (.inl h))) (fun l h => hn l (.inr (.inl h))) (unified_clean c n (i + t.length + (old pp).length) (j + t.length + (new pp).length) r)
    rw [h]
    refine ⟨by simp, ?_⟩
    rw [pl_line (unified_nl _ _ _ _) pp1.2, firstPiece, unified_head (by omega) (by omega), if_pos (by simp)]
/-! ### What diff writes is no context patch -/
theorem piece_len (L : List Line) : ∀ b M, firstPiece true true false L = some (b, M) → M.length ≤ L.length := by
  induction L with
  | nil => intro b M h; cases h
  | cons l t ih =>
    intro b M h
    rw [firstPiece] at h
    split at h
    · cases h; exact Nat.le_refl _
    split at h
    · cases h; exact Nat.le_refl _
    split at h
    · cases h
    · have := ih b M h; simp; omega
theorem no_stars {c : UInt8} {l : Line} (h : c ≠ 42) : isStars (c :: l) = false := by
  rw [isStars, show text "***************" = [42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42] by decide, after, if_neg h]; rfl
theorem head_stops {b : Bool} {L : List Line} (h : firstPiece true true false L = some (b, L)) : firstContext false L = none := by
  cases L with
  | nil => cases h
  | cons l t =>
    have piece : unifiedLine false l ≠ none ∨ normalLine false l ≠ none := by
      rw [firstPiece] at h
      split at h
      · next q => exact .inl q.2
      split at h
      · next q => exact .inr q.2
      split at h
      · cases h
      · have := piece_len t _ _ h; simp at this; omega
    have st : isStars l = false := by
      cases l with
      | nil => rfl
      | cons c l =>
        by_cases q : c = 42
        · subst q
          rcases piece with p | p
          · refine absurd ?_ p
            rw [unifiedLine, show text "@@ -" = [64, 64, 32, 45] by decide, after, if_neg (by decide)]; rfl
          · exact absurd (sign_line (by decide)) p
        · exact no_stars q
    rw [firstContext, st]
    simp only [Bool.false_eq_true, if_false]
    rw [if_pos (.inr piece)]
theorem any_of_patched {f p : List UInt8} (h : firstContext false (joined (cuts p)) = none) : anyForm false false false false false f p = patched true true false false f p := by
  rw [anyForm]
  by_cases e : p = []
  · rw [if_pos e, patched, if_pos e]
  rw [if_neg e]
  by_cases l : p.getLast? ≠ some 10
  · rw [if_pos l, patched, if_neg e, if_pos l]
  rw [if_neg l, if_neg (by simp), h]
  rfl
/-- **patch undoes what diff wrote.** `out` is what `diff` prints for the files `f` and `g` in the normal or the unified form (`diff_correct`); then `patch` makes `g` of `f` and `out`, with status 0. The names may not have a newline in them -/
theorem patch_of_diff (args : List (List UInt8)) (f g out : List UInt8) (status : UInt8) (form : Form) (p q : List UInt8) (h : Does args f g out status) (ha : asked args = some (form, false, p, q)) (hform : form = .normal ∨ ∃ c, form = .unified c) (hp : 10 ∉ p) (hq : 10 ∉ q)
    (hf : f.length ≤ 2 ^ 40) (hg : g.length ≤ 2 ^ 40) : anyForm false false false false false f out = (0, g) := by
  rw [Does, ha] at h; simp only at h
  by_cases e : f = g
  · rw [if_pos (by rw [e])] at h; rw [anyForm, if_pos h.1, e]
  have e' : ¬ (cuts f).map (key false) = (cuts g).map (key false) := fun r => by
    rw [show key false = id from rfl, List.map_id, List.map_id] at r
    exact e (by rw [← cuts_flat f, ← cuts_flat g, r])
  rw [if_neg e'] at h
  obtain ⟨_, s, W, rfl⟩ := h
  have lv : Level id s := W.level
  have G1 : ∀ l ∈ old s, Good l := by rw [W.from']; exact cuts_good f
  have G2 : ∀ l ∈ new s, Good l := by rw [W.to']; exact cuts_good g
  have L1 := cuts_count f; have L2 := cuts_count g
  rw [← W.from'] at L1; rw [← W.to'] at L2
  have F : Fits' [] ([] ++ new s) := by rw [List.nil_append, W.to']; exact fits_cuts g
  have ne : old s ≠ new s := fun r => e (by rw [← cuts_flat f, ← cuts_flat g, ← W.from', ← W.to', r])
  have last : ∀ {t : List UInt8}, Ends t → t ≠ [] → ¬ t.getLast? ≠ some 10 := fun h h' q => h.elim h' q
  cases form with
  | quiet => rcases hform with h | ⟨_, h⟩ <;> cases h
  | ed => rcases hform with h | ⟨_, h⟩ <;> cases h
  | forward => rcases hform with h | ⟨_, h⟩ <;> cases h
  | context _ => rcases hform with h | ⟨_, h⟩ <;> cases h
  | normal =>
    rw [Form.shows]
    rcases first_normal s 0 0 (by omega) (by omega) W.clean lv G1 G2 with ⟨_, r⟩ | ⟨h1, h2⟩
    · exact absurd r ne
    · rw [any_of_patched (head_stops (b := false) (by exact h2)), patched, if_neg h1, if_neg (last (ends_normal s 0 0) h1)]
      change (match firstPiece true true false (pl (normalForm 0 0 s)) with | none => _ | some (u, t) => _) = _
      rw [h2]
      have := undo_normal s [] 0 0 [] W.clean lv G1 G2 F (by simp; omega) (by omega)
      simp only [List.length_nil, Nat.add_zero, List.nil_append, List.flatten_nil] at this
      simp only; rw [← W.from', this, W.to', cuts_flat]
  | unified c =>
    obtain ⟨h1, h2⟩ := first_unified c s.length s 0 0 (by omega) (by omega) lv G1 G2 ne
    have un := undo_unified c (s.length + 1) s [] 0 0 [] (by omega) lv G1 G2 F (by simp; omega) (by omega)
    have en := ends_unified c (s.length + 1) 0 0 s
    have cl := unified_clean c (s.length + 1) 0 0 s
    rw [Form.shows]
    generalize unifiedForm c (s.length + 1) 0 0 s = t at *
    have e1 : text "--- " ++ p ++ text "\n+++ " ++ q ++ [10] ++ t = (45 :: ([45, 45, 32] ++ p)) ++ 10 :: ((43 :: ([43, 43, 32] ++ q)) ++ 10 :: t) := by
      rw [show text "--- " = [45, 45, 45, 32] by decide, show text "\n+++ " = [10, 43, 43, 43, 32] by decide]; simp
    have e2 : Ends (text "--- " ++ p ++ text "\n+++ " ++ q ++ [10] ++ t) := (Ends.line _).app en
    have e3 : text "--- " ++ p ++ text "\n+++ " ++ q ++ [10] ++ t ≠ [] := by simp
    have fc : firstContext false (joined (cuts (text "--- " ++ p ++ text "\n+++ " ++ q ++ [10] ++ t))) = none := by
      change firstContext false (pl _) = none
      rw [e1, pl_line (by simp [hp]) (by simp [Clean]), pl_line (by simp [hq]) cl]
      have skip : ∀ (c : UInt8) (l : Line) (T), c = 45 ∨ c = 43 → firstContext false ((c :: l) :: T) = firstContext false T := fun c l T hc => by
        have d0 : digit? c = false := by rcases hc with rfl | rfl <;> decide
        have a0 : c ≠ 64 ∧ c ≠ 60 ∧ c ≠ 62 ∧ c ≠ 42 := by rcases hc with rfl | rfl <;> decide
        have u0 : unifiedLine false (c :: l) = none := by rw [unifiedLine, show text "@@ -" = [64, 64, 32, 45] by decide, after, if_neg a0.1]; rfl
        have o0 : oldRange (c :: l) = none := by rw [oldRange, rangeLine, show text "*** " = [42, 42, 42, 32] by decide, after, if_neg a0.2.2.2]; rfl
        rw [firstContext, no_stars a0.2.2.2, u0, o0, sign_line d0]
        simp [a0]
      rw [List.cons_append, skip _ _ _ (.inl rfl), List.cons_append, skip _ _ _ (.inr rfl)]
      exact head_stops (b := true) h2
    rw [any_of_patched fc, patched, if_neg e3, if_neg (last e2 e3)]
    change (match firstPiece true true false (pl _) with | none => _ | some (u, t) => _) = _
    rw [e1, pl_line (by simp [hp]) (by simp [Clean]), pl_line (by simp [hq]) cl]
    have skip : ∀ (c : UInt8) (l : Line) (T), c = 45 ∨ c = 43 → firstPiece true true false ((c :: l) :: T) = firstPiece true true false T := fun c l T hc => by
      have d0 : digit? c = false := by rcases hc with rfl | rfl <;> decide
      have a0 : c ≠ 64 ∧ c ≠ 60 ∧ c ≠ 62 := by rcases hc with rfl | rfl <;> decide
      have u0 : unifiedLine false (c :: l) = none := by rw [unifiedLine, show text "@@ -" = [64, 64, 32, 45] by decide, after, if_neg a0.1]; rfl
      rw [firstPiece, u0, sign_line d0, if_neg (by simp), if_neg (by simp), if_neg (by simp [a0])]
    rw [List.cons_append, skip _ _ _ (.inl rfl), List.cons_append, skip _ _ _ (.inr rfl), h2]
    simp only [List.length_nil, Nat.add_zero, List.nil_append, List.flatten_nil] at un
    simp only; rw [← W.from', un, W.to', cuts_flat]
