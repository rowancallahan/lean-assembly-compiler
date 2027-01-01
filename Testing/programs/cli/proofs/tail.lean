-- uses: Text Opts Num Skip
/-- `+N`: true and N. `-N` is `N` -/
def signed : List UInt8 → Bool × Option Nat
  | 43 :: a => (true, number a)
  | 45 :: a => (false, number a)
  | a => (false, number a)
/-- how many of `total` lines or bytes to leave out: from number `n` on (`+n`), or all but the last `n` -/
def leaveOut (plus : Bool) (n total : Nat) : Nat := if plus then n - 1 else total - n
/-- the output for the number `a`, if it is one -/
def tailOf (bytes : Bool) (a : Bool × Option Nat) (inp : List UInt8) : UInt8 × List UInt8 :=
  match a with
  | (_, none) => (1, [])
  | (plus, some n) => (0, if bytes then inp.drop (leaveOut plus n inp.length) else dropLines (leaveOut plus n (lines inp).length) inp)
/-- the lines, each with its newline; the last one may be without -/
def cutLines : List UInt8 → List (List UInt8)
  | [] => []
  | b :: t => if b = 10 then [10] :: cutLines t else match cutLines t with
    | [] => [[b]]
    | l :: ls => (b :: l) :: ls
/-- the last `n` lines, last first -/
def reversed (n : Nat) (inp : List UInt8) : List UInt8 := ((cutLines inp).reverse.take n).flatten
/-- `-r`: a number with a sign is refused -/
def backwards (a : Option (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match a with
  | none => (0, reversed inp.length inp)
  | some a => if a.head? = some 43 ∨ a.head? = some 45 then (1, []) else match number a with
    | some n => (0, reversed n inp)
    | none => (1, [])
/-- 110 is `n`, 99 is `c`, 114 is `r`; `f` (102) changes nothing -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 :=
  match options [114, 102] [110, 99] [] args with
  | some (l, []) =>
    if (valueOf 114 l).isSome then (if (valueOf 99 l).isSome then (1, []) else backwards (valueOf 110 l) inp)
    else match valueOf 110 l, valueOf 99 l with
      | none, none => tailOf false (false, some 10) inp
      | some a, none => tailOf false (signed a) inp
      | none, some a => tailOf true (signed a) inp
      | some _, some _ => (1, [])
  | _ => (1, [])
theorem lineCount_eq (k : Nat) : ∀ (l : List UInt8), l.length ≤ k → ∀ (n : Nat) (x : List UInt8) (i e a : UInt64), Seg x i e l → l.length ≤ n → a.toNat + l.length < 2 ^ 32 → (lineCount n x i e a).toNat = a.toNat + (lines l).length ∧ (lines l).length ≤ l.length := by
  induction k with
  | zero =>
    intro l hl n x i e a h _ _
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases n <;> simp [lineCount, h.nil, lines_nil]
  | succ k ih =>
    intro l hl n x i e a h hn ha
    by_cases h0 : l = []
    · subst h0; cases n <;> simp [lineCount, h.nil, lines_nil]
    · obtain ⟨c, b, h1, _, h3, h4, h5, _⟩ := line_step h h0
      cases n with
      | zero => exact absurd (List.eq_nil_of_length_eq_zero (by omega)) h0
      | succ n =>
        have hlt : i < e := by
          cases l with
          | nil => exact absurd rfl h0
          | cons b l => exact h.cons.1
        have e1 : (a + 1).toNat = a.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
        obtain ⟨g1, g2⟩ := ih b (by omega) n x _ e (a + 1) h5 (by omega) (by omega)
        rw [lineCount, if_pos hlt, g1, h1, e1, List.length_cons]; omega
theorem sign_num {x p j a} (ha : 0 ∉ a) (h : Seg x p j a) (h0 : rd x j = 0) :
    (if rd x p == 43 then 1 else 0 : UInt64) = (if (signed a).1 then 1 else 0) ∧
    (1099511627776 < num x (if (if rd x p == 43 then 1 else 0 : UInt64) == 1 || rd x p == 45 then p + 1 else p) ↔ (signed a).2 = none) ∧
    (num x (if (if rd x p == 43 then 1 else 0 : UInt64) == 1 || rd x p == 45 then p + 1 else p)).toNat = (signed a).2.getD 2199023255552 := by
  cases a with
  | nil => cases h.nil_eq; simp [h0, signed]; exact ⟨num_none (by simp) h h0, num_eq (by simp) h h0⟩
  | cons b a =>
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    have ha' : 0 ∉ a := by simp at ha; exact ha.2
    by_cases b1 : b = 43
    · subst b1; simp [h2, signed]; exact ⟨num_none ha' h3 h0, num_eq ha' h3 h0⟩
    · by_cases b2 : b = 45
      · subst b2; simp [h2, signed]; exact ⟨num_none ha' h3 h0, num_eq ha' h3 h0⟩
      · have hs : signed (b :: a) = (false, number (b :: a)) := by unfold signed; split <;> simp_all
        simp [h2, eqn, b1, b2, hs]; exact ⟨num_none ha h h0, num_eq ha h h0⟩
theorem amount (s : Bool) (k t : UInt64) (n T : Nat) (hk : k.toNat = n) (ht : t.toNat = T) :
    (if (if s then 1 else 0 : UInt64) == 1 then (if k == 0 then 0 else k - 1) else if k < t then t - k else 0).toNat = leaveOut s n T := by
  subst hk ht; cases s
  · simp only [Bool.false_eq_true, if_false, leaveOut, show ((0 : UInt64) == 1) = false from rfl, lt64]
    split
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by omega))]
    · simp; omega
  · simp only [if_true, leaveOut, beq_self_eq_true]
    by_cases hk : k = 0
    · subst hk; rfl
    · rw [if_neg (by simpa using hk), (pred_nat k hk).1]
theorem rest_eq {x e inp} (hi : Seg x e (len x) inp) (b s : Bool) (k : UInt64) (n : Nat) (hk : k.toNat = n) :
    rest x (if b then 1 else 0) e (if s then 1 else 0) k = (tailOf b (s, some n) inp).1 :: (tailOf b (s, some n) inp).2 := by
  have lns := fun k => copy_all (skipLines_eq inp _ x _ _ k hi hi.fuel).2 (put [] 0)
  have byt := fun k => copy_all (skipBytes_eq k hi).2 (put [] 0)
  have cnt := (lineCount_eq _ inp (Nat.le_refl _) (len' x) x _ _ 0 hi hi.fuel (by have := hi.le; simp; omega)).1
  simp only [UInt64.toNat_zero, Nat.zero_add] at cnt
  cases b
  · have := amount s k _ n _ hk cnt
    simp only [rest, Bool.false_eq_true, if_false, beq_self_eq_true, if_true, lns, this]; rfl
  · have := amount s k _ n _ hk hi.size
    simp only [rest, if_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, if_false, byt, this]; rfl
theorem signedRest_eq {x e inp p j a} (hi : Seg x e (len x) inp) (b : Bool) (ha : 0 ∉ a) (h : Seg x p j a) (h0 : rd x j = 0) :
    signedRest x (if b then 1 else 0) e p = (tailOf b (signed a) inp).1 :: (tailOf b (signed a) inp).2 := by
  obtain ⟨q0, q1, q2⟩ := sign_num ha h h0
  rw [signedRest]
  rcases hs : signed a with ⟨s, _ | n⟩
  · rw [hs] at q1; simp only [q1.2 rfl, if_true]; rfl
  · rw [hs] at q0 q1 q2; simp only [reduceCtorEq, iff_false] at q1
    simp only [if_neg q1]; rw [q0] at q2 ⊢; exact rest_eq hi b s _ n q2
/-- one line: something, and a newline only at its end -/
def OneLine (l : List UInt8) : Prop := l ≠ [] ∧ 10 ∉ l.dropLast
theorem cutLines_one (l : List UInt8) : OneLine l → cutLines l = [l] := by
  induction l with
  | nil => exact fun h => absurd rfl h.1
  | cons b t ih =>
    intro h
    cases t with
    | nil => simp only [cutLines]; split <;> simp_all
    | cons c u =>
      have hb : b ≠ 10 := fun q => h.2 (by simp [List.dropLast, q])
      have ht : OneLine (c :: u) := ⟨by simp, fun q => h.2 (by simp only [List.dropLast]; exact List.mem_cons_of_mem _ q)⟩
      rw [cutLines, if_neg hb, ih ht]
theorem cutLines_split (a b : List UInt8) : cutLines (a ++ 10 :: b) = cutLines (a ++ [10]) ++ cutLines b := by
  induction a with
  | nil => simp [cutLines]
  | cons c a ih =>
    have ne : ∀ a : List UInt8, cutLines (a ++ [10]) ≠ [] := by
      intro a; cases a with
      | nil => simp [cutLines]
      | cons d a => simp only [List.cons_append, cutLines]; split; simp; split <;> simp
    simp only [List.cons_append, cutLines, ih]
    split
    · simp
    · cases h : cutLines (a ++ [10]) with
      | nil => exact absurd h (ne a)
      | cons l ls => rfl
theorem cutLines_len (l : List UInt8) : (cutLines l).length ≤ l.length := by
  induction l with
  | nil => simp [cutLines]
  | cons b t ih =>
    simp only [cutLines]
    split
    · simpa using ih
    · split <;> rename_i h <;> rw [h] at ih <;> simp at ih ⊢ <;> omega
/-- the lines of `a` and behind them what was read of a further one, last first -/
theorem back_eq (a : List UInt8) : ∀ (b : List UInt8) (n : Nat) (x : List UInt8) (s p q k : UInt64) (o : List UInt8),
    Seg x s p a → Seg x p q b → (b = [] ∨ OneLine b) → a.length ≤ n →
    (a = [] ∨ a.getLast? = some 10 → True) →
    back n x s p q k o = o ++ (((if b = [] then cutLines a else if a = [] ∨ a.getLast? = some 10 then cutLines a ++ [b] else cutLines (a ++ b))).reverse.take k.toNat).flatten := by
  induction hn : a.length generalizing a with
  | zero =>
    intro b n x s p q k o ha hb hl _ _
    have : a = [] := List.eq_nil_of_length_eq_zero hn
    subst this
    have hp := ha.nil_eq
    subst hp
    have out : back n x s s q k o = if k == 0 then o else copy (len' x) x s q o := by cases n <;> simp [back]
    rw [out]
    by_cases hk : k = 0
    · simp [hk]
    · have k1 : k.toNat ≠ 0 := fun z => hk (UInt64.toNat_inj.1 z)
      rw [if_neg (by simpa using hk), copy_all hb]
      obtain ⟨j, e⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
      by_cases q0 : b = []
      · simp [q0, cutLines]
      · simp [q0, cutLines, e]
  | succ len ih =>
    intro b n x s p q k o ha hb hl hle _
    rcases List.eq_nil_or_concat a with rfl | ⟨a', c, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at *
    have hn' : a'.length = len := by simpa using hn
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨h1, h2, h3⟩ := ha.snoc
      have hps : ¬ p = s := fun z => by have := ha.le; rw [z] at this; simp at this
      have hc : Seg x (p - 1) p [c] := by
        obtain ⟨j, j1, j2⟩ := ha.append
        have : j = p - 1 := j1.end_unique h3
        rwa [this] at j2
      have em : (p < q) = (b ≠ []) := by
        have := hb.le
        apply propext; rw [lt64]
        cases b with
        | nil => simp at this ⊢; omega
        | cons d b => simp at this ⊢; omega
      rw [back]
      by_cases hk : k = 0
      · simp [hk]
      have k1 : k.toNat ≠ 0 := fun z => hk (UInt64.toNat_inj.1 z)
      rw [if_neg (by simpa using hk), if_neg (by simpa using hps)]
      have cond : (decide (p < q) && rd x (p - 1) == 10) = true ↔ b ≠ [] ∧ c = 10 := by
        have ec : (c.toUInt64 = 10) = (c = 10) := u8c c 10
        rw [Bool.and_eq_true, decide_eq_true_eq, h2, beq_iff_eq, ec, em]
      have ends : ((a' ++ [c]) = [] ∨ (a' ++ [c]).getLast? = some 10) ↔ c = 10 := by simp
      by_cases g : b ≠ [] ∧ c = 10
      · rw [if_pos (cond.2 g)]
        obtain ⟨gb, rfl⟩ := g
        have bl : OneLine b := hl.resolve_left gb
        have k2 : (k - 1).toNat = k.toNat - 1 := by
          rw [UInt64.toNat_sub_of_le k 1 (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
        rw [ih a' hn' [10] n x s (p - 1) p (k - 1) _ h3 hc (Or.inr ⟨by simp, by simp⟩) (by omega) (fun _ => trivial), copy_all hb, if_neg gb, if_pos (ends.2 rfl), if_neg (by simp)]
        have all : (if a' = [] ∨ a'.getLast? = some 10 then cutLines a' ++ [[10]] else cutLines (a' ++ [10])) = cutLines (a' ++ [10]) := by
          split
          · rename_i z
            rcases z with rfl | z
            · simp [cutLines]
            · obtain ⟨a'', rfl⟩ := List.getLast?_eq_some_iff.1 z
              rw [List.append_assoc, List.singleton_append, cutLines_split a'' [10]]; simp [cutLines]
          · rfl
        obtain ⟨j, e⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
        rw [all, k2, e]
        simp
      · rw [if_neg (fun z => g (cond.1 z))]
        have nb : OneLine (c :: b) := by
          refine ⟨by simp, ?_⟩
          rcases hl with rfl | bl
          · simp
          · have cn : c ≠ 10 := fun z => g ⟨bl.1, z⟩
            cases b with
            | nil => simp
            | cons d b => simp only [List.dropLast, List.mem_cons, not_or]; exact ⟨Ne.symm cn, bl.2⟩
        have hcb : Seg x (p - 1) q (c :: b) := hc.join hb
        rw [ih a' hn' (c :: b) n x s (p - 1) q k o h3 hcb (Or.inr nb) (by omega) (fun _ => trivial), if_neg (List.cons_ne_nil _ _)]
        congr 3
        have step : (if a' = [] ∨ a'.getLast? = some 10 then cutLines a' ++ [c :: b] else cutLines (a' ++ c :: b)) = cutLines (a' ++ c :: b) := by
          split
          · rename_i z
            rcases z with rfl | z
            · simp [cutLines, cutLines_one _ nb]
            · obtain ⟨a'', rfl⟩ := List.getLast?_eq_some_iff.1 z
              rw [List.append_assoc, List.singleton_append, cutLines_split a'' (c :: b), cutLines_one _ nb]
          · rfl
        rw [step]
        by_cases bn : b = []
        · subst bn
          rw [if_pos rfl]
        · have cn : c ≠ 10 := fun z => g ⟨bn, z⟩
          rw [if_neg bn, if_neg (fun z => cn (ends.1 z)), List.append_assoc, List.singleton_append]
theorem tail_correct : Correct m spec 0 := by
  intro args fs inp hf h
  have op := fun q => opt_eq (f := 0x7266) (w := 0x6e63) (F := [114, 102]) (W := [110, 99]) h (packed _ _ (by decide)) (packed _ _ (by decide)) q
  have hn := op 110; have hc := op 99; have hr := op 114
  have hi := stdin_at hf h
  have hb := (block_at h).1
  generalize block args fs inp = x at *
  have h1 := hn.bad hb (by decide)
  rw [m, spec]
  simp only [show UInt8.toUInt64 110 = 110 from rfl, show UInt8.toUInt64 99 = 99 from rfl, show UInt8.toUInt64 114 = 114 from rfl] at *
  match ho : options [114, 102] [110, 99] [] args with
  | none => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x7266 0x6e63 110).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, o :: ops) => rw [ho] at h1; rw [if_pos (by simp [show ¬ (optOf x 0x7266 0x6e63 110).ops = argsEnd x from fun q => by simpa using h1.1 q])]; rfl
  | some (l, []) =>
    rw [ho] at hn hc hr h1
    have h1 := h1.2 ⟨l, rfl⟩
    have g1 := hn.given; have g2 := hc.given; have g3 := hr.given
    simp only [h1, bne_self_eq_false, Bool.false_or]
    cases v3 : valueOf 114 l with
    | some w =>
      have z3 : (optOf x 0x7266 0x6e63 114).val ≠ 0 := fun z => by simpa [v3] using g3.1 z
      rw [if_pos (show ((some w).isSome : Bool) = true from rfl)]
      cases v2 : valueOf 99 l with
      | some a =>
        have z2 : (optOf x 0x7266 0x6e63 99).val ≠ 0 := fun z => by simpa [v2] using g2.1 z
        by_cases z1 : (optOf x 0x7266 0x6e63 110).val = 0 <;> simp [z1, z2, z3] <;> rfl
      | none =>
        have z2 := g2.2 v2
        have bk : ∀ (k : UInt64), back (len' x) x (argsEnd x) (len x) (len x) k (put [] 0) = 0 :: reversed k.toNat inp := by
          intro k
          have he : Seg x (len x) (len x) [] := Seg.none hi.le.2.2 (by rw [len_nat x (by have := hi.le.2.2; omega)]; omega)
          rw [back_eq inp [] (len' x) x _ _ _ k _ hi he (Or.inl rfl) hi.fuel (fun _ => trivial), if_pos rfl]; rfl
        simp only [z2, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, if_false, if_pos (bne_iff_ne.2 z3), Bool.false_or, Option.isSome_none]
        cases v1 : valueOf 110 l with
        | none =>
          have z1 := g1.2 v1
          simp only [z1, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, if_false, backwards]
          rw [if_neg (by decide), bk]
          have le := cutLines_len inp
          have := hi.le
          have all : ∀ n, (cutLines inp).length ≤ n → reversed n inp = reversed (cutLines inp).length inp := by
            intro n hn
            unfold reversed
            rw [List.take_of_length_le (by simpa using hn), List.take_of_length_le (by simp)]
          rw [all (1099511627776 : UInt64).toNat (by simp; omega), all inp.length le]
        | some a =>
          obtain ⟨z1, za, j, z4, z5⟩ := Right.value hn v1 (by simp)
          have q1 := num_none za z4 z5; have q2 := num_eq za z4 z5
          have sign : (rd x (optOf x 0x7266 0x6e63 110).val == 43 || rd x (optOf x 0x7266 0x6e63 110).val == 45) = true ↔ a.head? = some 43 ∨ a.head? = some 45 := by
            cases a with
            | nil => cases z4.nil_eq; simp [z5]
            | cons c a =>
              have e1 : (c.toUInt64 = 43) = (c = 43) := u8c c 43
              have e2 : (c.toUInt64 = 45) = (c = 45) := u8c c 45
              simp [z4.cons.2.1, e1, e2]
          simp only [bne_iff_ne.2 z1, Bool.true_and, if_pos (bne_iff_ne.2 z1), backwards]
          by_cases sg : a.head? = some 43 ∨ a.head? = some 45
          · rw [if_pos (sign.2 sg), if_pos sg]; rfl
          · rw [if_neg (fun z => sg (sign.1 z)), if_neg sg]
            cases hv : number a with
            | none => simp [q1.2 hv]; rfl
            | some n =>
              rw [hv] at q1 q2; simp only [reduceCtorEq, iff_false] at q1; simp at q2
              simp only [if_true, if_neg q1, bk, q2]
    | none =>
      have z3 := g3.2 v3
      simp only [z3, bne_self_eq_false, Bool.false_eq_true, if_false, Option.isSome_none]
      cases v1 : valueOf 110 l with
      | none =>
        cases v2 : valueOf 99 l with
        | none => simp only [g1.2 v1, g2.2 v2, bne_self_eq_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false]; exact rest_eq hi false false 10 10 rfl
        | some a =>
          obtain ⟨z2, za, j, z4, z5⟩ := Right.value hc v2 (by simp)
          simp only [g1.2 v1, bne_self_eq_false, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false, if_pos (bne_iff_ne.2 z2)]
          exact signedRest_eq hi true za z4 z5
      | some a =>
        obtain ⟨z2, za, j, z4, z5⟩ := Right.value hn v1 (by simp)
        cases v2 : valueOf 99 l with
        | some a => simp [z2, (Right.value hc v2 (by simp)).1]; rfl
        | none =>
          simp only [g2.2 v2, bne_self_eq_false, Bool.and_false, Bool.or_self, Bool.false_eq_true, if_false, if_pos (bne_iff_ne.2 z2)]
          exact signedRest_eq hi false za z4 z5
