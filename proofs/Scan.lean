-- SPDX-License-Identifier: GPL-2.0-only
import Tape
/-! # The loops `scan` and `tape` of nano/step.lean against `tokens` and `parse` -/
namespace Step
/-- the state of `scan`: inside quotes, inside a word, a `<` is allowed, what comes next -/
def code (q w f : Bool) (k : Nat) : UInt64 := (q.toNat + 2 * w.toNat + 4 * f.toNat + 8 * k).toUInt64
def after1 (q w f : Bool) (k : Nat) (b : UInt8) : UInt64 :=
  if b = 39 then code (!q) true f (if w then k else 1) else if q then code q w f k else if b = 32 then code false false f k
  else if b = 60 then (if k = 1 ∧ f then code false false false 2 else 32) else if b = 124 then (if k = 1 then code false false false 3 else 32)
  else if w then code q w f k else code false true f 1
def stops (b : UInt8) : Bool := b == 32 || b == 60 || b == 124
theorem next_code : ∀ (b : UInt8) (q w f : Bool) (k : Fin 3), next (code q w f (k + 1)) b.toUInt64 = after1 q w f (k + 1) b := allBytes (by decide +kernel)
theorem opens_code : ∀ (b : UInt8) (q w f : Bool) (k : Fin 3), opens (code q w f (k + 1)) b.toUInt64 = if !w && (b == 39 || !stops b) then 1 else 0 := allBytes (by decide +kernel)
theorem inside_code : ∀ (b : UInt8) (q w f : Bool) (k : Fin 3), inside (code q w f (k + 1)) b.toUInt64 = if b != 39 && (q || !stops b) then 1 else 0 := allBytes (by decide +kernel)
theorem tag_code : ∀ (q w f : Bool) (k : Fin 3), (code q w f (k + 1) >>> 3).toUInt8 = (k.1 + 1).toUInt8 := by decide +kernel
theorem next_bad : ∀ b : UInt8, next 32 b.toUInt64 = 32 := allBytes (by decide +kernel)
theorem scan_bad (n : Nat) (x : List UInt8) : ∀ i, scan n x i 32 = 32 := by
  induction n with
  | zero => intro i; rfl
  | succ n ih =>
    intro i; rw [scan]; split
    · rfl
    · rw [show rd x i = (x.getD i.toNat 0).toUInt64 from rfl, next_bad]; exact ih _
/-- the line can be read: no quote is open, and the last command has its tool and its file -/
def acc (s : UInt64) : Bool := s &&& 1 == 0 && s >>> 3 == 1
theorem acc_code : ∀ (q w f : Bool) (k : Fin 3), acc (code q w f (k + 1)) = (!q && (k + 1 : Nat) == 1) := by decide +kernel

theorem quote_eq : '\''.toUInt8 = 39 := by decide
theorem tokens_cons (q : Bool) (w : Option Text) (b : UInt8) (t : Text) : tokens q w (b :: t) =
    if b = 39 then tokens (!q) (some (w.getD [])) t else if q then tokens q (some (w.getD [] ++ [b])) t
    else if b = 32 then (tokens q none t).map (w.toList.map .word ++ ·) else if b = 60 then (tokens q none t).map (w.toList.map .word ++ .less :: ·)
    else if b = 124 then (tokens q none t).map (w.toList.map .word ++ .pipe :: ·) else tokens q (some (w.getD [] ++ [b])) t := by
  rw [tokens]; rfl
theorem tokens_word (l : Text) : ∀ (q : Bool) (w : Text) (T : List Token), tokens q (some w) l = some T → ∃ u T', T = .word (w ++ u) :: T' := by
  induction l with
  | nil => intro q w T h; rw [tokens] at h; split at h <;> simp at h; exact ⟨[], [], by simp [← h]⟩
  | cons b l ih =>
    intro q w T h; rw [tokens_cons] at h
    split at h
    · exact ih _ _ _ h
    · split at h
      · obtain ⟨u, T', q⟩ := ih _ _ _ h; exact ⟨b :: u, T', by simpa using q⟩
      · split at h
        · simp at h; obtain ⟨T', _, q⟩ := h; exact ⟨[], T', by simp [← q]⟩
        · split at h
          · simp at h; obtain ⟨T', _, q⟩ := h; exact ⟨[], _, by simp [← q]; rfl⟩
          · split at h
            · simp at h; obtain ⟨T', _, q⟩ := h; exact ⟨[], _, by simp [← q]; rfl⟩
            · obtain ⟨u, T', q⟩ := ih _ _ _ h; exact ⟨b :: u, T', by simpa using q⟩
/-- the letters of the words are letters of the line -/
theorem tokens_letters (l : Text) : ∀ (q : Bool) (w : Option Text) (T : List Token), tokens q w l = some T → ∀ u, .word u ∈ T → ∀ b ∈ u, b ∈ w.getD [] ∨ b ∈ l := by
  induction l with
  | nil =>
    intro q w T h u hu b hb; rw [tokens] at h; split at h <;> simp at h; subst h
    cases w with
    | none => simp at hu
    | some w => simp at hu; subst hu; exact .inl hb
  | cons c l ih =>
    intro q w T h u hu b hb; rw [tokens_cons] at h
    have grow : ∀ q', tokens q' (some (w.getD [] ++ [c])) l = some T → b ∈ w.getD [] ∨ b ∈ c :: l := fun q' h => by
      have := ih _ _ _ h u hu b hb; simp at this ⊢; grind
    have cut : ∀ (m : List Token) T', tokens q none l = some T' → T = w.toList.map .word ++ m ++ T' → (∀ u, .word u ∉ m) → b ∈ w.getD [] ∨ b ∈ c :: l := fun m T' h e hm => by
      rw [e] at hu; simp only [List.mem_append] at hu
      rcases hu with (hu | hu) | hu
      · cases w with
        | none => simp at hu
        | some w => simp at hu; subst hu; exact .inl hb
      · exact absurd hu (hm u)
      · have := ih _ _ _ h u hu b hb; simp at this ⊢; exact .inr (.inr this)
    split at h
    · have := ih _ _ _ h u hu b hb; simp at this ⊢; grind
    · split at h
      · exact grow _ h
      · split at h
        · simp at h; obtain ⟨T', h, e⟩ := h; exact cut [] T' h (by simp [← e]) (by simp)
        · split at h
          · simp at h; obtain ⟨T', h, e⟩ := h; exact cut [.less] T' h (by simp [← e]) (by simp)
          · split at h
            · simp at h; obtain ⟨T', h, e⟩ := h; exact cut [.pipe] T' h (by simp [← e]) (by simp)
            · exact grow _ h
def okTokens (f : Bool) (k : Nat) : Option (List Token) → Bool | some T => gram f k T | none => false
def pre (w : Option Text) (t : UInt8) : List UInt8 := match w with | none => [] | some w => t :: w
/-- both loops at once: the line is accepted exactly if its tokens are, and then the tape is the tape of the tokens -/
theorem scan_tokens (l : Text) : ∀ (n : Nat) (x : List UInt8) (i e : UInt64) (q f : Bool) (w : Option Text) (k : Fin 3) (t : UInt8) (o : List UInt8), Seg x i e l → rd x e = 0 → 0 ∉ l → l.length ≤ n →
    (w = none → q = false ∧ t = (k.1 + 1).toUInt8) → (w.isSome = true → k = 0) →
    acc (scan n x i (code q w.isSome f (k + 1))) = okTokens f (k + 1) (tokens q w l) ∧
    ∀ T, tokens q w l = some T → gram f (k + 1) T = true → ∃ em, tape n x i (code q w.isSome f (k + 1)) o = o ++ em ∧ encT t T = pre w t ++ em := by
  induction l with
  | nil =>
    intro n x i e q f w k t o h h0 _ _ hn hk
    have hs : scan n x i (code q w.isSome f (k + 1)) = code q w.isSome f (k + 1) := by cases n <;> simp [scan, h.nil_eq, h0]
    have ht : tape n x i (code q w.isSome f (k + 1)) o = o := by cases n <;> simp [tape, h.nil_eq, h0]
    rw [hs, ht, acc_code, tokens]
    cases w with
    | none => obtain ⟨rfl, _⟩ := hn rfl; exact ⟨by simp [okTokens, gram], fun T hT _ => by simp at hT; subst hT; exact ⟨[], by simp, rfl⟩⟩
    | some w =>
      have := hk rfl; subst this
      refine ⟨by cases q <;> simp [okTokens, gram], fun T hT _ => ?_⟩
      split at hT <;> simp at hT; subst hT; exact ⟨[], by simp, by simp [encT, pre]⟩
  | cons b l ih =>
    intro n x i e q f w k t o h h0 hz hl hn hk
    obtain ⟨h1, h2, h3, _⟩ := h.cons
    simp only [List.mem_cons, not_or] at hz
    cases n with
    | zero => simp at hl
    | succ n =>
      have hb : ¬ (b.toUInt64 == 0) = true := by simp [zero8, Ne.symm hz.1]
      have hl : l.length ≤ n := by simpa using hl
      -- a byte that belongs to the word, or a quote: the word goes on or begins
      have word : ∀ (q' : Bool) (w' : Text) (g : List UInt8), next (code q w.isSome f (k + 1)) b.toUInt64 = code q' true f 1 → tokens q w (b :: l) = tokens q' (some w') l →
          tape (n + 1) x i (code q w.isSome f (k + 1)) o = tape n x (i + 1) (code q' true f 1) (o ++ g) → t :: w' = pre w t ++ g →
          acc (scan (n + 1) x i (code q w.isSome f (k + 1))) = okTokens f (k + 1) (tokens q w (b :: l)) ∧
          ∀ T, tokens q w (b :: l) = some T → gram f (k + 1) T = true → ∃ em, tape (n + 1) x i (code q w.isSome f (k + 1)) o = o ++ em ∧ encT t T = pre w t ++ em := by
        intro q' w' g e1 e2 e3 e4
        obtain ⟨i1, i2⟩ := ih n x (i + 1) e q' f (some w') 0 t (o ++ g) h3 h0 hz.2 hl (by simp) (fun _ => rfl)
        have hg : ∀ T, tokens q' (some w') l = some T → gram f (k + 1) T = gram f 1 T := fun T hT => by obtain ⟨u, T', q⟩ := tokens_word l _ _ _ hT; subst q; rfl
        rw [scan, h2, if_neg hb, e1, e2, e3]
        refine ⟨?_, fun T hT hgr => ?_⟩
        · rw [show code q' true f 1 = code q' (some w').isSome f ((0 : Fin 3) + 1) from rfl, i1]
          cases hT : tokens q' (some w') l with
          | none => rfl
          | some T => exact (hg T hT).symm
        · obtain ⟨em, j1, j2⟩ := i2 T hT (by show gram f 1 T = true; rw [← hg T hT]; exact hgr)
          exact ⟨g ++ em, by rw [← List.append_assoc]; exact j1, by rw [j2, ← List.append_assoc, ← e4]; rfl⟩
      -- a byte that ends the word: a space, `<`, `|`
      have ends : ∀ (f' : Bool) (k' : Fin 3) (m : List Token), next (code q w.isSome f (k + 1)) b.toUInt64 = code false false f' (k' + 1) → tokens q w (b :: l) = (tokens false none l).map (w.toList.map .word ++ m ++ ·) →
          tape (n + 1) x i (code q w.isSome f (k + 1)) o = tape n x (i + 1) (code false false f' (k' + 1)) o → (∀ T, gram f (k + 1) (w.toList.map .word ++ m ++ T) = gram f' (k' + 1) T) → (∀ T, encT t (w.toList.map .word ++ m ++ T) = pre w t ++ encT (k'.1 + 1).toUInt8 T) →
          acc (scan (n + 1) x i (code q w.isSome f (k + 1))) = okTokens f (k + 1) (tokens q w (b :: l)) ∧
          ∀ T, tokens q w (b :: l) = some T → gram f (k + 1) T = true → ∃ em, tape (n + 1) x i (code q w.isSome f (k + 1)) o = o ++ em ∧ encT t T = pre w t ++ em := by
        intro f' k' m e1 e2 e3 e4 e5
        obtain ⟨i1, i2⟩ := ih n x (i + 1) e false f' none k' (k'.1 + 1).toUInt8 o h3 h0 hz.2 hl (fun _ => ⟨rfl, rfl⟩) (by simp)
        rw [scan, h2, if_neg hb, e1, e2, e3]
        refine ⟨?_, fun T hT hgr => ?_⟩
        · rw [show code false false f' (k' + 1) = code false (none : Option Text).isSome f' (k' + 1) from rfl, i1]
          cases tokens false none l with
          | none => rfl
          | some T => exact (e4 T).symm
        · cases hT' : tokens false none l with
          | none => rw [hT'] at hT; simp at hT
          | some T' =>
            rw [hT'] at hT; simp only [Option.map_some, Option.some.injEq] at hT; subst hT
            obtain ⟨em, j1, j2⟩ := i2 T' hT' (by rw [← e4]; exact hgr)
            exact ⟨em, j1, by rw [e5, j2]; rfl⟩
      -- a mistake
      have bad : next (code q w.isSome f (k + 1)) b.toUInt64 = 32 → (∀ T, tokens q w (b :: l) = some T → gram f (k + 1) T = false) →
          acc (scan (n + 1) x i (code q w.isSome f (k + 1))) = okTokens f (k + 1) (tokens q w (b :: l)) ∧
          ∀ T, tokens q w (b :: l) = some T → gram f (k + 1) T = true → ∃ em, tape (n + 1) x i (code q w.isSome f (k + 1)) o = o ++ em ∧ encT t T = pre w t ++ em := by
        intro e1 e2; rw [scan, h2, if_neg hb, e1, scan_bad]
        refine ⟨?_, fun T hT hg => by rw [e2 T hT] at hg; simp at hg⟩
        cases hT : tokens q w (b :: l) with
        | none => rfl
        | some T => rw [okTokens, e2 T hT]; rfl
      have hnext := next_code b q w.isSome f k
      have htape : tape (n + 1) x i (code q w.isSome f (k + 1)) o = tape n x (i + 1) (after1 q w.isSome f (k + 1) b) (o ++ ((if !w.isSome && (b == 39 || !stops b) then [(k.1 + 1).toUInt8] else []) ++ if b != 39 && (q || !stops b) then [b] else [])) := by
        rw [tape]; simp only [h2]; rw [if_neg hb, opens_code, inside_code, hnext]
        cases (!w.isSome && (b == 39 || !stops b)) <;> cases (b != 39 && (q || !stops b)) <;> simp [put, tag_code]
      rw [after1] at hnext htape
      by_cases c1 : b = 39
      · subst c1
        refine word (!q) (w.getD []) (if w.isSome then [] else [t]) ?_ (by rw [tokens_cons, if_pos rfl]) ?_ ?_
        · rw [hnext, if_pos rfl]; cases w with
          | none => rfl
          | some w => rw [hk rfl]; rfl
        · rw [htape, if_pos rfl]; cases w with
          | none => rw [(hn rfl).2]; rfl
          | some w => rw [hk rfl]; rfl
        · cases w <;> simp [pre]
      · rw [if_neg c1] at hnext htape
        by_cases c2 : q = true
        · subst c2
          cases w with
          | none => exact absurd (hn rfl).1 (by simp)
          | some w =>
            have := hk rfl; subst this
            refine word true (w ++ [b]) [b] ?_ (by rw [tokens_cons, if_neg c1, if_pos rfl]; rfl) ?_ (by simp [pre])
            · rw [hnext, if_pos rfl]; rfl
            · rw [htape, if_pos rfl]; simp [c1]
        · have c2 : q = false := by simpa using c2
          subst c2; simp only [Bool.false_eq_true, if_false, Bool.false_or] at hnext htape
          by_cases c3 : b = 32
          · subst c3
            refine ends f k [] (by rw [hnext]; rfl) ?_ (by rw [htape]; simp [stops]) (fun T => ?_) (fun T => ?_)
            · rw [tokens_cons, if_neg (by decide), if_neg (by simp), if_pos rfl]; simp
            · cases w with
              | none => rfl
              | some w => rw [hk rfl]; rfl
            · cases w with
              | none => rw [(hn rfl).2]; rfl
              | some w => rw [hk rfl]; simp [encT, pre]
          · rw [if_neg c3] at hnext htape
            by_cases c4 : b = 60
            · subst c4
              have ht : tokens false w (60 :: l) = (tokens false none l).map (w.toList.map .word ++ [.less] ++ ·) := by
                rw [tokens_cons, if_neg (by decide), if_neg (by simp), if_neg (by decide), if_pos rfl]; simp
              rw [if_pos rfl] at hnext htape
              by_cases c5 : (k.1 + 1 = 1 ∧ f = true)
              · rw [if_pos c5] at hnext htape
                obtain ⟨c5, rfl⟩ := c5; have c5 : k = 0 := by apply Fin.ext; simpa using c5
                subst c5
                refine ends false 1 [.less] hnext ht (by rw [htape]; simp [stops]) (fun T => ?_) (fun T => ?_)
                · cases w <;> simp [gram]
                · cases w <;> simp [encT, pre]
              · rw [if_neg c5] at hnext
                refine bad hnext fun T hT => ?_
                rw [ht] at hT; simp only [Option.map_eq_some_iff] at hT; obtain ⟨T', _, rfl⟩ := hT
                cases w with
                | none => simp [gram]; intro z z'; exact absurd ⟨by rw [z]; rfl, z'⟩ c5
                | some w => simp [gram]; intro z'; exact absurd ⟨by rw [hk rfl]; rfl, z'⟩ c5
            · rw [if_neg c4] at hnext htape
              by_cases c6 : b = 124
              · subst c6
                have ht : tokens false w (124 :: l) = (tokens false none l).map (w.toList.map .word ++ [.pipe] ++ ·) := by
                  rw [tokens_cons, if_neg (by decide), if_neg (by simp), if_neg (by decide), if_neg (by decide), if_pos rfl]; simp
                rw [if_pos rfl] at hnext htape
                by_cases c5 : k.1 + 1 = 1
                · rw [if_pos c5] at hnext htape
                  have c5 : k = 0 := by apply Fin.ext; simpa using c5
                  subst c5
                  refine ends false 2 [.pipe] hnext ht (by rw [htape]; simp [stops]) (fun T => ?_) (fun T => ?_)
                  · cases w <;> simp [gram]
                  · cases w <;> simp [encT, pre]
                · rw [if_neg c5] at hnext
                  refine bad hnext fun T hT => ?_
                  rw [ht] at hT; simp only [Option.map_eq_some_iff] at hT; obtain ⟨T', _, rfl⟩ := hT
                  cases w with
                  | none => simp [gram]; intro z; exact absurd (by rw [z]; rfl) c5
                  | some w => exact absurd (by rw [hk rfl]; rfl) c5
              · rw [if_neg c6] at hnext htape
                have hs : stops b = false := by simp [stops, c3, c4, c6]
                refine word false (w.getD [] ++ [b]) (if w.isSome then [b] else [t, b]) ?_ (by rw [tokens_cons, if_neg c1, if_neg (by simp), if_neg c3, if_neg c4, if_neg c6]) ?_ ?_
                · rw [hnext]; cases w with
                  | none => rfl
                  | some w => rw [hk rfl]; rfl
                · rw [htape]; cases w with
                  | none => rw [(hn rfl).2]; simp [hs, c1]
                  | some w => rw [hk rfl]; simp [hs, c1]
                · cases w <;> simp [pre]

/-! ## The empty line -/
/-- a state that `scan` can be in -/
def Valid (s : UInt64) : Prop := s = 32 ∨ ∃ (q w f : Bool) (k : Fin 3), s = code q w f (k + 1) ∧ (w = true → k = 0) ∧ (w = false → q = false)
theorem after1_valid : ∀ (b : UInt8) (q w f : Bool) (k : Fin 3), (w = true → k = 0) → (w = false → q = false) → Valid (after1 q w f (k + 1) b) := by
  intro b q w f k h1 h2; unfold after1
  split
  · cases w with
    | true => rw [h1 rfl]; exact .inr ⟨!q, true, f, 0, rfl, by simp, by simp⟩
    | false => exact .inr ⟨!q, true, f, 0, rfl, by simp, by simp⟩
  · split
    · exact .inr ⟨_, _, _, _, rfl, h1, h2⟩
    · split
      · exact .inr ⟨false, false, f, k, rfl, by simp, by simp⟩
      · split
        · split
          · exact .inr ⟨false, false, false, 1, rfl, by simp, by simp⟩
          · exact .inl rfl
        · split
          · split
            · exact .inr ⟨false, false, false, 2, rfl, by simp, by simp⟩
            · exact .inl rfl
          · split
            · exact .inr ⟨_, _, _, _, rfl, h1, h2⟩
            · exact .inr ⟨false, true, f, 0, rfl, by simp, by simp⟩
theorem after1_start : ∀ (b : UInt8) (q w f : Bool) (k : Fin 3), (w = true → k = 0) → (w = false → q = false) → after1 q w f (k + 1) b = 28 → code q w f (k + 1) = 28 ∧ b = 32 := allBytes (by decide +kernel)
theorem scan_start (l : Text) : ∀ (n : Nat) (x : List UInt8) (i e s : UInt64), Seg x i e l → rd x e = 0 → 0 ∉ l → l.length ≤ n → Valid s → (scan n x i s = 28 ↔ s = 28 ∧ ∀ b ∈ l, b = 32) := by
  induction l with
  | nil => intro n x i e s h h0 _ _ _; have : scan n x i s = s := by cases n <;> simp [scan, h.nil_eq, h0]
           rw [this]; simp
  | cons b l ih =>
    intro n x i e s h h0 hz hn hv; obtain ⟨h1, h2, h3, _⟩ := h.cons; simp only [List.mem_cons, not_or] at hz
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [scan, h2, if_neg (by simp [zero8, Ne.symm hz.1])]
      rcases hv with rfl | ⟨q, w, f, k, rfl, v1, v2⟩
      · rw [next_bad, scan_bad]; simp
      · rw [next_code, ih n x _ e _ h3 h0 hz.2 (by simpa using hn) (after1_valid b q w f k v1 v2)]
        constructor
        · rintro ⟨g1, g2⟩; obtain ⟨g3, g4⟩ := after1_start b q w f k v1 v2 g1; exact ⟨g3, by simpa [g4] using g2⟩
        · rintro ⟨g1, g2⟩; simp at g2
          refine ⟨?_, g2.2⟩
          have : ∀ (q w f : Bool) (k : Fin 3), (w = false → q = false) → (w = true → k = 0) → code q w f (k + 1) = 28 → after1 q w f (k + 1) 32 = 28 := by decide +kernel
          rw [g2.1]; exact this q w f k v2 v1 g1
theorem tokens_empty (l : Text) : tokens false none l = some [] ↔ ∀ b ∈ l, b = 32 := by
  induction l with
  | nil => simp [tokens]
  | cons b l ih =>
    rw [tokens_cons]; by_cases c1 : b = 39
    · subst c1; simp only [if_true, Option.getD_none, Bool.not_false]
      constructor
      · intro h; obtain ⟨u, T, q⟩ := tokens_word _ _ _ _ h; simp at q
      · intro h; exact absurd (h 39 (by simp)) (by decide)
    · by_cases c3 : b = 32
      · subst c3; simp [ih]
      · simp only [c1, if_false, Bool.false_eq_true, c3]
        constructor
        · intro h; exfalso; split at h
          · simp at h
          · split at h
            · simp at h
            · obtain ⟨u, T, q⟩ := tokens_word _ _ _ _ h; simp at q
        · intro h; exact absurd (h b (by simp)) c3

/-- the commands of a line: letters only, a file in the first one at most, and once -/
structure Cmds (cs : List ICmd) : Prop where
  letters : ∀ c ∈ cs, ∀ w ∈ c.tool :: c.items.map (·.2), ∀ b ∈ w, 32 ≤ b
  first : ∀ c ∈ cs.head?, fileCount c.items ≤ 1
  others : ∀ c ∈ cs.tail, fileCount c.items = 0
/-- **The line is read as the specification says.** -/
theorem parse_scan {x a e l} (h : Seg x a e l) (h0 : rd x e = 0) (hl : ∀ b ∈ l, 32 ≤ b) :
    (scan (len' x) x a 28 = 28 ↔ parse l = some []) ∧
    (acc (scan (len' x) x a 28) = false → scan (len' x) x a 28 ≠ 28 → parse l = none) ∧
    (acc (scan (len' x) x a 28) = true → ∃ c cs, Cmds (c :: cs) ∧ parse l = some ((c :: cs).map ICmd.cmd) ∧ ∀ o, tape (len' x) x a 28 o = o ++ tapeOf (c :: cs)) := by
  have hz : 0 ∉ l := fun q => absurd (hl 0 q) (by decide)
  have e28 : code false (none : Option Text).isSome true ((2 : Fin 3) + 1) = 28 := by decide
  have start := scan_start l (len' x) x a e 28 h h0 hz h.fuel (.inr ⟨false, false, true, 2, by decide, by simp, by simp⟩)
  have main := fun o => scan_tokens l (len' x) x a e false true none 2 3 o h h0 hz h.fuel (fun _ => ⟨rfl, rfl⟩) (by simp)
  simp only [e28] at main
  have hT : ∀ T, tokens false none l = some T → T ≠ [] → parse l = none ∨ ∃ c cs, parse l = some (c :: cs) := by
    intro T hT hne; rw [parse_tokens, hT]; simp only [Option.bind_some, if_neg hne]
    match T with
    | .word t :: T => cases hb : behind true ⟨t, [], none⟩ (T.splitOnP isPipe) with
      | none => exact .inl (by dsimp only; rw [hb]; rfl)
      | some p => exact .inr ⟨p.1, p.2, by dsimp only; rw [hb]; rfl⟩
    | [] => exact .inl rfl
    | .less :: _ => exact .inl rfl
    | .pipe :: _ => exact .inl rfl
  refine ⟨?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [start, ← tokens_empty]; simp only [true_and]
    constructor
    · intro q; rw [parse_tokens, q]; rfl
    · intro q; cases hk : tokens false none l with
      | none => rw [parse_tokens, hk] at q; simp at q
      | some T =>
        by_cases hne : T = []
        · rw [hne]
        · rcases hT T hk hne with z | ⟨c, cs, z⟩ <;> rw [q] at z <;> simp at z
  · rw [(main []).1] at h1; rw [parse_tokens]
    cases hk : tokens false none l with
    | none => rfl
    | some T =>
      rw [hk] at h1; simp only [Option.bind_some, okTokens] at h1 ⊢
      match T with
      | [] => exact absurd (start.2 ⟨rfl, (tokens_empty l).1 hk⟩) h2
      | .word t :: T =>
        have := behind_eq T.length T true ⟨t, [], none⟩ (Nat.le_refl _) rfl
        rw [gram] at h1; simp only [Option.isNone_none, Bool.and_self] at this; rw [if_neg (by rw [h1]; simp)] at this
        simp [this]
      | .less :: _ => simp
      | .pipe :: _ => simp
  · rw [(main []).1] at h1
    cases hk : tokens false none l with
    | none => rw [hk] at h1; simp [okTokens] at h1
    | some T =>
      rw [hk] at h1; simp only [okTokens] at h1
      match T with
      | [] => simp [gram] at h1
      | .less :: _ => simp [gram] at h1
      | .pipe :: _ => simp [gram] at h1
      | .word t :: T =>
        have := behind_eq T.length T true ⟨t, [], none⟩ (Nat.le_refl _) rfl
        have h1' := h1; rw [gram] at h1; simp only [Option.isNone_none, Bool.and_self] at this; rw [if_pos h1] at this
        obtain ⟨its, cs, k1, k2, k3, k4, k5⟩ := this
        have words : ∀ w : Text, w ∈ t :: its.map (·.2) ++ cs.flatMap (fun d => d.tool :: d.items.map (·.2)) → ∀ b ∈ w, 32 ≤ b := fun w hw b hb => by
          have : .word w ∈ (Token.word t :: T) := by
            simp only [List.cons_append, List.mem_cons] at hw ⊢
            rcases hw with hw | hw
            · exact .inl (by rw [hw])
            · exact .inr (k5 w hw)
          have := tokens_letters l _ _ _ hk w this b hb; simp at this; exact hl b this
        refine ⟨⟨t, its⟩, cs, ⟨fun c hc w hw => ?_, by simpa using k3, by simpa using k4⟩, ?_, fun o => ?_⟩
        · refine words w ?_
          rcases List.mem_cons.1 hc with rfl | hc
          · exact List.mem_append_left _ hw
          · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨c, hc, hw⟩)
        · rw [parse_tokens, hk]; simp only [Option.bind_some, reduceCtorEq, if_false, k1]; rfl
        · obtain ⟨em, j1, j2⟩ := (main o).2 _ hk h1'
          rw [j1]; congr 1
          have : em = encT 3 (.word t :: T) := by rw [j2]; rfl
          rw [this, encT, k2]; simp [tapeOf, ICmd.enc]
end Step
