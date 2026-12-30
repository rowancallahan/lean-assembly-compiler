/- Nano/Lexer/StrVal: two facts about the text stage's specification (StrSpec.lean), for every program: no name of a program contains the byte `"`, with which the hidden names start (`step_names`),
and the numbers of a text give back its bytes (`run_eq`).  Testing/notes/TEXTS.md. -/
import Nano.Lexer.StrSound
import Nano.Lexer.Lex2Spec
set_option linter.unusedVariables false
namespace StrSpec
open LexSpec

/-! ### hidden names -/
theorem isW_ne (b : UInt8) (h : isW b = true) : b ≠ 34 := by rintro rfl; revert h; decide
theorem all_ne {l : List UInt8} : ∀ b ∈ l.takeWhile isW, b ≠ 34 := fun b h => isW_ne b (by
  induction l with
  | nil => simp at h
  | cons a l ih => rw [List.takeWhile_cons] at h; split at h
                   · rcases List.mem_cons.1 h with rfl | h
                     · assumption
                     · exact ih h
                   · simp at h)
theorem flat_ne {n : List UInt8} (h : ∀ b ∈ n, b ≠ 34) : (34 : UInt64) ∉ n.flatMap fun b => [1, b.toUInt64] := by
  intro m; obtain ⟨b, hb, hm⟩ := List.mem_flatMap.1 m
  simp at hm; exact h b hb (UInt8.toUInt64_inj.1 hm.symm)
/-- **no name of a program, no name of a `namespace` or `end` line, contains the byte `"`**: what one step of the lexer writes, if it writes a name -/
theorem step_names {l r : List UInt8} {e : W} (h : step l = some (e, r)) (hn : e.head? = some 14 ∨ e.head? = some 48 ∨ e.head? = some 49) : (34 : UInt64) ∉ e := by
  match l, h with
  | c :: s, h =>
    simp only [step] at h
    have nil : ∀ {e : W}, e = [] → ¬ (e.head? = some 14 ∨ e.head? = some 48 ∨ e.head? = some 49) := by rintro _ rfl; simp
    by_cases i1 : ((c == 32 && s.head? != some 46) || c == 10 || (c == 13 && s.head? == some 10)) = true
    · rw [ite_eq_left i1] at h; cases h; simp
    rw [ite_eq_right i1] at h
    by_cases i2 : (c == 45 && s.head? == some 45) = true
    · rw [ite_eq_left i2] at h; cases h; simp
    rw [ite_eq_right i2] at h
    by_cases i3 : (c == 45 && s.head? == some 62) = true
    · rw [ite_eq_left i3] at h; cases h; simp at hn
    rw [ite_eq_right i3] at h
    split at h
    · obtain ⟨t, -, he⟩ := Option.bind_eq_some_iff.1 h
      have : e = [] := by split at he <;> simp_all
      rw [this]; simp
    split at h
    · obtain ⟨t, -, he⟩ := Option.bind_eq_some_iff.1 h
      have : e = [] := by split at he <;> simp_all
      rw [this]; simp
    split at h
    · obtain ⟨⟨w, t⟩, -, he⟩ := Option.map_eq_some_iff.1 h
      cases he; simp at hn
    split at h
    · unfold charNum at h
      obtain ⟨⟨b, r1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
      simp only at h
      generalize (if TONAT.isPrefixOf r1.tail = true then TONAT else TOU64) = z at h
      split at h
      · cases h; simp at hn
      · cases h
    split at h
    · rename_i s k hf
      cases h
      have := List.mem_of_find?_eq_some hf
      have := (by decide : ∀ p ∈ opTable, p.2 ≠ 34) _ this
      simpa using fun e => this e.symm
    split at h
    · split at h
      · cases h; simp at hn
      · split at h
        · cases h; simp at hn
        · cases h
    split at h
    · split at h
      · cases h
      split at h
      · obtain ⟨⟨n, e'⟩, hs, he⟩ := Option.map_eq_some_iff.1 h
        cases he
        have : n = (List.dropWhile (· == 32) (List.dropWhile isW (c :: s))).takeWhile isW := by
          unfold scopeLine at hs; simp only at hs
          rcases NanoMain.if_some hs with ⟨-, h⟩ | ⟨-, h⟩ <;> cases h; rfl
        have f := flat_ne (n := n) (by rw [this]; exact all_ne)
        unfold scopeTok; split
        · split <;> simp
        · split <;> simpa using f
      split at h
      · split at h
        · cases h; simp
        · cases h
      split at h
      · cases h
      cases h
      split
      · rename_i k hk
        have : k = 14 ∨ k = 48 ∨ k = 49 := by revert hn; rw [hk]; simp
        rcases this with rfl | rfl | rfl <;> decide
      · have f := flat_ne (n := (c :: s).takeWhile isW) all_ne
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
        exact ⟨by decide, f, by decide⟩
    · cases h

/-! ### the bytes of a text -/
/-- the value of a numeral token's 8 words, the lowest byte first -/
def val : W → UInt64
  | [] => 0
  | b :: r => b + (val r <<< 8)
/-- what the hidden def `"b` computes (`PRE`): the bytes of `s` up to the first 0 -/
def bM : Nat → UInt64 → List UInt8 → List UInt8
  | 0, _, o => o
  | n + 1, s, o => if s == 0 then o else bM n (s >>> 8) (o ++ [s.toUInt8])
/-- what `"w` computes -/
def wM (o : List UInt8) (a b c d : UInt64) : List UInt8 := bM 8 d (bM 8 c (bM 8 b (bM 8 a o)))
/-- what the calls `opens f w`, `o`, `blocks f w` compute: `"w` on the numbers `num`, the first block innermost -/
def run : Nat → W → List UInt8 → List UInt8
  | 0, _, o => o
  | f + 1, w, o => if w = [] then o else run f (w.drop 32) (wM o (val (num w).tail) (val (num (w.drop 8)).tail) (val (num (w.drop 16)).tail) (val (num (w.drop 24)).tail))

theorem val_div (b : UInt64) (x : UInt64) (h : b.toNat < 256) (hx : x.toNat < 2 ^ 56) : (b + (x <<< 8)) >>> 8 = x ∧ (b + (x <<< 8)).toUInt8 = b.toUInt8 ∧ (b + (x <<< 8)).toNat = b.toNat + 256 * x.toNat := by
  have e : (b + (x <<< 8)).toNat = b.toNat + 256 * x.toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_eq]; omega
  refine ⟨UInt64.toNat_inj.1 ?_, UInt8.toNat_inj.1 ?_, e⟩
  · rw [UInt64.toNat_shiftRight, e]; simp [Nat.shiftRight_eq_div_pow]; omega
  · simp [e]; omega
theorem val_lt : ∀ (w : W), (∀ c ∈ w, c.toNat < 256) → w.length ≤ 8 → (val w).toNat < 256 ^ w.length
  | [], _, _ => by simp [val]
  | b :: w, h, hl => by
    have i := val_lt w (fun c hc => h c (by simp [hc])) (by simp at hl; omega)
    have l : w.length ≤ 7 := by simpa using hl
    have p : 256 ^ w.length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) l
    have := (val_div b (val w) (h b (by simp)) (by omega)).2.2
    have hb := h b (by simp)
    show (b + (val w <<< 8)).toNat < _
    rw [this, List.length_cons, Nat.pow_succ]; omega
/-- eight bytes: `w` without a 0, then zeros -/
theorem bM_eq : ∀ (n : Nat) (w : W) (k : Nat) (o : List UInt8), (∀ c ∈ w, c.toNat < 256 ∧ c ≠ 0) → w.length + k ≤ 8 → w.length ≤ n → bM n (val (w ++ List.replicate k 0)) o = o ++ w.map UInt64.toUInt8
  | n, [], k, o, _, _, _ => by
    have z : ∀ k, val (List.replicate k 0) = 0 := by intro k; induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ]; show (0 : UInt64) + (val _ <<< 8) = 0; rw [ih]; rfl
    cases n <;> simp [bM, z]
  | 0, _ :: _, _, _, _, _, h => by simp at h
  | n + 1, b :: w, k, o, h, hk, hn => by
    simp only [List.length_cons] at hk hn
    have hr : ∀ c ∈ w ++ List.replicate k (0 : UInt64), c.toNat < 256 := by
      intro c hc; rcases List.mem_append.1 hc with hc | hc
      · exact (h c (by simp [hc])).1
      · rw [(List.mem_replicate.1 hc).2]; decide
    have l := val_lt _ hr (by simp; omega)
    have p : 256 ^ (w ++ List.replicate k (0 : UInt64)).length ≤ 256 ^ 7 := Nat.pow_le_pow_right (by decide) (by simp; omega)
    obtain ⟨hb, h0⟩ := h b (by simp)
    obtain ⟨d1, d2, d3⟩ := val_div b (val (w ++ List.replicate k 0)) hb (by omega)
    show (if (b + (val (w ++ List.replicate k 0) <<< 8)) == 0 then o else bM n ((b + (val (w ++ List.replicate k 0) <<< 8)) >>> 8) (o ++ [(b + (val (w ++ List.replicate k 0) <<< 8)).toUInt8])) = _
    have ne : ¬ ((b + (val (w ++ List.replicate k 0) <<< 8)) == 0) = true := by
      intro e; have := congrArg UInt64.toNat (eq_of_beq e); rw [d3] at this
      exact h0 (UInt64.toNat_inj.1 (by simp at this ⊢; omega))
    rw [ite_eq_right ne, d1, d2, bM_eq n w k _ (fun c hc => h c (by simp [hc])) (by omega) (by omega)]; simp
theorem num_run (w : W) (o : List UInt8) (h : ∀ c ∈ w, c.toNat < 256 ∧ c ≠ 0) : bM 8 (val (num w).tail) o = o ++ (w.take 8).map UInt64.toUInt8 := by
  have e : (num w).tail = w.take 8 ++ List.replicate (8 - w.length) 0 := by
    simp only [num, List.tail_cons, List.take_append, List.take_replicate]; congr 2; omega
  rw [e]; exact bM_eq 8 _ _ o (fun c hc => h c (List.mem_of_mem_take hc)) (by simp; omega) (by simp; omega)
/-- **the calls of `arms` write the bytes of the text, and nothing else**; its bytes are not 0 (`LexSpec.text` refuses `\\0`) -/
theorem run_eq : ∀ (f : Nat) (w : W) (o : List UInt8), (∀ c ∈ w, c.toNat < 256 ∧ c ≠ 0) → w.length ≤ f → run f w o = o ++ w.map UInt64.toUInt8
  | 0, w, o, _, hl => by rw [List.eq_nil_of_length_eq_zero (by omega : w.length = 0)]; simp [run]
  | f + 1, w, o, h, hl => by
    unfold run
    by_cases e : w = []
    · rw [ite_eq_left e, e]; simp
    have l : 1 ≤ w.length := by cases w <;> simp at e ⊢
    have d : ∀ n, ∀ c ∈ w.drop n, c.toNat < 256 ∧ c ≠ 0 := fun n c hc => h c (List.mem_of_mem_drop hc)
    rw [ite_eq_right e, run_eq f _ _ (d 32) (by simp; omega)]
    unfold wM; rw [num_run _ _ h, num_run _ _ (d 8), num_run _ _ (d 16), num_run _ _ (d 24)]
    simp only [List.append_assoc, ← List.map_append]
    congr 2
    have s : ∀ n, w.drop n = (w.drop n).take 8 ++ w.drop (n + 8) := fun n => by rw [← List.drop_drop, List.take_append_drop]
    conv => rhs; rw [← List.drop_zero (l := w), s 0, s (0 + 8), s (0 + 8 + 8), s (0 + 8 + 8 + 8)]
    simp
/-- the texts of a program meet the assumption: no byte 0 -/
theorem text_ne : ∀ (f : Nat) {l r : List UInt8} {w : W}, LexSpec.text f l = some (w, r) → ∀ v r', textTok (w ++ r') = some (v, r') → ∀ c ∈ v, c.toNat < 256 ∧ c ≠ 0
  | 0, _, _, _, h, _, _, _ => by simp [LexSpec.text] at h
  | f + 1, l, r, w, h, v, r', hv => by
    unfold LexSpec.text at h
    split at h
    · cases h; simp [textTok] at hv; subst hv; simp
    obtain ⟨⟨b, r1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h; split at h
    · cases h
    rename_i hb
    obtain ⟨⟨w1, r2⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    simp only [List.cons_append, textTok] at hv
    obtain ⟨⟨v1, r3⟩, h3, h4⟩ := Option.map_eq_some_iff.1 hv
    cases h4
    intro c hc; rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨by simpa using b.toNat_lt, fun e => hb (UInt8.toUInt64_inj.1 e)⟩
    · exact text_ne f h1 _ _ h3 c hc
end StrSpec
