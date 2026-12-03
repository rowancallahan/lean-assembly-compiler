import Depfree.NKLex
import Nano.Lexer.DsSpec

/-! DEPFREE front-end certificate: the whole-source checks `noNilLet` and `numOkP` compose over chunks / defs, so the
kernel checks them piece by piece (`tokens` composes by `SrcLink.tokens_app`). `noNilLet` looks ahead from a `let`
past the next token and 5 more words; `nnlS` is `noNilLet` plus "that lookahead stays inside the chunk", which makes
a chunk's verdict independent of what follows it. -/

namespace ExprLeanNK
open ParSpec SrcLink ExprSpec DsSpec

theorem identTok_app (m : List UInt64) : ∀ (l : List UInt64) {w r : List UInt64}, identTok l = some (w, r) →
    identTok (l ++ m) = some (w, r ++ m) := by
  intro l
  induction l using identTok.induct with
  | case1 r0 => intro w r h; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | case2 b r0 ih =>
    intro w r h
    simp only [identTok] at h
    obtain ⟨⟨n', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    simp only [List.cons_append, identTok, ih h1, Option.map_some]
  | case3 l h0 h1 => intro w r h; rw [identTok] at h; · cases h
                     all_goals assumption

theorem splitTok_app (b : List UInt64) {a t r : List UInt64} (h : splitTok a = some (t, r)) :
    splitTok (a ++ b) = some (t, r ++ b) := by
  cases a with
  | nil => simp [splitTok] at h
  | cons k x =>
    simp only [splitTok, List.cons_append] at h ⊢
    split at h
    · rw [if_pos ‹_›]; split at h
      · rename_i h8
        rw [if_pos (by simp; omega), List.drop_append_of_le_length h8, List.take_append_of_le_length h8]
        simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
      · cases h
    · rw [if_neg ‹_›]; split at h
      · rw [if_pos ‹_›]
        obtain ⟨⟨n', r'⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
        simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
        simp only [identTok_app b x h1, Option.map_some]
      · rw [if_neg ‹_›]; simp only [Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩

/-- after the token `a`, a `let` is followed by a whole token and, if that is a name, by 5 more words that are not
`:= []` -/
def letSafe (a r : List UInt64) : Bool :=
  !(a == [2]) || (match splitTok r with
    | some (n, r') => !(n.head? == some 14) || (decide (5 ≤ r'.length) && !nilAt r')
    | none => false)

/-- `noNilLet` with the lookahead inside the list (fuel 0 suffices for the empty list) -/
def nnlS : Nat → List UInt64 → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f + 1, c :: r => match splitTok (c :: r) with
    | none => false
    | some (a, r') => letSafe a r' && nnlS f r'

theorem letSafe_app (b : List UInt64) {a r : List UInt64} (h : letSafe a r = true) :
    (a == [2] && (match splitTok (r ++ b) with
      | some (n, r') => n.head? == some 14 && nilAt r' | none => false)) = false := by
  unfold letSafe at h
  cases hA : (a == [2])
  · rfl
  · rw [hA] at h
    cases hs : splitTok r with
    | none => rw [hs] at h; simp at h
    | some p =>
      obtain ⟨n, r'⟩ := p
      rw [hs] at h; rw [splitTok_app b hs]
      dsimp only at h ⊢
      cases hn : (n.head? == some 14)
      · rfl
      · rw [hn] at h; simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at h
        simp only [Bool.true_and]
        unfold nilAt at h ⊢
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length h.1]; exact h.2

theorem nnl_mono : ∀ (f k : Nat) (a : List UInt64), noNilLet f a = true → noNilLet (f + k) a = true
  | 0, _, _, h => by simp [noNilLet] at h
  | f + 1, k, [], _ => by rw [show f + 1 + k = (f + k) + 1 by omega]; simp [noNilLet]
  | f + 1, k, c :: r, h => by
    rw [show f + 1 + k = (f + k) + 1 by omega]
    rw [noNilLet] at h ⊢
    cases hs : splitTok (c :: r) with
    | none => rw [hs] at h; cases h
    | some p =>
      rw [hs] at h; simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, nnl_mono f k _ h.2⟩
    all_goals (intro hh; cases hh)

/-- **one self-contained chunk, then the rest** -/
theorem nnl_app : ∀ (f g : Nat) (a b : List UInt64), nnlS f a = true → noNilLet g b = true →
    noNilLet (f + g) (a ++ b) = true
  | 0, g, [], b, _, h2 => by simpa using h2
  | f + 1, g, [], b, _, h2 => by have := nnl_mono g (f + 1) b h2; rwa [Nat.add_comm] at this
  | 0, _, _ :: _, _, h, _ => by simp [nnlS] at h
  | f + 1, g, c :: r, b, h, h2 => by
    rw [show f + 1 + g = (f + g) + 1 by omega]
    simp only [nnlS] at h
    cases hs : splitTok (c :: r) with
    | none => rw [hs] at h; cases h
    | some p =>
      obtain ⟨t, r'⟩ := p
      rw [hs] at h; simp only [Bool.and_eq_true] at h
      have hs' := splitTok_app b hs
      rw [List.cons_append] at hs' ⊢
      rw [noNilLet, hs']; simp only
      rw [nnl_app f g r' b h.2 h2, Bool.and_true]
      · exact congrArg (!·) (letSafe_app b h.1)
      · intro hh; cases hh

/-- the chaining step of the generated certificate (as `lex_cons`) -/
theorem nnl_cons {f F : Nat} {x X : List UInt64} (h1 : nnlS f x = true) (h2 : noNilLet F X = true) :
    noNilLet (f + F) (x ++ X) = true := nnl_app f F x X h1 h2

theorem nnl_fuel {f F : Nat} {x : List UInt64} (h : noNilLet f x = true) (hf : f ≤ F) : noNilLet F x = true := by
  have := nnl_mono f (F - f) x h
  rwa [show f + (F - f) = F by omega] at this

theorem all_cons' {α : Type} {p : α → Bool} {a : α} {l : List α} (h1 : p a = true) (h2 : l.all p = true) :
    (a :: l).all p = true := by simp [h1, h2]

/-- one def of `emitAllL`: annotate (consuming side flags), emit; the entry and the flags left -/
def emStep (ds : List DefI) (i : Nat) (n : List Nat) (da : DefA) (st : Sd) : Option ((String × X × X) × Sd) :=
  if da.id ≠ i then none else
  match annot da.body st with
  | none => none
  | some (b, st') => match ds[i]? with
    | none => none
    | some di => match emitDef ds (fun s => n.contains s) di b with
      | none => none
      | some (t, v) => some ((nameS di.name, t, v), st')

/-- **`emitAllL` composes def by def** -/
theorem emitAllL_step {ds : List DefI} {i : Nat} {n : List Nat} {ns : List (List Nat)} {da : DefA} {as : List DefA}
    {st st' : Sd} {e : String × X × X} {rest : List (String × X × X)} (h : emStep ds i n da st = some (e, st'))
    (h2 : emitAllL ds (i + 1) ns as st' = some rest) : emitAllL ds i (n :: ns) (da :: as) st = some (e :: rest) := by
  unfold emStep at h
  unfold emitAllL
  by_cases hi : da.id ≠ i
  · rw [if_pos hi] at h; cases h
  · rw [if_neg hi] at h ⊢
    cases ha : annot da.body st with
    | none => rw [ha] at h; cases h
    | some p =>
      obtain ⟨b, s1⟩ := p
      rw [ha] at h; dsimp only at h
      cases hd : ds[i]? with
      | none => rw [hd] at h; cases h
      | some di =>
        rw [hd] at h; dsimp only at h
        cases he : emitDef ds (fun s => n.contains s) di b with
        | none => rw [he] at h; cases h
        | some q =>
          obtain ⟨t, v⟩ := q
          rw [he] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          simp only [List.contains_eq_mem] at he
          simp [he, h2]

end ExprLeanNK
