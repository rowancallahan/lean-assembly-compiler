/- Nano/Lexer/TokAt: lists of tokens and places in the text.  The specification of the small forms (`SmlSpec`) works on lists of tokens, the code on places in the buffer.
`TokIn t e i L`: the tokens of `t` from `i` to `e` are `L`; so a loop over places is a recursion over `L`.  `Tks L`: each of `L` is one whole token, so `L` is what `toks` finds in its
words (`toks_flat`, `tokIn_all`): a stage that keeps `Tks` can be followed by another one. -/
import Nano.Lexer.CtrSound
import Nano.Lexer.FunSound
import Nano.Lexer.SmlSpec
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-! ### whole tokens -/
def TkW (a : W) : Prop := ∀ r, splitTok (a ++ r) = some (a, r)
def Tks (L : List W) : Prop := ∀ a ∈ L, TkW a

theorem tks_nil : Tks [] := by simp [Tks]
theorem tks_cons {a : W} {L : List W} : Tks (a :: L) ↔ TkW a ∧ Tks L := by simp [Tks]
theorem tks_app {A B : List W} : Tks (A ++ B) ↔ Tks A ∧ Tks B := by simp only [Tks, List.mem_append, or_imp, forall_and]
theorem tkW_one {c : UInt64} (c5 : c ≠ 5) (c14 : c ≠ 14) : TkW [c] := fun r => by simp [splitTok, c5, c14]

theorem identTok_loc : ∀ {l w r : W}, identTok l = some (w, r) → ∀ r', identTok (w ++ r') = some (w, r')
  | [], _, _, h, _ => by simp [identTok] at h
  | [x], w, r, h, r' => by
    by_cases h0 : x = 0
    · subst h0; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · rw [identTok.eq_def] at h; split at h <;> simp_all
  | x :: b :: l, w, r, h, r' => by
    by_cases h0 : x = 0
    · subst h0; simp only [identTok, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
    · by_cases h1 : x = 1
      · subst h1
        simp only [identTok, Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨w', r1⟩, h2, rfl, rfl⟩ := h
        simp only [List.cons_append, identTok, identTok_loc h2 r', Option.map_some]
      · rw [identTok.eq_def] at h; split at h <;> simp_all

theorem splitTok_tkW {l a r : W} (h : splitTok l = some (a, r)) : TkW a := fun r' => by
  cases l with
  | nil => simp [splitTok] at h
  | cons k l =>
    simp only [splitTok] at h
    split at h
    · rename_i k5; subst k5
      split at h
      · rename_i h8; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        have hl : (l.take 8).length = 8 := by simp; omega
        simp only [List.cons_append, splitTok, ite_true, List.length_append, hl, show 8 ≤ 8 + r'.length by omega]
        rw [List.take_left' hl, List.drop_left' hl]
      · cases h
    · split at h
      · rename_i k5 k14; subst k14
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
        obtain ⟨⟨w, r1⟩, h2, rfl, rfl⟩ := h
        simp [splitTok, identTok_loc h2 r']
      · rename_i k5 k14; simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact tkW_one k5 k14 r'

theorem tkW_ne {a : W} (h : TkW a) : a ≠ [] := by rintro rfl; have := h []; simp [splitTok] at this

theorem toks_tks : ∀ (f : Nat) (ts : W) (L : List W), toks f ts = some L → L.flatten = ts ∧ Tks L
  | 0, _, _, h => by simp [toks] at h
  | _ + 1, [], _, h => by simp only [toks, Option.some.injEq] at h; subst h; exact ⟨rfl, tks_nil⟩
  | f + 1, x :: xs, L, h => by
    simp only [toks, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨a, r⟩, h1, L', h2, rfl⟩ := h
    obtain ⟨h3, h4⟩ := toks_tks f r L' h2
    exact ⟨by rw [List.flatten_cons, h3]; exact (splitTok_app h1).symm, tks_cons.2 ⟨splitTok_tkW h1, h4⟩⟩

theorem toks_flat : ∀ (L : List W) (f : Nat), Tks L → L.length < f → toks f L.flatten = some L
  | [], f + 1, _, _ => rfl
  | a :: L, f + 1, h, hf => by
    obtain ⟨h1, h2⟩ := tks_cons.1 h
    have e : ∃ x xs, (a :: L).flatten = x :: xs := by
      obtain ⟨x, xs, e⟩ := List.exists_cons_of_ne_nil (tkW_ne h1); exact ⟨x, xs ++ L.flatten, by simp [e]⟩
    obtain ⟨x, xs, e⟩ := e
    rw [e, toks, ← e]
    · simp only [List.flatten_cons, h1 L.flatten, Option.bind_some, toks_flat L f h2 (by simp at hf; omega), Option.map_some]
    · simp
  | _, 0, _, hf => by simp at hf

/-! ### the tokens between two places -/
def TokIn (t : Buf) (e : UInt64) : UInt64 → List W → Prop
  | i, [] => i = e
  | i, a :: L => i.toNat < t.length ∧ i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧ a = slice t i.toNat (t0 t i).toNat ∧ TokIn t e (t0 t i) L

theorem TokIn.le {e : UInt64} : ∀ {L : List W} {i : UInt64}, TokIn t e i L → i.toNat + L.length ≤ e.toNat
  | [], i, h => by cases h; simp
  | a :: L, i, h => by obtain ⟨-, h1, -, -, h2⟩ := h; have := h2.le; simp only [List.length_cons]; omega
theorem TokIn.end_le {e : UInt64} : ∀ {L : List W} {i : UInt64}, TokIn t e i L → i.toNat ≤ t.length → e.toNat ≤ t.length
  | [], i, h, hi => by cases h; exact hi
  | a :: L, i, h, _ => h.2.2.2.2.end_le h.2.2.1
theorem TokIn.lt {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) : i < e := by have := h.le; simp at this; exact UInt64.lt_iff_toNat_lt.2 (by omega)
theorem TokIn.head {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) : a.head? = some (bget t i) := by
  rw [h.2.2.2.1, slice_head t _ _ h.2.1 h.2.2.1, BufL.bget_eq_getD]
/-- a token that is one word -/
theorem TokIn.one (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) (c : UInt64) (c5 : c ≠ 5) (c14 : c ≠ 14) : a = [c] ↔ bget t i = c := by
  constructor
  · rintro rfl; simpa using h.head.symm
  · intro hc; rw [h.2.2.2.1, (t0_one t i T h.1 (hc ▸ c5) (hc ▸ c14)).2, hc]
/-- the words -/
theorem TokIn.flat {e : UInt64} : ∀ {L : List W} {i : UInt64}, TokIn t e i L → L.flatten = slice t i.toNat e.toNat
  | [], i, h => by cases h; simp [slice]
  | a :: L, i, h => by
    have h1 := h.2.2.2.2.flat; have h2 := h.2.2.2.2.le; have h3 := h.2.1
    rw [List.flatten_cons, h1, h.2.2.2.1]
    unfold slice
    rw [show e.toNat - i.toNat = ((t0 t i).toNat - i.toNat) + (e.toNat - (t0 t i).toNat) by omega, List.take_add, List.drop_drop]; congr 3; omega
theorem TokIn.app {e : UInt64} : ∀ {A B : List W} {i : UInt64}, TokIn t e i (A ++ B) ↔ ∃ m, TokIn t m i A ∧ TokIn t e m B
  | [], B, i => ⟨fun h => ⟨i, rfl, h⟩, fun ⟨_, h1, h2⟩ => by cases h1; exact h2⟩
  | a :: A, B, i => by
    simp only [List.cons_append, TokIn, TokIn.app (A := A)]
    exact ⟨fun ⟨h1, h2, h3, h4, m, h5, h6⟩ => ⟨m, ⟨h1, h2, h3, h4, h5⟩, h6⟩, fun ⟨m, ⟨h1, h2, h3, h4, h5⟩, h6⟩ => ⟨h1, h2, h3, h4, m, h5, h6⟩⟩

theorem tokIn_drop (T : t.length < 16777216) {e : UInt64} (he : e.toNat = t.length) : ∀ (L : List W) (i : UInt64), Tks L → i.toNat ≤ t.length → t.drop i.toNat = L.flatten → TokIn t e i L
  | [], i, _, hi, h => by
    have := congrArg List.length h; simp at this; exact UInt64.toNat_inj.1 (by omega)
  | a :: L, i, hL, hi, h => by
    obtain ⟨h1, h2⟩ := tks_cons.1 hL
    have hl : i.toNat < t.length := by
      have := congrArg List.length h; have := List.length_pos_iff.2 (tkW_ne h1); simp at *; omega
    have hs : splitTok (t.drop i.toNat) = some (a, L.flatten) := by rw [h]; exact h1 _
    have h0 : t0 t i ≠ 0 := fun h0 => by rw [t0_none t i T hl h0] at hs; cases hs
    obtain ⟨h3, h4, h5⟩ := t0_sound t i T hl h0
    rw [h5] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs
    exact ⟨hl, h3, h4, hs.1.symm, tokIn_drop T he L _ h2 h4 hs.2⟩
/-- a text of whole tokens -/
theorem tokIn_all {L : List W} (hL : Tks L) (T : L.flatten.length < 16777216) {e : UInt64} (he : e.toNat = L.flatten.length) : TokIn L.flatten e 0 L :=
  tokIn_drop T he L 0 hL (by simp) (by simp)
end SmlSpec
