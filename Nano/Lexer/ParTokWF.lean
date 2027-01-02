/- Nano/Lexer/ParTokWF: `TokWF ts`, the token-buffer well-formedness hypothesis of `ParInv.ParserSound`; derived from
the lexer spec (`lexes_tokWF`, MainTokWF.lean; `ds_tokWF`, DsTok.lean).  List-level mirror of the heap relation
`ParInv.TokAt`: keywords (okTag, ≠ 5, ≠ 14), numerals `5, b₀..b₇` (words < 256), identifiers `14, (1, c)*, 0` (≥ 1 character). -/
import Nano.Parser.ParSpec
namespace ParSpec

theorem flat2_len' : ∀ nm : List UInt64, (nm.flatMap (fun c => [1, c])).length = 2 * nm.length
  | [] => rfl
  | c :: t => by rw [List.flatMap_cons, List.length_append, flat2_len' t]; simp; omega

/-- the words of nano's prelude that are tokens of their own: rd len len' put bnew bsize bget bset bpush Buf -/
def preW : List (List UInt8) :=
  [[114, 100],
   [108, 101, 110],
   [108, 101, 110, 39],
   [112, 117, 116],
   [98, 110, 101, 119],
   [98, 115, 105, 122, 101],
   [98, 103, 101, 116],
   [98, 115, 101, 116],
   [98, 112, 117, 115, 104],
   [66, 117, 102]]
/-- a name token the parser may get: some letters, each a byte, and not a prelude word.  The emitter needs it (Nano/Expr/AcceptP.lean): it writes names as strings -/
abbrev NmOK (nm : List UInt64) : Prop := nm ≠ [] ∧ (∀ c ∈ nm, c.toNat < 256) ∧ nm ∉ preW.map (·.map UInt8.toUInt64)
/-- a name token of a source text: also no dot -/
abbrev NmND (nm : List UInt64) : Prop := NmOK nm ∧ ∀ c ∈ nm, c ≠ 46

/-- token words and the tokens they stand for; every word of a whole token satisfies `T`, every name `P` -/
inductive TokG (T : Nat → Bool) (P : List UInt64 → Prop) : List UInt64 → List Tok → Prop
  | nil : TokG T P [] []
  | kw {r : List UInt64} {toks : List Tok} (t : UInt64) : t ≠ 5 → t ≠ 14 → T t.toNat = true → TokG T P r toks →
      TokG T P (t :: r) (.k t.toNat :: toks)
  | num {r : List UInt64} {toks : List Tok} (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → TokG T P r toks →
      TokG T P (5 :: bs ++ r) (.num (bytesVal (bs.map UInt64.toNat)) :: toks)
  | id {r : List UInt64} {toks : List Tok} (nm : List UInt64) : P nm → TokG T P r toks →
      TokG T P (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r) (.id (nm.map UInt64.toNat) :: toks)

/-- the tags of the types stage's output: a source text's, the conversions 129 .. 134 (`BldSpec.dot8`, `bld`) and `UInt32`, 135 -/
def okTagB (t : Nat) : Bool := okTag t || (decide (129 ≤ t) && decide (t ≤ 135))
theorem okTagB_M {t : Nat} (h : okTagB t = true) : okTagM t = true := by
  unfold okTagB at h; unfold okTagM; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact h.elim (fun h => .inl (.inl h)) .inr
/-- what the parser proofs ask for -/
abbrev TokM := TokG okTagM NmOK
/-- the same without the marked `def` -/
abbrev TokL := TokG okTagB NmOK
/-- the tokens of a source text (`DsSpec.ds_id`) -/
abbrev TokS := TokG okTag NmOK
/-- what the desugar stages give: no name has a dot -/
abbrev TokD := TokG okTagB NmND

theorem TokG.mono {T : Nat → Bool} {P Q : List UInt64 → Prop} (hPQ : ∀ nm, P nm → Q nm) {ts : List UInt64} {toks : List Tok} (h : TokG T P ts toks) : TokG T Q ts toks := by
  induction h with
  | nil => exact .nil
  | kw t h5 h14 hok _ ih => exact .kw t h5 h14 hok ih
  | num bs h8 hb _ ih => exact .num bs h8 hb ih
  | id nm hn _ ih => exact .id nm (hPQ nm hn) ih

theorem TokG.toM {P : List UInt64 → Prop} {ts : List UInt64} {toks : List Tok} (h : TokG okTagB P ts toks) : TokG okTagM P ts toks := by
  induction h with
  | nil => exact .nil
  | kw t h5 h14 hok _ ih => exact .kw t h5 h14 (okTagB_M hok) ih
  | num bs h8 hb _ ih => exact .num bs h8 hb ih
  | id nm hn _ ih => exact .id nm hn ih

/-- the token buffer decodes (as `TokM`) to some token list -/
def TokWF (ts : List UInt64) : Prop := ∃ toks, TokM ts toks
/-- the same with no dot in a name -/
def TokWFD (ts : List UInt64) : Prop := ∃ toks, TokD ts toks
theorem TokWFD.wf {ts : List UInt64} (h : TokWFD ts) : TokWF ts := let ⟨toks, ht⟩ := h; ⟨toks, (ht.mono fun _ hn => hn.1).toM⟩


theorem idn_flat (r : List Nat) : ∀ nm : List UInt64,
    idn ((nm.flatMap (fun c => [1, c])).map UInt64.toNat ++ 0 :: r) = some (nm.map UInt64.toNat, r)
  | [] => rfl
  | c :: t => by simp [idn, idn_flat r t]

theorem toNat_ne {t : UInt64} {n : Nat} (hn : n < 2 ^ 64) (h : t ≠ n.toUInt64) : t.toNat ≠ n := by
  intro e; apply h; apply UInt64.toNat_inj.mp; simp; omega

theorem detokA_of {r : List UInt64} {toks : List Tok} {P : List UInt64 → Prop} (ht : TokG okTagM P r toks) :
    ∀ f acc, r.length ≤ f → detokA f (r.map UInt64.toNat) acc = some (acc.reverse ++ toks) := by
  induction ht with
  | nil => intro f acc _; cases f <;> simp [detokA]
  | @kw r toks t h5 h14 hok _ ih =>
    intro f acc hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have a5 : t.toNat ≠ 5 := toNat_ne (by decide) h5
    have a14 : t.toNat ≠ 14 := toNat_ne (by decide) h14
    simp only [List.map_cons, detokA, a5, a14, hok, ite_false, ite_true]
    rw [ih f _ (by simp at hf; omega)]; simp
  | @num r toks bs h8 _ _ ih =>
    intro f acc hf
    simp only [List.length_cons, List.length_append, h8] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have e1 : (bs.map UInt64.toNat ++ r.map UInt64.toNat).drop 8 = r.map UInt64.toNat := List.drop_left' (by simp [h8])
    have e2 : (bs.map UInt64.toNat ++ r.map UInt64.toNat).take 8 = bs.map UInt64.toNat := List.take_left' (by simp [h8])
    simp only [List.map_cons, List.map_append, List.cons_append, detokA, show ((5 : UInt64).toNat = 5) from rfl, ite_true, List.length_append,
      List.length_map, h8, show 8 ≤ 8 + r.length by omega, e1, e2]
    rw [ih f _ (by omega)]; simp
  | @id r toks nm _ _ ih =>
    intro f acc hf
    simp only [List.length_cons, List.length_append, flat2_len'] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_cons, List.map_append, List.cons_append, detokA, show ((14 : UInt64).toNat = 14) from rfl, show ((0 : UInt64).toNat = 0) from rfl,
      ite_true, show ¬ (14 = 5) by decide, ite_false, idn_flat, Option.bind_some]
    rw [ih f _ (by omega)]; simp

/-- the token buffer's `TokL` decoding is ParSpec's `tokens` -/
theorem tokens_of {ts : List UInt64} {toks : List Tok} {P : List UInt64 → Prop} (ht : TokG okTagM P ts toks) : tokens ts = some toks := by
  have := detokA_of ht (ts.length + 1) [] (by omega)
  simpa [tokens, detok] using this

end ParSpec
