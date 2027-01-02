/- Nano/Lexer/MainTokWF: the lexer spec's output is a well-formed token buffer (`ParSpec.TokWFD`, the hypothesis of
`ParInv.ParserSound`), up to the scope markers: `Lexes x ts → TokLX ts`. -/
import Nano.Lexer.ParTokWF
import Nano.Lexer.Lex2Spec
import Nano.Lexer.NlSpec

namespace NanoMain
open ParSpec

/-- the words of whole tokens that the stages before the types stage pass on: the parser's, and 100 to 120
(`{` `}` `⟨` `⟩`, `with`, `structure`, `where`, enums, `deriving` and `Bool`), which `TypSpec.tyDs` removes -/
def dsTag (k : Nat) : Bool := okTagB k || (decide (100 ≤ k) && decide (k ≤ 121))
theorem dsTag_le {k : Nat} (h : dsTag k = true) : (k ≤ 47) ∨ k = 60 ∨ ((100 ≤ k) ∧ (k ≤ 121)) ∨ ((129 ≤ k) ∧ (k ≤ 131)) := by
  unfold dsTag okTagB okTag at h; simp at h; omega

/-- the letters of a name: bytes, and not a prelude word.  `NmOK nm` is `nm ≠ [] ∧ NmB nm` -/
abbrev NmB (nm : List UInt64) : Prop := (∀ c ∈ nm, c.toNat < 256) ∧ nm ∉ preW.map (·.map UInt8.toUInt64)
/-- a name with a dot is no prelude word -/
theorem nmB_dot {nm : List UInt64} (h : ∀ c ∈ nm, c.toNat < 256) (hd : 46 ∈ nm) : NmB nm :=
  ⟨h, fun hp => absurd hd ((by decide : ∀ p ∈ preW.map (·.map UInt8.toUInt64), (46 : UInt64) ∉ p) _ hp)⟩

/-- `ParSpec.TokL` with these words -/
inductive TokT : List UInt64 → List Tok → Prop
  | nil : TokT [] []
  | kw {r : List UInt64} {toks : List Tok} (t : UInt64) : t ≠ 5 → t ≠ 14 → dsTag t.toNat = true → TokT r toks →
      TokT (t :: r) (.k t.toNat :: toks)
  | num {r : List UInt64} {toks : List Tok} (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → TokT r toks →
      TokT (5 :: bs ++ r) (.num (bytesVal (bs.map UInt64.toNat)) :: toks)
  | id {r : List UInt64} {toks : List Tok} (nm : List UInt64) : nm ≠ [] → NmB nm → TokT r toks →
      TokT (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r) (.id (nm.map UInt64.toNat) :: toks)
def TokTW (ts : List UInt64) : Prop := ∃ toks, TokT ts toks

/-- **every word is a byte** -/
theorem tokT_byte {ts : List UInt64} {toks : List Tok} (h : TokT ts toks) : ∀ w ∈ ts, w.toNat < 256 := by
  induction h with
  | nil => simp
  | kw t _ _ hk _ ih =>
    intro w hw; rcases List.mem_cons.1 hw with rfl | hw
    · have := dsTag_le hk; omega
    · exact ih w hw
  | num bs _ hb _ ih =>
    intro w hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · decide
    · exact hb w hw
    · exact ih w hw
  | id nm _ hb _ ih =>
    replace hb := hb.1
    intro w hw; simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | ⟨c, hc, rfl | rfl⟩ | rfl | hw
    · decide
    · decide
    · exact hb _ hc
    · decide
    · exact ih w hw

theorem op_tags : ∀ e ∈ LexSpec.opTable, e.2 ≠ 5 ∧ e.2 ≠ 14 ∧
    (dsTag e.2.toNat = true ∨ (e.2 = 52 ∨ e.2 = 53) ∨ (e.2 = 54 ∨ e.2 = 55 ∨ e.2 = 86 ∨ e.2 = 87 ∨ e.2 = 67) ∨ (60 ≤ e.2 ∧ e.2 ≤ 66) ∨ (71 ≤ e.2 ∧ e.2 ≤ 73) ∨
      (77 ≤ e.2 ∧ e.2 ≤ 85)) := by
  decide
theorem kw_tags : ∀ e ∈ LexSpec.kwTable, e.2 ≠ 5 ∧ e.2 ≠ 14 ∧ (dsTag e.2.toNat = true ∨ (71 ≤ e.2 ∧ e.2 ≤ 73) ∨ (e.2 = 89 ∨ e.2 = 122)) := by decide

theorem le8_spec (n : Nat) : (LexSpec.le8 n).length = 8 ∧ ∀ b ∈ LexSpec.le8 n, b.toNat < 256 := by
  refine ⟨by simp [LexSpec.le8], fun b hb => ?_⟩
  simp only [LexSpec.le8, List.mem_map, List.mem_range] at hb
  obtain ⟨i, -, rfl⟩ := hb
  have : n / 256 ^ i % 256 < 256 := Nat.mod_lt _ (by decide)
  simp [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : n / 256 ^ i % 256 < 2 ^ 64)]; omega

theorem lookup_mem {α β : Type} [BEq α] : ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → ∃ a', (a', b) ∈ l
  | [], _, _, h => by simp at h
  | (x, y) :: r, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · cases h; exact ⟨x, by simp⟩
    · obtain ⟨a', h'⟩ := lookup_mem r a b h; exact ⟨a', List.mem_cons_of_mem _ h'⟩

/-- a condition token (60-66) or a propositional spelling (77-83) -/
abbrev CmU (k : UInt64) : Prop := k ≤ 66 ∨ (77 ≤ k ∧ k ≤ 83)

/-- token words with the lexer's scope markers (`LexSpec.scopeTok`), pipeline tokens (52 `<|` `$`, 53 `|>`), operator tokens (54 `~~~`, 55 `.`), the tokens 86 (`::`) and 87 (`++`), the
condition tokens (60-66 and the propositional spellings 77-83), the `fun` tokens (71-73) and, if `p`, the token 84 (`=~`) between whole tokens: what `Lexes` produces (`TokLX`);
`PropSpec.props` refuses 84 (`DsSpec.props_tokWF`), `ValSpec.vals` removes 77 to 83 (`DsSpec.vals_tokWF`), `DsSpec.frame` the markers
(`DsSpec.frame_tokWF`), `OpSpec.ops` the operator tokens (`DsSpec.ops_tokWF`), `BldSpec.bld` the tokens 86 and 87 (`BldSpec.bld_tokWF`), `FunSpec.fnDs` the `fun` tokens (`DsSpec.fnDs_tokWF`), `PipeSpec.pipe` the pipeline tokens (`DsSpec.pipe_tokWF`), `DsSpec.cmpDs` the condition tokens
(`DsSpec.ds_tokWF`) -/
inductive TokLB (p : Bool) : List UInt64 → Prop
  | nil : TokLB p []
  | kw {r : List UInt64} (t : UInt64) : t ≠ 5 → t ≠ 14 → dsTag t.toNat = true → TokLB p r → TokLB p (t :: r)
  | num {r : List UInt64} (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → TokLB p r → TokLB p (5 :: bs ++ r)
  | id {r : List UInt64} (nm : List UInt64) : nm ≠ [] → NmB nm → TokLB p r → TokLB p (14 :: nm.flatMap (fun c => [1, c]) ++ 0 :: r)
  | sc {r : List UInt64} (o : Bool) (n : List UInt8) : TokLB p r → TokLB p (LexSpec.scopeTok o n ++ r)
  | pp {r : List UInt64} (t : UInt64) : (t = 52 ∨ t = 53) → TokLB p r → TokLB p (t :: r)
  | op {r : List UInt64} (t : UInt64) : (t = 54 ∨ t = 55 ∨ t = 86 ∨ t = 87 ∨ t = 67) → TokLB p r → TokLB p (t :: r)
  | cm {r : List UInt64} (t : UInt64) : 60 ≤ t → CmU t → TokLB p r → TokLB p (t :: r)
  | fn {r : List UInt64} (t : UInt64) : 71 ≤ t → t ≤ 73 → TokLB p r → TokLB p (t :: r)
  | pr {r : List UInt64} (t : UInt64) : p = true → 77 ≤ t → t ≤ 85 → TokLB p r → TokLB p (t :: r)
/-- what the lexer gives -/
abbrev TokLX := TokLB true
/-- without the propositional tokens -/
abbrev TokLM := TokLB false

/-- the two cases of an `if` that returns `some` (no `simp`, unlike `split at h`; the condition is not restated) -/
theorem if_some {α : Type} {p : Prop} [Decidable p] {a b : Option α} {c : α} (h : (if p then a else b) = some c) :
    (p ∧ (a = some c)) ∨ ((¬ p) ∧ (b = some c)) := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact .inl ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; exact .inr ⟨hp, h⟩

/-- **the words of one lexer step**: nothing, a token of `TokLB true`, a text `88 (1 b)* 0`, `String` 89, `puts` 122, or the five tokens of a character constant -/
inductive Pc : List UInt64 → Prop
  | nil : Pc []
  | kw (t : UInt64) : t ≠ 5 → t ≠ 14 → dsTag t.toNat = true → Pc [t]
  | num (bs : List UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → Pc (5 :: bs)
  | id (nm : List UInt64) : nm ≠ [] → NmB nm → Pc (14 :: nm.flatMap (fun c => [1, c]) ++ [0])
  | sc (o : Bool) (n : List UInt8) : Pc (LexSpec.scopeTok o n)
  | pp (t : UInt64) : (t = 52 ∨ t = 53) → Pc [t]
  | op (t : UInt64) : (t = 54 ∨ t = 55 ∨ t = 86 ∨ t = 87 ∨ t = 67) → Pc [t]
  | cm (t : UInt64) : 60 ≤ t → CmU t → Pc [t]
  | fn (t : UInt64) : 71 ≤ t → t ≤ 73 → Pc [t]
  | pr (t : UInt64) : 77 ≤ t → t ≤ 85 → Pc [t]
  | tx (w : List UInt64) : (∀ c ∈ w, c.toNat < 256) → Pc (88 :: w.flatMap (fun c => [1, c]) ++ [0])
  | wd (t : UInt64) : (t = 89 ∨ t = 122) → Pc [t]
  | ch (bs : List UInt64) (k : UInt64) : bs.length = 8 → (∀ b ∈ bs, b.toNat < 256) → (k = 3 ∨ k = 35) → Pc (6 :: 5 :: bs ++ [8, k, 7])
/-- **what the lexer gives**: the words of its steps (and of the `;` it supplies) -/
inductive TokLS : List UInt64 → Prop
  | nil : TokLS []
  | cons {e t : List UInt64} : Pc e → TokLS t → TokLS (e ++ t)

/-- a numeral token of any form (decimal, hex, …): `5` and the 8 bytes of its value -/
theorem num_tok (n : Nat) : Pc (5 :: LexSpec.le8 n) := .num _ (le8_spec n).1 (le8_spec n).2

/-- a trivia step that checks what follows (doc comment, module doc, attribute): it emits nothing -/
theorem guard_nil {α : Type} {p q : Prop} [Decidable p] [Decidable q] {u : α} {e : List UInt64} {r : α}
    (h : (if p then none else if q then none else some (([] : List UInt64), u)) = some (e, r)) : e = [] := by
  rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h
  rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h
  · cases h; rfl

/-- the words of a text -/
theorem text_words : ∀ (f : Nat) {l : List UInt8} {w : List UInt64} {r : List UInt8}, LexSpec.text f l = some (w, r) →
    ∃ w' : List UInt64, (w = w'.flatMap (fun c => [1, c]) ++ [0]) ∧ (∀ c ∈ w', c.toNat < 256)
  | 0, _, _, _, h => by simp [LexSpec.text] at h
  | f + 1, l, w, r, h => by
    unfold LexSpec.text at h
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact ⟨[], rfl, by simp⟩
    obtain ⟨⟨b, r1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    obtain ⟨⟨w1, r2⟩, h1, he⟩ := Option.map_eq_some_iff.1 h
    cases he; obtain ⟨w', rfl, hb⟩ := text_words f h1
    refine ⟨b.toUInt64 :: w', by simp, fun c hc => ?_⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · have := b.toNat_lt; simp; omega
    · exact hb c hc

theorem ite_35 (p : Prop) [Decidable p] : (if p then (35 : UInt64) else 3) = 3 ∨ (if p then (35 : UInt64) else 3) = 35 := by
  by_cases h : p <;> simp [h]

/-- the words of a character constant -/
theorem charNum_words {l : List UInt8} {e : List UInt64} {r : List UInt8} (h : LexSpec.charNum l = some (e, r)) : Pc e := by
  unfold LexSpec.charNum at h
  obtain ⟨⟨b, r1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
  · have hb : ∀ c ∈ ([b.toUInt64, 0, 0, 0, 0, 0, 0, 0] : List UInt64), c.toNat < 256 := by
      have := b.toNat_lt; simp; omega
    injection h with h; injection h with h _; subst h
    exact .ch [b.toUInt64, 0, 0, 0, 0, 0, 0, 0] _ rfl hb (ite_35 _)
  · cases h

/-- one step of the lexer spec emits whole tokens.  One bullet per branch of `LexSpec.step`, in its order: blank,
line comment, ASCII arrow, block/doc comment, attribute, operator, numeral (one line per numeral form: `num_tok`), word -/
theorem step_tok {l : List UInt8} {e : List UInt64} {r : List UInt8} (h : LexSpec.step l = some (e, r)) : Pc e := by
  match l, h with
  | c :: rr, h =>
    simp only [LexSpec.step] at h
    -- blank
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact .nil
    -- line comment
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact .nil
    -- ASCII arrow `->`: the arrow token
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact .kw 17 (by decide) (by decide) (by decide)
    -- block comment, doc comment, module doc
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨_, -, he⟩ := Option.bind_eq_some_iff.1 h
      rw [guard_nil he]; exact .nil
    -- attribute
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨_, -, he⟩ := Option.bind_eq_some_iff.1 h
      rcases if_some he with ⟨-, he⟩ | ⟨-, he⟩
      · cases he; exact .nil
      · cases he
    -- a text
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨⟨w, t⟩, hw, he⟩ := Option.map_eq_some_iff.1 h
      cases he; obtain ⟨w', rfl, hb⟩ := text_words _ hw; exact .tx w' hb
    -- a character constant
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · exact charNum_words h
    split at h
    · -- operator
      rename_i s k hf
      cases h
      obtain ⟨a, b, c'⟩ := op_tags _ (List.mem_of_find?_eq_some hf)
      rcases c' with c' | c' | c' | ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩
      · exact .kw k a b c'
      · exact .pp k c'
      · exact .op k c'
      · exact .cm k l (.inl u)
      · exact .fn k l u
      · exact .pr k l u
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · -- numeral: one case per form
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact num_tok _
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact num_tok _
      · cases h
    rcases if_some h with ⟨hw, h⟩ | ⟨-, h⟩
    · -- word: `open`, scope line, dropped word, keyword, identifier
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      split at h
      · obtain ⟨⟨n, e'⟩, -, he⟩ := Option.map_eq_some_iff.1 h
        cases he; exact .sc _ n
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
        · cases h; exact .nil
        · cases h
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      cases h
      split
      · rename_i k hk
        obtain ⟨a', hm⟩ := lookup_mem _ _ _ hk
        obtain ⟨a, b, c'⟩ := kw_tags _ hm
        rcases c' with c' | ⟨l, u⟩ | c'
        · exact .kw k a b c'
        · exact .fn k l u
        · exact .wd k c'
      · rename_i hk
        have hne : ((c :: rr).takeWhile LexSpec.isW).map UInt8.toUInt64 ≠ [] := by simp [hw]
        have := Pc.id (((c :: rr).takeWhile LexSpec.isW).map UInt8.toUInt64) hne ⟨fun b hb => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb; have := a.toNat_lt; simp; omega, fun hq => by
          obtain ⟨p, h1, h2⟩ := List.mem_map.1 hq
          have h3 : p = (c :: rr).takeWhile LexSpec.isW := by
            refine List.map_inj_right (f := UInt8.toUInt64) (fun a b h => ?_) |>.1 h2
            apply UInt8.toNat_inj.1; have := congrArg UInt64.toNat h; simpa using this
          rw [← h3] at hk
          exact (by decide : ∀ p ∈ ParSpec.preW, LexSpec.kwTable.lookup p ≠ none) p h1 hk⟩
        simpa [List.flatMap_map, List.append_assoc] using this
    · cases h

theorem lexes_tokWF {x : List UInt8} {ts : List UInt64} (h : LexSpec.Lexes x ts) : TokLS ts := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih => exact .cons (step_tok hs) ih

/-- the condition tokens but `>` (60), the `fun` tokens and the propositional tokens are not parser tokens -/
theorem cm_ok (t : UInt64) (l : 61 ≤ t) : okTag t.toNat = false := by
  cases e : okTag t.toNat
  · rfl
  · unfold okTag at e; simp at e; rw [UInt64.le_iff_toNat_le] at l; simp at l; omega

theorem cmM_ok (t : UInt64) (l : 61 ≤ t) (u : t ≤ 128) : okTagM t.toNat = false := by
  have h := cm_ok t l
  have h21 : t.toNat ≠ 21 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
  rw [UInt64.le_iff_toNat_le] at u; simp only [UInt64.reduceToNat] at u; simp [okTagM, h, h21]; omega

theorem lexesS_tokWF {n : Nat} {s : List Nat} {x : List UInt8} {ts : List UInt64} (h : LexSpec.LexesS n s x ts) :
    TokLS ts := by
  induction h with
  | nil => exact .nil
  | site _ _ ih => exact .cons (e := [13]) (.kw 13 (by decide) (by decide) (by decide)) ih
  | cons _ hs _ ih => exact .cons (step_tok hs) ih

theorem lexesN_tokWF {x : List UInt8} {ts : List UInt64} (h : LexSpec.LexesN x ts) : TokLS ts := by
  obtain ⟨t0, h0, h1⟩ := h
  split at h1
  · exact h1 ▸ lexes_tokWF h0
  · exact lexesS_tokWF h1

theorem sc_head (o : Bool) (n : List UInt8) (r : List UInt64) :
    ∃ k r', LexSpec.scopeTok o n ++ r = k :: r' ∧ k ≠ 5 ∧ k ≠ 14 ∧ okTagM k.toNat = false := by
  unfold LexSpec.scopeTok
  split <;> cases o <;> exact ⟨_, _, rfl, by decide, by decide, by decide⟩

/-- marker-free token words: a `TokLX` buffer that ParSpec's `tokens` decodes is a `TokL` buffer -/
theorem tokLX_tokL {ts : List UInt64} (ht : TokLX ts) :
    ∀ f acc res, ts.length ≤ f → detokA f (ts.map UInt64.toNat) acc = some res → ∃ toks, TokL ts toks := by
  induction ht with
  | nil => intro _ _ _ _ _; exact ⟨[], .nil⟩
  | @kw r t h5 h14 hok _ ih =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have a5 : t.toNat ≠ 5 := toNat_ne (by decide) h5
    have a14 : t.toNat ≠ 14 := toNat_ne (by decide) h14
    simp only [List.map_cons, detokA, a5, a14, ite_false] at h
    have h21 : t.toNat ≠ 21 := fun e => by rw [e] at hok; exact absurd hok (by decide)
    cases hk : okTagB t.toNat
    · have e : okTagM t.toNat = false := by
        unfold okTagB at hk; unfold okTagM
        rw [Bool.or_eq_false_iff] at hk
        rw [hk.1, Bool.false_or, show (t.toNat == 21) = false by simpa using h21, Bool.false_or]; exact hk.2
      rw [e] at h; simp at h
    rw [okTagB_M hk, ite_eq_left rfl] at h
    obtain ⟨toks, h'⟩ := ih f _ _ (by simp at hf; omega) h
    exact ⟨_, .kw t h5 h14 hk h'⟩
  | @num r bs h8 hb _ ih =>
    intro f acc res hf h
    simp only [List.length_cons, List.length_append, h8] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have e1 : (bs.map UInt64.toNat ++ r.map UInt64.toNat).drop 8 = r.map UInt64.toNat := List.drop_left' (by simp [h8])
    simp only [List.map_cons, List.map_append, List.cons_append, detokA, show ((5 : UInt64).toNat = 5) from rfl, ite_true,
      List.length_append, List.length_map, h8, show 8 ≤ 8 + r.length by omega, e1] at h
    obtain ⟨toks, h'⟩ := ih f _ _ (by omega) h
    exact ⟨_, .num bs h8 hb h'⟩
  | @id r nm hne hb _ ih =>
    intro f acc res hf h
    simp only [List.length_cons, List.length_append, flat2_len'] at hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_cons, List.map_append, List.cons_append, detokA, show ((14 : UInt64).toNat = 14) from rfl,
      show ((0 : UInt64).toNat = 0) from rfl, ite_true, show ¬ (14 = 5) by decide, ite_false, idn_flat, Option.bind_some] at h
    obtain ⟨toks, h'⟩ := ih f _ _ (by omega) h
    exact ⟨_, .id nm ⟨hne, hb⟩ h'⟩
  | @sc r o n _ _ =>
    intro f acc res hf h
    obtain ⟨k, r', he, h5, h14, hok⟩ := sc_head o n r
    rw [he] at h hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have a5 : k.toNat ≠ 5 := toNat_ne (by decide) h5
    have a14 : k.toNat ≠ 14 := toNat_ne (by decide) h14
    simp [detokA, a5, a14, hok] at h
  | @pp r t hk _ _ =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rcases hk with rfl | rfl <;> simp (config := {decide := true}) [detokA] at h
  | @op r t hk _ _ =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [detokA] at h
  | @cm r t l u _ ih =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    by_cases e : t = 60
    · subst e
      have hok : okTagM 60 = true := by decide
      simp only [List.map_cons, detokA, show (60 : UInt64).toNat = 60 from rfl, show ¬ (60 = 5) by decide, show ¬ (60 = 14) by decide, hok, ite_false, ite_true] at h
      obtain ⟨toks, h'⟩ := ih f _ _ (by simp at hf; omega) h
      exact ⟨_, .kw 60 (by decide) (by decide) (by decide) h'⟩
    have l : 61 ≤ t := by
      rw [UInt64.le_iff_toNat_le] at l ⊢
      have : t.toNat ≠ 60 := fun h => e (UInt64.toNat_inj.1 h)
      simp only [UInt64.reduceToNat] at l ⊢; omega
    have a5 : t.toNat ≠ 5 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    have a14 : t.toNat ≠ 14 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    simp [detokA, a5, a14, cmM_ok t l (u.elim (fun u => UInt64.le_trans u (by decide)) (fun u => UInt64.le_trans u.2 (by decide)))] at h
  | @fn r t l u _ _ =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have l : 61 ≤ t := UInt64.le_trans (by decide) l
    have a5 : t.toNat ≠ 5 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    have a14 : t.toNat ≠ 14 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    simp [detokA, a5, a14, cmM_ok t l (UInt64.le_trans u (by decide))] at h
  | @pr r t _ l u _ _ =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have l : 61 ≤ t := UInt64.le_trans (by decide) l
    have a5 : t.toNat ≠ 5 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    have a14 : t.toNat ≠ 14 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    simp [detokA, a5, a14, cmM_ok t l (UInt64.le_trans u (by decide))] at h

theorem tokL_of_tokens {ts : List UInt64} {toks : List Tok} (ht : TokLX ts) (h : tokens ts = some toks) : TokL ts toks := by
  obtain ⟨toks', h'⟩ := tokLX_tokL ht (ts.length + 1) [] toks (by omega) (by simpa [tokens, detok] using h)
  have := tokens_of h'.toM; rw [h] at this; cases this; exact h'

/-- words of the lexer that decode hold no text: whole tokens -/
theorem tokLS_LX {ts : List UInt64} (ht : TokLS ts) :
    ∀ f acc res, ts.length ≤ f → detokA f (ts.map UInt64.toNat) acc = some res → TokLX ts := by
  induction ht with
  | nil => intro _ _ _ _ _; exact .nil
  | @cons e r hp _ ih =>
    -- a token of one word
    have one : ∀ (t : UInt64), t ≠ 5 → t ≠ 14 → ∀ f acc res, (t :: r).length ≤ f → detokA f ((t :: r).map UInt64.toNat) acc = some res → okTagM t.toNat = true ∧ TokLX r := by
      intro t h5 h14 f acc res hf h
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have a5 : t.toNat ≠ 5 := toNat_ne (by decide) h5
      have a14 : t.toNat ≠ 14 := toNat_ne (by decide) h14
      simp only [List.map_cons, detokA, a5, a14, ite_false] at h
      cases hk : okTagM t.toNat
      · rw [hk] at h; simp at h
      · rw [hk, ite_eq_left rfl] at h; exact ⟨rfl, ih f _ _ (by simp at hf; omega) h⟩
    intro f acc res hf h
    cases hp with
    | nil => exact ih f acc res hf h
    | kw t h5 h14 hk => exact .kw t h5 h14 hk (one t h5 h14 f acc res hf h).2
    | num bs h8 hb =>
      simp only [List.length_cons, List.length_append, h8] at hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      have e1 : (bs.map UInt64.toNat ++ r.map UInt64.toNat).drop 8 = r.map UInt64.toNat := List.drop_left' (by simp [h8])
      simp only [List.map_cons, List.map_append, List.cons_append, detokA, show ((5 : UInt64).toNat = 5) from rfl, ite_true,
        List.length_append, List.length_map, h8, show 8 ≤ 8 + r.length by omega, e1] at h
      exact .num bs h8 hb (ih f _ _ (by omega) h)
    | id nm hne hb =>
      simp only [List.length_cons, List.length_append, flat2_len', List.length_nil] at hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
      simp only [List.map_cons, List.map_append, List.cons_append, List.append_assoc, List.nil_append, List.map_nil, detokA, show ((14 : UInt64).toNat = 14) from rfl,
        show ((0 : UInt64).toNat = 0) from rfl, ite_true, show ¬ (14 = 5) by decide, ite_false, idn_flat, Option.bind_some] at h
      have := TokLB.id (p := true) nm hne hb (ih f _ _ (by omega) h)
      simpa [List.append_assoc] using this
    | sc o n =>
      obtain ⟨k, r', he, h5, h14, hok⟩ := sc_head o n r
      rw [he] at h hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      have a5 : k.toNat ≠ 5 := toNat_ne (by decide) h5
      have a14 : k.toNat ≠ 14 := toNat_ne (by decide) h14
      simp [detokA, a5, a14, hok] at h
    | pp t hk => exact .pp t hk (one t (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide) f acc res hf h).2
    | op t hk => exact .op t hk (one t (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) f acc res hf h).2
    | cm t l u => exact .cm t l u (one t (by rintro rfl; revert l; decide) (by rintro rfl; revert l; decide) f acc res hf h).2
    | fn t l u => exact .fn t l u (one t (by rintro rfl; revert l; decide) (by rintro rfl; revert l; decide) f acc res hf h).2
    | pr t l u => exact .pr t rfl l u (one t (by rintro rfl; revert l; decide) (by rintro rfl; revert l; decide) f acc res hf h).2
    | tx w hb =>
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
      simp only [List.cons_append, List.map_cons, detokA, show (88 : UInt64).toNat = 88 from rfl, show ¬ (88 = 5) by decide, show ¬ (88 = 14) by decide,
        show okTagM 88 = false by decide, ite_false, Bool.false_eq_true] at h
      cases h
    | wd t hk =>
      have := (one t (by rcases hk with rfl | rfl <;> decide) (by rcases hk with rfl | rfl <;> decide) f acc res hf h).1
      rcases hk with rfl | rfl <;> exact absurd this (by decide)
    | ch bs k h8 hb hk =>
      simp only [List.length_cons, List.length_append, h8, List.length_nil] at hf
      obtain ⟨f, rfl⟩ : ∃ f', f = f' + 5 := ⟨f - 5, by omega⟩
      have e1 : ∀ l : List Nat, (bs.map UInt64.toNat ++ l).drop 8 = l := fun l => List.drop_left' (by simp [h8])
      have hk' : k.toNat = 3 ∨ k.toNat = 35 := by rcases hk with rfl | rfl <;> decide
      have t6 : okTagM 6 = true := by decide
      have t8 : okTagM 8 = true := by decide
      have t7 : okTagM 7 = true := by decide
      have tk : okTagM k.toNat = true := by rcases hk' with e | e <;> rw [e] <;> decide
      have k5 : k.toNat ≠ 5 := by omega
      have k14 : k.toNat ≠ 14 := by omega
      simp only [List.map_cons, List.map_append, List.cons_append, List.append_assoc, List.nil_append, List.map_nil, detokA, show ((5 : UInt64).toNat = 5) from rfl,
        show ((6 : UInt64).toNat = 6) from rfl, show ((7 : UInt64).toNat = 7) from rfl, show ((8 : UInt64).toNat = 8) from rfl, show ¬ (6 = 5) by decide, show ¬ (6 = 14) by decide,
        show ¬ (8 = 5) by decide, show ¬ (8 = 14) by decide, show ¬ (7 = 5) by decide, show ¬ (7 = 14) by decide, t6, t7, t8, tk, k5, k14, ite_true, ite_false,
        List.length_append, List.length_cons, List.length_map, h8, show 8 ≤ 8 + (r.length + 1 + 1 + 1) by omega, e1] at h
      have hr := ih f _ _ (by omega) h
      have kd : dsTag k.toNat = true := by rcases hk' with e | e <;> rw [e] <;> decide
      have a := TokLB.kw 6 (by decide) (by decide) (by decide) (.num bs h8 hb (.kw 8 (by decide) (by decide) (by decide) (.kw k (by rintro rfl; exact k5 rfl) (by rintro rfl; exact k14 rfl) kd
        (.kw 7 (by decide) (by decide) (by decide) hr))))
      simpa [List.append_assoc] using a

/-- words of the lexer that decode are those tokens -/
theorem tokL_of_tokensS {ts : List UInt64} {toks : List Tok} (ht : TokLS ts) (h : tokens ts = some toks) : TokL ts toks :=
  tokL_of_tokens (tokLS_LX ht (ts.length + 1) [] toks (by omega) (by simpa [tokens, detok] using h)) h

end NanoMain
