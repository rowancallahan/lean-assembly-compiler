/- Nano/Lexer/MainTokWF: the lexer spec's output is a well-formed token buffer (`ParSpec.TokWFD`, the hypothesis of
`ParInv.ParserSound`), up to the scope markers: `Lexes x ts → TokLX ts`. -/
import Nano.Lexer.ParTokWF
import Nano.Lexer.Lex2Spec
import Nano.Lexer.NlSpec

namespace NanoMain
open ParSpec

/-- the words of whole tokens that the stages before the types stage pass on: the parser's, and 100 to 120
(`{` `}` `⟨` `⟩`, `with`, `structure`, `where`, enums, `deriving` and `Bool`), which `TypSpec.tyDs` removes -/
def dsTag (k : Nat) : Bool := okTag k || (decide (100 ≤ k) && decide (k ≤ 121))
theorem dsTag_le {k : Nat} (h : dsTag k = true) : (k ≤ 47) ∨ k = 60 ∨ ((100 ≤ k) ∧ (k ≤ 121)) := by
  unfold dsTag okTag at h; simp at h; omega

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
    (dsTag e.2.toNat = true ∨ (e.2 = 52 ∨ e.2 = 53) ∨ (e.2 = 54 ∨ e.2 = 55 ∨ e.2 = 86 ∨ e.2 = 87) ∨ (60 ≤ e.2 ∧ e.2 ≤ 66) ∨ (71 ≤ e.2 ∧ e.2 ≤ 73) ∨
      (77 ≤ e.2 ∧ e.2 ≤ 85)) := by
  decide
theorem kw_tags : ∀ e ∈ LexSpec.kwTable, e.2 ≠ 5 ∧ e.2 ≠ 14 ∧ (dsTag e.2.toNat = true ∨ (71 ≤ e.2 ∧ e.2 ≤ 73)) := by decide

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
  | op {r : List UInt64} (t : UInt64) : (t = 54 ∨ t = 55 ∨ t = 86 ∨ t = 87) → TokLB p r → TokLB p (t :: r)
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

/-- a numeral token of any form (decimal, hex, …): `5` and the 8 bytes of its value -/
theorem num_tok (n : Nat) {t : List UInt64} (ht : TokLX t) : TokLX (5 :: LexSpec.le8 n ++ t) :=
  .num _ (le8_spec n).1 (le8_spec n).2 ht

/-- a trivia step that checks what follows (doc comment, module doc, attribute): it emits nothing -/
theorem guard_nil {α : Type} {p q : Prop} [Decidable p] [Decidable q] {u : α} {e : List UInt64} {r : α}
    (h : (if p then none else if q then none else some (([] : List UInt64), u)) = some (e, r)) : e = [] := by
  rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h
  rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
  · cases h
  · cases h; rfl

/-- one step of the lexer spec emits whole tokens.  One bullet per branch of `LexSpec.step`, in its order: blank,
line comment, ASCII arrow, block/doc comment, attribute, operator, numeral (one line per numeral form: `num_tok`), word -/
theorem step_tok {l : List UInt8} {e : List UInt64} {r : List UInt8} (h : LexSpec.step l = some (e, r))
    {t : List UInt64} (ht : TokLX t) : TokLX (e ++ t) := by
  match l, h with
  | c :: rr, h =>
    simp only [LexSpec.step] at h
    -- blank
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact ht
    -- line comment
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact ht
    -- ASCII arrow `->`: the arrow token
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h; exact .kw 17 (by decide) (by decide) (by decide) ht
    -- block comment, doc comment, module doc
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨_, -, he⟩ := Option.bind_eq_some_iff.1 h
      rw [guard_nil he]; exact ht
    -- attribute
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨_, -, he⟩ := Option.bind_eq_some_iff.1 h
      rcases if_some he with ⟨-, he⟩ | ⟨-, he⟩
      · cases he; exact ht
      · cases he
    split at h
    · -- operator
      rename_i s k hf
      cases h
      obtain ⟨a, b, c'⟩ := op_tags _ (List.mem_of_find?_eq_some hf)
      rcases c' with c' | c' | c' | ⟨l, u⟩ | ⟨l, u⟩ | ⟨l, u⟩
      · exact .kw k a b c' ht
      · exact .pp k c' ht
      · exact .op k c' ht
      · exact .cm k l (.inl u) ht
      · exact .fn k l u ht
      · exact .pr k rfl l u ht
    rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
    · -- numeral: one case per form
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact num_tok _ ht
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; exact num_tok _ ht
      · cases h
    rcases if_some h with ⟨hw, h⟩ | ⟨-, h⟩
    · -- word: `open`, scope line, dropped word, keyword, identifier
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      split at h
      · obtain ⟨⟨n, e'⟩, -, he⟩ := Option.map_eq_some_iff.1 h
        cases he; exact .sc _ n ht
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
        · cases h; exact ht
        · cases h
      rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      cases h
      split
      · rename_i k hk
        obtain ⟨a', hm⟩ := lookup_mem _ _ _ hk
        obtain ⟨a, b, c'⟩ := kw_tags _ hm
        rcases c' with c' | ⟨l, u⟩
        · exact .kw k a b c' ht
        · exact .fn k l u ht
      · rename_i hk
        have hne : ((c :: rr).takeWhile LexSpec.isW).map UInt8.toUInt64 ≠ [] := by simp [hw]
        have := TokLB.id (p := true) (((c :: rr).takeWhile LexSpec.isW).map UInt8.toUInt64) hne ⟨fun b hb => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hb; have := a.toNat_lt; simp; omega, fun hq => by
          obtain ⟨p, h1, h2⟩ := List.mem_map.1 hq
          have h3 : p = (c :: rr).takeWhile LexSpec.isW := by
            refine List.map_inj_right (f := UInt8.toUInt64) (fun a b h => ?_) |>.1 h2
            apply UInt8.toNat_inj.1; have := congrArg UInt64.toNat h; simpa using this
          rw [← h3] at hk
          exact (by decide : ∀ p ∈ ParSpec.preW, LexSpec.kwTable.lookup p ≠ none) p h1 hk⟩ ht
        simpa [List.flatMap_map, List.append_assoc] using this
    · cases h

theorem lexes_tokWF {x : List UInt8} {ts : List UInt64} (h : LexSpec.Lexes x ts) : TokLX ts := by
  induction h with
  | nil => exact .nil
  | cons hs _ ih => exact step_tok hs ih

/-- the condition tokens but `>` (60), the `fun` tokens and the propositional tokens are not parser tokens -/
theorem cm_ok (t : UInt64) (l : 61 ≤ t) : okTag t.toNat = false := by
  cases e : okTag t.toNat
  · rfl
  · unfold okTag at e; simp at e; rw [UInt64.le_iff_toNat_le] at l; simp at l; omega

theorem cmM_ok (t : UInt64) (l : 61 ≤ t) : okTagM t.toNat = false := by
  have h := cm_ok t l
  have h21 : t.toNat ≠ 21 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
  simp [okTagM, h, h21]

theorem lexesS_tokWF {n : Nat} {s : List Nat} {x : List UInt8} {ts : List UInt64} (h : LexSpec.LexesS n s x ts) :
    TokLX ts := by
  induction h with
  | nil => exact .nil
  | site _ _ ih => exact .kw 13 (by decide) (by decide) (by decide) ih
  | cons _ hs _ ih => exact step_tok hs ih

theorem lexesN_tokWF {x : List UInt8} {ts : List UInt64} (h : LexSpec.LexesN x ts) : TokLX ts := by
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
    cases hk : okTag t.toNat
    · rw [show okTagM t.toNat = false by simp [okTagM, hk, h21]] at h; simp at h
    rw [show okTagM t.toNat = true by simp [okTagM, hk], ite_eq_left rfl] at h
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
    rcases hk with rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [detokA] at h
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
    simp [detokA, a5, a14, cmM_ok t l] at h
  | @fn r t l u _ _ =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have l : 61 ≤ t := UInt64.le_trans (by decide) l
    have a5 : t.toNat ≠ 5 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    have a14 : t.toNat ≠ 14 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    simp [detokA, a5, a14, cmM_ok t l] at h
  | @pr r t _ l u _ _ =>
    intro f acc res hf h
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by simp at hf; omega⟩
    have l : 61 ≤ t := UInt64.le_trans (by decide) l
    have a5 : t.toNat ≠ 5 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    have a14 : t.toNat ≠ 14 := by rw [UInt64.le_iff_toNat_le] at l; simp at l; omega
    simp [detokA, a5, a14, cmM_ok t l] at h

theorem tokL_of_tokens {ts : List UInt64} {toks : List Tok} (ht : TokLX ts) (h : tokens ts = some toks) : TokL ts toks := by
  obtain ⟨toks', h'⟩ := tokLX_tokL ht (ts.length + 1) [] toks (by omega) (by simpa [tokens, detok] using h)
  have := tokens_of h'.toM; rw [h] at this; cases this; exact h'

end NanoMain
