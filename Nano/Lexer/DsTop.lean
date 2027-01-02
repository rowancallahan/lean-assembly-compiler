/- Nano/Lexer/DsTop: **the desugar stage as a whole** (`C.t10`, `DsSpec.ds`): it meets its specification (`t10_sound`), its
output is a token buffer of the parser (`ds_tokWF`), and a text without any of the rewritten forms is unchanged (`ds_id`). -/
import Nano.Lexer.TypTok
import Nano.Lexer.ElmTok
import Nano.Lexer.BytSound
import Nano.Lexer.StrSound
import Nano.Lexer.HoleSound
namespace DsSpec
open C ParSpec NanoMain

/-- a name without its last `k` characters, when that is none of nano's own words, is a name -/
theorem cut_id {m : List UInt64} (k : Nat) (hb : NmB m) (hk : 2 * k + 2 < 2 * m.length + 2)
    (hr : BldSpec.RES.contains ((14 :: m.flatMap (fun c => [1, c]) ++ [0]).take (2 * m.length + 2 - (2 * k + 1)) ++ [0]) = false) :
    m.take (m.length - k) ≠ [] ∧ NmB (m.take (m.length - k)) ∧
      (14 :: m.flatMap (fun c => [1, c]) ++ [0]).take (2 * m.length + 2 - (2 * k + 1)) = 14 :: (m.take (m.length - k)).flatMap (fun c => [1, c]) := by
  have e : (14 :: m.flatMap (fun c => [1, c]) ++ [0]).take (2 * m.length + 2 - (2 * k + 1)) = 14 :: (m.take (m.length - k)).flatMap (fun c => [1, c]) := by
    rw [show 2 * m.length + 2 - (2 * k + 1) = 2 * (m.length - k) + 1 by omega, List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by rw [BldSpec.flat_len]; omega), BldSpec.flat_take]
  rw [e] at hr
  have R : ∀ q ∈ ([] : List UInt64) :: preW.map (·.map UInt8.toUInt64), BldSpec.RES.contains (14 :: q.flatMap (fun c => [1, c]) ++ [0]) = true := by decide
  have no : m.take (m.length - k) ∉ ([] : List UInt64) :: preW.map (·.map UInt8.toUInt64) := fun q => by rw [R _ q] at hr; cases hr
  exact ⟨fun q => no (by rw [q]; simp), ⟨fun c hc => hb.1 c (List.mem_of_mem_take hc), fun q => no (List.mem_cons_of_mem _ q)⟩, e⟩

/-- **the marks keep whole tokens**, and no def gets another name -/
theorem dot8_tok : ∀ (f : Nat) (ts : List UInt64) (t : List Tok), ts.length < f → TokT ts t → TypSound.RootsOk t →
    ∃ t', TokT (BldSpec.dot8 f ts) t' ∧ TypSound.RootsOk t' ∧ (∀ n p, t' = .id n :: p → ∃ q, t = .id n :: q)
  | 0, _, _, h, _, _ => by omega
  | f + 1, ts, t, hf, ht, hr => by
    have ro : ∀ {k : Nat} {t : List Tok}, k ≠ 1 → TypSound.RootsOk t → TypSound.RootsOk (.k k :: t) := fun hk h n p hs => by
      rcases List.suffix_cons_iff.1 hs with e | e
      · injection e with e _; injection e with e; exact absurd e.symm hk
      · exact h n p e
    have ri : ∀ {n : List Nat} {t : List Tok}, TypSound.RootsOk t → TypSound.RootsOk (.id n :: t) := fun h n p hs => by
      rcases List.suffix_cons_iff.1 hs with e | e
      · cases e
      · exact h n p e
    cases ht with
    | nil => exact ⟨[], .nil, hr, fun _ _ h => by cases h⟩
    | @kw r toks k h5 h14 hk h0 =>
      obtain ⟨t', g, d, hd⟩ := dot8_tok f r toks (by simp at hf; omega) h0 hr.tail
      have e : BldSpec.dot8 (f + 1) (k :: r) = k :: BldSpec.dot8 f r := by
        simp only [BldSpec.dot8, splitTok, h5, h14, ite_false]
        rw [ite_eq_right (by simp [h14]), ite_eq_right (by simp [h14]), ite_eq_right (by simp [h14]), ite_eq_right (by simp [BldSpec.B, BldSpec.nm]), ite_eq_right (by simp [BldSpec.C, BldSpec.nm]), ite_eq_right (by simp [BldSpec.D, BldSpec.nm]), ite_eq_right (by simp [BldSpec.M64]), ite_eq_right (by simp [BldSpec.M32])]; rfl
      rw [e]
      refine ⟨_, .kw k h5 h14 hk g, fun n p hs => ?_, fun _ _ h => by cases h⟩
      rcases List.suffix_cons_iff.1 hs with e | e
      · injection e with e1 e2
        obtain ⟨q, rfl⟩ := hd n p e2.symm
        exact hr n q (by rw [e1]; exact List.suffix_refl _)
      · exact d n p e
    | @num r toks bs h8 hb h0 =>
      obtain ⟨t', g, d, -⟩ := dot8_tok f r toks (by simp at hf; omega) h0 hr.tail
      have e : BldSpec.dot8 (f + 1) (5 :: bs ++ r) = 5 :: bs ++ BldSpec.dot8 f r := by
        have e1 : (bs ++ r).take 8 = bs := List.take_left' h8
        have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
        simp only [BldSpec.dot8, List.cons_append, splitTok, ite_true, List.length_append, h8, show 8 ≤ 8 + r.length by omega, e1, e2]
        rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp [BldSpec.B, BldSpec.nm]), ite_eq_right (by simp [BldSpec.C, BldSpec.nm]), ite_eq_right (by simp [BldSpec.D, BldSpec.nm]), ite_eq_right (by simp [BldSpec.M64]), ite_eq_right (by simp [BldSpec.M32])]; rfl
      rw [e]
      refine ⟨_, .num bs h8 hb g, fun n p hs => ?_, fun _ _ h => by cases h⟩
      rcases List.suffix_cons_iff.1 hs with e | e
      · cases e
      · exact d n p e
    | @id r toks m hm hb h0 =>
      obtain ⟨t', g, d, -⟩ := dot8_tok f r toks (by simp at hf; omega) h0 hr.tail
      have l : (14 :: m.flatMap (fun c => [1, c]) ++ [0]).length = 2 * m.length + 2 := by rw [List.length_append, List.length_cons, BldSpec.flat_len]; rfl
      simp only [BldSpec.dot8, List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some]
      rw [← List.cons_append, l]
      have cut : ∀ (k : Nat) (w : UInt64), (w = 130 ∨ w = 133 ∨ w = 132) → 2 * k + 2 < 2 * m.length + 2 →
          BldSpec.RES.contains ((14 :: m.flatMap (fun c => [1, c]) ++ [0]).take (2 * m.length + 2 - (2 * k + 1)) ++ [0]) = false →
          ∃ t', TokT ([6, w] ++ (14 :: m.flatMap (fun c => [1, c]) ++ [0]).take (2 * m.length + 2 - (2 * k + 1)) ++ [0, 7] ++ BldSpec.dot8 f r) t' ∧ TypSound.RootsOk t' ∧ (∀ n p, t' = .id n :: p → ∃ q, Tok.id (m.map UInt64.toNat) :: toks = .id n :: q) := fun k w hw hk hr => by
        obtain ⟨n0, nb, e⟩ := cut_id k hb hk hr
        rw [e]
        have w5 : w ≠ 5 ∧ w ≠ 14 ∧ w.toNat ≠ 1 ∧ dsTag w.toNat = true := by rcases hw with rfl | rfl | rfl <;> decide
        have := TokT.kw 6 (by decide) (by decide) (by decide) (TokT.kw w w5.1 w5.2.1 w5.2.2.2 (TokT.id _ n0 nb (TokT.kw 7 (by decide) (by decide) (by decide) g)))
        exact ⟨_, by simpa using this, ro (by decide) (ro w5.2.2.1 (ri (ro (by decide) d))), fun _ _ h => by cases h⟩
      have mk : ∀ w : UInt64, (w = 129 ∨ w = 130 ∨ w = 131 ∨ w = 133 ∨ w = 132) → ∃ t', TokT ([w] ++ BldSpec.dot8 f r) t' ∧ TypSound.RootsOk t' ∧ (∀ n p, t' = .id n :: p → ∃ q, Tok.id (m.map UInt64.toNat) :: toks = .id n :: q) := fun w hw => by
        have w5 : w ≠ 5 ∧ w ≠ 14 ∧ w.toNat ≠ 1 ∧ dsTag w.toNat = true := by rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
        exact ⟨_, .kw w w5.1 w5.2.1 w5.2.2.2 g, ro w5.2.2.1 d, fun _ _ h => by cases h⟩
      split
      · rename_i c; exact cut 8 130 (.inl rfl) (by omega) c.2.2.2
      split
      · rename_i c; exact cut 9 133 (.inr (.inl rfl)) (by omega) c.2.2.2
      split
      · rename_i c; exact cut 9 132 (.inr (.inr rfl)) (by omega) c.2.2.2
      split
      · exact mk 129 (.inl rfl)
      split
      · exact mk 130 (.inr (.inl rfl))
      split
      · exact mk 131 (.inr (.inr (.inl rfl)))
      split
      · exact mk 133 (.inr (.inr (.inr (.inl rfl))))
      split
      · exact mk 132 (.inr (.inr (.inr (.inr rfl))))
      · exact ⟨_, by simpa using TokT.id m hm hb g, ri d, fun n p h => ⟨toks, by injection h with h _; rw [h]⟩⟩

/-- the stages before the def-name check: whole tokens, the words 100 to 106 still among them, every character a byte -/
theorem dsN_tokT {ts c0 : List UInt64} (ht : TokLM ts) (h : dsN ts = some c0) : TokTW c0 ∧ c0.length < 2 ^ 24 := by
  unfold dsN at h
  obtain ⟨m0, hm0, h0⟩ := Option.bind_eq_some_iff.1 h
  unfold dsF at hm0
  obtain ⟨m', hm', h1⟩ := Option.bind_eq_some_iff.1 hm0
  obtain ⟨m, hm, hs⟩ := Option.bind_eq_some_iff.1 hm'
  unfold dsM at hm
  obtain ⟨b, hb, h2⟩ := Option.bind_eq_some_iff.1 hm
  obtain ⟨b1, hb1, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨d, hd, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨q, hq, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨p, hp, h2⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨p1, hp1, h2'⟩ := Option.bind_eq_some_iff.1 h2
  obtain ⟨k1, hk1, h2'⟩ := Option.bind_eq_some_iff.1 h2'
  obtain ⟨b', hb', h2''⟩ := Option.bind_eq_some_iff.1 h2'
  obtain ⟨p2, hp2, h2''⟩ := Option.bind_eq_some_iff.1 h2''
  obtain ⟨b3, hb3, h2''⟩ := Option.bind_eq_some_iff.1 h2''
  unfold dsQ at h2''
  obtain ⟨c, hc, h3⟩ := Option.bind_eq_some_iff.1 h2''
  obtain ⟨c', hc', h3⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨v, hv, h4⟩ := Option.bind_eq_some_iff.1 h3
  obtain ⟨w, l⟩ := ds0_tokWF (cmpDs_tok (vals_tokWF (pipe_tokWF (ctrDs_tokWF (fnDs_tokWF (BldSpec.bld_tokWF (BldSpec.elms_tokWF (LstSpec.lst_tokWF (ops_tokWF (prj_tokWF (dots_tokWF (sml_tokWF (frame_tokWF ht _ _ _ _ hb) hb1) hd) hq) hp) hp1) hk1) hb') hp2) hb3) hc) hc') hv) h4
  obtain ⟨⟨toks, w'⟩, l'⟩ := dsW_tokWF (dsS_tokWF w hs) (by rw [dsS_len hs]; exact l) h1
  exact ⟨holes_tok _ _ _ _ _ w' h0, by rw [holes_len _ _ _ _ h0]; exact l'⟩


/-- the words before the desugaring are bytes -/
theorem tokLB_byte {p : Bool} {ts : List UInt64} (h : TokLB p ts) : ∀ w ∈ ts, w.toNat < 256 := by
  have one : ∀ {t : UInt64} {r : List UInt64}, t ≤ 135 → (∀ w ∈ r, w.toNat < 256) → ∀ w ∈ t :: r, w.toNat < 256 := by
    intro t r ht hr w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · have := UInt64.le_iff_toNat_le.1 ht; simp only [UInt64.reduceToNat] at this; omega
    · exact hr w hw
  have nm : ∀ {m r : List UInt64}, (∀ b ∈ m, b.toNat < 256) → (∀ w ∈ r, w.toNat < 256) → ∀ w ∈ m.flatMap (fun c => [1, c]) ++ 0 :: r, w.toNat < 256 := by
    intro m r hm hr w hw
    simp only [List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨c, hc, rfl | rfl⟩ | rfl | hw
    · decide
    · exact hm _ hc
    · decide
    · exact hr w hw
  induction h with
  | nil => simp
  | kw t _ _ hk _ ih =>
    refine one ?_ ih
    have := dsTag_le hk; rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega
  | num bs _ hb _ ih =>
    intro w hw; simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hw | hw
    · decide
    · exact hb w hw
    · exact ih w hw
  | id m _ hb _ ih => rw [List.cons_append]; exact one (by decide) (nm hb.1 ih)
  | sc o n _ ih =>
    intro w hw; rcases List.mem_append.1 hw with hw | hw
    · unfold LexSpec.scopeTok at hw; split at hw
      · rw [List.mem_singleton.1 hw]; cases o <;> decide
      · simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | ⟨c, -, rfl | rfl⟩ | rfl
        · cases o <;> decide
        · decide
        · decide
        · have := c.toNat_lt; simpa using this
        · decide
    · exact ih w hw
  | pp t hk _ ih => exact one (by rcases hk with rfl | rfl <;> decide) ih
  | op t hk _ ih => exact one (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide) ih
  | cm t _ hk _ ih => exact one (hk.elim (fun h => UInt64.le_trans h (by decide)) (fun h => UInt64.le_trans h.2 (by decide))) ih
  | fn t _ hk _ ih => exact one (UInt64.le_trans hk (by decide)) ih
  | pr t _ _ hk _ ih => exact one (UInt64.le_trans hk (by decide)) ih

/-- `keep` passes the words on -/
theorem keep_eq {a b : List UInt64} (h : NameSpec.keep a = some b) : b = a := by
  unfold NameSpec.keep at h; split at h <;> cases h; rfl

/-- **the desugared words are well formed**, and every def has a proper name (`TypSound.DefNm`: bytes, no dot, no prelude word, no root name of Lean) -/
theorem ds_tokDefs {ts ts' : List UInt64} (ht : TokLS ts) (h : ds ts = some ts') : (∃ t, TokM ts' t ∧ BytSound.DefsOkM t) ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
  split at hy
  case isFalse => cases hy
  have ht := StrSpec.strs_tokWF ht hy
  obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
  have ht := props_tokWF ht hz
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨a', hA, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨t, g⟩, l⟩ := dsA_tokWF (dsN_tokT ht ha) hA
  cases keep_eq hb
  have hk : NameSpec.namesOk a' = true := by
    unfold NameSpec.keep at hb; split at hb
    · assumption
    · cases hb
  obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨t8, g8, r8, -⟩ := dot8_tok _ _ _ (Nat.lt_succ_self _) g (TypSound.roots_of g _ hk)
  obtain ⟨⟨t', g', d⟩, l'⟩ := TypSound.tyDs_tokWF ⟨t8, g8, r8⟩ (Nat.lt_of_le_of_lt (BldSpec.dot8_len _ _) l) hc
  exact (BytSound.i0_ok l' g' d).2 _ h
theorem ds_tokWF {ts ts' : List UInt64} (ht : TokLS ts) (h : ds ts = some ts') : TokWF ts' ∧ ts'.length < 2 ^ 24 := by
  obtain ⟨⟨t, g, -⟩, l⟩ := ds_tokDefs ht h; exact ⟨⟨t, g⟩, l⟩

theorem z1 : i0 (t255 (BldSpec.dot8 (([] : Buf).length + 1) [])) = [] := by decide
theorem t448_dot (t : Buf) (h : t.length < 16777216) : t448 16777216 t 0 bnew = BldSpec.dot8 (t.length + 1) t := by
  rw [BldSpec.t448_eq h 16777216 (t.length + 1) 0 bnew (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h) (Nat.lt_succ_of_le (Nat.sub_le _ _)) (Nat.zero_le _)]; rfl
set_option maxRecDepth 4000 in
/-- **the desugar stage meets its specification**: if `C.t10` accepts the lexer's words, its output is their desugaring `ds` -/
theorem t10_sound (t : Buf) (ht : t.length < 16777216) (hT : TokLS t) (h : t10 t ≠ []) : ds t = some (t10 t) := by
  unfold t10 at h ⊢; simp only at h ⊢
  by_cases h1 : t392 (bget t (i14 16777216 t 0 - 1)) = 1
  case neg => rw [ite_eq_right (by simp [h1])] at h; exact absurd rfl h
  rw [ite_eq_left (by simp [h1])] at h ⊢
  have hf := StrSpec.start_ok t ht h1
  have z : i0 (t255 (t448 16777216 [] 0 bnew)) = [] := by
    have e := t448_dot [] (Nat.zero_lt_succ _)
    rw [e]; exact z1
  have h0 : C.i22 t ≠ [] := fun e => h (by
    rw [e, show t137 (t92 (t138 16777216 [] 0 0 0)) = [] by decide, z]; split <;> rfl)
  have hS := StrSpec.i22_sound t ht h0
  replace ht := StrSpec.strs_len ht hS
  replace hT := StrSpec.strs_tokWF hT hS
  generalize C.i22 t = w at *
  have z0 : i0 [] = [] := by decide
  by_cases hj : j10 (t137 (t92 (t138 16777216 w 0 0 0))) = 1
  · rw [ite_eq_left (by simp [hj])] at h ⊢
    have hA : t137 (t92 (t138 16777216 w 0 0 0)) ≠ [] := fun e => h (by rw [e]; exact z)
    have h92 : t92 (t138 16777216 w 0 0 0) ≠ [] := fun e => hA (by rw [e]; decide)
    obtain ⟨hp, hl0⟩ := PropSpec.t138_props w ht (fun e => h92 (by rw [e]; decide))
    obtain ⟨hm, hl92⟩ := t92_sound _ hl0 (tokLB_byte (props_tokWF hT hp)) h92
    obtain ⟨ha, hl⟩ := t137_sound _ hl92 hA
    have hd := dsA_tokWF (dsN_tokT (props_tokWF hT hp) hm) ha
    have hb := tokT_byte hd.1.choose_spec
    have hk := NameSpec.j10_sound _ (by omega) hj
    obtain ⟨t8, g8, r8, -⟩ := dot8_tok _ _ _ (Nat.lt_succ_self _) hd.1.choose_spec (TypSound.roots_of hd.1.choose_spec _ hk)
    rw [t448_dot _ hl] at h ⊢
    have l8 := Nat.lt_of_le_of_lt (BldSpec.dot8_len ((t137 (t92 (t138 16777216 w 0 0 0))).length + 1) _) hl
    have h2 := (TypSound.t255_ok l8 (tokT_byte g8)).resolve_left (fun e => h (by rw [e]; exact z0))
    obtain ⟨⟨t', g', d⟩, l'⟩ := TypSound.tyDs_tokWF ⟨t8, g8, r8⟩ l8 h2
    unfold ds; rw [ite_eq_left hf, hS, Option.bind_some, hp, Option.bind_some, hm, Option.bind_some, ha, Option.bind_some]
    unfold NameSpec.keep; rw [ite_eq_left hk, Option.bind_some, h2, Option.bind_some]
    exact (BytSound.i0_ok l' g' d).1.resolve_left h
  · rw [ite_eq_right (by simp [hj])] at h; exact absurd rfl h

/-- a text without words above 99 has none of the marks 129, 130, 131 -/
theorem tokS_of_noTy {ts : List UInt64} {toks : List Tok} (ht : TokL ts toks) : ∀ f, TypSpec.noTy f ts = true → TokS ts toks := by
  induction ht with
  | nil => exact fun _ _ => .nil
  | @kw r toks k h5 h14 hok h0 ih =>
    intro f h; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by cases f with | zero => cases h | succ _ => rfl⟩
    simp only [TypSpec.noTy, splitTok, h5, h14, ite_false, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, List.headD_cons] at h
    have l : k.toNat ≤ 99 := by have := of_decide_eq_false h.1.1; rw [UInt64.not_lt, UInt64.le_iff_toNat_le] at this; simpa using this
    refine .kw k h5 h14 ?_ (ih f h.2)
    unfold okTagB at hok; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.elim id fun h => absurd h.1 (by omega)
  | @num r toks bs h8 hb _ ih =>
    intro f h; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by cases f with | zero => cases h | succ _ => rfl⟩
    have e2 : (bs ++ r).drop 8 = r := List.drop_left' h8
    have e3 : 8 ≤ 8 + r.length := by omega
    simp only [List.cons_append, TypSpec.noTy, splitTok, ite_true, List.length_append, h8, e3, e2, Bool.and_eq_true] at h
    exact .num bs h8 hb (ih f h.2)
  | @id r toks nm hne hr ih =>
    intro f h; obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by cases f with | zero => cases h | succ _ => rfl⟩
    simp only [List.cons_append, TypSpec.noTy, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some, Bool.and_eq_true] at h
    exact .id nm hne (ih f h.2)

/-- a token buffer without operator forms, `match`, … (`dsN_id`), with no def named like a root name and no dot in a name:
`ds` is the identity -/
theorem ds_id {ts : List UInt64} {toks : List Tok} (ht : TokS ts toks) (hm : noMatch (ts.length + 1) ts = true)
    (hl : ts.length < 2 ^ 24) (hn : noNilLet (ts.length + 1) ts = true) (hc : noRw (ts.length + 1) ts = true)
    (hs : noSwap (ts.length + 1) ts false = true) (hw : noWild (ts.length + 1) ts = true) (hv : ValSpec.noVal (ts.length + 1) ts [0] 0 = true)
    (ho : OpSpec.noOp (ts.length + 1) ts [] = true) (hf : FunSpec.chk (ts.length + 1) ts 0 1 = 1) (hp : DotSpec.hasOpt (ts.length + 1) ts = false) (hb : BldSpec.has 0 (ts.length + 1) ts = false ∧ BldSpec.anyBare (ts.length + 1) ts = false)
    (ha : AscSpec.noAsc AscSpec.IDN (ts.length + 1) ts = true ∧ AscSpec.noAsc AscSpec.IDK (ts.length + 1) ts = true ∧ AscSpec.noAsc AscSpec.IDB (ts.length + 1) ts = true ∧ AscSpec.noAsc AscSpec.IDW (ts.length + 1) ts = true) (h8 : BldSpec.dot8 (ts.length + 1) ts = ts) (hk : NameSpec.namesOk ts = true)
    (hy : TypSpec.noTy (ts.length + 1) ts = true) (h1 : StrSpec.start ts = true) (hB : BytSpec.has (ts.length + 1) ts = false) (hT : StrSpec.has (ts.length + 1) ts = false)
    (hsm : SmlSpec.noSml (ts.length + 1) SmlSpec.s0 ts = true) : ds ts = some ts := by
  unfold ds PropSpec.props; rw [ite_eq_left h1, StrSpec.strs_id hT, Option.bind_some, props_id ht _ (by omega), Option.bind_some, dsN_id ht hm hl hn hc hs hw hv ho hf hp hb hsm, Option.bind_some]
  unfold AscSpec.dsA; simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, Bool.and_self, ite_true]; rw [Option.bind_some]
  unfold NameSpec.keep; rw [ite_eq_left hk, Option.bind_some]
  rw [h8]; unfold TypSpec.tyDs; rw [ite_eq_left hy, Option.bind_some]
  unfold BytSpec.byts; rw [hB]; rfl


end DsSpec
