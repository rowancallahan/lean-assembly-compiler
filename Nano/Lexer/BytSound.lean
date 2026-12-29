/- Nano/Lexer/BytSound: `C.i0` (Byt.lean) meets `BytSpec.byts`, and what it writes are tokens of the parser. -/
import Nano.Lexer.Byt
import Nano.Lexer.BytSpec
import Nano.Lexer.DsTok
import Nano.Lexer.TypTok
namespace BytSound
open C ParSpec NanoMain DsSpec BytSpec

/-- the tokens after this step -/
inductive Mk : List Tok → List Tok → Prop
  | nil : Mk [] []
  | same (a : Tok) {l m : List Tok} : a ≠ .k 21 → Mk l m → Mk (a :: l) (a :: m)
  | mark {l m : List Tok} : Mk l m → Mk (.k 1 :: l) (.k 21 :: m)
  | list {l m : List Tok} : Mk l m → Mk (.k 4 :: l) (.k 37 :: .k 38 :: m)

theorem Mk.refl {ts : List UInt64} {toks : List Tok} (h : TokL ts toks) : Mk toks toks := by
  induction h with
  | nil => exact .nil
  | kw t _ _ hok _ ih => exact .same _ (by intro e; injection e with e; rw [e] at hok; exact absurd hok (by decide)) ih
  | num _ _ _ _ ih => exact .same _ (by simp) ih
  | id _ _ _ ih => exact .same _ (by simp) ih

/-- the names of the defs, marked or not, are proper names -/
def DefsOkM (t : List Tok) : Prop := ∀ (u : Bool) n post, (Tok.k (if u then 21 else 1) :: .id n :: post) <:+ t → TypSound.DefNm n
theorem Mk.defs {l m : List Tok} (h : Mk l m) (hd : TypSound.DefsOk l) : DefsOkM m := by
  have nx : ∀ {l m : List Tok}, Mk l m → ∀ n post, m = .id n :: post → ∃ post', l = .id n :: post' := by
    intro l m h n post e; cases h <;> cases e; exact ⟨_, rfl⟩
  have key : ∀ {l m : List Tok}, Mk l m → ∀ (u : Bool) n post, (Tok.k (if u then 21 else 1) :: .id n :: post) <:+ m → ∃ post', (Tok.k 1 :: .id n :: post') <:+ l := by
    intro l m h
    induction h with
    | nil => intro u n post hs; have := hs.length_le; simp at this
    | @same a l m ha h ih =>
      intro u n post hs
      rcases List.suffix_cons_iff.1 hs with e | e
      · injection e with e1 e2
        cases u with
        | true => exact absurd e1.symm ha
        | false => obtain ⟨p, rfl⟩ := nx h n post e2.symm; rw [← e1]; exact ⟨p, List.suffix_refl _⟩
      · obtain ⟨p, hp⟩ := ih u n post e; exact ⟨p, hp.trans (List.suffix_cons _ _)⟩
    | @mark l m h ih =>
      intro u n post hs
      rcases List.suffix_cons_iff.1 hs with e | e
      · injection e with e1 e2; obtain ⟨p, rfl⟩ := nx h n post e2.symm; exact ⟨p, List.suffix_refl _⟩
      · obtain ⟨p, hp⟩ := ih u n post e; exact ⟨p, hp.trans (List.suffix_cons _ _)⟩
    | @list l m h ih =>
      intro u n post hs
      rcases List.suffix_cons_iff.1 hs with e | e
      · injection e with e1 e2; cases e2
      rcases List.suffix_cons_iff.1 e with e | e
      · injection e with e1 e2; cases u <;> simp at e1
      · obtain ⟨p, hp⟩ := ih u n post e; exact ⟨p, hp.trans (List.suffix_cons _ _)⟩
  intro u n post hs; obtain ⟨p, hp⟩ := key h u n post hs; exact hd n p hp

/-- the first token of a token buffer: its words `a`; a word that is a token of its own is seen in the first word -/
theorem splitL {w : List UInt64} {l : List Tok} (h : TokL w l) (hw : w ≠ []) :
    ∃ a k r ts, splitTok w = some (a, r) ∧ l = k :: ts ∧ TokL r ts ∧ (∀ u m, TokM u m → TokM (a ++ u) (k :: m)) ∧
      (∀ c : UInt64, c ≠ 5 → c ≠ 14 → ((a = [c]) ↔ w.head? = some c)) ∧ (∀ c : UInt64, c ≠ 5 → c ≠ 14 → w.head? = some c → k = .k c.toNat) ∧ k ≠ .k 21 := by
  cases h with
  | nil => exact absurd rfl hw
  | @kw r ts k h5 h14 hok h0 =>
    exact ⟨[k], .k k.toNat, r, ts, by simp [splitTok, h5, h14], rfl, h0, fun _ _ h => .kw k h5 h14 (by simp [okTagM, hok]) h, fun c _ _ => by simp,
      fun c _ _ e => by simp at e; rw [e], by intro e; injection e with e; rw [e] at hok; exact absurd hok (by decide)⟩
  | @num r ts bs h8 hb h0 =>
    refine ⟨5 :: bs, _, r, ts, ?_, rfl, h0, fun _ _ h => .num bs h8 hb h, fun c c5 _ => ?_, fun c c5 _ e => ?_, by simp⟩
    · simp only [List.cons_append, splitTok, ite_true, List.length_append, h8]
      rw [ite_eq_left (by omega), List.take_left' h8, List.drop_left' h8]
    · constructor
      · intro e; injection e with e1 e2; exact absurd e1.symm c5
      · intro e; simp at e; exact absurd e.symm c5
    · simp at e; exact absurd e.symm c5
  | @id r ts nm hn h0 =>
    refine ⟨14 :: nm.flatMap (fun c => [1, c]) ++ [0], _, r, ts, ?_, rfl, h0, fun u m h => by simpa using TokG.id nm hn h, fun c _ c14 => ?_, fun c _ c14 e => ?_, by simp⟩
    · simp only [List.cons_append, splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, identTok_flat, Option.map_some]
    · constructor
      · intro e; injection e with e1 e2; exact absurd e1.symm c14
      · intro e; simp at e; exact absurd e.symm c14
    · simp at e; exact absurd e.symm c14

/-- one step of a loop of the code over a token buffer -/
theorem step {t : Buf} {i : UInt64} {toks : List Tok} (ht : t.length < 16777216) (hl : i.toNat < t.length) (h : TokL (t.drop i.toNat) toks) :
    ∃ k ts, toks = k :: ts ∧ i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧
      splitTok (t.drop i.toNat) = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) ∧ TokL (t.drop (t0 t i).toNat) ts ∧
      (∀ u m, TokM u m → TokM (slice t i.toNat (t0 t i).toNat ++ u) (k :: m)) ∧
      (∀ c : UInt64, c ≠ 5 → c ≠ 14 → ((slice t i.toNat (t0 t i).toNat = [c]) ↔ bget t i = c)) ∧ (∀ c : UInt64, c ≠ 5 → c ≠ 14 → bget t i = c → k = .k c.toNat) ∧ k ≠ .k 21 := by
  have hd := drop_cons' hl
  obtain ⟨a, k, r, ts, hs, rfl, h0, hc, h1, h2, h3⟩ := splitL h (by rw [hd]; simp)
  have hz : t0 t i ≠ 0 := fun e => by rw [t0_none t i ht hl e] at hs; cases hs
  obtain ⟨z1, z2, z3⟩ := t0_sound t i ht hl hz
  rw [z3] at hs; simp only [Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
  have hh : ∀ c, (t.drop i.toNat).head? = some c ↔ bget t i = c := fun c => by rw [hd, BufL.bget_eq_getD]; simp
  exact ⟨k, ts, rfl, z1, z2, z3, h0, hc, fun c a b => (h1 c a b).trans (hh c), fun c a b e => h2 c a b ((hh c).2 e), h3⟩

theorem out {t : Buf} {i : UInt64} (ht : t.length < 16777216) (h : ¬ i.toNat < t.length) : ¬ (i < bsize t) := fun e => h ((lt_bsize ht).1 e)

theorem i1_ok : ∀ (n f : Nat) (t : Buf) (i : UInt64) (toks : List Tok), t.length < 16777216 → t.length - i.toNat < n → t.length - i.toNat < f → TokL (t.drop i.toNat) toks →
    i1 n t i = if has f (t.drop i.toNat) then 1 else 0
  | 0, _, _, _, _, _, h, _, _ => absurd h (by omega)
  | _, 0, _, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, f + 1, t, i, toks, ht, h1, h2, h => by
    rw [i1.eq_2, has.eq_2]
    by_cases hl : i.toNat < t.length
    case neg => rw [ite_eq_right (out ht hl), List.drop_eq_nil_of_le (by omega)]; rfl
    obtain ⟨k, ts, -, z1, z2, z3, h0, -, hw, -⟩ := step ht hl h
    rw [ite_eq_left ((lt_bsize ht).2 hl), z3, i1_ok n f t (t0 t i) ts ht (by omega) (by omega) h0]
    by_cases e : bget t i = 4
    · simp [e, (hw 4 (by decide) (by decide)).2 e]
    · simp [e, mt (hw 4 (by decide) (by decide)).1 e]

theorem i2_ok : ∀ (n f : Nat) (t : Buf) (i : UInt64) (toks : List Tok), t.length < 16777216 → t.length - i.toNat < n → t.length - i.toNat < f → TokL (t.drop i.toNat) toks →
    i2 n t i = if head f (t.drop i.toNat) then 1 else 0
  | 0, _, _, _, _, _, h, _, _ => absurd h (by omega)
  | _, 0, _, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, f + 1, t, i, toks, ht, h1, h2, h => by
    rw [i2.eq_2, head.eq_2]
    by_cases hl : i.toNat < t.length
    case neg => rw [ite_eq_right (out ht hl), List.drop_eq_nil_of_le (by omega)]; rfl
    obtain ⟨k, ts, -, z1, z2, z3, h0, -, hw, -⟩ := step ht hl h
    rw [ite_eq_left ((lt_bsize ht).2 hl), z3]; simp only
    rw [i2_ok n f t (t0 t i) ts ht (by omega) (by omega) h0]
    have w4 := hw 4 (by decide) (by decide)
    have w37 := hw 37 (by decide) (by decide)
    have w9 := hw 9 (by decide) (by decide)
    have w18 := hw 18 (by decide) (by decide)
    by_cases e4 : bget t i = 4
    · simp [e4, w4.2 e4]
    by_cases e37 : bget t i = 37
    · simp [e37, w37.2 e37]
    by_cases e9 : bget t i = 9
    · simp [e9, w9.2 e9]
    by_cases e18 : bget t i = 18
    · simp [e18, w18.2 e18]
    simp [e4, e37, e9, e18, mt w4.1 e4, mt w37.1 e37, mt w9.1 e9, mt w18.1 e18]

theorem i3_ok {t : Buf} {i : UInt64} {toks : List Tok} (ht : t.length < 16777216) (h : TokL (t.drop i.toNat) toks) : i3 t i = if (t.drop i.toNat).take 4 = [14, 1, 109, 0] then 1 else 0 := by
  by_cases hl : i.toNat < t.length
  case neg =>
    have e : bget t i = 0 := by rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    unfold i3; rw [e, List.drop_eq_nil_of_le (by omega)]; rfl
  have b : ∀ j : UInt64, j.toNat < 4 → bget t (i + j) = (t.drop i.toNat).getD j.toNat 0 := by
    intro j hj; rw [BufL.bget_eq_getD, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have b0 := b 0 (by decide); have b1 := b 1 (by decide); have b2 := b 2 (by decide); have b3 := b 3 (by decide)
  rw [UInt64.add_zero] at b0
  unfold i3; rw [b0, b1, b2, b3]; clear b b0 b1 b2 b3
  have hn := splitL h
  generalize t.drop i.toNat = L at h hn ⊢
  rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, r⟩⟩⟩⟩
  · rfl
  · by_cases e0 : x0 = 14 <;> simp [e0]
  · by_cases e0 : x0 = 14 <;> by_cases e1 : x1 = 1 <;> simp [e0, e1]
  · by_cases e0 : x0 = 14 <;> by_cases e1 : x1 = 1 <;> by_cases e2 : x2 = 109 <;> simp [e0, e1, e2]
    -- a name without its end is no token
    subst e0 e1 e2; obtain ⟨a, k, r, ts, hs, -⟩ := hn (by simp); simp [splitTok, identTok] at hs
  · by_cases e0 : x0 = 14 <;> by_cases e1 : x1 = 1 <;> by_cases e2 : x2 = 109 <;> by_cases e3 : x3 = 0 <;> simp [e0, e1, e2, e3]

theorem i4_ok : ∀ (n f : Nat) (t : Buf) (i : UInt64) (o : Buf) (toks : List Tok), t.length < 16777216 → t.length - i.toNat < n → t.length - i.toNat < f → TokL (t.drop i.toNat) toks →
    ∃ u ms, byt f (t.drop i.toNat) = some u ∧ i4 n t i o = o ++ u ∧ TokM u ms ∧ Mk toks ms ∧ u.length ≤ 2 * (t.length - i.toNat)
  | 0, _, _, _, _, _, _, h, _, _ => absurd h (by omega)
  | _, 0, _, _, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, f + 1, t, i, o, toks, ht, h1, h2, h => by
    rw [i4.eq_2]
    by_cases hl : i.toNat < t.length
    case neg =>
      rw [ite_eq_right (out ht hl)]; rw [List.drop_eq_nil_of_le (by omega)] at h ⊢
      cases h; exact ⟨[], [], rfl, by simp, .nil, .nil, by simp⟩
    obtain ⟨k, ts, rfl, z1, z2, z3, h0, hc, hw, hk, h21⟩ := step ht hl h
    have w1 := hw 1 (by decide) (by decide)
    have w4 := hw 4 (by decide) (by decide)
    have hb : ∀ u, byt f (t.drop (t0 t i).toNat) = some u → byt (f + 1) (t.drop i.toNat) =
        some ((if bget t i = 1 then (if head f (t.drop (t0 t i).toNat) ∧ (t.drop (t0 t i).toNat).take 4 ≠ [14, 1, 109, 0] then [21] else [1]) else if bget t i = 4 then [37, 38] else slice t i.toNat (t0 t i).toNat) ++ u) := by
      intro u hu
      have := z3; rw [drop_cons' hl] at this ⊢
      rw [byt.eq_3, this, Option.bind_some]; simp only [hu, Option.map_some, w1, w4]
    rw [ite_eq_left ((lt_bsize ht).2 hl)]; simp only
    obtain ⟨u, ms, a1, a2, a3, a4, a5⟩ := i4_ok n f t (t0 t i) (if bget t i == 1 then t26 o (if i2 16777216 t (t0 t i) == 1 then (if i3 t (t0 t i) == 1 then 1 else 21) else 1) else if bget t i == 4 then t26 (t26 o 37) 38 else t6 16777216 t i (t0 t i) o)
      ts ht (by omega) (by omega) h0
    rw [a2]
    by_cases e1 : bget t i = 1
    · cases hk 1 (by decide) (by decide) e1
      rw [i2_ok 16777216 f t (t0 t i) ts ht (by omega) (by omega) h0, i3_ok ht h0]
      by_cases c : head f (t.drop (t0 t i).toNat) = true ∧ (t.drop (t0 t i).toNat).take 4 ≠ [14, 1, 109, 0]
      · refine ⟨21 :: u, .k 21 :: ms, by rw [hb u a1, ite_eq_left e1, ite_eq_left c]; rfl, ?_, .kw 21 (by decide) (by decide) (by decide) a3, .mark a4, by simp; omega⟩
        simp [e1, c.1, c.2, t26, bpush]
      · refine ⟨1 :: u, .k 1 :: ms, by rw [hb u a1, ite_eq_left e1, ite_eq_right c]; rfl, ?_, .kw 1 (by decide) (by decide) (by decide) a3, .same _ (by simp) a4, by simp; omega⟩
        by_cases d : head f (t.drop (t0 t i).toNat) = true
        · simp [e1, d, Classical.not_not.1 (fun q => c ⟨d, q⟩), t26, bpush]
        · simp [e1, d, t26, bpush]
    by_cases e4 : bget t i = 4
    · cases hk 4 (by decide) (by decide) e4
      refine ⟨37 :: 38 :: u, .k 37 :: .k 38 :: ms, by rw [hb u a1, ite_eq_right e1, ite_eq_left e4]; rfl, ?_, .kw 37 (by decide) (by decide) (by decide) (.kw 38 (by decide) (by decide) (by decide) a3), .list a4, by simp; omega⟩
      simp [e4, t26, bpush]
    · refine ⟨slice t i.toNat (t0 t i).toNat ++ u, k :: ms, by rw [hb u a1, ite_eq_right e1, ite_eq_right e4], ?_, hc _ _ a3, .same _ h21 a4, ?_⟩
      · simp only [e1, e4, beq_iff_eq, ite_false]; rw [t6_eq _ _ _ _ _ ht z2 (by omega) (by omega)]; simp
      · rw [List.length_append, slice_len (by omega) z2]; omega

/-- **the step meets its rule**, and its words are tokens of the parser -/
theorem i0_ok {t : Buf} {toks : List Tok} (ht : t.length < 2 ^ 24) (h : TokL t toks) (hd : TypSound.DefsOk toks) :
    (i0 t = [] ∨ byts t = some (i0 t)) ∧ ∀ u, byts t = some u → (∃ ms, TokM u ms ∧ DefsOkM ms) ∧ u.length < 2 ^ 24 := by
  have h' : TokL (t.drop (0 : UInt64).toNat) toks := by simpa using h
  have E := i1_ok 16777216 (t.length + 1) t 0 toks ht (by simp; omega) (by simp) h'
  simp only [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero] at E
  unfold i0 byts; rw [E]
  by_cases c : has (t.length + 1) t = true
  case neg =>
    simp only [c, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Option.some.injEq]
    exact ⟨.inr trivial, fun u e => e ▸ ⟨⟨toks, h.toM, (Mk.refl h).defs hd⟩, ht⟩⟩
  simp only [c, ite_true, show ((1 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ite_false]
  obtain ⟨u, ms, a1, a2, a3, a4, a5⟩ := i4_ok 16777216 (t.length + 1) t 0 bnew toks ht (by simp; omega) (by simp) h'
  simp only [show (0 : UInt64).toNat = 0 from rfl, List.drop_zero, Nat.sub_zero, bnew, List.nil_append] at a1 a2 a5
  rw [a1, show i4 16777216 t 0 bnew = u from a2, Option.bind_some]
  have hs : (bsize u < 16777216) ↔ u.length < 2 ^ 24 := by rw [UInt64.lt_iff_toNat_lt, bsize_toNatL (by omega)]; simp
  by_cases q : u.length < 2 ^ 24
  · rw [ite_eq_left (hs.2 q), ite_eq_left q]
    exact ⟨.inr rfl, fun v e => by cases e; exact ⟨⟨ms, a3, a4.defs hd⟩, q⟩⟩
  · rw [ite_eq_right (mt hs.1 q), ite_eq_right q]
    exact ⟨.inl rfl, fun v e => by cases e⟩

end BytSound
