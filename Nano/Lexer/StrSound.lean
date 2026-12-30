/- Nano/Lexer/StrSound: the text stage (Str.lean) meets its specification (`i22_sound`: `StrSpec.strs`) and gives well-formed token words (`strs_tokWF`).  Testing/notes/TEXTS.md. -/
import Nano.Lexer.Str
import Nano.Lexer.PrjSound
import Nano.Lexer.DsTok
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace StrSpec
open C DsSpec
abbrev W := List UInt64
abbrev M24 (t : W) : Prop := t.length < 16777216

/-! ### the token at a place -/
/-- an identifier's rest and a text's rest are the same words -/
theorem txt_ident (l : W) : ∀ {s r : W}, identTok l = some (s, r) → ∃ w, textTok l = some (w, r) ∧ s = w.flatMap (fun c => [1, c]) ++ [0] := by
  induction l using identTok.induct with
  | case1 r => intro s r' h; simp [identTok] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨[], by simp [textTok], rfl⟩
  | case2 b l ih =>
    intro s r h; simp only [identTok] at h
    obtain ⟨⟨s', r'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2; obtain ⟨w, g1, rfl⟩ := ih h1
    exact ⟨b :: w, by simp [textTok, g1], by simp⟩
  | case3 l h1 h2 => intro s r h; unfold identTok at h; split at h <;> simp_all

/-- what `texts` and `body` do at a token that is no text -/
theorem texts_ne (f : Nat) (k : UInt64) (r : W) (h : k ≠ 88) : texts (f + 1) (k :: r) = (splitTok (k :: r)).bind fun (_, r) => texts f r := by
  rw [texts]
  · intro e; cases e
  · intro r' e; injection e with e _; exact h e
theorem body_ne (f : Nat) (c : UInt64) (r : W) (k : UInt64) (h : c ≠ 88) : body (f + 1) (c :: r) k =
    (splitTok (c :: r)).bind fun (a, r) => (body f r k).map ((if a = [89] then TY else if a = [122] then PN else a) ++ ·) := by
  rw [body]
  · intro e; cases e
  · intro r' e; injection e with e _; exact h e

theorem txt_len {l : W} : ∀ {r w : W}, textTok l = some (w, r) → 2 * w.length + 1 + r.length = l.length := by
  induction l using textTok.induct with
  | case1 r => intro r' w h; simp [textTok] at h; obtain ⟨rfl, rfl⟩ := h; simp; omega
  | case2 b l ih => intro r' w h; simp only [textTok] at h; obtain ⟨⟨a, a'⟩, g1, g2⟩ := Option.map_eq_some_iff.1 h; cases g2; have := ih g1; simp; omega
  | case3 l h1 h2 => intro r' w h; simp [textTok] at h

/-- the token at `i` ends at `e`: a text, or any other token -/
def At (t : W) (i e : Nat) : Prop := i < e ∧ e ≤ t.length ∧
  ((t.getD i 0 = 88 ∧ ∃ w, textTok (t.drop (i + 1)) = some (w, t.drop e)) ∨ (t.getD i 0 ≠ 88 ∧ splitTok (t.drop i) = some (slice t i e, t.drop e)))

theorem i12_at (t : W) (i : UInt64) (ht : M24 t) (hi : i.toNat < t.length) (h : i12 t i ≠ 0) : At t i.toNat (i12 t i).toNat := by
  unfold i12 at h ⊢
  by_cases k : bget t i = 88
  · rw [ite_eq_left (by simp [k])] at h ⊢
    rw [BufL.bget_eq_getD] at k
    have p := add1 (p := i) (by omega)
    obtain ⟨a, b, c⟩ := t1_sound _ t (i + 1) ht (by omega) h
    obtain ⟨w, d, -⟩ := txt_ident _ c
    exact ⟨by omega, b, .inl ⟨k, w, by rw [← p]; exact d⟩⟩
  · rw [ite_eq_right (by simpa using k)] at h ⊢
    rw [BufL.bget_eq_getD] at k
    obtain ⟨a, b, c⟩ := t0_sound t i ht hi h
    exact ⟨a, b, .inr ⟨k, c⟩⟩

theorem i12_none (t : W) (i : UInt64) (ht : M24 t) (hi : i.toNat < t.length) (h : i12 t i = 0) (f : Nat) : texts (f + 1) (t.drop i.toNat) = none := by
  have d := drop_cons' hi
  unfold i12 at h
  by_cases k : bget t i = 88
  · rw [ite_eq_left (by simp [k])] at h
    rw [BufL.bget_eq_getD] at k
    have p := add1 (p := i) (by omega)
    have n := t1_none _ t (i + 1) ht (by omega) (by omega) h
    have : textTok (t.drop (i.toNat + 1)) = none := by
      rw [p] at n
      cases g : textTok (t.drop (i.toNat + 1)) with
      | none => rfl
      | some v =>
        have : ∀ (l : W) v, textTok l = some v → identTok l ≠ none := by
          intro l; induction l using textTok.induct with
          | case1 r => simp [identTok]
          | case2 b r ih => intro v hv; simp only [textTok] at hv; obtain ⟨a, h1, -⟩ := Option.map_eq_some_iff.1 hv; simp [identTok, ih _ h1]
          | case3 l h1 h2 => intro v hv; simp [textTok] at hv
        exact absurd n (this _ _ g)
    rw [d, k]; simp only [texts, this, Option.bind_none]
  · rw [ite_eq_right (by simpa using k)] at h
    rw [BufL.bget_eq_getD] at k
    have n := t0_none t i ht hi h
    rw [d] at n ⊢
    rw [texts_ne _ _ _ k, n]; rfl

/-- one step of `texts` and `body` at `i` -/
theorem texts_at {t : W} {i e : Nat} (h : At t i e) (f : Nat) :
    texts (f + 1) (t.drop i) = if t.getD i 0 = 88 then (textTok (t.drop (i + 1))).bind fun (w, _) => (texts f (t.drop e)).map (w :: ·) else texts f (t.drop e) := by
  obtain ⟨h1, h2, h⟩ := h
  have d := drop_cons' (x := t) (n := i) (by omega)
  rcases h with ⟨k, w, h⟩ | ⟨k, h⟩
  · rw [ite_eq_left k, d, k]; simp only [texts, h, Option.bind_some]
  · rw [ite_eq_right k]; rw [d] at h ⊢
    rw [texts_ne _ _ _ k, h]; rfl
theorem body_at {t : W} {i e : Nat} (h : At t i e) (f : Nat) (k : UInt64) :
    body (f + 1) (t.drop i) k = if t.getD i 0 = 88 then (body f (t.drop e) (k + 1)).map (ARG ++ ctr k ++ 7 :: ·)
      else (body f (t.drop e) k).map ((if slice t i e = [89] then TY else if slice t i e = [122] then PN else slice t i e) ++ ·) := by
  obtain ⟨h1, h2, h⟩ := h
  have d := drop_cons' (x := t) (n := i) (by omega)
  rcases h with ⟨k, w, h⟩ | ⟨k, h⟩
  · rw [ite_eq_left k, d, k]; simp only [body, h, Option.bind_some]
  · rw [ite_eq_right k]; rw [d] at h ⊢
    rw [body_ne _ _ _ _ k, h]; rfl

/-! ### is there a text; the scope lines; the number of the texts -/
theorem i13_eq (t : W) (ht : M24 t) : ∀ (n m : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < m →
    i13 n t i = if has m (t.drop i.toNat) = true then 1 else 0
  | 0, _, _, _, h, _ => by omega
  | _, 0, _, _, _, h => by omega
  | n + 1, m + 1, i, hi, hn, hm => by
    unfold i13
    by_cases l : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize ht).2 l)]
      have d := drop_cons' l
      have h1 : has (m + 1) (t.drop i.toNat) = match splitTok (t.drop i.toNat) with | some (a, r) => a == [88] || a == [89] || a == [122] || has m r | none => false := by
        rw [d]; rfl
      rw [h1]; simp only
      have hk : t.getD i.toNat 0 = bget t i := (BufL.bget_eq_getD ..).symm
      generalize bget t i = k at hk
      have one : k ≠ 5 → k ≠ 14 → splitTok (t.drop i.toNat) = some ([k], t.drop (i.toNat + 1)) := by
        intro h5 h14; rw [d, hk]; simp [splitTok, h5, h14]
      by_cases a : k = 88
      · subst a; rw [one (by decide) (by decide)]; simp
      rw [ite_eq_right (show ¬ (k == 88) = true by simpa using a)]
      by_cases b : k = 89
      · subst b; rw [one (by decide) (by decide)]; simp
      rw [ite_eq_right (show ¬ (k == 89) = true by simpa using b)]
      by_cases c : k = 122
      · subst c; rw [one (by decide) (by decide)]; simp
      rw [ite_eq_right (show ¬ (k == 122) = true by simpa using c)]
      by_cases z : t0 t i = 0
      · rw [ite_eq_left (by simp [z]), t0_none t i ht l z]; rfl
      · rw [ite_eq_right (by simpa using z)]
        obtain ⟨p, q, r⟩ := t0_sound t i ht l z
        have hd := slice_head t i.toNat _ p q
        rw [hk] at hd
        have ne : ∀ k' : UInt64, k ≠ k' → (slice t i.toNat (t0 t i).toNat == [k']) = false := by
          intro k' h; rw [beq_eq_false_iff_ne]; intro e; rw [e] at hd; simp at hd; exact h hd.symm
        rw [r]; simp only [ne _ a, ne _ b, ne _ c, Bool.false_or]
        exact i13_eq t ht n m _ q (by omega) (by omega)
    · rw [ite_eq_right (fun k => l ((lt_bsize ht).1 k)), List.drop_eq_nil_of_le (by omega)]; rfl

theorem i14_sound (t : W) (ht : M24 t) : ∀ (n m : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < m → i14 n t i ≠ 0 →
    ∃ e, (i14 n t i).toNat = e + 1 ∧ i.toNat ≤ e ∧ e ≤ t.length ∧ scopes m (t.drop i.toNat) = some (slice t i.toNat e, t.drop e)
  | 0, _, _, _, _, h => absurd rfl h
  | _, 0, _, _, h, _ => by omega
  | n + 1, m + 1, i, hi, hm, h => by
    unfold i14 at h ⊢
    have len : ∀ k : UInt64, bget t i = k → k ≠ 0 → i.toNat < t.length := by
      intro k hk h0; rw [BufL.bget_eq_getD] at hk
      by_cases l : i.toNat < t.length
      · exact l
      · exact absurd (hk.symm.trans (getD_none (by omega))) h0
    by_cases a : bget t i = 50
    · have l := len _ a (by decide)
      rw [ite_eq_left (by simp [a])] at h ⊢
      have p := add1 (p := i) (by omega)
      obtain ⟨e, e1, e2, e3, e4⟩ := i14_sound t ht n m (i + 1) (by omega) (by omega) h
      refine ⟨e, e1, by omega, e3, ?_⟩
      rw [BufL.bget_eq_getD] at a; rw [p] at e4
      rw [drop_cons' l, a, slice_cons (by omega) e3, a]; simp only [scopes, e4, Option.map_some]
    rw [ite_eq_right (by simpa using a)] at h ⊢
    by_cases b : bget t i = 48
    · have l := len _ b (by decide)
      rw [ite_eq_left (by simp [b])] at h ⊢; simp only at h ⊢
      have p := add1 (p := i) (by omega)
      by_cases z : t0 t (i + 1) = 0
      · rw [ite_eq_left (by simp [z])] at h; exact absurd rfl h
      rw [ite_eq_right (by simpa using z)] at h ⊢
      by_cases y : i + 1 < bsize t
      · rw [ite_eq_left y] at h ⊢
        obtain ⟨q1, q2, q3⟩ := t0_sound t (i + 1) ht ((lt_bsize ht).1 y) z
        obtain ⟨e, e1, e2, e3, e4⟩ := i14_sound t ht n m _ q2 (by omega) h
        refine ⟨e, e1, by omega, e3, ?_⟩
        rw [BufL.bget_eq_getD] at b; rw [p] at q3 q1
        rw [drop_cons' l, b, slice_cons (by omega) e3, b]
        simp only [scopes, q3, Option.bind_some, e4, Option.map_some, List.cons_append, p]
        rw [← PrjSpec.slice_cut (by omega) e2]
      · rw [ite_eq_right y] at h; exact absurd rfl h
    · rw [ite_eq_right (by simpa using b)]
      have p := add1 (p := i) (by omega)
      refine ⟨i.toNat, p, Nat.le_refl _, hi, ?_⟩
      have : slice t i.toNat i.toNat = [] := by simp [slice]
      rw [this]
      rw [BufL.bget_eq_getD] at a b
      by_cases l : i.toNat < t.length
      · rw [drop_cons' l]; unfold scopes; split
        · rename_i h1; injection h1 with h1 _; exact absurd h1 a
        · rename_i h1; injection h1 with h1 _; exact absurd h1 b
        · rfl
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl

/-- every token of the program from `i` on, by the texts there: the way of `i15`, `i20`, `i21` -/
theorem i15_sound (t : W) (ht : M24 t) : ∀ (n m : Nat) (i c : UInt64), i.toNat ≤ t.length → t.length - i.toNat < m → c ≠ 0 → c.toNat + (t.length - i.toNat) < 2 ^ 32 → i15 n t i c ≠ 0 →
    ∃ l, texts m (t.drop i.toNat) = some l ∧ (i15 n t i c).toNat = c.toNat + l.length
  | 0, _, _, _, _, _, _, _, h => absurd rfl h
  | _, 0, _, _, _, h, _, _, _ => by omega
  | n + 1, m + 1, i, c, hi, hm, h0, hc, h => by
    unfold i15 at h ⊢
    by_cases l : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize ht).2 l)] at h ⊢; simp only at h ⊢
      by_cases z : i12 t i = 0
      · rw [ite_eq_left (by simp [z])] at h; exact absurd rfl h
      rw [ite_eq_right (by simpa using z)] at h ⊢
      have A := i12_at t i ht l z
      have T := texts_at A m
      rw [BufL.bget_eq_getD] at h ⊢
      by_cases k : t.getD i.toNat 0 = 88
      · rw [ite_eq_left (by simp only [k]; rfl)] at h ⊢
        rw [ite_eq_left k] at T
        obtain ⟨a, b, w | w⟩ := A
        · obtain ⟨-, w, hw⟩ := w
          have c1 : (c + 1).toNat = c.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
          obtain ⟨l', h1, h2⟩ := i15_sound t ht n m _ (c + 1) b (by omega) (fun e => by have := congrArg UInt64.toNat e; rw [c1] at this; simp at this) (by omega) h
          refine ⟨w :: l', ?_, ?_⟩
          · rw [T, hw]; simp [h1]
          · rw [h2, c1]; simp; omega
        · exact absurd k w.1
      · rw [ite_eq_right (by simpa using k)] at h ⊢
        rw [ite_eq_right k] at T
        obtain ⟨a, b, -⟩ := A
        obtain ⟨l', h1, h2⟩ := i15_sound t ht n m _ c b (by omega) h0 (by omega) h
        exact ⟨l', by rw [T, h1], h2⟩
    · rw [ite_eq_right (fun k => l ((lt_bsize ht).1 k)), List.drop_eq_nil_of_le (by omega)]; exact ⟨[], rfl, rfl⟩

/-! ### the words that are written -/
theorem i16_eq (k : UInt64) (o : W) : i16 k o = o ++ ctr k := by simp [i16, bpush, ctr]
theorem i17_eq (l : UInt64) (hl : l.toNat < 2 ^ 32) : ∀ (n : Nat) (k : UInt64) (o : W), k.toNat ≤ l.toNat → l.toNat - k.toNat ≤ n → i17 n k l o = o ++ ctrs (l.toNat - k.toNat) k
  | 0, k, o, h1, h2 => by rw [show l.toNat - k.toNat = 0 by omega]; simp [i17, ctrs]
  | n + 1, k, o, h1, h2 => by
    unfold i17
    by_cases h : k < l
    · have h' := UInt64.lt_iff_toNat_lt.1 h
      have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      rw [ite_eq_left h, i17_eq l hl n (k + 1) _ (by omega) (by omega), i16_eq, show l.toNat - k.toNat = (l.toNat - (k + 1).toNat) + 1 by omega]
      simp [ctrs, bpush]
    · have h' : ¬ k.toNat < l.toNat := fun e => h (UInt64.lt_iff_toNat_lt.2 e)
      rw [ite_eq_right h, show l.toNat - k.toNat = 0 by omega]; simp [ctrs]

/-- inside a text at `p`: the bytes `w` are left, then `r` -/
def In (t : W) (p : UInt64) (w r : W) : Prop := p.toNat < t.length ∧ textTok (t.drop p.toNat) = some (w, r)
theorem in_step {t : W} (ht : M24 t) {p : UInt64} {w r : W} (h : In t p w r) :
    (w = [] ∧ bget t p ≠ 1) ∨ ∃ b w', w = b :: w' ∧ bget t p = 1 ∧ bget t (p + 1) = b ∧ In t (p + 2) w' r := by
  obtain ⟨l, h⟩ := h
  have d := drop_cons' l
  rw [BufL.bget_eq_getD, BufL.bget_eq_getD, add1 (by omega)]
  generalize t.getD p.toNat 0 = k at d
  rw [d] at h
  cases e : t.drop (p.toNat + 1) with
  | nil =>
    rw [e] at h; unfold textTok at h; split at h
    · rename_i h1; injection h1 with h1 _; injection h with h; injection h with h _; subst h1 h; exact .inl ⟨rfl, by decide⟩
    · rename_i h1; injection h1 with _ h1; cases h1
    · cases h
  | cons b l' =>
    have l1 : p.toNat + 1 < t.length := by
      apply Decidable.byContradiction; intro n; rw [List.drop_eq_nil_of_le (by omega)] at e; cases e
    have d1 := drop_cons' l1
    rw [e] at h d1; injection d1 with d1 d2
    unfold textTok at h; split at h
    · rename_i h1; injection h1 with h1 _; injection h with h; injection h with h _; subst h1 h; exact .inl ⟨rfl, by decide⟩
    · rename_i h1; injection h1 with h1 h3; injection h3 with h3 h4; subst h1 h3 h4
      obtain ⟨⟨w', r'⟩, g1, g2⟩ := Option.map_eq_some_iff.1 h
      cases g2
      refine .inr ⟨_, w', rfl, rfl, d1.symm, ?_⟩
      have p2 := add2 (p := p) (by omega)
      rw [d2] at g1
      refine ⟨?_, by rw [p2]; exact g1⟩
      apply Decidable.byContradiction; intro n; rw [List.drop_eq_nil_of_le (by omega)] at g1; cases g1
    · cases h

theorem i18_eq (t : W) (ht : M24 t) (r : W) : ∀ (n : Nat) (p : UInt64) (w o : W), In t p w r →
    ∃ q, i18 n t p o = (q, o ++ (w ++ List.replicate n 0).take n) ∧ In t q (w.drop n) r
  | 0, p, w, o, h => ⟨p, by simp [i18], by simpa using h⟩
  | n + 1, p, w, o, h => by
    unfold i18
    rcases in_step ht h with ⟨rfl, h1⟩ | ⟨b, w', rfl, h1, h2, h3⟩
    · rw [ite_eq_right (by simpa using h1)]
      obtain ⟨q, g1, g2⟩ := i18_eq t ht r n p [] (bpush o 0) h
      exact ⟨q, by rw [g1]; simp [bpush, List.replicate_succ], by simpa using g2⟩
    · rw [ite_eq_left (by simp [h1]), h2]
      obtain ⟨q, g1, g2⟩ := i18_eq t ht r n (p + 2) w' (bpush o b) h3
      refine ⟨q, ?_, by simpa using g2⟩
      rw [g1]; simp only [bpush, List.append_assoc, List.cons_append, List.nil_append, List.take_succ_cons]
      have : (w' ++ List.replicate (n + 1) 0).take n = (w' ++ List.replicate n 0).take n := by
        rw [List.replicate_succ', ← List.append_assoc]; exact List.take_append_of_le_length (by simp)
      rw [this]

theorem t260_app : ∀ (n : Nat) (a : UInt64) (o : W), t260 n a o = o ++ t260 n a []
  | 0, _, o => by simp [t260]
  | n + 1, a, o => by simp only [t260, t260_app n _ (bpush o _), t260_app n _ (bpush [] _)]; simp [bpush]
theorem t260_in (n : Nat) (a : UInt64) (o x : W) : t260 n a (o ++ x) = o ++ t260 n a x := by rw [t260_app, t260_app n a x, List.append_assoc]
theorem k_LW (o : W) : t260 7 4187013561719814 o = o ++ LW := by rw [t260_app, show LW = t260 7 4187013561719814 [] by decide]
theorem k_ON (o : W) : t260 4 29098510 o = o ++ ON := by rw [t260_app, show ON = t260 4 29098510 [] by decide]
theorem k_ARG (o : W) : t260 7 990797690600686094 (t260 7 3694432352476166 o) = o ++ ARG := by
  rw [t260_app 7, t260_app 7 _ o, show ARG = t260 7 3694432352476166 [] ++ t260 7 990797690600686094 [] by decide]; simp
theorem k_TY (o : W) : t260 6 5772579176974 o = o ++ TY := by rw [t260_app, show TY = t260 6 5772579176974 [] by decide]
theorem k_PN (o : W) : t260 6 7696724525582 o = o ++ PN := by rw [t260_app, show PN = t260 6 7696724525582 [] by decide]
set_option maxRecDepth 20000 in
theorem i10_eq (o : W) : i10 o = o ++ PRE := by
  have : ∀ o, i10 o = o ++ i10 [] := by
    intro o; have : i10 (o ++ []) = o ++ i10 [] := by unfold i10; simp only [t260_in]
    rwa [List.append_nil] at this
  rw [this, show PRE = i10 [] by decide]
set_option maxRecDepth 20000 in
theorem i11_eq (o : W) : i11 o = o ++ MID := by
  have : ∀ o, i11 o = o ++ i11 [] := by
    intro o; have : i11 (o ++ []) = o ++ i11 [] := by unfold i11; simp only [t260_in]
    rwa [List.append_nil] at this
  rw [this, show MID = i11 [] by decide]

theorem i27_eq (e : UInt64) (he : e.toNat < 2 ^ 24) : ∀ (n f : Nat) (p : UInt64) (w o : W), p.toNat < 2 ^ 25 → (p.toNat + 2 * w.length = e.toNat ∨ (w = [] ∧ e.toNat ≤ p.toNat)) → w.length ≤ n → w.length ≤ f →
    i27 n p e o = o ++ opens f w
  | 0, f, p, w, o, _, _, h1, h2 => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases f <;> simp [i27, opens]
  | n + 1, f, p, w, o, hp, h, h1, h2 => by
    unfold i27
    by_cases hw : w = []
    · subst hw
      rw [ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; simp at h; omega)]; cases f <;> simp [opens]
    have hl : 1 ≤ w.length := by cases w <;> simp at hw ⊢
    have h' : p.toNat + 2 * w.length = e.toNat := h.resolve_right fun x => hw x.1
    obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
    have p1 : (p + 64).toNat = p.toNat + 64 := by rw [UInt64.toNat_add]; simp; omega
    rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt]; omega), i27_eq e he n f (p + 64) (w.drop 32) _ (by omega) ?_ (by simp; omega) (by simp; omega), k_LW]
    · conv => rhs; unfold opens
      rw [ite_eq_right hw]; simp
    · by_cases c : 32 ≤ w.length
      · left; rw [p1, List.length_drop]; omega
      · right; exact ⟨List.drop_eq_nil_of_le (by omega), by omega⟩
theorem i19_eq (t : W) (ht : M24 t) (r : W) : ∀ (n f : Nat) (p : UInt64) (w o : W), In t p w r → w.length ≤ n → w.length ≤ f → i19 n t p o = o ++ blocks f w
  | 0, f, p, w, o, h, h1, h2 => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; cases f <;> simp [i19, blocks]
  | n + 1, f, p, w, o, h, h1, h2 => by
    unfold i19
    rcases in_step ht h with ⟨rfl, g⟩ | ⟨b, w', hw, g, -, -⟩
    · rw [ite_eq_right (by simpa using g)]; cases f <;> simp [blocks]
    · rw [ite_eq_left (by simp [g])]
      have hl : 1 ≤ w.length := by rw [hw]; simp
      obtain ⟨f, rfl⟩ : ∃ k, f = k + 1 := ⟨f - 1, by omega⟩
      obtain ⟨p1, e1, h1'⟩ := i18_eq t ht r 8 p w (t26 o 5) h
      rw [e1]; simp only
      obtain ⟨p2, e2, h2'⟩ := i18_eq t ht r 8 p1 _ (t26 _ 5) h1'
      rw [e2]; simp only
      obtain ⟨p3, e3, h3'⟩ := i18_eq t ht r 8 p2 _ (t26 _ 5) h2'
      rw [e3]; simp only
      obtain ⟨p4, e4, h4'⟩ := i18_eq t ht r 8 p3 _ (t26 _ 5) h3'
      rw [e4]; simp only
      rw [i19_eq t ht r n f p4 _ _ h4' (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)]
      conv => rhs; unfold blocks
      rw [ite_eq_right (by rw [hw]; simp)]
      simp only [num, List.drop_drop, bpush, List.append_assoc, List.cons_append, List.nil_append]

theorem arms_nil (k : UInt64) : arms [] k = [] := rfl
theorem i20_eq (t : W) (ht : M24 t) : ∀ (n m : Nat) (i k : UInt64) (o : W) (l : List W), i.toNat ≤ t.length → t.length - i.toNat < n → texts m (t.drop i.toNat) = some l → i20 n t i k o = o ++ arms l k
  | 0, _, _, _, _, _, _, h, _ => by omega
  | _, 0, _, _, _, _, _, _, h => by simp [texts] at h
  | n + 1, m + 1, i, k, o, l, hi, hn, h => by
    unfold i20
    by_cases j : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize ht).2 j)]
      have z : i12 t i ≠ 0 := fun z => by rw [i12_none t i ht j z] at h; cases h
      have A := i12_at t i ht j z
      rw [texts_at A m] at h
      rw [BufL.bget_eq_getD]
      by_cases c : t.getD i.toNat 0 = 88
      · rw [ite_eq_left (by simp only [c]; rfl)]
        rw [ite_eq_left c] at h
        obtain ⟨a, b, w | w⟩ := A
        · obtain ⟨-, w, hw⟩ := w
          rw [hw, Option.bind_some] at h
          obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          have hl : w.length ≤ t.length := by
            have := txt_len hw; simp at this; omega
          have p1 := add1 (p := i) (by omega)
          have e1 : (i12 t i - 1).toNat = i.toNat + 1 + 2 * w.length := by
            have := txt_len hw; simp only [List.length_drop] at this
            have := ht
            rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp; omega
          have I : In t (i + 1) w (t.drop (i12 t i).toNat) := by
            refine ⟨?_, by rw [p1]; exact hw⟩
            apply Decidable.byContradiction; intro n; rw [List.drop_eq_nil_of_le (by omega)] at hw; cases hw
          rw [i20_eq t ht n m _ (k + 1) _ l' b (by omega) h1, i19_eq t ht _ 16777216 w.length (i + 1) w _ I (by omega) (Nat.le_refl _), k_ON, i27_eq _ (by rw [e1]; have h24 : t.length < 2 ^ 24 := ht; have := txt_len hw; simp only [List.length_drop] at this; omega) 16777216 w.length (i + 1) w _ (by omega) (.inl (by rw [e1]; omega)) (by omega) (Nat.le_refl _), i16_eq]
          simp [arms, bpush]
        · exact absurd c w.1
      · rw [ite_eq_right (by simpa using c)]
        rw [ite_eq_right c] at h
        exact i20_eq t ht n m _ k o l A.2.1 (by have := A.1; omega) h
    · rw [ite_eq_right (fun k => j ((lt_bsize ht).1 k))]
      rw [List.drop_eq_nil_of_le (by omega)] at h; cases h; simp [arms]

theorem i21_eq (t : W) (ht : M24 t) : ∀ (n m : Nat) (i k : UInt64) (o : W) (l : List W), i.toNat ≤ t.length → t.length - i.toNat < n → texts m (t.drop i.toNat) = some l →
    ∃ b, body m (t.drop i.toNat) k = some b ∧ i21 n t i k o = o ++ b
  | 0, _, _, _, _, _, _, h, _ => by omega
  | _, 0, _, _, _, _, _, _, h => by simp [texts] at h
  | n + 1, m + 1, i, k, o, l, hi, hn, h => by
    unfold i21
    by_cases j : i.toNat < t.length
    · rw [ite_eq_left ((lt_bsize ht).2 j)]; simp only
      have z : i12 t i ≠ 0 := fun z => by rw [i12_none t i ht j z] at h; cases h
      have A := i12_at t i ht j z
      rw [texts_at A m] at h
      rw [body_at A m k]
      rw [BufL.bget_eq_getD]
      by_cases c : t.getD i.toNat 0 = 88
      · rw [ite_eq_left c, ite_eq_left (show (t.getD i.toNat 0 == 88) = true by simp only [c]; rfl)]
        rw [ite_eq_left c] at h
        obtain ⟨a, b, w | w⟩ := A
        · obtain ⟨-, w, hw⟩ := w
          rw [hw, Option.bind_some] at h
          obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨b', g1, g2⟩ := i21_eq t ht n m _ (k + 1) (t26 (i16 k (t260 7 990797690600686094 (t260 7 3694432352476166 o))) 7) l' b (by omega) h1
          refine ⟨_, by rw [g1]; rfl, ?_⟩
          rw [g2, k_ARG, i16_eq]; simp [bpush]
        · exact absurd c w.1
      · rw [ite_eq_right c, ite_eq_right (show ¬ (t.getD i.toNat 0 == 88) = true by simpa using c)]
        rw [ite_eq_right c] at h
        obtain ⟨a, b, w | w⟩ := A
        · exact absurd w.1 c
        obtain ⟨-, w⟩ := w
        have hd := slice_head t i.toNat _ a b
        obtain ⟨b', g1, g2⟩ := i21_eq t ht n m _ k (if (t.getD i.toNat 0 == 89) = true then t260 6 5772579176974 o else if (t.getD i.toNat 0 == 122) = true then t260 6 7696724525582 o else t6 16777216 t i (i12 t i) o) l b (by omega) h
        refine ⟨_, by rw [g1]; rfl, ?_⟩
        rw [g2, k_TY, k_PN, t6_eq _ t _ _ o ht b (by omega) (by omega)]
        have one : ∀ c' : UInt64, c' ≠ 5 → c' ≠ 14 → (t.getD i.toNat 0 = c' ↔ slice t i.toNat (i12 t i).toNat = [c']) := by
          intro c' h5 h14; constructor
          · intro e; rw [drop_cons' j, e] at w; simp only [splitTok, h5, h14, ite_false] at w; injection w with w; injection w with w _; exact w.symm
          · intro e; rw [e] at hd; simp at hd; rw [List.getD_eq_getElem?_getD]; exact hd.symm
        by_cases c1 : t.getD i.toNat 0 = 89
        · rw [ite_eq_left (by simp only [c1]; rfl), ite_eq_left ((one 89 (by decide) (by decide)).1 c1)]; simp
        rw [ite_eq_right (by simpa using c1), ite_eq_right (fun e => c1 ((one 89 (by decide) (by decide)).2 e))]
        by_cases c2 : t.getD i.toNat 0 = 122
        · rw [ite_eq_left (by simp only [c2]; rfl), ite_eq_left ((one 122 (by decide) (by decide)).1 c2)]; simp
        rw [ite_eq_right (by simpa using c2), ite_eq_right (fun e => c2 ((one 122 (by decide) (by decide)).2 e))]; simp
    · rw [ite_eq_right (fun k => j ((lt_bsize ht).1 k))]
      rw [List.drop_eq_nil_of_le (by omega)] at h ⊢; exact ⟨[], rfl, by simp⟩

/-! ### the lengths -/
theorem opens_len : ∀ (f : Nat) (w : W), (opens f w).length ≤ 7 * w.length
  | 0, w => by simp [opens]
  | f + 1, w => by
    unfold opens; split
    · simp
    · rename_i h
      have := opens_len f (w.drop 32)
      have hw : 1 ≤ w.length := by cases w <;> simp at h ⊢
      simp only [List.length_append, List.length_drop, show LW.length = 7 from rfl] at this ⊢; omega
theorem blocks_len : ∀ (f : Nat) (w : W), (blocks f w).length ≤ 37 * w.length
  | 0, w => by simp [blocks]
  | f + 1, w => by
    unfold blocks; split
    · simp
    · rename_i h
      have := blocks_len f (w.drop 32)
      have hw : 1 ≤ w.length := by cases w <;> simp at h ⊢
      have n : ∀ w : W, (num w).length = 9 := fun w => by simp [num]
      simp only [List.length_append, n, List.length_cons, List.length_drop] at this ⊢; omega
/-- the words of the texts -/
def sz (l : List W) : Nat := (l.map fun w => w.length + 1).sum
theorem sz_cons (w : W) (l : List W) : sz (w :: l) = w.length + 1 + sz l := by simp [sz]
theorem arms_len : ∀ (l : List W) (k : UInt64), (arms l k).length ≤ 54 * sz l
  | [], _ => by simp [arms, sz]
  | w :: l, k => by
    have := arms_len l (k + 1); have := opens_len w.length w; have := blocks_len w.length w
    simp only [arms, sz_cons, List.length_append, List.length_cons, show ON.length = 4 from rfl, show (ctr k).length = 6 from rfl] at this ⊢; omega
theorem ctrs_len : ∀ (n : Nat) (k : UInt64), (ctrs n k).length = 7 * n
  | 0, _ => rfl
  | n + 1, k => by simp only [ctrs, List.length_append, List.length_cons, ctrs_len n, show (ctr k).length = 6 from rfl]; omega
theorem split_len {l a r : W} (h : splitTok l = some (a, r)) : a.length + r.length = l.length ∧ 1 ≤ a.length :=
  ⟨by rw [splitTok_app h, List.length_append], splitTok_len h⟩
theorem texts_len : ∀ (f : Nat) (ts : W) (l : List W), texts f ts = some l → sz l ≤ ts.length
  | 0, _, _, h => by simp [texts] at h
  | f + 1, [], l, h => by simp [texts] at h; subst h; simp [sz]
  | f + 1, k :: r, l, h => by
    by_cases c : k = 88
    · subst c; simp only [texts] at h
      obtain ⟨⟨w, r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have h2 : (texts f r').map (w :: ·) = some l := h2
      obtain ⟨l', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have := texts_len f _ _ h3; have := txt_len h1; simp only [sz_cons, List.length_cons] at this ⊢; omega
    · rw [texts_ne _ _ _ c] at h
      obtain ⟨⟨w, r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have := texts_len f _ _ h2; have := split_len h1; omega
theorem body_len : ∀ (f : Nat) (ts : W) (k : UInt64) (b : W), body f ts k = some b → b.length ≤ 24 * ts.length
  | 0, _, _, _, h => by simp [body] at h
  | f + 1, [], k, b, h => by simp [body] at h; subst h; simp
  | f + 1, c :: r, k, b, h => by
    by_cases c8 : c = 88
    · subst c8; simp only [body] at h
      obtain ⟨⟨w, r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      have h2 : (body f r' (k + 1)).map (ARG ++ ctr k ++ 7 :: ·) = some b := h2
      obtain ⟨l', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have := body_len f _ _ _ h3; have := txt_len h1
      simp only [List.length_append, List.length_cons, show ARG.length = 14 from rfl, show (ctr k).length = 6 from rfl]; omega
    · rw [body_ne _ _ _ _ c8] at h
      obtain ⟨⟨w, r'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
      have := body_len f _ _ _ h3; have := split_len h1
      have : (if w = [89] then TY else if w = [122] then PN else w).length ≤ 6 * w.length := by
        split
        · rename_i e; subst e; decide
        · split
          · rename_i e; subst e; decide
          · omega
      simp only [List.length_append]; omega

set_option maxRecDepth 4000 in
/-- **the stage meets its specification** -/
theorem i22_sound (t : W) (ht : M24 t) (h : i22 t ≠ []) : strs t = some (i22 t) := by
  unfold i22 at h ⊢
  have H := i13_eq t ht 16777216 (t.length + 1) 0 (by simp) (by simp; omega) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at H
  unfold strs; simp only
  by_cases a : has (t.length + 1) t = true
  case neg =>
    have a' : has (t.length + 1) t = false := by simpa using a
    rw [H, a', ite_eq_left rfl]; rfl
  rw [H, ite_eq_left a] at h ⊢
  rw [ite_eq_right (show ¬ has (t.length + 1) t = false by rw [a]; simp)]
  rw [ite_eq_right (show ¬ ((1 : UInt64) == 0) = true by decide)] at h ⊢
  simp only at h ⊢
  have s0 : i14 16777216 t 0 ≠ 0 := by
    intro e; rw [e] at h
    have : i15 16777216 t (0 - 1) 1 = 1 := by unfold i15; rw [ite_eq_right (fun k => by have := (lt_bsize ht).1 k; simp at this; omega)]
    rw [this, ite_eq_right (by decide)] at h; exact absurd rfl h
  obtain ⟨e, e1, -, e3, e4⟩ := i14_sound t ht _ (t.length + 1) 0 (by simp) (by simp) s0
  have e5 : (i14 16777216 t 0 - 1).toNat = e := by rw [UInt64.toNat_sub, e1]; simp; omega
  simp only [UInt64.toNat_zero, List.drop_zero] at e4
  generalize i14 16777216 t 0 - 1 = s at *
  subst e5
  by_cases g : i15 16777216 t s 1 - 2 < 126
  case neg => rw [ite_eq_right g] at h; exact absurd rfl h
  rw [ite_eq_left g] at h ⊢
  have g' : 2 ≤ (i15 16777216 t s 1).toNat ∧ (i15 16777216 t s 1).toNat < 128 := by
    have := UInt64.lt_iff_toNat_lt.1 g; rw [UInt64.toNat_sub] at this; have := (i15 16777216 t s 1).toNat_lt; simp at *; omega
  obtain ⟨l, l1, l2⟩ := i15_sound t ht _ (t.length + 1) s 1 e3 (by omega) (by decide) (by simp; omega) (fun z => by rw [z] at g'; simp at g')
  simp only [UInt64.reduceToNat] at l2
  obtain ⟨b, b1, b2⟩ := i21_eq t ht 16777216 (t.length + 1) s 1 (i20 16777216 t s 1 (i11 (i17 127 1 (i15 16777216 t s 1) (i10 (t6 16777216 t 0 s bnew))))) l e3 (by omega) l1
  have E : i21 16777216 t s 1 (i20 16777216 t s 1 (i11 (i17 127 1 (i15 16777216 t s 1) (i10 (t6 16777216 t 0 s bnew))))) =
      slice t 0 s.toNat ++ PRE ++ ctrs l.length 1 ++ MID ++ arms l 1 ++ b := by
    rw [b2, i20_eq t ht _ _ s 1 _ l e3 (by omega) l1, i11_eq, i17_eq _ (by omega) _ _ _ (by simp; omega) (by simp; omega), i10_eq, t6_eq _ t 0 s _ ht e3 (by simp) (by simp; omega),
      l2, show 1 + l.length - (1 : UInt64).toNat = l.length by simp]
    simp [bnew]
  rw [E] at h ⊢
  rw [e4, Option.bind_some]; simp only
  rw [l1, Option.bind_some, b1, Option.bind_some]
  generalize ho : slice t 0 s.toNat ++ PRE ++ ctrs l.length 1 ++ MID ++ arms l 1 ++ b = o at *
  have n1 := arms_len l 1
  have n2 := texts_len _ _ _ l1
  have n3 := body_len _ _ _ _ b1
  have n4 : o.length < 2 ^ 40 := by
    rw [← ho]; simp only [List.length_append, slice_len (Nat.zero_le _) e3, ctrs_len, show PRE.length = 296 from rfl, show MID.length = 90 from rfl]
    simp only [List.length_drop] at n2 n3; have : t.length < 16777216 := ht; omega
  have n5 : (bsize o).toNat = o.length := by simp [bsize]; omega
  by_cases u : bsize o < 16777216
  · rw [ite_eq_left u, ite_eq_left ⟨by rintro rfl; simp at l2; omega, by omega, by have := UInt64.lt_iff_toNat_lt.1 u; rw [n5] at this; simpa using this⟩]
  · rw [ite_eq_right u] at h; exact absurd rfl h

/-! ### the words are well formed: what the lexer gives (`NanoMain.TokLS`) becomes `NanoMain.TokLX` -/
open NanoMain ParSpec
/-- a piece that may stand in front of well-formed words -/
def Fr (a : W) : Prop := ∀ u, TokLX u → TokLX (a ++ u)
theorem Fr.nil : Fr [] := fun u h => h
theorem Fr.app {a b : W} (ha : Fr a) (hb : Fr b) : Fr (a ++ b) := fun u h => by rw [List.append_assoc]; exact ha _ (hb u h)
theorem Fr.kw (k : UInt64) (h : k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true) : Fr [k] := fun u hu => .kw k h.1 h.2.1 h.2.2 hu
theorem Fr.cons {k : UInt64} {b : W} (h : k ≠ 5 ∧ k ≠ 14 ∧ dsTag k.toNat = true) (hb : Fr b) : Fr (k :: b) := (Fr.kw k h).app hb
theorem txt_flat {l : W} : ∀ {r w : W}, textTok l = some (w, r) → l = w.flatMap (fun c => [1, c]) ++ 0 :: r := by
  induction l using textTok.induct with
  | case1 r => intro r' w h; simp [textTok] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | case2 b l ih => intro r' w h; simp only [textTok] at h; obtain ⟨⟨a, a'⟩, g1, g2⟩ := Option.map_eq_some_iff.1 h; cases g2; rw [ih g1]; simp
  | case3 l h1 h2 => intro r' w h; simp [textTok] at h
theorem flat_txt (w r : W) : textTok (w.flatMap (fun c => [1, c]) ++ 0 :: r) = some (w, r) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append, textTok, ih, Option.map_some]

/-- a check for the constant words -/
def chk : Nat → W → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, k :: r =>
    if k = 5 then decide (8 ≤ r.length) && (r.take 8).all (fun b => decide (b.toNat < 256)) && chk f (r.drop 8)
    else if k = 14 then match textTok r with
      | some (w, r') => decide (w ≠ []) && w.all (fun b => decide (b.toNat < 256)) && !(preW.map (·.map UInt8.toUInt64)).contains w && chk f r'
      | none => false
    else (k == 55 || dsTag k.toNat) && chk f r
theorem chk_Fr : ∀ (f : Nat) (a : W), chk f a = true → Fr a
  | 0, _, h => by simp [chk] at h
  | f + 1, [], _ => .nil
  | f + 1, k :: r, h => by
    unfold chk at h
    by_cases h5 : k = 5
    · rw [ite_eq_left h5] at h; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
      intro u hu
      have := chk_Fr f _ h.2 u hu
      have := TokLB.num (p := true) (r.take 8) (by simp; omega) h.1.2 this
      rw [h5]; simpa only [List.cons_append, ← List.append_assoc, List.take_append_drop] using this
    rw [ite_eq_right h5] at h
    by_cases h14 : k = 14
    · rw [ite_eq_left h14] at h
      split at h
      · rename_i w r' hw
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        intro u hu
        have := TokLB.id (p := true) w h1 ⟨h2, h3⟩ (chk_Fr f _ h4 u hu)
        rw [h14, txt_flat hw]; simpa using this
      · cases h
    rw [ite_eq_right h14] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    intro u hu
    have := chk_Fr f _ h.2 u hu
    rcases h.1 with h1 | h1
    · exact .op k (.inr (.inl h1)) this
    · exact .kw k h5 h14 h1 this

set_option maxRecDepth 20000 in
theorem PRE_Fr : Fr PRE := chk_Fr 300 _ (by decide)
set_option maxRecDepth 20000 in
theorem MID_Fr : Fr MID := chk_Fr 100 _ (by decide)
theorem ctr_Fr (k : UInt64) (h : k.toNat < 128) : Fr (ctr k) := fun u hu => by
  refine TokLB.id (p := true) [34, 128 + k] (by simp) ⟨?_, ?_⟩ hu
  · intro c hc; simp at hc; rcases hc with rfl | rfl
    · decide
    · rw [UInt64.toNat_add]; simp; omega
  · intro hp; exact absurd (by simp : (34 : UInt64) ∈ [34, 128 + k]) ((by decide : ∀ p ∈ preW.map (·.map UInt8.toUInt64), (34 : UInt64) ∉ p) _ hp)
theorem ctrs_Fr : ∀ (n : Nat) (k : UInt64), k.toNat + n ≤ 128 → Fr (ctrs n k)
  | 0, _, _ => .nil
  | n + 1, k, h => by
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    exact Fr.cons (by decide) ((ctr_Fr k (by omega)).app (ctrs_Fr n _ (by omega)))
theorem num_Fr {w : W} (h : ∀ c ∈ w, c.toNat < 256) : Fr (num w) := fun u hu => by
  refine TokLB.num (p := true) _ (by simp) (fun b hb => ?_) hu
  have := List.mem_of_mem_take hb
  rcases List.mem_append.1 this with h1 | h1
  · exact h _ h1
  · rw [(List.mem_replicate.1 h1).2]; decide
theorem opens_Fr : ∀ (f : Nat) (w : W), Fr (opens f w)
  | 0, _ => .nil
  | f + 1, w => by
    unfold opens; split
    · exact .nil
    · exact (chk_Fr 9 LW (by decide)).app (opens_Fr f _)
theorem blocks_Fr : ∀ (f : Nat) (w : W), (∀ c ∈ w, c.toNat < 256) → Fr (blocks f w)
  | 0, _, _ => .nil
  | f + 1, w, h => by
    have d : ∀ n, ∀ c ∈ w.drop n, c.toNat < 256 := fun n c hc => h c (List.mem_of_mem_drop hc)
    unfold blocks; split
    · exact .nil
    · exact ((((num_Fr h).app (num_Fr (d 8))).app (num_Fr (d 16))).app (num_Fr (d 24))).app (Fr.cons (by decide) (blocks_Fr f _ (d 32)))
theorem arms_Fr : ∀ (l : List W) (k : UInt64), (∀ w ∈ l, ∀ c ∈ w, c.toNat < 256) → k.toNat + l.length ≤ 128 → Fr (arms l k)
  | [], _, _, _ => .nil
  | w :: l, k, h, hk => by
    simp only [List.length_cons] at hk
    have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have := arms_Fr l (k + 1) (fun w hw => h w (by simp [hw])) (by omega)
    unfold arms
    have a := (Fr.cons (k := 18) (by decide) (Fr.cons (k := 108) (by decide) (ctr_Fr k (by omega)))).app
      (Fr.cons (k := 19) (by decide) ((((opens_Fr w.length w).app (chk_Fr 9 ON (by decide))).app (blocks_Fr w.length w (h w (by simp)))).app this))
    simpa only [List.append_assoc, List.cons_append] using a

/-- whole tokens, none of them a text, `String` or `puts` -/
inductive Sp : W → Prop
  | nil : Sp []
  | tok {a r : W} : (∀ t, splitTok (a ++ t) = some (a, t)) → a ≠ [88] → a ≠ [89] → a ≠ [122] → a.head? ≠ some 88 → Sp r → Sp (a ++ r)
theorem Sp.one {k : UInt64} (h : k ≠ 5 ∧ k ≠ 14 ∧ k ≠ 88 ∧ k ≠ 89 ∧ k ≠ 122) : Sp [k] := by
  have := Sp.tok (a := [k]) (r := []) (fun t => by simp [splitTok, h.1, h.2.1]) (by simp [h.2.2.1]) (by simp [h.2.2.2.1]) (by simp [h.2.2.2.2]) (by simp [h.2.2.1]) .nil
  simpa using this
theorem Sp.app {a b : W} (ha : Sp a) (hb : Sp b) : Sp (a ++ b) := by
  induction ha with
  | nil => exact hb
  | tok h1 h2 h3 h4 h5 _ ih => rw [List.append_assoc]; exact .tok h1 h2 h3 h4 h5 ih
theorem Sp.num {bs : W} (h : bs.length = 8) : Sp (5 :: bs) := by
  have := Sp.tok (a := 5 :: bs) (r := []) (fun t => by simp [splitTok, List.take_left' h, List.drop_left' h, h]) (by simp) (by simp) (by simp) (by simp) .nil
  simpa using this
theorem Sp.id (w : W) : Sp (14 :: w.flatMap (fun c => [1, c]) ++ [0]) := by
  have := Sp.tok (a := 14 :: w.flatMap (fun c => [1, c]) ++ [0]) (r := []) (fun t => by
    have := identTok_flat w t
    simp only [List.cons_append, List.append_assoc, List.nil_append] at this ⊢; simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, this, Option.map_some]) (by simp) (by simp) (by simp) (by simp) .nil
  simpa using this
/-- the walks over such words -/
theorem Sp.texts {e : W} (h : Sp e) (t : W) : ∀ (f : Nat) (l : List W), StrSpec.texts f (e ++ t) = some l → ∃ f', StrSpec.texts f' t = some l ∧ ∀ (k : UInt64) (b : W), body f (e ++ t) k = some b → ∃ b', body f' t k = some b' ∧ b = e ++ b' := by
  induction h with
  | nil => intro f l h; exact ⟨f, h, fun k b h => ⟨b, h, rfl⟩⟩
  | @tok a r h1 h2 h3 h4 h5 _ ih =>
    intro f l h
    have := splitTok_len (h1 (r ++ t))
    cases f with
    | zero => simp [StrSpec.texts] at h
    | succ f =>
      cases a with
      | nil => simp at this
      | cons c a =>
        have hc : c ≠ 88 := by simpa using h5
        have H := h1 (r ++ t)
        rw [List.append_assoc]
        simp only [List.append_assoc, List.cons_append] at h H ⊢
        rw [texts_ne _ _ _ hc, H, Option.bind_some] at h
        obtain ⟨f', g1, g2⟩ := ih f l h
        refine ⟨f', g1, fun k b hb => ?_⟩
        rw [body_ne _ _ _ _ hc, H, Option.bind_some] at hb
        obtain ⟨b1, q1, rfl⟩ := Option.map_eq_some_iff.1 hb
        obtain ⟨b', q2, rfl⟩ := g2 k b1 q1
        exact ⟨b', q2, by simp [h3, h4]⟩
theorem Sp.has {e : W} (h : Sp e) (t : W) : ∀ (f : Nat), (e ++ t).length < f → StrSpec.has f (e ++ t) = false → ∃ f', t.length < f' ∧ StrSpec.has f' t = false := by
  induction h with
  | nil => intro f hl h; exact ⟨f, hl, h⟩
  | @tok a r h1 h2 h3 h4 h5 _ ih =>
    intro f hl h
    have := splitTok_len (h1 (r ++ t))
    cases f with
    | zero => omega
    | succ f =>
      cases a with
      | nil => simp at this
      | cons c a =>
        have H := h1 (r ++ t)
        rw [List.append_assoc] at h
        simp only [List.cons_append] at h H
        unfold StrSpec.has at h; rw [H] at h
        simp only [Bool.or_eq_false_iff] at h
        exact ih f (by simp at hl ⊢; omega) h.2

/-- a step of the lexer: words that stay, a text, `String` or `puts` -/
theorem pc_cases {e : W} (h : Pc e) : (Sp e ∧ Fr e) ∨ (∃ w : W, (∀ c ∈ w, c.toNat < 256) ∧ e = 88 :: w.flatMap (fun c => [1, c]) ++ [0]) ∨ e = [89] ∨ e = [122] := by
  have nt : ∀ {k : UInt64}, k.toNat ≠ 5 ∧ k.toNat ≠ 14 ∧ k.toNat ≠ 88 ∧ k.toNat ≠ 89 ∧ k.toNat ≠ 122 → k ≠ 5 ∧ k ≠ 14 ∧ k ≠ 88 ∧ k ≠ 89 ∧ k ≠ 122 := by
    rintro k ⟨h1, h2, h3, h4, h5⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp_all
  cases h with
  | nil => exact .inl ⟨.nil, .nil⟩
  | kw t h5 h14 h => have := dsTag_le h; exact .inl ⟨.one (nt ⟨fun e => h5 (UInt64.toNat_inj.1 e), fun e => h14 (UInt64.toNat_inj.1 e), by omega, by omega, by omega⟩), .kw t ⟨h5, h14, h⟩⟩
  | num bs h8 hb => exact .inl ⟨.num h8, fun u hu => .num bs h8 hb hu⟩
  | id nm hne hb => exact .inl ⟨.id nm, fun u hu => by have := TokLB.id (p := true) nm hne hb hu; simpa using this⟩
  | sc o n =>
    refine .inl ⟨?_, fun u hu => .sc o n hu⟩
    unfold LexSpec.scopeTok; split
    · cases o <;> exact .one (by decide)
    · have : (n.flatMap fun b => [1, b.toUInt64]) = (n.map UInt8.toUInt64).flatMap (fun c => [1, c]) := by simp [List.flatMap_map]
      rw [this]
      have i := Sp.id (n.map UInt8.toUInt64)
      cases o
      · exact (Sp.one (k := 49) (by decide)).app i
      · exact (Sp.one (k := 48) (by decide)).app i
  | pp t h => exact .inl ⟨.one (by rcases h with rfl | rfl <;> decide), fun u hu => .pp t h hu⟩
  | op t h => exact .inl ⟨.one (by rcases h with rfl | rfl | rfl <;> decide), fun u hu => .op t h hu⟩
  | cm t h1 h2 =>
    have h1' := UInt64.le_iff_toNat_le.1 h1
    have h2' : t.toNat ≤ 83 := by rcases h2 with h | h
                                  · have := UInt64.le_iff_toNat_le.1 h; simp at this; omega
                                  · have := UInt64.le_iff_toNat_le.1 h.2; simpa using this
    simp at h1'
    exact .inl ⟨.one (nt (by omega)), fun u hu => .cm t h1 h2 hu⟩
  | fn t h1 h2 => 
    have h1' := UInt64.le_iff_toNat_le.1 h1; have h2' := UInt64.le_iff_toNat_le.1 h2; simp at h1' h2'
    exact .inl ⟨.one (nt (by omega)), fun u hu => .fn t h1 h2 hu⟩
  | pr t h1 h2 =>
    have h1' := UInt64.le_iff_toNat_le.1 h1; have h2' := UInt64.le_iff_toNat_le.1 h2; simp at h1' h2'
    exact .inl ⟨.one (nt (by omega)), fun u hu => .pr t rfl h1 h2 hu⟩
  | tx w h => exact .inr (.inl ⟨w, h, rfl⟩)
  | wd t h => exact .inr (.inr (h.imp (fun e => by rw [e]) (fun e => by rw [e])))
  | ch bs k h8 hb hk =>
    refine .inl ⟨?_, ?_⟩
    · have := ((Sp.one (k := 6) (by decide)).app (Sp.num h8)).app (((Sp.one (k := 8) (by decide)).app (Sp.one (k := k) (by rcases hk with rfl | rfl <;> decide))).app (Sp.one (k := 7) (by decide)))
      simpa using this
    · have : Fr (6 :: (5 :: bs) ++ (8 :: k :: [7])) := (Fr.cons (by decide) (fun u hu => TokLB.num (p := true) bs h8 hb hu)).app
        (Fr.cons (by decide) (Fr.cons (by rcases hk with rfl | rfl <;> decide) (Fr.kw 7 (by decide))))
      simpa using this

theorem texts_tok {ts : W} (h : TokLS ts) : ∀ (f : Nat) (l : List W), texts f ts = some l → (∀ w ∈ l, ∀ c ∈ w, c.toNat < 256) ∧ ∀ (k : UInt64) (b : W), k.toNat + l.length ≤ 128 → body f ts k = some b → TokLX b := by
  induction h with
  | nil => intro f l h; cases f <;> simp [texts] at h; subst h; exact ⟨by simp, fun k b _ h => by simp [body] at h; subst h; exact .nil⟩
  | @cons e t he _ ih =>
    intro f l h
    rcases pc_cases he with ⟨h1, h2⟩ | ⟨w, hw, rfl⟩ | h1
    · obtain ⟨f', g1, g2⟩ := h1.texts t f l h
      obtain ⟨i1, i2⟩ := ih f' l g1
      refine ⟨i1, fun k b hk hb => ?_⟩
      obtain ⟨b', q1, rfl⟩ := g2 k b hb
      exact h2 _ (i2 k b' hk q1)
    · cases f with
      | zero => simp [texts] at h
      | succ f =>
        have e : (88 :: w.flatMap (fun c => [1, c]) ++ [0]) ++ t = 88 :: (w.flatMap (fun c => [1, c]) ++ 0 :: t) := by simp
        rw [e] at h ⊢; simp only [texts, flat_txt, Option.bind_some] at h
        obtain ⟨l', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨i1, i2⟩ := ih f l' h1
        refine ⟨fun w' hw' => ?_, fun k b hk hb => ?_⟩
        · rcases List.mem_cons.1 hw' with rfl | h
          · exact hw
          · exact i1 _ h
        · simp only [body, flat_txt, Option.bind_some] at hb
          obtain ⟨b', q1, rfl⟩ := Option.map_eq_some_iff.1 hb
          simp only [List.length_cons] at hk
          have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
          have := ((chk_Fr 9 ARG (by decide)).app (ctr_Fr k (by omega))).app (Fr.kw 7 (by decide)) _ (i2 (k + 1) b' (by omega) q1)
          simpa using this
    · cases f with
      | zero => simp [texts] at h
      | succ f =>
        have key : ∀ (c : UInt64) (P : W), c ≠ 88 → c ≠ 5 → c ≠ 14 → Fr P → (if [c] = [89] then TY else if [c] = [122] then PN else [c]) = P → e = [c] →
            (∀ w ∈ l, ∀ c ∈ w, c.toNat < 256) ∧ ∀ (k : UInt64) (b : W), k.toNat + l.length ≤ 128 → body (f + 1) (e ++ t) k = some b → TokLX b := by
          rintro c P hc h5 h14 hP hE rfl
          have s : splitTok (c :: t) = some ([c], t) := by simp [splitTok, h5, h14]
          simp only [List.cons_append, List.nil_append] at h ⊢
          rw [texts_ne _ _ _ hc, s, Option.bind_some] at h
          obtain ⟨i1, i2⟩ := ih f l h
          refine ⟨i1, fun k b hk hb => ?_⟩
          rw [body_ne _ _ _ _ hc, s, Option.bind_some] at hb
          simp only [hE] at hb
          obtain ⟨b', q1, rfl⟩ := Option.map_eq_some_iff.1 hb
          exact hP _ (i2 k b' hk q1)
        rcases h1 with h1 | h1
        · exact key 89 TY (by decide) (by decide) (by decide) (chk_Fr 9 TY (by decide)) (by simp) h1
        · exact key 122 PN (by decide) (by decide) (by decide) (chk_Fr 9 PN (by decide)) (by simp) h1

theorem scopes_tok {ts : W} (h : TokLS ts) : ∀ (f : Nat) (s r : W), scopes f ts = some (s, r) → Fr s ∧ TokLS r := by
  have stop : ∀ (f : Nat) (k : UInt64) (r a b : W), k ≠ 50 → k ≠ 48 → scopes f (k :: r) = some (a, b) → a = [] ∧ b = k :: r := by
    intro f k r a b h1 h2 h
    cases f with
    | zero => simp [scopes] at h
    | succ f =>
      rw [scopes] at h
      · cases h; exact ⟨rfl, rfl⟩
      · intro r' e; injection e with e _; exact h1 e
      · intro r' e; injection e with e _; exact h2 e
  induction h with
  | nil => intro f s r h; cases f <;> simp [scopes] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨.nil, .nil⟩
  | @cons e t he ht ih =>
    intro f s r h
    have go : ∀ (k : UInt64) (e' : W), e = k :: e' → k ≠ 50 → k ≠ 48 → Fr s ∧ TokLS r := by
      rintro k e' rfl h1 h2
      obtain ⟨rfl, rfl⟩ := stop f k _ s r h1 h2 h
      exact ⟨.nil, .cons he ht⟩
    have big : ∀ {k : UInt64}, k.toNat ≠ 50 ∧ k.toNat ≠ 48 → k ≠ 50 ∧ k ≠ 48 := by rintro k ⟨h1, h2⟩; constructor <;> rintro rfl <;> simp_all
    have he' := he
    cases he with
    | nil => exact ih f s r h
    | kw t h5 h14 q => have := dsTag_le q; exact go t [] rfl (big (by omega)).1 (big (by omega)).2
    | num bs => exact go 5 _ rfl (by decide) (by decide)
    | id nm => exact go 14 _ rfl (by decide) (by decide)
    | pp t q => exact go t [] rfl (by rcases q with rfl | rfl <;> decide) (by rcases q with rfl | rfl <;> decide)
    | op t q => exact go t [] rfl (by rcases q with rfl | rfl | rfl <;> decide) (by rcases q with rfl | rfl | rfl <;> decide)
    | cm t h1 => have h1' := UInt64.le_iff_toNat_le.1 h1; simp at h1'; exact go t [] rfl (big (by omega)).1 (big (by omega)).2
    | fn t h1 => have h1' := UInt64.le_iff_toNat_le.1 h1; simp at h1'; exact go t [] rfl (big (by omega)).1 (big (by omega)).2
    | pr t h1 => have h1' := UInt64.le_iff_toNat_le.1 h1; simp at h1'; exact go t [] rfl (big (by omega)).1 (big (by omega)).2
    | tx w => exact go 88 _ rfl (by decide) (by decide)
    | wd t q => exact go t [] rfl (by rcases q with rfl | rfl <;> decide) (by rcases q with rfl | rfl <;> decide)
    | ch bs k => exact go 6 _ rfl (by decide) (by decide)
    | sc o n =>
      by_cases hn : n = []
      · subst hn; cases o
        · exact go 51 [] rfl (by decide) (by decide)
        · cases f with
          | zero => simp [scopes] at h
          | succ f =>
            have h : (scopes f t).map (fun (a, b) => ((50 : UInt64) :: a, b)) = some (s, r) := h
            obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2; obtain ⟨i1, i2⟩ := ih f _ _ h1
            exact ⟨fun u hu => TokLB.sc (p := true) true [] (i1 u hu), i2⟩
      · cases o
        · exact go 49 _ (by simp [LexSpec.scopeTok, hn]; rfl) (by decide) (by decide)
        · cases f with
          | zero => simp [scopes] at h
          | succ f =>
            have e : LexSpec.scopeTok true n ++ t = 48 :: (14 :: ((n.flatMap fun b => [1, b.toUInt64]) ++ [0] ++ t)) := by simp [LexSpec.scopeTok, hn]
            rw [e] at h; simp only [scopes, split_sc, Option.bind_some] at h
            obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
            cases h2; obtain ⟨i1, i2⟩ := ih f _ _ h1
            refine ⟨fun u hu => ?_, i2⟩
            have := TokLB.sc (p := true) true n (i1 u hu); simpa [LexSpec.scopeTok, hn] using this

/-- **the output of the stage is a token buffer of the next stage** -/
theorem strs_tokWF {ts o : W} (ht : TokLS ts) (h : strs ts = some o) : TokLX o := by
  unfold strs at h; simp only at h
  by_cases a : has (ts.length + 1) ts = false
  · rw [ite_eq_left a] at h; cases h
    have : ∀ {ts : W}, TokLS ts → ∀ f, ts.length < f → has f ts = false → TokLX ts := by
      intro ts ht; induction ht with
      | nil => intro _ _ _; exact .nil
      | @cons e t he _ ih =>
        intro f hf h
        rcases pc_cases he with ⟨h1, h2⟩ | ⟨w, -, rfl⟩ | h1
        · obtain ⟨f', g1, g2⟩ := h1.has t f hf h; exact h2 _ (ih f' g1 g2)
        · cases f with
          | zero => omega
          | succ f => simp [has, splitTok] at h
        · cases f with
          | zero => omega
          | succ f => rcases h1 with rfl | rfl <;> simp [has, splitTok] at h
    exact this ht _ (Nat.lt_succ_self _) a
  · rw [ite_eq_right a] at h
    obtain ⟨⟨s, r⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, h3, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    case isFalse => cases h
    rename_i q
    cases h
    obtain ⟨s1, s2⟩ := scopes_tok ht _ _ _ h1
    obtain ⟨t1, t2⟩ := texts_tok s2 _ _ h2
    have o1 : (1 : UInt64).toNat = 1 := rfl
    have B := t2 1 b (by omega) h3
    exact ((((s1.app PRE_Fr).app (ctrs_Fr _ 1 (by omega))).app MID_Fr).app (arms_Fr l 1 t1 (by omega))) _ B

/-- the stage gives fewer than 2^24 words, if it gets fewer -/
theorem strs_len {ts o : W} (hl : ts.length < 2 ^ 24) (h : strs ts = some o) : o.length < 2 ^ 24 := by
  unfold strs at h; simp only at h
  split at h
  · cases h; exact hl
  · obtain ⟨⟨s, r⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, h3, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i q; cases h; exact q.2.2
    · cases h
/-- the check of the first word behind the scope lines -/
theorem start_ok (t : W) (ht : M24 t) (h : t392 (bget t (i14 16777216 t 0 - 1)) = 1) : start t = true := by
  have s0 : i14 16777216 t 0 ≠ 0 := by
    intro e; rw [e, BufL.bget_eq_getD, getD_none (by simp; omega)] at h; exact absurd h (by decide)
  obtain ⟨e, e1, -, e3, e4⟩ := i14_sound t ht _ (t.length + 1) 0 (by simp) (by simp) s0
  have e5 : (i14 16777216 t 0 - 1).toNat = e := by rw [UInt64.toNat_sub, e1]; simp; omega
  simp only [UInt64.toNat_zero, List.drop_zero] at e4
  unfold start; rw [e4]; subst e5
  exact t392_ok t _ (by rw [h]; decide) e3
/-- a program without a text, `String` and `puts` is unchanged -/
theorem strs_id {ts : W} (h : has (ts.length + 1) ts = false) : strs ts = some ts := by unfold strs; rw [ite_eq_left h]
end StrSpec
