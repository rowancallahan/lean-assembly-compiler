/- Nano/Lexer/AscSound: the ascription rewrite `C.t27` (Nano/Lexer/Dsg.lean: `t23` … `t27`) meets its specification
`DsSpec.asc` / `DsSpec.ds1` (Nano/Lexer/DsSpec.lean), and with it the whole stage:
`t10_sound : C.t10 t ≠ [] → DsSpec.ds t = some (C.t10 t)`.  Testing/notes/FE_ASCRIBE.md. -/
import Nano.Lexer.DsSound
namespace DsSpec
open C

/-! ### a text without an ascribed let -/

/-- `: UInt64 :=` (`r`: the tokens after a let's name) -/
def ascAt (r : List UInt64) : Bool := r.take 3 == [8, 3, 9]

/-- no token `let`, name, `: UInt64 :=` (what `C.t23` computes) -/
def noAsc : Nat → List UInt64 → Bool
  | 0, _ => false
  | _ + 1, [] => true
  | f + 1, ts => match splitTok ts with
    | none => false
    | some (a, r) =>
      !(a == [2] && (match splitTok r with | some (n, r') => n.head? == some 14 && ascAt r' | none => false)) &&
        noAsc f r

theorem ascHead_none {r : List UInt64}
    (h : (match splitTok r with | some (n, r') => n.head? == some 14 && ascAt r' | none => false) = false) :
    ascHead r = none := by
  unfold ascHead
  cases hs : splitTok r with
  | none => rfl
  | some nr =>
    obtain ⟨n, r'⟩ := nr
    rw [hs] at h
    simp only [ascAt, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
    simp only
    rw [ite_eq_right]
    rintro ⟨h1, h2⟩
    rcases h with h | h
    · exact h h1
    · exact h h2

/-- **a text without an ascribed let is unchanged** by the rewrite (no ascribed let is open) -/
theorem asc_noAsc : ∀ (f g : Nat) (ts : List UInt64) (st : List Bool), noAsc g ts = true → ts.length < f →
    (∀ b ∈ st, b = false) → asc f ts st = some ts
  | 0, _, _, _, _, h, _ => by omega
  | f + 1, _, [], _, _, _, _ => by simp [asc]
  | f + 1, 0, _ :: _, _, hn, _, _ => by simp [noAsc] at hn
  | f + 1, g + 1, x :: xs, st, hn, hf, hst => by
    simp only [noAsc] at hn
    split at hn
    · cases hn
    rename_i a r hs
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.and_eq_false_iff] at hn
    obtain ⟨hm, hr⟩ := hn
    have hts := splitTok_app hs
    have hal := splitTok_len hs
    have hrl : r.length < f := by
      have := congrArg List.length hts; simp only [List.length_cons, List.length_append] at this hf; omega
    simp only [asc, hs, Option.bind_some]
    by_cases a2 : a = [2]
    · rw [ite_eq_left a2]
      have : ascHead r = none := by
        rcases hm with hm | hm
        · simp [a2] at hm
        · exact ascHead_none hm
      rw [this]; simp only
      rw [asc_noAsc f g r _ hr hrl (by intro b hb; simp only [List.mem_cons] at hb; rcases hb with e | e; exact e; exact hst b e),
        hts, a2]; rfl
    · rw [ite_eq_right a2]
      by_cases a13 : a = [13]
      · rw [ite_eq_left a13, asc_noAsc f g r _ hr hrl (fun b hb => hst b (List.mem_of_mem_tail hb)), hts, a13]
        have : st.head? ≠ some true := by
          intro e; have := hst true (List.mem_of_mem_head? e); cases this
        simp [this]
      · rw [ite_eq_right a13, asc_noAsc f g r _ hr hrl hst, hts]; rfl

/-- the rewrite adds at most ten words per token -/
theorem asc_len : ∀ (f : Nat) (ts : List UInt64) (st : List Bool) (out : List UInt64), asc f ts st = some out →
    out.length ≤ 11 * ts.length
  | 0, _, _, _, h => by simp [asc] at h
  | f + 1, [], _, out, h => by simp only [asc] at h; cases h; simp
  | f + 1, x :: xs, st, out, h => by
    simp only [asc] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    simp only at h
    have hts := congrArg List.length (splitTok_app hs)
    have hal := splitTok_len hs
    simp only [List.length_append] at hts
    rw [hts]
    by_cases a2 : a = [2]
    · rw [ite_eq_left a2] at h
      cases hh : ascHead r with
      | none =>
        rw [hh] at h; simp only at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        simp only [List.length_cons]; omega
      | some nr =>
        obtain ⟨n, r2⟩ := nr
        rw [hh] at h; simp only at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r2 _ o ho
        unfold ascHead at hh
        cases hs2 : splitTok r with
        | none => rw [hs2] at hh; cases hh
        | some nr1 =>
          obtain ⟨n1, r1⟩ := nr1
          rw [hs2] at hh; simp only at hh
          split at hh
          · cases hh
            have e2 := congrArg List.length (splitTok_app hs2)
            simp only [List.length_append] at e2
            simp only [List.length_cons, List.length_append, List.length_drop] at this ⊢
            omega
          · cases hh
    · rw [ite_eq_right a2] at h
      by_cases a13 : a = [13]
      · rw [ite_eq_left a13] at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        have e : (if st.head? = some true then 27 :: ZERO else []).length ≤ 10 := by split <;> simp [ZERO]
        simp only [List.length_append, List.length_cons]; omega
      · rw [ite_eq_right a13] at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        simp only [List.length_append]; omega

/-! ### the prescan: t24 (`: UInt64 :=`), t23 (any ascribed let?) -/

theorem t24_asc (t : Buf) (j : UInt64) (hj : j.toNat ≤ t.length) (ht : t.length < 16777216) :
    (t24 t j = 1 ↔ (t.drop j.toNat).take 3 = [8, 3, 9]) := by
  have g : ∀ k : UInt64, k.toNat < 5 → bget t (j + k) = (t.drop j.toNat).getD k.toNat 0 := fun k hk => by
    rw [BufL.bget_eq_getD, addU (by omega) (by omega)]; simp [List.getD_eq_getElem?_getD]
  have g0 : bget t j = (t.drop j.toNat).getD 0 0 := by rw [BufL.bget_eq_getD]; simp [List.getD_eq_getElem?_getD]
  have g1 := g 1 (by decide); have g2 := g 2 (by decide)
  unfold t24
  rw [g0, g1, g2]
  generalize t.drop j.toNat = l
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp <;> (try intros) <;> simp_all
  by_cases h1 : a = 8 <;> by_cases h2 : b = 3 <;> by_cases h3 : c = 9 <;> simp [h1, h2, h3]

theorem t23_01 : ∀ (n : Nat) (t : Buf) (i : UInt64), t23 n t i = 0 ∨ t23 n t i = 1
  | 0, _, _ => .inl rfl
  | n + 1, t, i => by
    simp only [t23]
    repeat (first | refine ite01 ?_ ?_ | exact t23_01 n t _ | exact .inl rfl | exact .inr rfl | split)

theorem t23_sound : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t23 n t i = 1 → noAsc f (t.drop i.toNat) = true
  | 0, _, _, _, _, _, _, h => by simp [t23] at h
  | n + 1, f, t, i, ht, hi, hf, h => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t23] at h
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt] at h
      have hl := (lt_bsize ht).1 hlt
      have c1 : t0 t i ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
      rw [ite_eq_right (by simpa using c1)] at h
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have ih : t23 n t (t0 t i) = 1 → noAsc f (t.drop (t0 t i).toNat) = true := fun h' =>
        t23_sound n f t (t0 t i) ht e2 (by omega) h'
      rw [drop_cons' hl] at e3 ⊢
      simp only [noAsc, e3]
      by_cases k2 : bget t i = 2
      · rw [ite_eq_left (by simpa using k2)] at h
        have a1 : slice t i.toNat (t0 t i).toNat = [2] := (tok_single t i ht hl c1 2 (by decide) (by decide)).2 k2
        rw [a1]
        by_cases hj : t0 t i < bsize t
        · rw [ite_eq_left hj] at h
          have hjl := (lt_bsize ht).1 hj
          by_cases k14 : bget t (t0 t i) = 14
          · rw [ite_eq_left (by simpa using k14)] at h
            have c2 : t0 t (t0 t i) ≠ 0 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
            rw [ite_eq_right (by simpa using c2)] at h
            obtain ⟨f1, f2, f3⟩ := t0_sound t (t0 t i) ht hjl c2
            have n24 : t24 t (t0 t (t0 t i)) ≠ 1 := by intro e'; rw [ite_eq_left (by simpa using e')] at h; cases h
            rw [ite_eq_right (by simpa using n24)] at h
            have hn : ascAt (t.drop (t0 t (t0 t i)).toNat) = false := by
              unfold ascAt; simpa using fun e => n24 ((t24_asc t _ f2 ht).2 e)
            simp [f3, hn, ih h]
          · rw [ite_eq_right (by simpa using k14)] at h
            have hh : ∀ n r', splitTok (t.drop (t0 t i).toNat) = some (n, r') → n.head? ≠ some 14 := fun n r' e => by
              have := splitTok_head e
              rw [this, List.head?_drop]; simp only [List.getElem?_eq_getElem hjl]
              intro e2; apply k14; rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; simpa using e2
            cases hs : splitTok (t.drop (t0 t i).toNat) with
            | none => simp [ih h]
            | some nr => obtain ⟨n', r'⟩ := nr; simp [hh n' r' hs, ih h]
        · rw [ite_eq_right hj] at h
          have : (t0 t i).toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hj; omega
          rw [this] at ih ⊢
          obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
          simp [splitTok, noAsc]
      · rw [ite_eq_right (by simpa using k2)] at h
        have a1 : slice t i.toNat (t0 t i).toNat ≠ [2] := fun e => k2 ((tok_single t i ht hl c1 2 (by decide) (by decide)).1 e)
        simp [a1, ih h]
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; simp [noAsc]

/-! ### the stack of open lets as one word -/

/-- the word of a let stack: a leading 1, then one bit per open let, the innermost lowest -/
def encN : List Bool → Nat
  | [] => 1
  | b :: st => 2 * encN st + (if b then 1 else 0)

theorem encN_pos : ∀ st : List Bool, 1 ≤ encN st
  | [] => by simp [encN]
  | _ :: st => by have := encN_pos st; simp only [encN]; omega

theorem enc_nil {s : UInt64} {st : List Bool} (h : s.toNat = encN st) : s = 1 ↔ st = [] := by
  constructor
  · intro e; subst e
    cases st with
    | nil => rfl
    | cons b st => have := encN_pos st; simp only [encN] at h; have : (1 : UInt64).toNat = 1 := rfl; omega
  · intro e; subst e; exact UInt64.toNat_inj.1 (by simpa [encN] using h)

theorem enc_push {s : UInt64} {st : List Bool} (h : s.toNat = encN st) (hs : s < 4611686018427387904) :
    (s + s).toNat = encN (false :: st) ∧ (s + s + 1).toNat = encN (true :: st) := by
  have hs' : s.toNat < 4611686018427387904 := by simpa using UInt64.lt_iff_toNat_lt.1 hs
  have e1 : (s + s).toNat = s.toNat + s.toNat := by rw [UInt64.toNat_add]; omega
  have e2 : (s + s + 1).toNat = s.toNat + s.toNat + 1 := by
    rw [UInt64.toNat_add, e1]; have : (1 : UInt64).toNat = 1 := rfl; omega
  simp only [encN, e1, e2, ← h]; constructor <;> simp <;> omega

theorem enc_pop {s : UInt64} {b : Bool} {st : List Bool} (h : s.toNat = encN (b :: st)) :
    (s >>> 1).toNat = encN st ∧ (s &&& 1 = 1 ↔ b = true) := by
  simp only [encN] at h
  constructor
  · rw [UInt64.toNat_shiftRight]
    have : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [this, Nat.shiftRight_eq_div_pow]; cases b <;> simp at h <;> omega
  · have e : (s &&& 1).toNat = s.toNat % 2 := by
      rw [UInt64.toNat_and]; have : (1 : UInt64).toNat = 1 := rfl; rw [this, Nat.and_one_is_mod]
    constructor
    · intro e1; rw [e1] at e; have : (1 : UInt64).toNat = 1 := rfl
      cases b with
      | true => rfl
      | false => simp at h; omega
    · intro e1; subst e1; apply UInt64.toNat_inj.1; rw [e]; have : (1 : UInt64).toNat = 1 := rfl; simp at h; omega

theorem t26_eq (o : Buf) : t26 o = o ++ 27 :: ZERO := by simp [t26, bpush, ZERO]

/-! ### the rewrite loop t25 -/

theorem ascHead_some {t : Buf} {e g : Nat} (h1 : e < g) (h2 : g ≤ t.length)
    (hs : splitTok (t.drop e) = some (slice t e g, t.drop g)) (h14 : t.getD e 0 = 14)
    (h3 : (t.drop g).take 3 = [8, 3, 9]) : ascHead (t.drop e) = some (slice t e g, t.drop (g + 3)) := by
  unfold ascHead
  rw [hs]; simp only
  rw [ite_eq_left ⟨by rw [slice_head t e g h1 h2, h14], h3⟩, List.drop_drop]

theorem ascHead_no {t : Buf} {e g : Nat} (h1 : e < g) (h2 : g ≤ t.length)
    (hs : splitTok (t.drop e) = some (slice t e g, t.drop g))
    (h : t.getD e 0 ≠ 14 ∨ (t.drop g).take 3 ≠ [8, 3, 9]) : ascHead (t.drop e) = none := by
  unfold ascHead
  rw [hs]; simp only
  rw [ite_eq_right]
  rintro ⟨a, b⟩
  rcases h with h | h
  · rw [slice_head t e g h1 h2] at a; exact h (by simpa using a)
  · exact h b

/-- **the rewrite loop is sound**: an accepted run appends the specification's output -/
theorem t25_sound : ∀ (n : Nat) (t : Buf) (i s : UInt64) (o : Buf) (st : List Bool) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → s.toNat = encN st → t.length - i.toNat < f → t25 n t i s o ≠ [] →
    ∃ out, asc f (t.drop i.toNat) st = some out ∧ t25 n t i s o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, hne => by simp [t25, bnew] at hne
  | n + 1, t, i, s, o, st, f, ht, hi, hs, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t25, ite_eq_left hlt] at hne ⊢
      have c1 : t0 t i ≠ 0 := by
        intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
      simp only [bF c1, Bool.false_eq_true, ite_false] at hne ⊢
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have single : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (slice t i.toNat (t0 t i).toNat = [x] ↔ bget t i = x) :=
        fun x h5 h14 => tok_single t i ht hl c1 x h5 h14
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      have e3' := e3
      rw [drop_cons' hl] at e3' ⊢
      simp only [asc, e3', Option.bind_some]
      by_cases k2 : bget t i = 2
      · have a2 : A = [2] := (single 2 (by decide) (by decide)).2 k2
        simp only [bT k2, ite_true] at hne ⊢
        rw [ite_eq_left a2]
        by_cases hs62 : s < 4611686018427387904
        · simp only [hs62, ite_true] at hne ⊢
          obtain ⟨p0, p1⟩ := enc_push hs hs62
          by_cases hj : E < bsize t
          · simp only [hj, ite_true] at hne ⊢
            have hjl := (lt_bsize ht).1 hj
            have c2 : t0 t E ≠ 0 := by
              intro e'; simp only [e', beq_self_eq_true, ite_true] at hne; exact hne rfl
            simp only [bF c2, Bool.false_eq_true, ite_false] at hne ⊢
            obtain ⟨f1, f2, f3⟩ := t0_sound t E ht hjl c2
            generalize hG : t0 t E = G at *
            -- the let is not ascribed: copy `let`, continue at the name
            have plain : ascHead (t.drop E.toNat) = none → t25 n t E (s + s) (bpush o 2) ≠ [] →
                ∃ out, (match ascHead (t.drop E.toNat) with
                  | some (n, r2) => (asc f r2 (true :: st)).map fun o => 2 :: n ++ 9 :: o
                  | none => (asc f (t.drop E.toNat) (false :: st)).map (2 :: ·)) = some out ∧
                  t25 n t E (s + s) (bpush o 2) = o ++ out := by
              intro hh hne'
              obtain ⟨out, g1, g2⟩ := t25_sound n t E (s + s) (bpush o 2) (false :: st) f ht e2 p0 (by omega) hne'
              refine ⟨2 :: out, ?_, by rw [g2]; simp [bpush]⟩
              rw [hh]; simp only; rw [g1]; rfl
            by_cases k14 : bget t E = 14
            · simp only [bT k14, ite_true] at hne ⊢
              by_cases h24 : t24 t G = 1
              · simp only [bT h24, ite_true] at hne ⊢
                have h3 := (t24_asc t G f2 ht).1 h24
                have hG3 : G.toNat + 3 ≤ t.length := by
                  have := congrArg List.length h3; simp only [List.length_take, List.length_drop] at this
                  simp at this; omega
                have eG3 : (G + 3).toNat = G.toNat + 3 := addU (by omega) (by decide)
                have hh := ascHead_some f1 f2 f3 (by rw [← BufL.bget_eq_getD]; exact k14) h3
                rw [t6_eq _ t E G _ ht f2 (by omega) (by omega)] at hne ⊢
                obtain ⟨out, g1, g2⟩ := t25_sound n t (G + 3) (s + s + 1) _ (true :: st) f ht (by omega) p1 (by omega) hne
                rw [eG3] at g1
                refine ⟨2 :: slice t E.toNat G.toNat ++ 9 :: out, ?_, by rw [g2]; simp [bpush]⟩
                rw [hh]; simp only; rw [g1]; rfl
              · simp only [bF h24, Bool.false_eq_true, ite_false] at hne ⊢
                exact plain (ascHead_no f1 f2 f3 (.inr fun e => h24 ((t24_asc t G f2 ht).2 e))) hne
            · simp only [bF k14, Bool.false_eq_true, ite_false] at hne ⊢
              exact plain (ascHead_no f1 f2 f3 (.inl (by rw [← BufL.bget_eq_getD]; exact k14))) hne
          · simp only [hj, ite_false, bnew] at hne; exact absurd rfl hne
        · simp only [hs62, ite_false, bnew] at hne; exact absurd rfl hne
      · have a2 : A ≠ [2] := fun e => k2 ((single 2 (by decide) (by decide)).1 e)
        simp only [bF k2, Bool.false_eq_true, ite_false] at hne ⊢
        rw [ite_eq_right a2]
        by_cases k13 : bget t i = 13
        · have a13 : A = [13] := (single 13 (by decide) (by decide)).2 k13
          simp only [bT k13, ite_true] at hne ⊢
          rw [ite_eq_left a13]
          by_cases s1 : s = 1
          · have hst := (enc_nil hs).1 s1
            subst hst
            simp only [bT s1, ite_true] at hne ⊢
            obtain ⟨out, g1, g2⟩ := t25_sound n t E 1 (bpush o 13) [] f ht e2 rfl (by omega) hne
            refine ⟨13 :: out, ?_, by rw [g2]; simp [bpush]⟩
            simp only [List.tail_nil, List.head?_nil]; rw [g1]; rfl
          · simp only [bF s1, Bool.false_eq_true, ite_false] at hne ⊢
            cases st with
            | nil => exact absurd ((enc_nil hs).2 rfl) s1
            | cons b st =>
              obtain ⟨q0, q1⟩ := enc_pop hs
              by_cases hb : s &&& 1 = 1
              · have hb' := q1.1 hb; subst hb'
                simp only [bT hb, ite_true] at hne ⊢
                rw [t26_eq] at hne ⊢
                obtain ⟨out, g1, g2⟩ := t25_sound n t E (s >>> 1) _ st f ht e2 q0 (by omega) hne
                refine ⟨27 :: ZERO ++ 13 :: out, ?_, by rw [g2]; simp [bpush]⟩
                simp only [List.tail_cons, List.head?_cons, ite_true]; rw [g1]; rfl
              · have hb' : b = false := by
                  cases b with
                  | false => rfl
                  | true => exact absurd (q1.2 rfl) hb
                subst hb'
                simp only [bF hb, Bool.false_eq_true, ite_false] at hne ⊢
                obtain ⟨out, g1, g2⟩ := t25_sound n t E (s >>> 1) _ st f ht e2 q0 (by omega) hne
                refine ⟨13 :: out, ?_, by rw [g2]; simp [bpush]⟩
                simp only [List.tail_cons, List.head?_cons]; rw [g1]; simp
        · have a13 : A ≠ [13] := fun e => k13 ((single 13 (by decide) (by decide)).1 e)
          simp only [bF k13, Bool.false_eq_true, ite_false] at hne ⊢
          rw [ite_eq_right a13]
          rw [t6_eq _ t i E o ht e2 (by omega) (by omega), hA] at hne ⊢
          obtain ⟨out, g1, g2⟩ := t25_sound n t E s _ st f ht e2 hs (by omega) hne
          exact ⟨A ++ out, by rw [g1]; rfl, by rw [g2]; simp⟩
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      refine ⟨[], by rw [this]; simp [asc], by simp [t25, hlt]⟩

/-! ### the stage -/

theorem t27_sound (t : Buf) (ht : t.length < 16777216) (h : t27 t ≠ []) : ds1 t = some (t27 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  unfold ds1
  rw [ite_eq_left (by simpa using ht)]
  unfold t27 at h ⊢
  by_cases h23 : t23 16777216 t 0 = 1
  · rw [ite_eq_left (bT h23)] at h ⊢
    have hn := t23_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h23
    simp only [UInt64.toNat_zero, List.drop_zero] at hn
    rw [asc_noAsc _ _ t [] hn (by omega) (by simp), Option.bind_some]
    exact t20_sound t ht h
  · simp only [bF h23, Bool.false_eq_true, ite_false, hb, ite_true] at h ⊢
    have hne : t25 16777216 t 0 1 bnew ≠ [] := by
      intro e; rw [e] at h; simp [t20, bsize, bnew, t11] at h
    obtain ⟨out, g1, g2⟩ := t25_sound 16777216 t 0 1 bnew [] (t.length + 1) ht (by simp) rfl (by simp) hne
    simp only [UInt64.toNat_zero, List.drop_zero] at g1
    rw [g2] at h ⊢
    simp only [bnew, List.nil_append] at h ⊢
    have hl := asc_len _ _ _ _ g1
    have hO : bsize out < 16777216 := by
      cases Decidable.em (bsize out < 16777216) with
      | inl e => exact e
      | inr e => simp only [e, ite_false] at h; exact absurd rfl h
    have hO' : out.length < 16777216 := by
      rw [UInt64.lt_iff_toNat_lt] at hO; simp [bsize] at hO; omega
    simp only [hO, ite_true] at h ⊢
    rw [g1, Option.bind_some]
    exact t20_sound out hO' h

/-- **the desugar stage is sound**: if `C.t10` accepts a token buffer (below 2^24 words), its output is the
specification's `ds` -/
theorem t10_sound (t : Buf) (ht : t.length < 16777216) (h : t10 t ≠ []) : ds t = some (t10 t) := by
  have hb : bsize t < 16777216 := by
    rw [UInt64.lt_iff_toNat_lt, bsize_toNat ht]; simpa using ht
  unfold t10 at h ⊢
  rw [ite_eq_left hb] at h ⊢
  unfold ds
  by_cases h19 : t19 16777216 t 0 = 1
  · rw [ite_eq_left (bT h19)] at h ⊢
    have := t19_sound _ (t.length + 1) t 0 ht (by simp) (by simp) h19 0 (.inl rfl) []
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    rw [this, Option.bind_some]
    exact t27_sound t ht h
  rw [ite_eq_right (bN h19)] at h ⊢
  by_cases h192 : t19 16777216 t 0 = 2
  · rw [ite_eq_left (bT h192)] at h ⊢
    have hne : t16 16777216 t 0 0 bnew 0 bnew ≠ [] := by
      intro e; rw [e] at h; simp [t27, t23, t20, bsize, bnew, t11] at h
    obtain ⟨body, g1, g2, g3⟩ := t16_sound 16777216 t 0 0 bnew 0 bnew [] (t.length + 1) ht (by simp) (by simp) (by decide)
      (sr0 t) (by simp) (by simp [bnew]) hne
    simp only [UInt64.toNat_zero, List.drop_zero, List.map_nil] at g1
    rw [g3] at h ⊢
    simp only [bnew, List.nil_append] at h ⊢
    rw [g1, Option.bind_some]
    exact t27_sound body (by omega) h
  · rw [ite_eq_right (bN h192)] at h; exact absurd rfl h

end DsSpec
