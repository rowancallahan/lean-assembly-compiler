/- Nano/Lexer/AscSound: the ascription stage `C.t137` (Nano/Lexer/Dsg.lean: `t132` … `t137`) meets its specification
`AscSpec.dsA` (Nano/Lexer/AscSpec.lean): `t137_sound`.  Testing/notes/STRICT_GAPS.md, section 4. -/
import Nano.Lexer.WildSound
import Nano.Lexer.CmpSound
namespace DsSpec
open C AscSpec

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
        obtain ⟨n, id, r2⟩ := nr
        rw [hh] at h; simp only at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r2 _ o ho
        unfold ascHead at hh
        cases hs2 : splitTok r with
        | none => rw [hs2] at hh; cases hh
        | some nr1 =>
          obtain ⟨n1, r1⟩ := nr1
          rw [hs2] at hh; simp only at hh
          have e2 := congrArg List.length (splitTok_app hs2)
          simp only [List.length_append] at e2
          have go : ∀ {k : UInt64} {d : List UInt64}, r1.take 3 = [8, k, 9] → d.length = 4 → some (n1, d, r1.drop 3) = some (n, id, r2) →
              (2 :: n ++ 9 :: id ++ 6 :: o).length ≤ 11 * (a.length + r.length) := fun {k d} hc hd e => by
            cases e
            have e3 := congrArg List.length hc
            simp only [List.length_take, List.length_cons, List.length_nil] at e3
            simp only [List.length_cons, List.length_append, List.length_drop, hd] at this ⊢
            omega
          split at hh
          · rename_i hc; exact go hc.2 rfl hh
          · split at hh
            · rename_i hc; exact go hc.2 rfl hh
            · cases hh
    · rw [ite_eq_right a2] at h
      by_cases a13 : a = [13]
      · rw [ite_eq_left a13] at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        by_cases hh : st.head? = some true <;> simp [hh] <;> omega
      · rw [ite_eq_right a13] at h
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        simp only [List.length_append]; omega

/-! ### the prescan: t132 (`: UInt64 :=`, `: Nat :=`), t133 (is there one?) -/

/-- the type token of the identity `c` -/
def tOf (c : UInt64) : UInt64 := if c = 64 then 3 else 35

theorem t132_asc (t : Buf) (j : UInt64) (hj : j.toNat ≤ t.length) (ht : t.length < 16777216) {c : UInt64} (hc : c = 64 ∨ c = 38) :
    (t132 t j = c ↔ (t.drop j.toNat).take 3 = [8, tOf c, 9]) := by
  have g : ∀ k : UInt64, k.toNat < 5 → bget t (j + k) = (t.drop j.toNat).getD k.toNat 0 := fun k hk => by
    rw [BufL.bget_eq_getD, addU (by omega) (by omega)]; simp [List.getD_eq_getElem?_getD]
  have g0 : bget t j = (t.drop j.toNat).getD 0 0 := by rw [BufL.bget_eq_getD]; simp [List.getD_eq_getElem?_getD]
  have g1 := g 1 (by decide); have g2 := g 2 (by decide)
  unfold t132
  rw [g0, g1, g2]
  generalize t.drop j.toNat = l
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · rcases hc with rfl | rfl <;> simp
  · rcases hc with rfl | rfl <;> simp
  · rcases hc with rfl | rfl <;> simp
  · simp only [List.getD_cons_zero, List.getD_eq_getElem?_getD, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, beq_iff_eq,
      show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases h1 : x = 8
    · by_cases h3 : z = 9
      · by_cases h2 : y = 3
        · rcases hc with rfl | rfl <;> simp [h1, h2, h3, tOf]
        · by_cases h4 : y = 35
          · rcases hc with rfl | rfl <;> simp [h1, h3, h4, tOf]
          · rcases hc with rfl | rfl <;> simp [h1, h2, h3, h4, tOf]
      · rcases hc with rfl | rfl <;> simp [h1, h3]
    · rcases hc with rfl | rfl <;> simp [h1]

/-- `t132` is one of the three -/
theorem t132_cases (t : Buf) (j : UInt64) : t132 t j = 0 ∨ t132 t j = 64 ∨ t132 t j = 38 := by
  unfold t132; repeat (first | exact .inl rfl | exact .inr (.inl rfl) | exact .inr (.inr rfl) | split)

/-- the prescan's answers: 1, no such let; 2, there is one -/
theorem t133_ok {c : UInt64} (hc : c = 64 ∨ c = 38) : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t133 n t i c = 0 ∨ (t133 n t i c = 1 ∧ noAsc (tOf c) f (t.drop i.toNat) = true) ∨
      (t133 n t i c = 2 ∧ noAsc (tOf c) f (t.drop i.toNat) = false)
  | 0, _, _, _, _, _, _ => .inl rfl
  | n + 1, f, t, i, ht, hi, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [t133]
    by_cases hlt : i < bsize t
    · rw [ite_eq_left hlt]
      have hl := (lt_bsize ht).1 hlt
      by_cases c1 : t0 t i = 0
      · rw [ite_eq_left (by simpa using c1)]; exact .inl rfl
      rw [ite_eq_right (by simpa using c1)]
      obtain ⟨e1, e2, e3⟩ := t0_sound t i ht hl c1
      have ih := t133_ok hc n f t (t0 t i) ht e2 (by omega)
      rw [drop_cons' hl] at e3 ⊢
      simp only [noAsc, e3]
      by_cases k2 : bget t i = 2
      · rw [ite_eq_left (by simpa using k2)]
        have a1 : slice t i.toNat (t0 t i).toNat = [2] := (tok_single t i ht hl c1 2 (by decide) (by decide)).2 k2
        rw [a1]
        by_cases hj : t0 t i < bsize t
        · rw [ite_eq_left hj]
          have hjl := (lt_bsize ht).1 hj
          by_cases k14 : bget t (t0 t i) = 14
          · rw [ite_eq_left (by simpa using k14)]
            by_cases c2 : t0 t (t0 t i) = 0
            · rw [ite_eq_left (by simpa using c2)]; exact .inl rfl
            rw [ite_eq_right (by simpa using c2)]
            obtain ⟨f1, f2, f3⟩ := t0_sound t (t0 t i) ht hjl c2
            by_cases n24 : t132 t (t0 t (t0 t i)) = c
            · rw [ite_eq_left (by simpa using n24)]
              have hh := slice_head t _ _ f1 f2
              rw [← BufL.bget_eq_getD, k14] at hh
              exact .inr (.inr ⟨rfl, by simp [f3, hh, (t132_asc t _ f2 ht hc).1 n24]⟩)
            · rw [ite_eq_right (by simpa using n24)]
              have hn : ((t.drop (t0 t (t0 t i)).toNat).take 3 == [8, tOf c, 9]) = false := by
                simpa using fun e => n24 ((t132_asc t _ f2 ht hc).2 e)
              simpa [f3, hn] using ih
          · rw [ite_eq_right (by simpa using k14)]
            have hh : ∀ n r', splitTok (t.drop (t0 t i).toNat) = some (n, r') → n.head? ≠ some 14 := fun n r' e => by
              have := splitTok_head e
              rw [this, List.head?_drop]; simp only [List.getElem?_eq_getElem hjl]
              intro e2; apply k14; rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl]; simpa using e2
            cases hs : splitTok (t.drop (t0 t i).toNat) with
            | none => simpa using ih
            | some nr => obtain ⟨n', r'⟩ := nr; simpa [hh n' r' hs] using ih
        · rw [ite_eq_right hj]
          have : (t0 t i).toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hj; omega
          rw [this] at ih ⊢
          simpa [splitTok] using ih
      · rw [ite_eq_right (by simpa using k2)]
        have a1 : slice t i.toNat (t0 t i).toNat ≠ [2] := fun e => k2 ((tok_single t i ht hl c1 2 (by decide) (by decide)).1 e)
        simpa [a1] using ih
    · rw [ite_eq_right hlt]
      have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      rw [this]; exact .inr (.inl ⟨rfl, by simp [noAsc]⟩)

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

/-- the identity's name -/
def idOf (c : UInt64) : List UInt64 := [14, 1, c, 0]
theorem t134_eq (o : Buf) (c : UInt64) : t134 o c = o ++ idOf c ++ [6] := by simp [t134, bpush, idOf]

/-! ### the rewrite loop t135 -/

theorem ascHead_some {t : Buf} {e g : Nat} (h1 : e < g) (h2 : g ≤ t.length)
    (hs : splitTok (t.drop e) = some (slice t e g, t.drop g)) (h14 : t.getD e 0 = 14)
    {c : UInt64} (hc : c = 64 ∨ c = 38) (h3 : (t.drop g).take 3 = [8, tOf c, 9]) : ascHead (t.drop e) = some (slice t e g, idOf c, t.drop (g + 3)) := by
  unfold ascHead
  rw [hs]; simp only
  have hh : (slice t e g).head? = some 14 := by rw [slice_head t e g h1 h2, h14]
  rcases hc with rfl | rfl
  · rw [ite_eq_left ⟨hh, h3⟩, List.drop_drop]; rfl
  · rw [ite_eq_right (by rw [h3]; simp [tOf]), ite_eq_left ⟨hh, h3⟩, List.drop_drop]; rfl

theorem ascHead_no {t : Buf} {e g : Nat} (h1 : e < g) (h2 : g ≤ t.length)
    (hs : splitTok (t.drop e) = some (slice t e g, t.drop g))
    (h : t.getD e 0 ≠ 14 ∨ ((t.drop g).take 3 ≠ [8, 3, 9] ∧ (t.drop g).take 3 ≠ [8, 35, 9])) : ascHead (t.drop e) = none := by
  unfold ascHead
  rw [hs]; simp only
  rcases h with h | h
  · have hh : ¬ (slice t e g).head? = some 14 := by rw [slice_head t e g h1 h2]; simpa using h
    rw [ite_eq_right (fun a => hh a.1), ite_eq_right (fun a => hh a.1)]
  · rw [ite_eq_right (fun a => h.1 a.2), ite_eq_right (fun a => h.2 a.2)]

/-- **the rewrite loop is sound**: an accepted run appends the specification's output -/
theorem t135_sound : ∀ (n : Nat) (t : Buf) (i s : UInt64) (o : Buf) (st : List Bool) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → s.toNat = encN st → t.length - i.toNat < f → t135 n t i s o ≠ [] →
    ∃ out, asc f (t.drop i.toNat) st = some out ∧ t135 n t i s o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, hne => by simp [t135, bnew] at hne
  | n + 1, t, i, s, o, st, f, ht, hi, hs, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t135, ite_eq_left hlt] at hne ⊢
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
            have plain : ascHead (t.drop E.toNat) = none → t135 n t E (s + s) (bpush o 2) ≠ [] →
                ∃ out, (match ascHead (t.drop E.toNat) with
                  | some (n, i, r2) => (asc f r2 (true :: st)).map fun o => 2 :: n ++ 9 :: i ++ 6 :: o
                  | none => (asc f (t.drop E.toNat) (false :: st)).map (2 :: ·)) = some out ∧
                  t135 n t E (s + s) (bpush o 2) = o ++ out := by
              intro hh hne'
              obtain ⟨out, g1, g2⟩ := t135_sound n t E (s + s) (bpush o 2) (false :: st) f ht e2 p0 (by omega) hne'
              refine ⟨2 :: out, ?_, by rw [g2]; simp [bpush]⟩
              rw [hh]; simp only; rw [g1]; rfl
            by_cases k14 : bget t E = 14
            · simp only [bT k14, ite_true] at hne ⊢
              by_cases h24 : t132 t G = 0
              rotate_left
              · simp only [bF h24, Bool.false_eq_true, ite_false] at hne ⊢
                have hc := (t132_cases t G).resolve_left h24
                have h3 := (t132_asc t G f2 ht hc).1 rfl
                generalize t132 t G = c at *
                have hG3 : G.toNat + 3 ≤ t.length := by
                  have := congrArg List.length h3; simp only [List.length_take, List.length_drop] at this
                  simp at this; omega
                have eG3 : (G + 3).toNat = G.toNat + 3 := addU (by omega) (by decide)
                have hh := ascHead_some f1 f2 f3 (by rw [← BufL.bget_eq_getD]; exact k14) hc h3
                rw [t6_eq _ t E G _ ht f2 (by omega) (by omega), t134_eq] at hne ⊢
                obtain ⟨out, g1, g2⟩ := t135_sound n t (G + 3) (s + s + 1) _ (true :: st) f ht (by omega) p1 (by omega) hne
                rw [eG3] at g1
                refine ⟨2 :: slice t E.toNat G.toNat ++ 9 :: idOf c ++ 6 :: out, ?_, by rw [g2]; simp [bpush]⟩
                rw [hh]; simp only; rw [g1]; rfl
              · simp only [bT h24, ite_true] at hne ⊢
                have no : ∀ {c : UInt64}, (c = 64 ∨ c = 38) → c ≠ 0 → (t.drop G.toNat).take 3 ≠ [8, tOf c, 9] := fun hc h0 e =>
                  h0 (((t132_asc t G f2 ht hc).2 e).symm.trans h24)
                exact plain (ascHead_no f1 f2 f3 (.inr ⟨no (c := 64) (.inl rfl) (by decide), no (c := 38) (.inr rfl) (by decide)⟩)) hne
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
            obtain ⟨out, g1, g2⟩ := t135_sound n t E 1 (bpush o 13) [] f ht e2 rfl (by omega) hne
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
                obtain ⟨out, g1, g2⟩ := t135_sound n t E (s >>> 1) _ st f ht e2 q0 (by omega) hne
                refine ⟨[7] ++ 13 :: out, ?_, by rw [g2]; simp [bpush]⟩
                simp only [List.tail_cons, List.head?_cons, ite_true]; rw [g1]; rfl
              · have hb' : b = false := by
                  cases b with
                  | false => rfl
                  | true => exact absurd (q1.2 rfl) hb
                subst hb'
                simp only [bF hb, Bool.false_eq_true, ite_false] at hne ⊢
                obtain ⟨out, g1, g2⟩ := t135_sound n t E (s >>> 1) _ st f ht e2 q0 (by omega) hne
                refine ⟨13 :: out, ?_, by rw [g2]; simp [bpush]⟩
                simp only [List.tail_cons, List.head?_cons]; rw [g1]; simp
        · have a13 : A ≠ [13] := fun e => k13 ((single 13 (by decide) (by decide)).1 e)
          simp only [bF k13, Bool.false_eq_true, ite_false] at hne ⊢
          rw [ite_eq_right a13]
          rw [t6_eq _ t i E o ht e2 (by omega) (by omega), hA] at hne ⊢
          obtain ⟨out, g1, g2⟩ := t135_sound n t E s _ st f ht e2 hs (by omega) hne
          exact ⟨A ++ out, by rw [g1]; rfl, by rw [g2]; simp⟩
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      refine ⟨[], by rw [this]; simp [asc], by simp [t135, hlt]⟩

/-! ### the stage -/

theorem t136_1 (o : Buf) (c k : UInt64) : t136 o 1 c k = o := rfl
theorem t136_eq (o : Buf) : t136 o 2 64 3 = o ++ IDDEF := by simp [t136, bpush, IDDEF]
theorem t136_eqK (o : Buf) : t136 o 2 38 35 = o ++ IDDEFK := by simp [t136, bpush, IDDEFK]

/-! ### the declaration of `Option` at the start -/
theorem t390_ok {t : Buf} {b : Buf} (hb : b.length < 100) : ∀ (n : Nat) (i : UInt64), b.length - i.toNat < n → i.toNat ≤ b.length → (t390 n t b i i = 1 ↔ ∀ k, i.toNat ≤ k → k < b.length → t.getD k 0 = b.getD k 0)
  | 0, _, h, _ => by omega
  | n + 1, i, h, hi => by
    have lt : i < bsize b ↔ i.toNat < b.length := by rw [UInt64.lt_iff_toNat_lt, bsize_toNatL (by omega)]
    simp only [t390, lt, beq_iff_eq]
    by_cases hl : i.toNat < b.length
    · have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
      have IH := t390_ok (t := t) hb n (i + 1) (by omega) (by omega)
      rw [ite_eq_left hl, BufL.bget_eq_getD, BufL.bget_eq_getD]
      by_cases e : t.getD i.toNat 0 = b.getD i.toNat 0
      · rw [ite_eq_left e, IH]
        constructor
        · intro H k h1 h2
          by_cases ek : k = i.toNat
          · rw [ek, e]
          · exact H k (by omega) h2
        · intro H k h1 h2; exact H k (by omega) h2
      · rw [ite_eq_right e]; exact iff_of_false (by decide) fun H => e (H _ (Nat.le_refl _) hl)
    · rw [ite_eq_right hl]; exact iff_of_true rfl fun k h1 h2 => by omega
theorem opt_at {t : Buf} : t390 16777216 t t366 0 0 = 1 ↔ DotSpec.OPT.isPrefixOf t = true := by
  have l : DotSpec.OPT.length = 50 := by decide
  rw [show t366 = DotSpec.OPT by decide, t390_ok (by omega) _ _ (by rw [l]; decide) (by simp), List.isPrefixOf_iff_prefix]
  constructor
  · intro H
    have lt : 49 < t.length := by
      rcases Nat.lt_or_ge 49 t.length with h | h
      · exact h
      · have := H 49 (by simp) (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h] at this; exact absurd this (by decide)
    refine List.prefix_iff_eq_take.2 (List.ext_getElem (by rw [List.length_take]; omega) fun k h1 h2 => ?_)
    have := H k (by simp) h1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem h1] at this
    simpa using this.symm
  · rintro ⟨r, rfl⟩ k - h
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
/-- **the ascription stage meets its specification**, and its output is below 2^24 words -/
theorem t137_sound (t : Buf) (ht : t.length < 16777216) (h : t137 t ≠ []) :
    dsA t = some (t137 t) ∧ (t137 t).length < 16777216 := by
  have A := t133_ok (c := 64) (.inl rfl) 16777216 (t.length + 1) t 0 ht (by simp) (by simp)
  have B := t133_ok (c := 38) (.inr rfl) 16777216 (t.length + 1) t 0 ht (by simp) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero, show tOf 64 = 3 from rfl, show tOf 38 = 35 from rfl] at A B
  unfold t137 at h ⊢
  unfold dsA
  generalize t133 16777216 t 0 64 = a at *
  generalize t133 16777216 t 0 38 = b at *
  simp only at h ⊢
  by_cases z : a * b = 0
  · rw [ite_eq_left (bT z)] at h; exact absurd rfl h
  rw [ite_eq_right (bN z)] at h ⊢
  have A := A.resolve_left (by rintro rfl; simp at z)
  have B := B.resolve_left (by rintro rfl; simp at z)
  by_cases h1 : a * b = 1
  · rw [ite_eq_left (bT h1)]
    rcases A with ⟨rfl, na⟩ | ⟨rfl, -⟩ <;> rcases B with ⟨rfl, nb⟩ | ⟨rfl, -⟩
    · rw [na, nb]; exact ⟨rfl, ht⟩
    all_goals exact absurd h1 (by decide)
  rw [ite_eq_right (bN h1)] at h ⊢
  have nab : (noAsc 3 (t.length + 1) t && noAsc 35 (t.length + 1) t) = false := by
    rcases A with ⟨rfl, na⟩ | ⟨rfl, na⟩ <;> rcases B with ⟨rfl, nb⟩ | ⟨rfl, nb⟩
    · exact absurd rfl h1
    all_goals simp [na, nb]
  rw [nab]; simp only [Bool.false_eq_true, ite_false]
  -- `p`: the declaration of `Option`, or nothing; `r`: the text after it
  obtain ⟨p, r, i, e1, e2, e3, e4, e5, e6⟩ : ∃ (p r : List UInt64) (i : UInt64), (t = p ++ r) ∧ (p.length ≤ 50) ∧ (i.toNat = p.length) ∧
      ((if DotSpec.OPT.isPrefixOf t = true then DotSpec.OPT else []) = p) ∧ ((if (t390 16777216 t t366 0 0 == 1) = true then k1 + 49 else 0) = i) ∧
      ((if (t390 16777216 t t366 0 0 == 1) = true then t366 else bnew) = p) := by
    by_cases g : t390 16777216 t t366 0 0 = 1
    · obtain ⟨r, e⟩ := List.isPrefixOf_iff_prefix.1 (opt_at.1 g)
      exact ⟨DotSpec.OPT, r, k1 + 49, e.symm, by decide, rfl, by rw [ite_eq_left (opt_at.1 g)], by rw [ite_eq_left (bT g)], by rw [ite_eq_left (bT g)]; decide⟩
    · exact ⟨[], t, 0, rfl, by simp, rfl, by rw [ite_eq_right (mt opt_at.2 g)], by rw [ite_eq_right (bN g)], by rw [ite_eq_right (bN g)]; rfl⟩
  rw [e4]; rw [e5, e6] at h ⊢
  -- `q`: `p` and the identity defs
  obtain ⟨q, q1, q2, q3⟩ : ∃ q : List UInt64, (p ++ (if noAsc 3 (t.length + 1) t = true then [] else IDDEF) ++ (if noAsc 35 (t.length + 1) t = true then [] else IDDEFK) = q) ∧
      (t136 (t136 p a 64 3) b 38 35 = q) ∧ (q.length ≤ 90) := by
    refine ⟨_, rfl, ?_, ?_⟩
    · rcases A with ⟨rfl, na⟩ | ⟨rfl, na⟩ <;> rcases B with ⟨rfl, nb⟩ | ⟨rfl, nb⟩ <;> simp [na, nb, t136_1, t136_eq, t136_eqK]
    · have hI : IDDEF.length = 20 := rfl
      have hK : IDDEFK.length = 20 := rfl
      simp only [List.length_append]; split <;> split <;> simp [hI, hK] <;> omega
  rw [q1]; rw [q2] at h ⊢
  have hdr : t.drop p.length = r := by rw [e1, List.drop_left]
  have hlt : t.length = p.length + r.length := by rw [e1, List.length_append]
  have hne : t135 16777216 t i 1 q ≠ [] := by
    intro e; rw [e] at h; simp [bsize, bnew] at h
  obtain ⟨out, g1, g2⟩ := t135_sound 16777216 t i 1 q [] (t.length + 1) ht (by omega) rfl (by omega) hne
  rw [e3, hdr] at g1
  rw [g2] at h ⊢
  have hl := asc_len _ _ _ _ g1
  have hL : (q ++ out).length < 2 ^ 30 := by simp only [List.length_append]; omega
  by_cases hO : bsize (q ++ out) < 16777216
  · simp only [hO, ite_true] at h ⊢
    have hO' : (q ++ out).length < 16777216 := by
      have := UInt64.lt_iff_toNat_lt.1 hO; rw [bsize_toNatL hL] at this; simpa using this
    simp only [hdr, g1, Option.bind_some]
    rw [ite_eq_left (by simpa using hO')]
    exact ⟨rfl, hO'⟩
  · simp only [hO, ite_false] at h; exact absurd rfl h

end DsSpec
