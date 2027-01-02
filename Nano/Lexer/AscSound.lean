/- Nano/Lexer/AscSound: the ascription stage `C.t137` (Nano/Lexer/Dsg.lean: `t132` … `t137`, `t393`) meets its specification
`AscSpec.dsA` (Nano/Lexer/AscSpec.lean): `t137_sound`.  Testing/notes/STRICT_GAPS.md, section 4. -/
import Nano.Lexer.WildSound
import Nano.Lexer.CmpSound
namespace DsSpec
open C AscSpec

theorem ascHead_len {x z : UInt64} {r n i r2 : List UInt64} (h : ascHead x z r = some (n, i, r2)) : i.length ≤ 8 ∧ r.length = n.length + 3 + r2.length := by
  unfold ascHead at h
  cases hs : splitTok r with
  | none => rw [hs] at h; cases h
  | some nr =>
    obtain ⟨n1, r1⟩ := nr
    rw [hs] at h; simp only at h
    have e2 := congrArg List.length (splitTok_app hs)
    simp only [List.length_append] at e2
    have go : ∀ {k : UInt64} {d : List UInt64}, r1.take 3 = [8, k, z] → d.length ≤ 8 → some (n1, d, r1.drop 3) = some (n, i, r2) →
        i.length ≤ 8 ∧ r.length = n.length + 3 + r2.length := fun {k d} hc hd e => by
      cases e
      have e3 := congrArg List.length hc
      simp only [List.length_take, List.length_cons, List.length_nil] at e3
      exact ⟨hd, by simp only [List.length_drop]; omega⟩
    split at h
    · rename_i hc; exact go hc.2 (by decide) h
    · split at h
      · rename_i hc; exact go hc.2 (by decide) h
      · split at h
        · rename_i hc; exact go hc.2 (by decide) h
        · split at h
          · rename_i hc; exact go hc.2 (by decide) h
          · cases h

theorem asc1_len {a r n i r2 : List UInt64} (h : asc1 a r = some (n, i, r2)) : i.length ≤ 8 ∧ r.length = n.length + 3 + r2.length := by
  unfold asc1 at h; split at h
  · exact ascHead_len h
  · split at h
    · exact ascHead_len h
    · cases h

/-- the rewrite adds at most twelve words per token -/
theorem asc_len : ∀ (f : Nat) (ts : List UInt64) (st : List Bool) (out : List UInt64), asc f ts st = some out →
    out.length ≤ 13 * ts.length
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
    cases hh : asc1 a r with
    | some nr =>
      obtain ⟨n, id, r2⟩ := nr
      obtain ⟨l1, l2⟩ := asc1_len hh
      rw [hh] at h; simp only at h
      split at h
      all_goals
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r2 _ o ho
        simp only [List.length_cons, List.length_append]; omega
    | none =>
      rw [hh] at h; simp only at h
      split at h
      · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        simp only [List.length_cons]; omega
      split at h
      · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        by_cases hh : st.head? = some true <;> simp [hh] <;> omega
      · obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 h
        have := asc_len f r _ o ho
        simp only [List.length_append]; omega

/-! ### the prescan: t132, t393 (is there an ascription here?), t133 (is there one anywhere?) -/

/-- the identity's name -/
def idOf (c : UInt64) : List UInt64 := if c = 56 then IDB else if c = 50 then IDW else [14, 1, c, 0]
theorem idOf_inj {c d : UInt64} (hc : c = 64 ∨ c = 38 ∨ c = 56 ∨ c = 50) (hd : d = 64 ∨ d = 38 ∨ d = 56 ∨ d = 50) : idOf c = idOf d ↔ c = d := by
  rcases hc with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> decide

/-- **`t132` is `ascHead`**, unless the token at `e` is malformed -/
theorem t132_ok (t : Buf) (e x z : UInt64) (hx : x ≠ 0) (hz : z ≠ 0) (ht : t.length < 16777216) (he : e.toNat ≤ t.length) :
    (t132 t e x z = 0 ∧ (ascHead x z (t.drop e.toNat) = none ∨ (e < bsize t ∧ t0 t e = 0))) ∨
    ∃ c, (c = 64 ∨ c = 38 ∨ c = 56 ∨ c = 50) ∧ t132 t e x z = c ∧ e.toNat < (t0 t e).toNat ∧ (t0 t e).toNat + 3 ≤ t.length ∧
      ascHead x z (t.drop e.toNat) = some (slice t e.toNat (t0 t e).toNat, idOf c, t.drop ((t0 t e).toNat + 3)) := by
  unfold t132
  by_cases hl : e.toNat < t.length
  rotate_left
  · have e0 : bget t e = 0 := by rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
    rw [e0, List.drop_eq_nil_of_le (by omega)]
    exact .inl ⟨by simp only; rw [ite_eq_right (by simpa using fun h => hx h.symm)], .inl rfl⟩
  have hlt := (lt_bsize ht).2 hl
  dsimp only
  by_cases c1 : t0 t e = 0
  · refine .inl ⟨?_, .inr ⟨hlt, c1⟩⟩
    rw [c1]; split <;> rfl
  obtain ⟨f1, f2, f3⟩ := t0_sound t e ht hl c1
  have hh : (slice t e.toNat (t0 t e).toNat).head? = some (bget t e) := by rw [slice_head t _ _ f1 f2, BufL.bget_eq_getD]
  by_cases hx1 : bget t e = x
  rotate_left
  · rw [ite_eq_right (by simpa using hx1)]
    refine .inl ⟨rfl, .inl ?_⟩
    unfold ascHead; rw [f3]; simp only
    rw [hh, ite_eq_right (fun a => hx1 (Option.some.inj a.1)), ite_eq_right (fun a => hx1 (Option.some.inj a.1)), ite_eq_right (fun a => hx1 (Option.some.inj a.1)), ite_eq_right (fun a => hx1 (Option.some.inj a.1))]
  rw [ite_eq_left (by simpa using hx1), ite_eq_right (by simpa using c1)]
  generalize t0 t e = j at *
  have g : ∀ k : UInt64, k.toNat < 5 → bget t (j + k) = (t.drop j.toNat).getD k.toNat 0 := fun k hk => by
    rw [BufL.bget_eq_getD, addU (by omega) (by omega)]; simp [List.getD_eq_getElem?_getD]
  have g0 : bget t j = (t.drop j.toNat).getD 0 0 := by rw [BufL.bget_eq_getD]; simp [List.getD_eq_getElem?_getD]
  have hd : ∀ {c k : UInt64}, (c = 64 ∧ k = 3 ∨ c = 38 ∧ k = 35 ∨ c = 56 ∧ k = 38 ∨ c = 50 ∧ k = 135) → (t.drop j.toNat).take 3 = [8, k, z] →
      j.toNat + 3 ≤ t.length ∧ ascHead x z (t.drop e.toNat) = some (slice t e.toNat j.toNat, idOf c, t.drop (j.toNat + 3)) := fun hc h3 => by
    refine ⟨by have := congrArg List.length h3; simp only [List.length_take, List.length_drop] at this; simp at this; omega, ?_⟩
    unfold ascHead; rw [f3]; simp only; rw [hh, hx1, h3, List.drop_drop]
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_left ⟨rfl, rfl⟩]; rfl
    · rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]; rfl
    · rw [ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]; rfl
    · rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_left ⟨rfl, rfl⟩]; rfl
  have no : (t.drop j.toNat).take 3 ≠ [8, 3, z] → (t.drop j.toNat).take 3 ≠ [8, 35, z] → (t.drop j.toNat).take 3 ≠ [8, 38, z] → (t.drop j.toNat).take 3 ≠ [8, 135, z] → ascHead x z (t.drop e.toNat) = none := fun h1 h2 h3 h4 => by
    unfold ascHead; rw [f3]; simp only; rw [ite_eq_right (fun a => h1 a.2), ite_eq_right (fun a => h3 a.2), ite_eq_right (fun a => h4 a.2), ite_eq_right (fun a => h2 a.2)]
  rw [g0, g 1 (by decide), g 2 (by decide)]
  generalize t.drop j.toNat = l at hd no ⊢
  have nil : ∀ {q : UInt64}, (∀ k, l.take 3 ≠ [8, k, z]) → q = 0 → (q = 0 ∧ (ascHead x z (t.drop e.toNat) = none ∨ (e < bsize t ∧ j = 0))) := fun h h0 => ⟨h0, .inl (no (h _) (h _) (h _) (h _))⟩
  rcases l with _ | ⟨p, _ | ⟨q, _ | ⟨w, r⟩⟩⟩
  · exact .inl (nil (by simp) (by simp))
  · exact .inl (nil (by simp) (by simp))
  · exact .inl (nil (by simp) (by simp [Ne.symm hz]))
  · simp only [List.getD_cons_zero, List.getD_eq_getElem?_getD, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, beq_iff_eq,
      show (1 : UInt64).toNat = 1 from rfl, show (2 : UInt64).toNat = 2 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hd nil no ⊢
    by_cases h1 : p = 8
    rotate_left
    · exact .inl ⟨by simp [h1], .inl (no (by simp [h1]) (by simp [h1]) (by simp [h1]) (by simp [h1]))⟩
    by_cases h3 : w = z
    rotate_left
    · exact .inl ⟨by simp [h3], .inl (no (by simp [h3]) (by simp [h3]) (by simp [h3]) (by simp [h3]))⟩
    by_cases h2 : q = 3
    · obtain ⟨a1, a2⟩ := hd (.inl ⟨rfl, rfl⟩) ⟨h1, h2, h3⟩
      exact .inr ⟨64, .inl rfl, by simp [h1, h2, h3], f1, a1, a2⟩
    by_cases h4 : q = 35
    · obtain ⟨a1, a2⟩ := hd (.inr (.inl ⟨rfl, rfl⟩)) ⟨h1, h4, h3⟩
      exact .inr ⟨38, .inr (.inl rfl), by simp [h1, h3, h4], f1, a1, a2⟩
    by_cases h5 : q = 38
    · obtain ⟨a1, a2⟩ := hd (.inr (.inr (.inl ⟨rfl, rfl⟩))) ⟨h1, h5, h3⟩
      exact .inr ⟨56, .inr (.inr (.inl rfl)), by simp [h1, h3, h5], f1, a1, a2⟩
    by_cases h6 : q = 135
    · obtain ⟨a1, a2⟩ := hd (.inr (.inr (.inr ⟨rfl, rfl⟩))) ⟨h1, h6, h3⟩
      exact .inr ⟨50, .inr (.inr (.inr rfl)), by simp [h1, h3, h6], f1, a1, a2⟩
    · exact .inl ⟨by simp [h2, h4, h5, h6], .inl (no (by simp [h2]) (by simp [h4]) (by simp [h5]) (by simp [h6]))⟩

/-- **`t393` is `asc1`**, unless the token at `e` is malformed -/
theorem t393_ok (t : Buf) (i e : UInt64) (ht : t.length < 16777216) (he : e.toNat ≤ t.length) {a : List UInt64}
    (h2 : a = [2] ↔ bget t i = 2) (h6 : a = [6] ↔ bget t i = 6) :
    (t393 t i e = 0 ∧ (asc1 a (t.drop e.toNat) = none ∨ (e < bsize t ∧ t0 t e = 0))) ∨
    ∃ c, (c = 64 ∨ c = 38 ∨ c = 56 ∨ c = 50) ∧ t393 t i e = c ∧ e.toNat < (t0 t e).toNat ∧ (t0 t e).toNat + 3 ≤ t.length ∧ (a = [2] ∨ a = [6]) ∧
      asc1 a (t.drop e.toNat) = some (slice t e.toNat (t0 t e).toNat, idOf c, t.drop ((t0 t e).toNat + 3)) := by
  unfold t393 asc1
  by_cases k2 : bget t i = 2
  · rw [ite_eq_left (bT k2), ite_eq_left (h2.2 k2)]
    rcases t132_ok t e 14 9 (by decide) (by decide) ht he with h | ⟨c, g1, g2, g3, g4, g5⟩
    · exact .inl h
    · exact .inr ⟨c, g1, g2, g3, g4, .inl (h2.2 k2), g5⟩
  rw [ite_eq_right (bN k2), ite_eq_right (mt h2.1 k2)]
  by_cases k6 : bget t i = 6
  · rw [ite_eq_left (bT k6), ite_eq_left (h6.2 k6)]
    rcases t132_ok t e 5 7 (by decide) (by decide) ht he with h | ⟨c, g1, g2, g3, g4, g5⟩
    · exact .inl h
    · exact .inr ⟨c, g1, g2, g3, g4, .inr (h6.2 k6), g5⟩
  · rw [ite_eq_right (bN k6), ite_eq_right (mt h6.1 k6)]; exact .inl ⟨rfl, .inl rfl⟩

theorem t133_z {n : Nat} {t : Buf} {e c : UInt64} (h : e < bsize t) (h0 : t0 t e = 0) : t133 n t e c = 0 := by
  cases n with
  | zero => rfl
  | succ n => simp only [t133]; rw [ite_eq_left h, ite_eq_left (bT h0)]

/-- the prescan's answers: 1, no ascription with `c`; 2, there is one -/
theorem t133_ok {c : UInt64} (hc : c = 64 ∨ c = 38 ∨ c = 56 ∨ c = 50) : ∀ (n f : Nat) (t : Buf) (i : UInt64), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < f → t133 n t i c = 0 ∨ (t133 n t i c = 1 ∧ noAsc (idOf c) f (t.drop i.toNat) = true) ∨
      (t133 n t i c = 2 ∧ noAsc (idOf c) f (t.drop i.toNat) = false)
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
      have A := t393_ok t i (t0 t i) ht e2 (tok_single t i ht hl c1 2 (by decide) (by decide)) (tok_single t i ht hl c1 6 (by decide) (by decide))
      rw [drop_cons' hl] at e3 ⊢
      simp only [noAsc, e3]
      have c0 : (0 : UInt64) ≠ c := by rcases hc with rfl | rfl | rfl | rfl <;> decide
      rcases A with ⟨a1, a2⟩ | ⟨d, hd, a1, -, -, -, a2⟩
      · rw [a1, ite_eq_right (bN c0)]
        rcases a2 with a2 | ⟨a2, a3⟩
        · simpa [a2] using ih
        · exact .inl (t133_z a2 a3)
      · rw [a1, a2]
        by_cases e : d = c
        · rw [ite_eq_left (bT e)]; exact .inr (.inr ⟨rfl, by simp [e]⟩)
        · rw [ite_eq_right (bN e)]
          have : (idOf d == idOf c) = false := by simpa using mt (idOf_inj hd hc).1 e
          simpa [this] using ih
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

theorem t134_eq (o : Buf) (c : UInt64) : t134 o c = o ++ idOf c := by
  by_cases h : c = 56 <;> by_cases h' : c = 50 <;> simp [t134, bpush, idOf, IDB, IDW, h, h']

/-! ### the rewrite loop t135 -/

theorem t135_z {n : Nat} {t : Buf} {e s : UInt64} {o : Buf} (h : e < bsize t) (h0 : t0 t e = 0) : t135 n t e s o = [] := by
  cases n with
  | zero => rfl
  | succ n => simp only [t135]; rw [ite_eq_left h, ite_eq_left (bT h0)]; rfl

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
      have Q : (t393 t i E = 0 ∧ (asc1 A (t.drop E.toNat) = none ∨ (E < bsize t ∧ t0 t E = 0))) ∨ _ :=
        t393_ok t i E ht e2 (single 2 (by decide) (by decide)) (single 6 (by decide) (by decide))
      -- after an ascription: the next position
      have nx : (t0 t E).toNat + 3 ≤ t.length → (t0 t E + 3).toNat = (t0 t E).toNat + 3 := fun h => addU (by omega) (by decide)
      by_cases k2 : bget t i = 2
      · have a2 : A = [2] := (single 2 (by decide) (by decide)).2 k2
        simp only [bT k2, ite_true] at hne ⊢
        by_cases hs62 : s < 4611686018427387904
        rotate_left
        · simp only [hs62, ite_false, bnew] at hne; exact absurd rfl hne
        simp only [hs62, ite_true] at hne ⊢
        obtain ⟨p0, p1⟩ := enc_push hs hs62
        rcases Q with ⟨c0, h0⟩ | ⟨c, hc, c0, f1, f2, -, hh⟩
        · -- the let is not ascribed: copy `let`, continue at the name
          simp only [bT c0, ite_true] at hne ⊢
          have hh := h0.resolve_right fun h => hne (t135_z h.1 h.2)
          obtain ⟨out, g1, g2⟩ := t135_sound n t E (s + s) (bpush o 2) (false :: st) f ht e2 p0 (by omega) hne
          refine ⟨2 :: out, ?_, by rw [g2]; simp [bpush]⟩
          rw [hh]; simp only; rw [ite_eq_left a2, g1]; rfl
        · have h24 : c ≠ 0 := by rcases hc with rfl | rfl | rfl | rfl <;> decide
          rw [c0] at hne ⊢
          simp only [bF h24, Bool.false_eq_true, ite_false] at hne ⊢
          have eG3 := nx f2
          rw [t6_eq _ t E _ _ ht (by omega) (by omega) (by omega), t134_eq] at hne ⊢
          obtain ⟨out, g1, g2⟩ := t135_sound n t _ (s + s + 1) _ (true :: st) f ht (by omega) p1 (by omega) hne
          rw [eG3] at g1
          refine ⟨2 :: slice t E.toNat (t0 t E).toNat ++ 9 :: idOf c ++ 6 :: out, ?_, by rw [g2]; simp [bpush]⟩
          rw [hh]; simp only; rw [ite_eq_left a2, g1]; rfl
      · have a2 : A ≠ [2] := fun e => k2 ((single 2 (by decide) (by decide)).1 e)
        simp only [bF k2, Bool.false_eq_true, ite_false] at hne ⊢
        by_cases k13 : bget t i = 13
        · have a13 : A = [13] := (single 13 (by decide) (by decide)).2 k13
          simp only [bT k13, ite_true] at hne ⊢
          rw [show asc1 A (t.drop E.toNat) = none by rw [a13]; rfl]; simp only
          rw [ite_eq_right a2, ite_eq_left a13]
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
          rcases Q with ⟨c0, h0⟩ | ⟨c, hc, c0, f1, f2, h6, hh⟩
          · simp only [bT c0, ite_true] at hne ⊢
            have hh := h0.resolve_right fun h => hne (t135_z h.1 h.2)
            rw [t6_eq _ t i E o ht e2 (by omega) (by omega), hA] at hne ⊢
            obtain ⟨out, g1, g2⟩ := t135_sound n t E s _ st f ht e2 hs (by omega) hne
            refine ⟨A ++ out, ?_, by rw [g2]; simp⟩
            rw [hh]; simp only; rw [ite_eq_right a2, ite_eq_right a13, g1]; rfl
          · -- a number with its type
            have h24 : c ≠ 0 := by rcases hc with rfl | rfl | rfl | rfl <;> decide
            rw [c0] at hne ⊢
            simp only [bF h24, Bool.false_eq_true, ite_false] at hne ⊢
            have eG3 := nx f2
            rw [t6_eq _ t E _ _ ht (by omega) (by omega) (by omega), t134_eq] at hne ⊢
            obtain ⟨out, g1, g2⟩ := t135_sound n t _ s _ st f ht (by omega) hs (by omega) hne
            rw [eG3] at g1
            refine ⟨6 :: idOf c ++ slice t E.toNat (t0 t E).toNat ++ 7 :: out, ?_, by rw [g2]; simp [bpush]⟩
            rw [hh]; simp only; rw [ite_eq_right a2, g1]; rfl
    · have : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      refine ⟨[], by rw [this]; simp [asc], by simp [t135, hlt]⟩

/-! ### the stage -/

theorem t136_1 (o : Buf) (c k : UInt64) : t136 o 1 c k = o := rfl
theorem t136_eq (o : Buf) : t136 o 2 64 3 = o ++ IDDEF := by simp [t136, t134, bpush, IDDEF]
theorem t136_eqK (o : Buf) : t136 o 2 38 35 = o ++ IDDEFK := by simp [t136, t134, bpush, IDDEFK]
theorem t136_eqB (o : Buf) : t136 o 2 56 38 = o ++ IDDEFB := by simp [t136, t134, bpush, IDDEFB]
theorem t136_eqW (o : Buf) : t136 o 2 50 135 = o ++ IDDEFW := by simp [t136, t134, bpush, IDDEFW]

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
  have B := t133_ok (c := 38) (.inr (.inl rfl)) 16777216 (t.length + 1) t 0 ht (by simp) (by simp)
  have D := t133_ok (c := 56) (.inr (.inr (.inl rfl))) 16777216 (t.length + 1) t 0 ht (by simp) (by simp)
  have W := t133_ok (c := 50) (.inr (.inr (.inr rfl))) 16777216 (t.length + 1) t 0 ht (by simp) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero, show idOf 64 = IDN from rfl, show idOf 38 = IDK from rfl, show idOf 56 = IDB from rfl, show idOf 50 = IDW from rfl] at A B D W
  unfold t137 at h ⊢
  unfold dsA
  generalize t133 16777216 t 0 64 = a at *
  generalize t133 16777216 t 0 38 = b at *
  generalize t133 16777216 t 0 56 = d at *
  generalize t133 16777216 t 0 50 = w at *
  simp only at h ⊢
  by_cases z : a * b * d * w = 0
  · rw [ite_eq_left (bT z)] at h; exact absurd rfl h
  rw [ite_eq_right (bN z)] at h ⊢
  have A := A.resolve_left (by rintro rfl; simp at z)
  have B := B.resolve_left (by rintro rfl; simp at z)
  have D := D.resolve_left (by rintro rfl; simp at z)
  have W := W.resolve_left (by rintro rfl; simp at z)
  by_cases h1 : a * b * d * w = 1
  · rw [ite_eq_left (bT h1)]
    rcases A with ⟨rfl, na⟩ | ⟨rfl, -⟩ <;> rcases B with ⟨rfl, nb⟩ | ⟨rfl, -⟩ <;> rcases D with ⟨rfl, nd⟩ | ⟨rfl, -⟩ <;> rcases W with ⟨rfl, nw⟩ | ⟨rfl, -⟩
    · rw [na, nb, nd, nw]; exact ⟨rfl, ht⟩
    all_goals exact absurd h1 (by decide)
  rw [ite_eq_right (bN h1)] at h ⊢
  have nab : (noAsc IDN (t.length + 1) t && noAsc IDK (t.length + 1) t && noAsc IDB (t.length + 1) t && noAsc IDW (t.length + 1) t) = false := by
    rcases A with ⟨rfl, na⟩ | ⟨rfl, na⟩ <;> rcases B with ⟨rfl, nb⟩ | ⟨rfl, nb⟩ <;> rcases D with ⟨rfl, nd⟩ | ⟨rfl, nd⟩ <;> rcases W with ⟨rfl, nw⟩ | ⟨rfl, nw⟩
    · exact absurd rfl h1
    all_goals simp [na, nb, nd, nw]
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
  obtain ⟨q, q1, q2, q3⟩ : ∃ q : List UInt64, (p ++ (if noAsc IDN (t.length + 1) t = true then [] else IDDEF) ++ (if noAsc IDK (t.length + 1) t = true then [] else IDDEFK) ++ (if noAsc IDB (t.length + 1) t = true then [] else IDDEFB) ++ (if noAsc IDW (t.length + 1) t = true then [] else IDDEFW) = q) ∧
      (t136 (t136 (t136 (t136 p a 64 3) b 38 35) d 56 38) w 50 135 = q) ∧ (q.length ≤ 136) := by
    refine ⟨_, rfl, ?_, ?_⟩
    · rcases A with ⟨rfl, na⟩ | ⟨rfl, na⟩ <;> rcases B with ⟨rfl, nb⟩ | ⟨rfl, nb⟩ <;> rcases D with ⟨rfl, nd⟩ | ⟨rfl, nd⟩ <;> rcases W with ⟨rfl, nw⟩ | ⟨rfl, nw⟩ <;> simp [na, nb, nd, nw, t136_1, t136_eq, t136_eqK, t136_eqB, t136_eqW]
    · have hI : IDDEF.length = 20 := rfl
      have hK : IDDEFK.length = 20 := rfl
      have hB : IDDEFB.length = 22 := rfl
      have hW : IDDEFW.length = 24 := rfl
      simp only [List.length_append]; split <;> split <;> split <;> split <;> simp [hI, hK, hB, hW] <;> omega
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
