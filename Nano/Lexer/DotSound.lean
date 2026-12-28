/- Nano/Lexer/DotSound: the code of the stage for dotted names and brackets (`C.t160` to `C.t162`) meets `DotSpec.dots`. -/
import Nano.Lexer.CmpSound
import Nano.Lexer.DotSpec
namespace DotSpec
open C DsSpec

theorem bt {a b : UInt64} (h : a = b) : (a == b) = true := by simpa using h
theorem bn {a b : UInt64} (h : a ≠ b) : ¬ (a == b) = true := by simpa using h

theorem headDrop {t : Buf} {e : UInt64} {k : UInt64} (hk : k ≠ 0) : ((t.drop e.toNat).head? = some k) ↔ (bget t e = k) := by
  rw [BufL.bget_eq_getD, List.head?_drop, List.getD_eq_getElem?_getD]
  cases h : t[e.toNat]? with
  | none => simp; exact fun e => hk e.symm
  | some v => simp

theorem pos_lt {t : Buf} {e : UInt64} (h : bget t e ≠ 0) : e.toNat < t.length := by
  apply Classical.byContradiction; intro hn; apply h
  rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem w55 : (55 : UInt64) ≠ 0 := by decide
theorem w14 : (14 : UInt64) ≠ 0 := by decide

/-- the token at `i` -/
theorem tok0 {t : Buf} (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) :
    (t0 t i = 0 ∧ splitTok (t.drop i.toNat) = none) ∨ (t0 t i ≠ 0 ∧ i.toNat < (t0 t i).toNat ∧ (t0 t i).toNat ≤ t.length ∧
      splitTok (t.drop i.toNat) = some (slice t i.toNat (t0 t i).toNat, t.drop (t0 t i).toNat) ∧
      (slice t i.toNat (t0 t i).toNat).head? = some (bget t i)) := by
  by_cases h0 : t0 t i = 0
  · exact .inl ⟨h0, t0_none t i L hi h0⟩
  · obtain ⟨a1, a2, a3⟩ := t0_sound t i L hi h0
    refine .inr ⟨h0, a1, a2, a3, ?_⟩
    rw [slice_head t _ _ a1 a2, BufL.bget_eq_getD]

/-- the test for `with` at `e` -/
theorem with_at {t : Buf} (L : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) (h : t3 t e (t0 t e) = 1) :
    e.toNat < (t0 t e).toNat ∧ (t0 t e).toNat ≤ t.length ∧ splitTok (t.drop e.toNat) = some (WITH, t.drop (t0 t e).toNat) := by
  have hi : e.toNat < t.length := by
    apply Classical.byContradiction; intro hn
    have b0 : bget t e = 0 := by
      apply Classical.byContradiction; intro hb; exact hn (pos_lt hb)
    simp only [t3, b0] at h; rw [ite_eq_right (show ¬ ((0 : UInt64) == 14) = true by decide), ite_self] at h; exact absurd h (by decide)
  rcases tok0 L hi with ⟨h0, -⟩ | ⟨-, a1, a2, a3, -⟩
  · have : ¬ (t0 t e == e + 10) = true := by
      rw [h0]; simp; intro hh; have := congrArg UInt64.toNat hh; rw [UInt64.toNat_add] at this; simp at this; omega
    unfold t3 at h; rw [ite_eq_right this] at h; exact absurd h (by decide)
  · rw [t3_eq t e _ L a1 a2] at h
    split at h
    · rename_i hw; rw [hw] at a3; exact ⟨a1, a2, a3⟩
    · exact absurd h (by decide)

theorem t160_sound {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < f →
    t.length - i.toNat < n → ((t160 n t i = 1) ↔ (isWith f (t.drop i.toNat) = true))
  | 0, _, _, _, _, h => by omega
  | _ + 1, 0, _, _, h, _ => by omega
  | n + 1, f + 1, i, hi, h1, h2 => by
    simp only [t160, isWith]
    by_cases h14 : bget t i = 14
    · have hl := pos_lt (by rw [h14]; exact w14)
      rw [ite_eq_left (bt h14)]
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0), a]; simp
      rw [ite_eq_right (bn h0), a3]; simp only [a4, h14, headDrop w55, beq_self_eq_true, Bool.true_and]
      generalize t0 t i = e at *
      by_cases h55 : bget t e = 55
      · have hel := pos_lt (by rw [h55]; exact w55)
        have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
        rw [ite_eq_left (bt h55), ite_eq_left h55, List.tail_drop, ← e1]
        exact t160_sound L n f (e + 1) (by omega) (by omega) (by omega)
      · rw [ite_eq_right (bn h55), ite_eq_right h55]
        constructor
        · intro h; rw [(with_at L a2 h).2.2]; simp
        · intro h
          by_cases hel : e.toNat < t.length
          · rcases tok0 L hel with ⟨-, b⟩ | ⟨-, b1, b2, b3, -⟩
            · rw [b] at h; simp at h
            · rw [b3] at h; rw [t3_eq t e _ L b1 b2]; simp at h; rw [ite_eq_left h]
          · rw [List.drop_eq_nil_of_le (by omega)] at h; simp [splitTok] at h
    · rw [ite_eq_right (bn h14)]
      constructor
      · intro h; exact absurd h (by decide)
      · intro h
        by_cases hl : i.toNat < t.length
        · rcases tok0 L hl with ⟨-, b⟩ | ⟨-, -, -, b3, b4⟩
          · rw [b] at h; simp at h
          · rw [b3] at h; simp [b4, h14] at h
        · rw [List.drop_eq_nil_of_le (by omega)] at h; simp [splitTok] at h

theorem t3_01 (t : Buf) (i e : UInt64) : t3 t i e = 0 ∨ t3 t i e = 1 := by
  unfold t3; repeat' split
  all_goals simp
theorem t160_01 (t : Buf) : ∀ (n : Nat) (i : UInt64), t160 n t i = 0 ∨ t160 n t i = 1
  | 0, _ => .inl rfl
  | n + 1, i => by
    simp only [t160]; repeat' split
    all_goals first | exact .inl rfl | exact t160_01 t n _ | exact t3_01 _ _ _
theorem t160_eq {t : Buf} (L : t.length < 16777216) (f : Nat) (i : UInt64) (hi : i.toNat ≤ t.length) (h : t.length - i.toNat < f) :
    t160 16777216 t i = if isWith f (t.drop i.toNat) then 1 else 0 := by
  have s := t160_sound L 16777216 f i hi h (by omega)
  rcases t160_01 t 16777216 i with e | e
  · rw [e] at s ⊢; rw [ite_eq_right (fun h => absurd (s.2 h) (by decide))]
  · rw [ite_eq_left (s.1 e), e]

theorem q_and (c w : Bool) : ((if c then (1 : UInt64) else 0) + (if w then 2 else 0)) &&& 1 = if c then 1 else 0 := by
  cases c <;> cases w <;> decide
theorem q_or (c w : Bool) : ((if c then (1 : UInt64) else 0) + (if w then 2 else 0)) ||| 1 =
    (if true then (1 : UInt64) else 0) + (if w then 2 else 0) := by
  cases c <;> cases w <;> decide
theorem q_lt (c w : Bool) : ((if c then (1 : UInt64) else 0) + (if w then 2 else 0) < 2) ↔ w = false := by
  cases c <;> cases w <;> decide
theorem q_0 (c w : Bool) : (((if c then (1 : UInt64) else 0) + (if w then 2 else 0)) == 0) = !(c || w) := by
  cases c <;> cases w <;> decide

theorem slice_tail {t : Buf} {i e : Nat} (h : i < e) (he : e ≤ t.length) : slice t (i + 1) e = (slice t i e).tail := by
  unfold slice
  rw [drop_cons' (show i < t.length by omega), show e - i = (e - (i + 1)) + 1 by omega]; rfl
theorem slice_init {t : Buf} {i e : Nat} (h : i < e) (he : e ≤ t.length) : slice t i (e - 1) = (slice t i e).dropLast := by
  unfold slice
  rw [List.dropLast_take (by simp; omega)]; congr 1; omega

/-- a token that starts with 14 has another word -/
theorem id_len {t : Buf} (L : t.length < 16777216) {i : UInt64} (hi : i.toNat < t.length) (h14 : bget t i = 14)
    (h0 : t0 t i ≠ 0) : i.toNat + 2 ≤ (t0 t i).toNat := by
  obtain ⟨a1, a2, a3⟩ := t0_sound t i L hi h0
  rw [drop_cons' hi, ← BufL.bget_eq_getD, h14] at a3
  simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at a3
  obtain ⟨m, r, b1, b2, -⟩ := a3
  have hm : m ≠ [] := by
    intro e; subst e; unfold identTok at b1; split at b1
    · simp at b1
    · simp at b1
    · cases b1
  have := congrArg List.length b2
  rw [slice_len (by omega) a2] at this
  cases m with
  | nil => exact absurd rfl hm
  | cons _ _ => simp at this; omega

theorem w18 : (18 : UInt64) ≠ 0 := by decide

/-- the constructors of an `inductive` from `i` on -/
theorem t163_eq {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (o : Buf), i.toNat ≤ t.length →
    t.length - i.toNat < n → t.length - i.toNat < f → ∃ (j : UInt64) (w : List UInt64), t163 n t i o = (j, o ++ w) ∧
      j.toNat ≤ t.length ∧ i.toNat ≤ j.toNat ∧ bars f (t.drop i.toNat) = (w, t.drop j.toNat)
  | 0, _, _, _, _, h, _ => by omega
  | _ + 1, 0, _, _, _, _, h => by omega
  | n + 1, f + 1, i, o, hi, h1, h2 => by
    simp only [t163]
    by_cases h18 : bget t i = 18
    · have hl := pos_lt (by rw [h18]; exact w18)
      have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
      have hd : t.drop i.toNat = 18 :: t.drop (i + 1).toNat := by rw [drop_cons' hl, ← BufL.bget_eq_getD, h18, i1]
      have stop : splitTok (t.drop (i + 1).toNat) = none ∨ (∃ a r, splitTok (t.drop (i + 1).toNat) = some (a, r) ∧ a.head? ≠ some 14) →
          ∃ (j : UInt64) (w : List UInt64), (i, o) = (j, o ++ w) ∧ j.toNat ≤ t.length ∧ i.toNat ≤ j.toNat ∧
            bars (f + 1) (t.drop i.toNat) = (w, t.drop j.toNat) := by
        intro q
        refine ⟨i, [], by simp, hi, Nat.le_refl _, ?_⟩
        rw [hd]; unfold bars
        rcases q with q | ⟨a, r, q, q2⟩
        · simp only [q]
        · simp only [q, q2, ite_false]
      rw [ite_eq_left (bt h18)]
      by_cases hl1 : (i + 1).toNat < t.length
      · rcases tok0 L hl1 with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
        · rw [ite_eq_left (bt h0), ite_eq_right (by decide)]; exact stop (.inl a)
        · rw [ite_eq_right (bn h0)]
          by_cases h14 : bget t (i + 1) = 14
          · rw [ite_eq_left (bt h14), t6_eq _ t _ _ _ L a2 (by omega) (by omega)]
            obtain ⟨j, w, b1, b2, b3, b4⟩ := t163_eq L n f (t0 t (i + 1)) (o ++ slice t (i + 1).toNat (t0 t (i + 1)).toNat) a2 (by omega) (by omega)
            refine ⟨j, slice t (i + 1).toNat (t0 t (i + 1)).toNat ++ w, by rw [b1, List.append_assoc], b2, by omega, ?_⟩
            rw [hd]; unfold bars
            simp only [a3, a4, h14, ite_true, b4]
          · rw [ite_eq_right (bn h14)]; exact stop (.inr ⟨_, _, a3, by rw [a4]; simpa using h14⟩)
      · have b0 : bget t (i + 1) = 0 := by
          apply Classical.byContradiction; intro hb; exact hl1 (pos_lt hb)
        rw [b0, ite_self, ite_eq_right (by decide)]
        exact stop (.inl (by rw [List.drop_eq_nil_of_le (by omega)]; rfl))
    · rw [ite_eq_right (bn h18), ite_eq_right (by decide)]
      refine ⟨i, [], by simp, hi, Nat.le_refl _, ?_⟩
      unfold bars; split
      · rename_i f' ts _ e; exact absurd ((headDrop w18).1 (by rw [e]; rfl)) h18
      · rfl

theorem bars_len : ∀ (f : Nat) (ts : List UInt64), (bars f ts).1.length + (bars f ts).2.length ≤ ts.length
  | 0, ts => by simp [bars]
  | f + 1, ts => by
    unfold bars; split
    · rename_i f' r e; cases e
      split
      · rename_i a r2 hs
        have := bars_len f r2
        have hl : r.length = a.length + r2.length := by rw [splitTok_app hs, List.length_append]
        split
        · simp only [List.length_append, List.length_cons]; omega
        · simp
      · simp
    · simp

/-! ### `true`, `false`, `Bool` -/
theorem gt110 {k : UInt64} : 110 < k ↔ 111 ≤ k := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
theorem lt114 {k : UInt64} : k < 114 ↔ k ≤ 113 := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
theorem bB {k : UInt64} (h : 111 ≤ k ∧ k ≤ 113) : (if 110 < k then (if k < 114 then k1 else 0) else (0 : UInt64)) = 1 := by
  rw [ite_eq_left (gt110.2 h.1), ite_eq_left (lt114.2 h.2)]; rfl
theorem bB' {k : UInt64} (h : ¬ (111 ≤ k ∧ k ≤ 113)) : ¬ ((if 110 < k then (if k < 114 then k1 else 0) else (0 : UInt64)) == 1) = true := by
  by_cases a : 110 < k
  · rw [ite_eq_left a, ite_eq_right (fun b => h ⟨gt110.1 a, lt114.1 b⟩)]; decide
  · rw [ite_eq_right a]; decide
theorem bool_eq {k : UInt64} {o : Buf} (h : 111 ≤ k ∧ k ≤ 113) : (if (k == 113) = true then t330 o else t331 k o) = o ++ bool k := by
  have : k = 111 ∨ k = 112 ∨ k = 113 := by
    obtain ⟨a, b⟩ := h; rw [UInt64.le_iff_toNat_le] at a b; simp at a b
    rw [← UInt64.toNat_inj, ← UInt64.toNat_inj, ← UInt64.toNat_inj]; simp; omega
  rcases this with rfl | rfl | rfl <;> simp [t330, t331, bool, bpush]
theorem bool_len (k : UInt64) : (bool k).length ≤ 10 := by unfold bool; split <;> (try split) <;> simp

theorem t161_sound {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (c w : Bool) (o : Buf), i.toNat ≤ t.length →
    t.length - i.toNat < f → (w = true → ∃ g, t.length - i.toNat < g ∧ isWith g (t.drop i.toNat) = true) →
    t161 n t i ((if c then 1 else 0) + (if w then 2 else 0)) o ≠ [] →
    ∃ r, go f (t.drop i.toNat) c w = some r ∧ t161 n t i ((if c then 1 else 0) + (if w then 2 else 0)) o = o ++ r
  | 0, _, _, _, _, _, _, _, _, h => by simp [t161, bnew] at h
  | _ + 1, 0, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, c, w, o, hi, h1, hw, h => by
    have nb : ¬ (bnew ≠ []) := by simp [bnew]
    simp only [t161] at h ⊢
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      rw [ite_eq_left hlt] at h ⊢
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0)] at h; exact absurd h nb
      rw [ite_eq_right (bn h0)] at h ⊢
      have hne : t.drop i.toNat ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
      simp only [go, hne, ite_false, a3, Option.bind_some, a4]
      by_cases h14 : bget t i = 14
      · have a5 := id_len L hl h14 h0
        generalize he : t0 t i = e at *
        rw [ite_eq_left (bt h14)] at h ⊢
        rw [q_and] at h ⊢
        rw [ite_eq_left (show some (bget t i) = some 14 by rw [h14])]
        have ia : (i + (if c then (1 : UInt64) else 0)).toNat = i.toNat + (if c then 1 else 0) := by
          cases c
          · simp
          · exact add1 (by omega)
        have sl : ∀ e' : Nat, i.toNat + 1 ≤ e' → e' ≤ t.length → i.toNat < e' →
            slice t (i.toNat + (if c then 1 else 0)) e' = if c then (slice t i.toNat e').tail else slice t i.toNat e' := by
          intro e' _ h2 h3; cases c
          · rfl
          · exact slice_tail h3 h2
        simp only [headDrop w55]
        by_cases h55 : bget t e = 55
        · have hel := pos_lt (by rw [h55]; exact w55)
          have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
          have em : (e - 1).toNat = e.toNat - 1 := by
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
          rw [ite_eq_left (bt h55), q_or] at h ⊢
          rw [ite_eq_left h55, List.tail_drop, ← e1]
          obtain ⟨r, g1, g2⟩ := t161_sound L n f (e + 1) true w _ (by omega) (by omega) (fun hw' => by
            obtain ⟨g, k1, k2⟩ := hw hw'
            cases g with
            | zero => omega
            | succ g =>
              simp only [isWith, a3, a4, h14, headDrop w55, h55, ite_true, Bool.and_eq_true, List.tail_drop, ← e1] at k2
              exact ⟨g, by omega, k2.2⟩) h
          rw [g1, g2, t6_eq _ t _ _ _ L (by omega) (by rw [ia, em]; split <;> omega) (by rw [em]; omega), ia, em, sl _ (by omega) (by omega) (by omega),
            slice_init (by omega) a2]
          refine ⟨_, rfl, ?_⟩
          have dl : ∀ l : List UInt64, l.tail.dropLast = l.dropLast.tail := by
            intro l; match l with
            | [] => rfl
            | [_] => rfl
            | _ :: _ :: _ => rfl
          cases c <;> simp [bpush, dl]
        · rw [ite_eq_right (bn h55)] at h ⊢
          rw [ite_eq_right h55]
          have cp : t6 16777216 t (i + (if c then (1 : UInt64) else 0)) e o = o ++ (if c then (slice t i.toNat e.toNat).tail else slice t i.toNat e.toNat) := by
            rw [t6_eq _ t _ _ _ L a2 (by rw [ia]; split <;> omega) (by omega), ia, sl _ (by omega) a2 a1]
          rw [cp] at h ⊢
          cases w with
          | false =>
            rw [ite_eq_left ((q_lt c false).2 rfl)] at h ⊢
            obtain ⟨r, g1, g2⟩ := t161_sound L n f e false false _ a2 (by omega) (fun h => by cases h) h
            refine ⟨(if c then (slice t i.toNat e.toNat).tail else slice t i.toNat e.toNat) ++ r, ?_, ?_⟩
            · simp only [Bool.false_eq_true, ite_false, Option.bind_some, g1, Option.map_some]
            · rw [← List.append_assoc]; exact g2
          | true =>
            have hq : ¬ ((if c then (1 : UInt64) else 0) + (if true then 2 else 0) < 2) := fun e => by have := (q_lt c true).1 e; cases this
            rw [ite_eq_right hq] at h ⊢
            obtain ⟨g, k1, k2⟩ := hw rfl
            cases g with
            | zero => omega
            | succ g =>
              simp only [isWith, a3, a4, h14, headDrop w55, h55, ite_false, Bool.and_eq_true] at k2
              have k3 : t3 t e (t0 t e) = 1 := by
                have k2 := k2.2
                by_cases hel : e.toNat < t.length
                · rcases tok0 L hel with ⟨-, b⟩ | ⟨-, b1, b2, b3, -⟩
                  · rw [b] at k2; simp at k2
                  · rw [b3] at k2; rw [t3_eq t e _ L b1 b2]; simp at k2; rw [ite_eq_left k2]
                · rw [List.drop_eq_nil_of_le (by omega)] at k2; simp [splitTok] at k2
              obtain ⟨b1, b2, b3⟩ := with_at L a2 k3
              obtain ⟨r, g1, g2⟩ := t161_sound L n f (t0 t e) false false _ b2 (by omega) (fun h => by cases h) h
              refine ⟨(if c then (slice t i.toNat e.toNat).tail else slice t i.toNat e.toNat) ++ r, ?_, ?_⟩
              · rw [ite_eq_left rfl, b3, Option.map_some, Option.bind_some, g1]; rfl
              · rw [← List.append_assoc]; exact g2
      · have one : ∀ k : UInt64, k ≠ 5 → k ≠ 14 → ((slice t i.toNat (t0 t i).toNat = [k]) ↔ (bget t i = k)) := by
          intro k k5 k14
          constructor
          · intro e; rw [e] at a4; simpa using a4.symm
          · intro e; rw [drop_cons' hl, ← BufL.bget_eq_getD, e] at a3
            simp only [splitTok, k5, k14, ite_false, Option.some.injEq, Prod.mk.injEq] at a3; exact a3.1.symm
        have a5 := h14
        generalize he : t0 t i = e at *
        rw [ite_eq_right (bn h14)] at h ⊢
        rw [ite_eq_right (by simpa using h14)]
        rw [q_0] at h ⊢
        by_cases cw : (c || w) = true
        · rw [cw] at h; simp [bnew] at h
        rw [show (!(c || w)) = true by simpa using cw, ite_eq_left rfl] at h ⊢
        rw [ite_eq_right cw]
        have hd0 : (slice t i.toNat e.toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, a4]; rfl
        simp only [one 107 (by decide) (by decide), one 55 (by decide) (by decide), one 108 (by decide) (by decide), one 3 (by decide) (by decide),
          one 7 (by decide) (by decide), one 31 (by decide) (by decide), Option.some.injEq, headDrop w55, one 100 (by decide) (by decide), one 101 (by decide) (by decide), one 102 (by decide) (by decide), one 103 (by decide) (by decide), hd0]
        have CP : ∀ (o1 : Buf) (g : Buf → Buf) (z : List UInt64), (∀ l, g l = l ++ z) →
            t161 n t e 0 (g (t6 16777216 t i e o1)) ≠ [] → ∃ r, go f (t.drop e.toNat) false false = some r ∧
              t161 n t e 0 (g (t6 16777216 t i e o1)) = o1 ++ (slice t i.toNat e.toNat ++ z ++ r) := by
          intro o1 g z hg h
          rw [hg, t6_eq _ t _ _ _ L a2 (by omega)] at h ⊢
          any_goals omega
          obtain ⟨r, g1, g2⟩ := t161_sound L n f e false false _ a2 (by omega) (fun h => by cases h) h
          refine ⟨r, g1, ?_⟩
          have g2 : t161 n t e 0 _ = _ := g2
          rw [g2]; simp
        by_cases h107 : bget t i = 107
        · rw [ite_eq_left (bt h107)] at h ⊢
          rw [ite_eq_left h107]
          have n14 : bget t e = 14 := by
            apply Classical.byContradiction; intro n14
            rw [ite_eq_right (bn n14)] at h; simp [bnew] at h
          have hel := pos_lt (by rw [n14]; exact w14)
          rcases tok0 L hel with ⟨n0, -⟩ | ⟨n0, b1, b2, b3, b4⟩
          · rw [ite_eq_left (bt n14), n0] at h; simp [bnew] at h
          generalize hA : t0 t e = A at *
          rw [ite_eq_left (bt n14), ite_eq_right (bn n0)] at h ⊢
          rw [b3, Option.bind_some]; dsimp only
          -- the position after the `where`
          have hB : ∃ B : UInt64, (if (bget t A == 106) = true then A + 1 else A) = B ∧ B.toNat ≤ t.length ∧ e.toNat < B.toNat ∧
              (if (t.drop A.toNat).head? = some 106 then (t.drop A.toNat).tail else t.drop A.toNat) = t.drop B.toNat := by
            by_cases w : bget t A = 106
            · have hAl := pos_lt (by rw [w]; decide)
              have A1 : (A + 1).toNat = A.toNat + 1 := add1 (by omega)
              exact ⟨A + 1, by rw [ite_eq_left (bt w)], by omega, by omega, by
                rw [ite_eq_left ((headDrop (by decide)).2 w), List.tail_drop, A1]⟩
            · exact ⟨A, by rw [ite_eq_right (bn w)], by omega, by omega, by rw [ite_eq_right (fun q => w ((headDrop (by decide)).1 q))]⟩
          obtain ⟨B, hB1, hB2, hB3, hB4⟩ := hB
          rw [hB1] at h ⊢
          rw [hB4, t6_eq _ t _ _ _ L b2 (by omega) (by omega)] at *
          obtain ⟨j, w, c1, c2, c3, c4⟩ := t163_eq L 16777216 ((t.drop e.toNat).length + 1) B
            (bpush (bpush o 107 ++ slice t e.toNat A.toNat) 106) hB2 (by omega) (by simp; omega)
          rw [c1] at h ⊢; rw [c4]; dsimp only at h ⊢
          by_cases j14 : bget t j = 14
          · rw [j14] at h; simp [bnew] at h
          rw [ite_eq_right (bn j14)] at h ⊢
          rw [ite_eq_left ⟨by rw [b4, n14], fun q => j14 ((headDrop w14).1 q)⟩]
          obtain ⟨r, g1, g2⟩ := t161_sound L n f j false false _ c2 (by omega) (fun h => by cases h) h
          have g2 : t161 n t j 0 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        rw [ite_eq_right (bn h107)] at h ⊢
        rw [ite_eq_right h107]
        by_cases hdot : bget t i = 55 ∨ bget t i = 108
        · have hd1 : (if (bget t i == 55) = true then k1 else if (bget t i == 108) = true then 1 else 0) = 1 := by
            rcases hdot with q | q <;> rw [q] <;> rfl
          rw [hd1, ite_eq_left (show ((1 : UInt64) == 1) = true by decide)] at h ⊢
          rw [ite_eq_left hdot]
          obtain ⟨r, g1, g2⟩ := t161_sound L n f e true false _ a2 (by omega) (fun h => by cases h) h
          have g2 : t161 n t e 1 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        have hd1 : (if (bget t i == 55) = true then k1 else if (bget t i == 108) = true then 1 else 0) = 0 := by
          rw [ite_eq_right (bn fun q => hdot (.inl q)), ite_eq_right (bn fun q => hdot (.inr q))]
        rw [hd1, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
        rw [ite_eq_right hdot]
        by_cases h3 : bget t i = 3 ∧ bget t e = 55
        · have hel := pos_lt (by rw [h3.2]; exact w55)
          have e1 : (e + 1).toNat = e.toNat + 1 := add1 (by omega)
          rw [ite_eq_left (bt h3.2), ite_eq_left (bt h3.1), ite_eq_left (show (k1 == 1) = true by decide)] at h ⊢
          rw [ite_eq_left h3, List.tail_drop, ← e1]
          obtain ⟨r, g1, g2⟩ := t161_sound L n f (e + 1) false false _ (by omega) (by omega) (fun h => by cases h) h
          have g2 : t161 n t (e + 1) 0 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        have hd3 : (if (bget t e == 55) = true then (if (bget t i == 3) = true then k1 else 0) else 0) = 0 := by
          by_cases q : bget t e = 55
          · rw [ite_eq_left (bt q), ite_eq_right (bn fun q' => h3 ⟨q', q⟩)]
          · rw [ite_eq_right (bn q)]
        rw [hd3, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
        rw [ite_eq_right h3]
        by_cases hno : bget t e = 55 ∧ (bget t i = 5 ∨ bget t i = 7 ∨ bget t i = 31 ∨ bget t i = 101 ∨ bget t i = 103 ∨ 111 ≤ bget t i)
        · exfalso; revert h; rw [ite_eq_left (bt hno.1)]
          rcases hno.2 with q | q | q | q | q | q
          iterate 5 rw [q]; simp [bnew, k1]
          have q := gt110.2 q
          have n : ∀ k : UInt64, k ≤ 110 → ¬ (bget t i == k) = true := fun k hk e => by rw [beq_iff_eq.1 e] at q; exact absurd q (UInt64.not_lt.2 hk)
          rw [ite_eq_right (n 5 (by decide)), ite_eq_right (n 7 (by decide)), ite_eq_right (n 31 (by decide)), ite_eq_right (n 101 (by decide)), ite_eq_right (n 103 (by decide)), ite_eq_left q]
          simp [bnew]
        have hd4 : (if (bget t e == 55) = true then (if (bget t i == 5) = true then k1 else if (bget t i == 7) = true then 1
            else if (bget t i == 31) = true then 1 else if (bget t i == 101) = true then 1 else if (bget t i == 103) = true then 1 else if 110 < bget t i then 1 else 0) else 0) = 0 := by
          by_cases q : bget t e = 55
          · simp only [q, true_and, not_or] at hno
            simp [hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1, mt gt110.1 hno.2.2.2.2.2]
          · rw [ite_eq_right (bn q)]
        rw [hd4, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)] at h ⊢
        rw [ite_eq_right hno]
        by_cases hb : 111 ≤ bget t i ∧ bget t i ≤ 113
        · rw [ite_eq_left (bt (bB hb))] at h ⊢
          rw [ite_eq_left hb]
          rw [bool_eq hb] at h ⊢
          obtain ⟨r, g1, g2⟩ := t161_sound L n f e false false _ a2 (by omega) (fun h => by cases h) h
          have g2 : t161 n t e 0 _ = _ := g2
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
        rw [ite_eq_right (bB' hb)] at h ⊢
        rw [ite_eq_right hb]
        by_cases h82 : bget t i = 100
        · rw [ite_eq_left (bt h82)] at h ⊢
          rw [ite_eq_left h82]
          rw [t160_eq L ((t.drop e.toNat).length + 1) e a2 (by simp)] at h ⊢
          generalize hv : isWith ((t.drop e.toNat).length + 1) (t.drop e.toNat) = b at h ⊢
          have hb : b = true → ∃ g, t.length - e.toNat < g ∧ isWith g (t.drop e.toNat) = true := fun e' =>
            ⟨_, by simp, hv.trans e'⟩
          have q : (if b then (1 : UInt64) else 0) + (if b then 1 else 0) = (if false then 1 else 0) + (if b then 2 else 0) := by
            cases b <;> decide
          have q2 : (if ((if b then (1 : UInt64) else 0) == 1) = true then (104 : UInt64) else 100) = if b then 104 else 100 := by
            cases b <;> rfl
          rw [q, q2] at h ⊢
          obtain ⟨r, g1, g2⟩ := t161_sound L n f e false b _ a2 (by omega) hb h
          exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
        rw [ite_eq_right (bn h82)] at h ⊢
        rw [ite_eq_right h82]
        by_cases h84 : bget t i = 102
        · have n3 : bget t i ≠ 101 := by rw [h84]; decide
          have n5 : bget t i ≠ 103 := by rw [h84]; decide
          rw [ite_eq_left (bt h84), ite_eq_right (bn n3), ite_eq_right (bn n5)] at h ⊢
          rw [ite_eq_left h84]
          obtain ⟨r, g1, g2⟩ := CP (bpush o 6) (fun l => l) [] (by simp) h
          refine ⟨_, by rw [g1]; rfl, ?_⟩
          rw [g2, (one 102 (by decide) (by decide)).2 h84]; simp [bpush]
        rw [ite_eq_right (bn h84)] at h ⊢
        rw [ite_eq_right h84]
        by_cases h83 : bget t i = 101
        · rw [ite_eq_left (bt h83)] at h ⊢
          rw [ite_eq_left (.inl h83)]
          obtain ⟨r, g1, g2⟩ := CP o (fun l => bpush l 7) [7] (fun _ => rfl) h
          exact ⟨_, by rw [g1]; rfl, g2⟩
        rw [ite_eq_right (bn h83)] at h ⊢
        by_cases h85 : bget t i = 103
        · rw [ite_eq_left (bt h85)] at h ⊢
          rw [ite_eq_left (.inr h85)]
          obtain ⟨r, g1, g2⟩ := CP o (fun l => bpush l 7) [7] (fun _ => rfl) h
          exact ⟨_, by rw [g1]; rfl, g2⟩
        rw [ite_eq_right (bn h85)] at h ⊢
        rw [ite_eq_right (by simp [h83, h85])]
        obtain ⟨r, g1, g2⟩ := CP o (fun l => l) [] (by simp) h
        exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      rw [ite_eq_right hlt, q_0] at h ⊢
      rw [List.drop_eq_nil_of_le hi']
      cases hcw : (c || w)
      · exact ⟨[], by simp [go, hcw], by simp⟩
      · rw [hcw] at h; simp [bnew] at h

theorem ite_or {α : Type} {c : Prop} [Decidable c] {a b x : α} (h : (if c then a else b) = x) : (c ∧ a = x) ∨ (¬ c ∧ b = x) := by
  by_cases p : c
  · rw [ite_eq_left p] at h; exact .inl ⟨p, h⟩
  · rw [ite_eq_right p] at h; exact .inr ⟨p, h⟩

set_option maxHeartbeats 2000000 in
theorem go_len : ∀ (f : Nat) (ts : List UInt64) (c w : Bool) (o : List UInt64), go f ts c w = some o →
    o.length + (if c then 1 else 0) ≤ 10 * ts.length
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ts, c, w, o, h => by
    unfold go at h; dsimp only at h
    by_cases e : ts = []
    · rw [ite_eq_left e] at h
      split at h
      · cases h
      · rename_i cw; cases h
        have : c = false := by cases c <;> simp_all
        subst this; simp
    rw [ite_eq_right e] at h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have ha : 1 ≤ a.length := splitTok_len hs
    have hl : ts.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    dsimp only at h
    by_cases h14 : a.head? = some 14
    · rw [ite_eq_left h14] at h
      -- a name has at least two words
      have h2 : 2 ≤ a.length := by
        cases ts with
        | nil => simp [splitTok] at hs
        | cons k l =>
          have : k = 14 := by simpa [h14] using (splitTok_head hs).symm
          subst this
          simp only [splitTok, show ¬ ((14 : UInt64) = 5) by decide, ite_false, ite_true, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hs
          obtain ⟨m, r', b1, b2, -⟩ := hs
          cases m with
          | nil => exact absurd rfl (identTok_ne b1)
          | cons _ _ => rw [← b2]; simp
      have tl : (if c then a.tail else a).length + (if c then 1 else 0) ≤ a.length := by cases c <;> simp; omega
      split at h
      · rename_i h55
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len f _ _ _ _ h1
        cases r with
        | nil => simp at h55
        | cons k r => simp at this hl ⊢; omega
      · obtain ⟨r', h0, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len f _ _ _ _ h1
        have hr : r'.length ≤ r.length := by
          split at h0
          · obtain ⟨⟨b, r2⟩, h2, rfl⟩ := Option.map_eq_some_iff.1 h0
            have := congrArg List.length (splitTok_app h2); rw [List.length_append] at this; simp only; omega
          · cases h0; exact Nat.le_refl _
        simp only [List.length_append]; simp at this; omega
    rw [ite_eq_right h14] at h
    by_cases cw : (c || w) = true
    · rw [ite_eq_left cw] at h; cases h
    rw [ite_eq_right cw] at h
    have hc : c = false := by
      cases c with
      | false => rfl
      | true => exact absurd rfl cw
    simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero]
    by_cases h107 : a = [107]
    · rw [ite_eq_left h107] at h
      obtain ⟨⟨n, r1⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      have t1 : (if r1.head? = some 106 then r1.tail else r1).length ≤ r1.length := by split <;> simp
      generalize (if r1.head? = some 106 then r1.tail else r1) = q at h t1
      have b := bars_len (r.length + 1) q
      generalize bars (r.length + 1) q = v at h b
      by_cases hv : n.head? = some 14 ∧ v.2.head? ≠ some 14
      · rw [ite_eq_left hv] at h
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := go_len f _ _ _ _ h1
        have n1 := splitTok_len h2
        have := congrArg List.length (splitTok_app h2); rw [List.length_append] at this
        simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
      · rw [ite_eq_right hv] at h; cases h
    rw [ite_eq_right h107] at h
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, ite_true] at *; omega
    rcases ite_or h with ⟨h3, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1
      have : r.tail.length + 1 = r.length := by
        cases r with
        | nil => cases h3.2
        | cons _ _ => simp
      simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · cases h
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; have := bool_len (a.headD 0)
      simp only [List.length_append, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    rcases ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil, Bool.false_eq_true, ite_false] at *; omega
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, Bool.false_eq_true, ite_false] at *; omega

/-- one of the three words occurs: `t333` -/
theorem t333_eq {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64), i.toNat ≤ t.length → t.length - i.toNat < n → t.length - i.toNat < f →
    (t333 n t i == 1) = hasBool f (t.drop i.toNat)
  | 0, _, _, _, h, _ => by omega
  | n + 1, f, i, hi, hn, hf => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      simp only [t333, ite_eq_left hlt, hasBool]
      rcases tok0 L hl with ⟨n0, b⟩ | ⟨n0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt n0), b]; rfl
      · rw [ite_eq_right (bn n0), a3]
        have hd0 : (slice t i.toNat (t0 t i).toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, a4]; rfl
        dsimp only; rw [hd0]
        by_cases hb : 111 ≤ bget t i ∧ bget t i ≤ 113
        · rw [ite_eq_left (bt (bB hb))]; simp [hb.1, hb.2]
        · rw [ite_eq_right (bB' hb), t333_eq L n f _ a2 (by omega) (by omega)]
          have : (decide (111 ≤ bget t i) && decide (bget t i ≤ 113)) = false := by simpa using hb
          rw [this]; rfl
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      simp only [t333, ite_eq_right hlt, hasBool]
      rw [List.drop_eq_nil_of_le hi']; rfl

theorem t332_eq : t332 = BOOL := by decide

/-- a text that is written after `BOOL` or as it is: `t162`, `t344` -/
theorem pre_ok {o : Buf} {c : Prop} [Decidable c] (hl : o.length < 2 ^ 62) (h : (if ((if bsize o < 16777216 then bsize o else 0) == 0) = true then bnew else
      if bsize (if c then t6 16777216 o 0 (bsize o) t332 else o) < 16777216 then (if c then t6 16777216 o 0 (bsize o) t332 else o) else bnew) ≠ []) :
    (if ((if bsize o < 16777216 then bsize o else 0) == 0) = true then bnew else
      if bsize (if c then t6 16777216 o 0 (bsize o) t332 else o) < 16777216 then (if c then t6 16777216 o 0 (bsize o) t332 else o) else bnew) =
      (if c then BOOL ++ o else o) ∧ (if c then BOOL ++ o else o).length < 16777216 ∧ o ≠ [] := by
  have n0 : ¬ ((if bsize o < 16777216 then bsize o else 0) == 0) = true := fun e => by rw [ite_eq_left e] at h; exact h rfl
  have L : o.length < 16777216 := by
    by_cases b : bsize o < 16777216
    · rw [UInt64.lt_iff_toNat_lt] at b; simp [bsize] at b; omega
    · rw [ite_eq_right b] at n0; exact absurd rfl n0
  rw [ite_eq_right n0] at h ⊢
  have e : (if c then t6 16777216 o 0 (bsize o) t332 else o) = if c then BOOL ++ o else o := by
    split
    · rw [t6_eq _ o _ _ _ L (by rw [bsize_toNat L]; omega) (by simp) (by rw [bsize_toNat L]; simp; omega), t332_eq, bsize_toNat L]; simp [slice]
    · rfl
  rw [e] at h ⊢
  have b : bsize (if c then BOOL ++ o else o) < 16777216 := by
    apply Classical.byContradiction; intro b; rw [ite_eq_right b] at h; exact h rfl
  rw [ite_eq_left b]
  refine ⟨rfl, ?_, fun e => n0 (by subst e; rfl)⟩
  have : (if c then BOOL ++ o else o).length < 2 ^ 63 := by
    split
    · rw [List.length_append]; have : BOOL.length = 18 := rfl
      omega
    · omega
  rw [UInt64.lt_iff_toNat_lt] at b; simp [bsize] at b; omega

/-- **the stage meets its specification** -/
theorem t162_sound (t : Buf) (L : t.length < 16777216) (h : t162 t ≠ []) : dots t = some (t162 t) ∧ (t162 t).length < 16777216 := by
  unfold t162 at h ⊢; simp only at h ⊢
  have h0 : t161 16777216 t 0 0 bnew ≠ [] := by
    intro e; rw [e] at h; exact h rfl
  obtain ⟨r, g1, g2⟩ := t161_sound L 16777216 (t.length + 1) 0 false false bnew (by simp) (by simp) (fun h => by cases h) h0
  have g2 : t161 16777216 t 0 0 bnew = r := by simpa [bnew] using g2
  have hl := go_len _ _ _ _ _ g1; simp at hl
  rw [g2] at h ⊢
  obtain ⟨a1, a2, -⟩ := pre_ok (by omega) h
  have hb := t333_eq L 16777216 (t.length + 1) 0 (by simp) (by simpa using L) (by simp)
  simp only [UInt64.toNat_zero, List.drop_zero] at g1 hb
  rw [hb] at a1 a2 h ⊢
  rw [a1]
  refine ⟨?_, a2⟩
  unfold dots
  rw [g1, Option.bind_some]
  simp only [ite_eq_left (show _ < 2 ^ 24 from a2)]

end DotSpec
