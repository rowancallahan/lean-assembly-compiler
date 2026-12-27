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
        simp only [one 100 (by decide) (by decide), one 101 (by decide) (by decide), one 102 (by decide) (by decide), one 103 (by decide) (by decide)]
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

theorem go_len : ∀ (f : Nat) (ts : List UInt64) (c w : Bool) (o : List UInt64), go f ts c w = some o → o.length ≤ 2 * ts.length
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ts, c, w, o, h => by
    simp only [go] at h
    split at h
    · split at h <;> cases h; simp
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have ha : 1 ≤ a.length := splitTok_len hs
    have hl : ts.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    dsimp only at h
    have tl : (if c then a.tail else a).length ≤ a.length := by split <;> simp
    split at h
    · split at h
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
        simp only [List.length_append]; omega
    split at h
    · cases h
    split at h
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    split at h
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    split at h
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := go_len f _ _ _ _ h1; simp only [List.length_append]; omega

/-! ### the pattern `⟨ a , b ⟩` -/
theorem t17_conv {t : Buf} (L : t.length < 16777216) : ∀ (n : Nat) (a e b : UInt64), e.toNat - a.toNat < n → a.toNat ≤ e.toNat → e.toNat ≤ t.length →
    slice t b.toNat (b.toNat + (e.toNat - a.toNat)) = slice t a.toNat e.toNat → t17 n t a e b = 1
  | 0, _, _, _, h, _, _, _ => by omega
  | n + 1, a, e, b, h, h1, h2, h3 => by
    simp only [t17]
    by_cases hl : a.toNat < e.toNat
    · have ln := congrArg List.length h3
      rw [slice_len h1 h2] at ln
      have hb : b.toNat + (e.toNat - a.toNat) ≤ t.length := by unfold slice at ln; simp at ln; omega
      have s1 := slice_cons hl h2
      have s2 : slice t b.toNat (b.toNat + (e.toNat - a.toNat)) = t.getD b.toNat 0 :: slice t (b.toNat + 1) (b.toNat + (e.toNat - a.toNat)) := slice_cons (by omega) hb
      rw [s1, s2] at h3; injection h3 with h3 h4
      have a1 : (a + 1).toNat = a.toNat + 1 := add1 (by omega)
      have b1 : (b + 1).toNat = b.toNat + 1 := add1 (by omega)
      rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 hl), ite_eq_left ((lt_bsize L).2 (by omega)), ite_eq_left (by rw [BufL.bget_eq_getD, BufL.bget_eq_getD, h3]; simp)]
      exact t17_conv L n (a + 1) e (b + 1) (by omega) (by omega) h2 (by rw [a1, b1, show b.toNat + 1 + (e.toNat - (a.toNat + 1)) = b.toNat + (e.toNat - a.toNat) by omega]; exact h4)
    · rw [ite_eq_right (fun h => hl (UInt64.lt_iff_toNat_lt.1 h))]

/-- the tokens `xs`, a `,` after each, from `s` to `i` -/
def Ch (t : Buf) (i : UInt64) : UInt64 → List (List UInt64) → Prop
  | s, [] => s = i
  | s, x :: xs => s.toNat < (t0 t s).toNat ∧ (t0 t s).toNat < i.toNat ∧ i.toNat ≤ t.length ∧ slice t s.toNat (t0 t s).toNat = x ∧ Ch t i (t0 t s + 1) xs
theorem Ch.le {t : Buf} {i : UInt64} (hi : i.toNat < 16777216) : ∀ {xs : List (List UInt64)} {s : UInt64}, Ch t i s xs → s.toNat ≤ i.toNat
  | [], _, h => by rw [show _ = _ from h]; exact Nat.le_refl _
  | _ :: _, _, h => by have := h.1; have := h.2.1; omega
theorem Ch.snoc {t : Buf} (L : t.length < 16777216) {i : UInt64} (h1 : i.toNat < (t0 t i).toNat) (h2 : (t0 t i).toNat < t.length) : ∀ {xs : List (List UInt64)} {s : UInt64}, Ch t i s xs →
    Ch t (t0 t i + 1) s (xs ++ [slice t i.toNat (t0 t i).toNat])
  | [], s, h => by
    have : s = i := h; subst this
    have : (t0 t s + 1).toNat = (t0 t s).toNat + 1 := add1 (by omega)
    exact ⟨h1, by omega, by omega, rfl, rfl⟩
  | x :: xs, s, h => by
    have : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
    obtain ⟨g1, g2, g3, g4, g5⟩ := h
    exact ⟨g1, by omega, by omega, g4, Ch.snoc L h1 h2 g5⟩
theorem t274_ok {t : Buf} (L : t.length < 16777216) {i : UInt64} (h1 : i.toNat < (t0 t i).toNat) (h2 : (t0 t i).toNat ≤ t.length) (hw : slice t i.toNat (t0 t i).toNat ≠ WILD) :
    ∀ (n : Nat) (xs : List (List UInt64)) (s : UInt64), i.toNat - s.toNat < n → Ch t i s xs → t274 n t s i = 0 → slice t i.toNat (t0 t i).toNat ∉ xs
  | 0, _, _, h, _, _ => by omega
  | n + 1, [], _, _, _, _ => by simp
  | n + 1, x :: xs, s, hn, hc, h => by
    obtain ⟨g1, g2, g3, g4, g5⟩ := hc
    have e1 : (t0 t s + 1).toNat = (t0 t s).toNat + 1 := add1 (by omega)
    simp only [t274] at h
    rw [ite_eq_left (UInt64.lt_iff_toNat_lt.2 (by omega))] at h
    have t4z : t4 t i (t0 t i) = 0 := by rw [t4_eq t i _ L h1 h2, ite_eq_right hw]
    split at h
    · rw [t4z] at h; exact absurd h (by decide)
    · rename_i hne
      intro hm; rcases List.mem_cons.1 hm with e | hm
      · refine hne (bt (t17_conv L 16777216 s (t0 t s) i (by omega) (by omega) (by omega) ?_))
        have l1 := slice_len (t := t) (Nat.le_of_lt h1) h2
        have l2 := slice_len (t := t) (Nat.le_of_lt g1) (by omega)
        rw [e, ← g4, l2] at l1
        rw [show i.toNat + ((t0 t s).toNat - s.toNat) = (t0 t i).toNat by omega, e, g4]
      · exact t274_ok L h1 h2 hw n xs (t0 t s + 1) (by omega) g5 h hm

theorem pk7 (o : Buf) : t260 7 19281113214360585 o = o ++ [9, 14, 1, 64, 1, 36, 1] := by simp [t260, bpush]; decide
theorem pk4 (o : Buf) : t260 4 1744848897 o = o ++ [1, 36, 0, 13] := by simp [t260, bpush]; decide
theorem pk6 (o : Buf) : t260 6 1266714704878610 o = o ++ [18, 14, 1, 64, 1, 36] := by simp [t260, bpush]; decide
theorem w15 : (15 : UInt64) ≠ 0 := by decide
theorem nz {q : UInt64} : ¬ ((0 : UInt64) == (if (q == 15) = true then q else 19)) = true := by
  simp only [beq_iff_eq]; split
  · rename_i h; rw [h]; decide
  · decide

theorem t275_ok {t : Buf} (L : t.length < 16777216) {s : UInt64} : ∀ (n f : Nat) (i k : UInt64) (o : Buf) (xs : List (List UInt64)), t.length - i.toNat < f →
    k.toNat < 20 → i.toNat ≤ t.length → Ch t i s xs → (t275 n t s i k o).1 ≠ 0 →
    ∃ w, pat f k.toNat xs (t.drop i.toNat) = some (w, t.drop (t275 n t s i k o).1.toNat) ∧ (t275 n t s i k o).2 = o ++ w ∧ i.toNat < (t275 n t s i k o).1.toNat ∧
      (t275 n t s i k o).1.toNat ≤ t.length
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [t275] at h
  | _ + 1, 0, _, _, _, _, h, _, _, _, _ => by omega
  | n + 1, f + 1, i, k, o, xs, h1, hk, hi, hc, h => by
    simp only [t275] at h ⊢
    by_cases hz : ((if (bget t i == 14) = true then if (t0 t i == 0) = true then (0 : UInt64) else if k < 10 then if (t274 16777216 t s i == 0) = true then
        (if (bget t (t0 t i) == 15) = true then bget t (t0 t i) else if (bget t (t0 t i) == 103) = true then bget t (t0 t i + 1) else 0) else 0 else 0 else 0) ==
        (if (bget t (t0 t i) == 15) = true then bget t (t0 t i) else 19)) = true
    · rw [ite_eq_left hz] at h
      rw [ite_eq_left hz]
      have h14 : bget t i = 14 := by
        apply Classical.byContradiction; intro hn; rw [ite_eq_right (bn hn)] at hz; exact nz hz
      have hl := pos_lt (by rw [h14]; exact w14)
      rw [ite_eq_left (bt h14)] at hz
      have h0 : t0 t i ≠ 0 := by
        intro hn; rw [ite_eq_left (bt hn)] at hz; exact nz hz
      rw [ite_eq_right (bn h0)] at hz
      have k9 : k < 10 := by
        apply Classical.byContradiction; intro hn; rw [ite_eq_right hn] at hz; exact nz hz
      rw [ite_eq_left k9] at hz
      have hd : t274 16777216 t s i = 0 := by
        apply Classical.byContradiction; intro hn; rw [ite_eq_right (bn hn)] at hz; exact nz hz
      rw [ite_eq_left (bt hd)] at hz
      rcases tok0 L hl with ⟨h0', -⟩ | ⟨-, a1, a2, a3, a4⟩
      · exact absurd h0' h0
      have hnd : ¬ ((slice t i.toNat (t0 t i).toNat).head? ≠ some 14 ∨ 9 < k.toNat ∨ (slice t i.toNat (t0 t i).toNat ≠ WILD ∧ slice t i.toNat (t0 t i).toNat ∈ xs)) := by
        have := UInt64.lt_iff_toNat_lt.1 k9; simp only [UInt64.reduceToNat] at this
        rw [a4, h14]
        rintro (h | h | ⟨h, h'⟩)
        · exact h rfl
        · omega
        · exact t274_ok L a1 a2 h 16777216 xs s (by omega) hc hd h'
      simp only [pat, a3, Option.bind_some, hnd, ite_false]
      have k1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
      have kk : UInt64.ofNat k.toNat = k := by simp
      by_cases h15 : bget t (t0 t i) = 15
      · have jl := pos_lt (by rw [h15]; exact w15)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have dj : t.drop (t0 t i).toNat = 15 :: t.drop (t0 t i + 1).toNat := by rw [drop_cons' jl, ← BufL.bget_eq_getD, h15, j1]
        rw [ite_eq_left (bt h15)] at h ⊢
        obtain ⟨w, g1, g2, g3, g4⟩ := t275_ok L n f (t0 t i + 1) (k + 1) _ (xs ++ [slice t i.toNat (t0 t i).toNat]) (by omega) (by omega) (by omega) (hc.snoc L a1 jl) h
        rw [k1] at g1
        simp only [dj, g1, Option.map_some]
        refine ⟨_, rfl, ?_, by omega, g4⟩
        rw [g2, pk7, t6_eq _ t _ _ _ L a2 (by omega) (by omega)]
        simp [plet, PV, bpush, kk]
      · simp only [beq_iff_eq, h15, ite_false] at hz
        have h85 : bget t (t0 t i) = 103 := by
          apply Classical.byContradiction; intro hn; rw [ite_eq_right hn] at hz; exact absurd hz (by decide)
        rw [ite_eq_left h85] at hz
        have jl := pos_lt (by rw [h85]; decide)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have jl2 := pos_lt (by rw [hz]; decide)
        have j2 : (t0 t i + 2).toNat = (t0 t i).toNat + 2 := addU (by omega) (by decide)
        have dj : t.drop (t0 t i).toNat = 103 :: 19 :: t.drop (t0 t i + 2).toNat := by
          rw [drop_cons' jl, ← BufL.bget_eq_getD, h85, ← j1, drop_cons' jl2, ← BufL.bget_eq_getD, hz, j1, j2]
        rw [ite_eq_right (bn h15)] at h ⊢
        simp only [dj]
        refine ⟨_, rfl, ?_, by simp only [j2]; omega, by simp only [j2]; omega⟩
        rw [pk7, pk4, t6_eq _ t _ _ _ L a2 (by omega) (by omega)]
        simp [plet, PV, bpush, kk]
    · rw [ite_eq_right hz] at h; exact absurd rfl h

/-- the seven high bytes of a number are 0 -/
theorem hi0 {a b c d e f g : UInt64} : a ||| b ||| c ||| d ||| e ||| f ||| g = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 := by
  simp only [UInt64.or_eq_zero_iff, and_assoc]
theorem t163_sound {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i : UInt64) (o : Buf), i.toNat ≤ t.length → t.length - i.toNat < f →
    t163 n t i o ≠ [] → ∃ r, dig f (t.drop i.toNat) = some r ∧ t163 n t i o = o ++ r
  | 0, _, _, _, _, _, h => by simp [t163, bnew] at h
  | _ + 1, 0, _, _, _, h, _ => by omega
  | n + 1, f + 1, i, o, hi, h1, h => by
    have nb : ¬ (bnew ≠ []) := by simp [bnew]
    simp only [t163] at h ⊢
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      rw [ite_eq_left hlt] at h ⊢
      have hne : t.drop i.toNat ≠ [] := by intro e; have := congrArg List.length e; simp at this; omega
      rcases tok0 L hl with ⟨h0, a⟩ | ⟨h0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (bt h0)] at h; exact absurd h nb
      rw [ite_eq_right (bn h0)] at h ⊢
      simp only [dig, hne, ite_false, a3, Option.bind_some, headDrop (show (5 : UInt64) ≠ 0 by decide)]
      by_cases h5 : bget t i = 55 ∧ bget t (t0 t i) = 5
      · obtain ⟨h55, h5⟩ := h5
        have e1 : t0 t i = i + 1 := by simp [t0, h55]
        have i1 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
        have one : slice t i.toNat (t0 t i).toNat = [55] := by
          rw [drop_cons' hl, ← BufL.bget_eq_getD, h55] at a3
          simp only [splitTok, show ¬ ((55 : UInt64) = 5) by decide, show ¬ ((55 : UInt64) = 14) by decide, ite_false, Option.some.injEq, Prod.mk.injEq] at a3
          exact a3.1.symm
        have gd : ∀ k : UInt64, k.toNat < 20 → bget t (t0 t i + k) = (t.drop (t0 t i).toNat).getD k.toNat 0 := fun k hk => by
          rw [BufL.bget_eq_getD, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
        have c5 : (if (bget t i == 55) = true then bget t (t0 t i) else 0) = 5 := by simp [h55, h5]
        rw [ite_eq_left (bt c5)] at h ⊢
        rw [ite_eq_left ⟨one, h5⟩]
        simp only [gd 1 (by decide), gd 2 (by decide), gd 3 (by decide), gd 4 (by decide), gd 5 (by decide), gd 6 (by decide), gd 7 (by decide), gd 8 (by decide)] at h ⊢
        have ln := t.length_drop (i := (t0 t i).toNat)
        have dd : (t.drop (t0 t i).toNat).drop 9 = t.drop ((t0 t i).toNat + 9) := by rw [List.drop_drop]
        rw [dd]
        generalize hr : t.drop (t0 t i).toNat = r at *
        by_cases big : 9 ≤ r.length
        · have z : ¬ (t0 t (t0 t i) == 0) = true := by
            have T : ∀ e, bget t e = 5 → t0 t e = if e + 8 < bsize t then e + 9 else 0 := fun e h => by simp [t0, h]
            rw [T _ h5, ite_eq_left]
            · simp only [beq_iff_eq]; intro hh; have := congrArg UInt64.toNat hh; rw [UInt64.toNat_add] at this; simp at this; omega
            · refine (lt_bsize L).2 ?_; rw [UInt64.toNat_add]; simp; omega
          simp only [z, Bool.false_eq_true, ite_false] at h ⊢
          obtain ⟨x0, b, x2, x3, x4, x5, x6, x7, x8, r', rfl⟩ : ∃ x0 b x2 x3 x4 x5 x6 x7 x8 r', r = x0 :: b :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r' := by
            match r, big with
            | x0 :: b :: x2 :: x3 :: x4 :: x5 :: x6 :: x7 :: x8 :: r', _ => exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
          simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero,
            List.cons.injEq, and_true] at h ⊢
          have B : (if (b == 0) = true then (1 : UInt64) else if b < 10 then x2 ||| x3 ||| x4 ||| x5 ||| x6 ||| x7 ||| x8 else 1) = 0 ↔
              1 ≤ b ∧ b ≤ 9 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0 := by
            have p : (b = 0) ↔ ¬ 1 ≤ b := by rw [UInt64.le_iff_toNat_le, ← UInt64.toNat_inj]; simp only [UInt64.reduceToNat]; omega
            have q : b < 10 ↔ b ≤ 9 := by rw [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]; simp only [UInt64.reduceToNat]; omega
            by_cases b0 : b = 0
            · have := p.1 b0; simp [b0]
            · have p1 : 1 ≤ b := Classical.byContradiction fun h => b0 (p.2 h)
              simp only [beq_iff_eq, b0, ite_false, p1, true_and, ← q]
              by_cases b9 : b < 10
              · simp only [b9, ite_true, true_and, hi0]
              · simp [b9]
          by_cases hb : 1 ≤ b ∧ b ≤ 9 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0 ∧ x6 = 0 ∧ x7 = 0 ∧ x8 = 0
          · rw [ite_eq_left (bt (B.2 hb))] at h ⊢
            rw [ite_eq_left hb]
            have e9 : (t0 t i + 9).toNat = (t0 t i).toNat + 9 := by rw [UInt64.toNat_add]; simp; simp at ln; omega
            obtain ⟨r2, g1, g2⟩ := t163_sound L n f (t0 t i + 9) _ (by rw [e9]; simp at ln; omega) (by rw [e9]; omega) h
            rw [e9] at g1
            exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
          · rw [ite_eq_right (fun e => hb (B.1 (by simpa using e)))] at h; exact absurd h nb
        · -- a number has nine words
          have z : t0 t (t0 t i) = 0 := by
            have T : ∀ e, bget t e = 5 → t0 t e = if e + 8 < bsize t then e + 9 else 0 := fun e h => by simp [t0, h]
            rw [T _ h5, ite_eq_right]
            intro hh; have := (lt_bsize L).1 hh; rw [UInt64.toNat_add] at this; simp at this; omega
          rw [z] at h; exact absurd h (by simp [bnew])
      have c5 : ¬ ((if (bget t i == 55) = true then bget t (t0 t i) else 0) == 5) = true := by
        simp only [beq_iff_eq]; split
        · rename_i h; exact fun e => h5 ⟨h, e⟩
        · decide
      have n55 : ¬ (slice t i.toNat (t0 t i).toNat = [55] ∧ bget t (t0 t i) = 5) := by
        rintro ⟨e, e5⟩; rw [e] at a4; simp at a4; exact h5 ⟨a4.symm, e5⟩
      rw [ite_eq_right c5] at h ⊢
      rw [ite_eq_right n55]
      have gl : ∀ k : UInt64, k.toNat < 4 → bget t (t0 t i + k) = (t.drop (t0 t i).toNat).getD k.toNat 0 := fun k hk => by
        rw [BufL.bget_eq_getD, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have g0 : bget t (t0 t i) = (t.drop (t0 t i).toNat).getD 0 0 := by have := gl 0 (by decide); simpa using this
      have T3 : (t.drop (t0 t i).toNat).take 3 = [13, 55, 14] ↔ bget t (t0 t i) = 13 ∧ bget t (t0 t i + 1) = 55 ∧ bget t (t0 t i + 2) = 14 := by
        rw [g0, gl 1 (by decide), gl 2 (by decide)]
        rcases t.drop (t0 t i).toNat with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩ <;> simp
      by_cases h13 : bget t i = 13 ∧ bget t (t0 t i) = 13 ∧ bget t (t0 t i + 1) = 55 ∧ bget t (t0 t i + 2) = 14
      · obtain ⟨k1, k2, k3, k4⟩ := h13
        have one : slice t i.toNat (t0 t i).toNat = [13] := by
          rw [drop_cons' hl, ← BufL.bget_eq_getD, k1] at a3
          simp only [splitTok, show ¬ ((13 : UInt64) = 5) by decide, show ¬ ((13 : UInt64) = 14) by decide, ite_false, Option.some.injEq, Prod.mk.injEq] at a3
          exact a3.1.symm
        have tk := T3.2 ⟨k2, k3, k4⟩
        have l3 : (t0 t i).toNat + 3 ≤ t.length := by
          have := congrArg List.length tk; rw [List.length_take, List.length_drop] at this; simp at this; omega
        have e3 : (t0 t i + 3).toNat = (t0 t i).toNat + 3 := by rw [UInt64.toNat_add]; simp; omega
        have c13 : ((if (bget t i == 13) = true then if (bget t (t0 t i) == 13) = true then if (bget t (t0 t i + 1) == 55) = true then bget t (t0 t i + 2) else 0 else 0 else 0) == 14) = true := by
          simp [k1, k2, k3, k4]
        rw [ite_eq_left c13] at h ⊢
        rw [ite_eq_left ⟨one, tk⟩, List.drop_drop, ← e3]
        obtain ⟨r, g1, g2⟩ := t163_sound L n f (t0 t i + 3) _ (by omega) (by omega) h
        exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp [bpush]⟩
      have c13 : ¬ ((if (bget t i == 13) = true then if (bget t (t0 t i) == 13) = true then if (bget t (t0 t i + 1) == 55) = true then bget t (t0 t i + 2) else 0 else 0 else 0) == 14) = true := by
        simp only [beq_iff_eq]
        by_cases k1 : bget t i = 13 <;> by_cases k2 : bget t (t0 t i) = 13 <;> by_cases k3 : bget t (t0 t i + 1) = 55 <;> simp only [k1, k2, k3, ite_true, ite_false] <;>
          first | decide | exact fun k4 => h13 ⟨k1, k2, k3, k4⟩
      have n13 : ¬ (slice t i.toNat (t0 t i).toNat = [13] ∧ (t.drop (t0 t i).toNat).take 3 = [13, 55, 14]) := by
        rintro ⟨e, e5⟩; rw [e] at a4; simp at a4; exact h13 ⟨a4.symm, T3.1 e5⟩
      rw [ite_eq_right c13] at h ⊢
      rw [ite_eq_right n13]
      simp only [headDrop (show (102 : UInt64) ≠ 0 by decide)]
      by_cases h8 : bget t i = 18 ∧ bget t (t0 t i) = 102
      · obtain ⟨h18, h84⟩ := h8
        have one : slice t i.toNat (t0 t i).toNat = [18] := by
          rw [drop_cons' hl, ← BufL.bget_eq_getD, h18] at a3
          simp only [splitTok, show ¬ ((18 : UInt64) = 5) by decide, show ¬ ((18 : UInt64) = 14) by decide, ite_false, Option.some.injEq, Prod.mk.injEq] at a3
          exact a3.1.symm
        have jl := pos_lt (show bget t (t0 t i) ≠ 0 by rw [h84]; decide)
        have j1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1 (by omega)
        have c8 : ((if (bget t i == 18) = true then bget t (t0 t i) else 0) == 102) = true := by simp [h18, h84]
        rw [ite_eq_left c8] at h ⊢
        rw [ite_eq_left ⟨one, h84⟩, List.tail_drop, ← j1]
        have T := t275_ok L (s := t0 t i + 1) 16777216 ((t.drop (t0 t i).toNat).length + 1) (t0 t i + 1) 1 (bpush (bpush (t260 6 1266714704878610 o) 0) 19) [] (by rw [List.length_drop]; omega) (by decide)
          (by omega) rfl
        generalize t275 16777216 t (t0 t i + 1) (t0 t i + 1) 1 (bpush (bpush (t260 6 1266714704878610 o) 0) 19) = v at T h ⊢
        obtain ⟨p, o1⟩ := v
        simp only at T h ⊢
        by_cases z : p = 0
        · rw [ite_eq_left (bt z)] at h; exact absurd h nb
        rw [ite_eq_right (bn z)] at h ⊢
        obtain ⟨w, g1, g2, g3, g4⟩ := T z
        simp only [UInt64.reduceToNat] at g1
        rw [g1, Option.bind_some]
        rw [g2, pk6] at h ⊢
        obtain ⟨r, g5, g6⟩ := t163_sound L n f _ _ g4 (by omega) h
        exact ⟨_, by rw [g5]; rfl, by rw [g6]; simp [bpush, PV]⟩
      have c8 : ¬ ((if (bget t i == 18) = true then bget t (t0 t i) else 0) == 102) = true := by
        simp only [beq_iff_eq]; split
        · rename_i h; exact fun e => h8 ⟨h, e⟩
        · decide
      have n8 : ¬ (slice t i.toNat (t0 t i).toNat = [18] ∧ bget t (t0 t i) = 102) := by
        rintro ⟨e, e5⟩; rw [e] at a4; simp at a4; exact h8 ⟨a4.symm, e5⟩
      rw [ite_eq_right c8, t6_eq _ t _ _ _ L a2 (by omega) (by omega)] at h ⊢
      rw [ite_eq_right n8]
      obtain ⟨r, g1, g2⟩ := t163_sound L n f (t0 t i) _ a2 (by omega) h
      exact ⟨_, by rw [g1]; rfl, by rw [g2]; simp⟩
    · have hi' : t.length ≤ i.toNat := by have := (not_congr (lt_bsize L)).1 hlt; omega
      rw [ite_eq_right hlt] at h ⊢
      rw [List.drop_eq_nil_of_le hi']
      exact ⟨[], by simp [dig], by simp⟩

theorem pat_len : ∀ (f k : Nat) (xs : List (List UInt64)) (ts w r : List UInt64), pat f k xs ts = some (w, r) → w.length + 8 * r.length ≤ 8 * ts.length
  | 0, _, _, _, _, _, h => by simp [pat] at h
  | f + 1, k, xs, ts, w, r, h => by
    simp only [pat] at h
    obtain ⟨⟨x, r0⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hl : ts.length = x.length + r0.length := by rw [splitTok_app hs, List.length_append]
    have hx := splitTok_len hs
    dsimp only at h; split at h
    · cases h
    split at h
    · obtain ⟨⟨w', r2⟩, h1, h⟩ := Option.map_eq_some_iff.1 h
      have := pat_len f _ _ _ _ _ h1
      cases h; simp [plet, PV] at hl hx ⊢; omega
    · cases h; simp [plet, PV] at hl hx ⊢; omega
    · cases h
theorem dig_len : ∀ (f : Nat) (ts o : List UInt64), dig f ts = some o → o.length ≤ 8 * ts.length
  | 0, _, _, h => by simp [dig] at h
  | f + 1, ts, o, h => by
    simp only [dig] at h
    split at h
    · cases h; simp
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have hl : ts.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    dsimp only at h
    split at h
    · rename_i hc
      split at h
      · rename_i hb
        obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        have := dig_len f _ _ h1
        have h7 := congrArg List.length hb.2.2
        rw [hc.1] at hl; simp at this h7 hl ⊢; omega
      · cases h
    split at h
    · rename_i hc
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := dig_len f _ _ h1
      have h3 := congrArg List.length hc.2
      rw [hc.1] at hl; simp at this h3 hl ⊢; omega
    split at h
    · rename_i hc
      obtain ⟨⟨w, r1⟩, h0, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      dsimp only at h1
      have := dig_len f _ _ h1
      have p := pat_len _ _ _ _ _ _ h0
      have : 1 ≤ r.length := by cases r <;> simp at hc ⊢
      rw [hc.1] at hl; simp [PV] at this hl p ⊢; omega
    · obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have := dig_len f _ _ h1; rw [List.length_append]; omega

/-- **the stage meets its specification** -/
theorem t162_sound (t : Buf) (L : t.length < 16777216) (h : t162 t ≠ []) : dots t = some (t162 t) ∧ (t162 t).length < 16777216 := by
  unfold t162 at h ⊢; simp only at h ⊢
  have hd : t163 16777216 t 0 bnew ≠ [] := by
    intro e; rw [e] at h; exact h (by decide)
  obtain ⟨t', d1, d2⟩ := t163_sound L 16777216 (t.length + 1) 0 bnew (by simp) (by simp) hd
  have d2 : t163 16777216 t 0 bnew = t' := by simpa [bnew] using d2
  simp only [UInt64.toNat_zero, List.drop_zero] at d1
  rw [d2] at h ⊢
  have hs' : bsize t' < 16777216 := by
    apply Classical.byContradiction; intro hs'; rw [ite_eq_right hs'] at h; exact h rfl
  have L' : t'.length < 16777216 := by
    have := dig_len _ _ _ d1
    rw [UInt64.lt_iff_toNat_lt] at hs'; simp [bsize] at hs'; omega
  rw [ite_eq_left hs'] at h ⊢
  by_cases hs : bsize (t161 16777216 t' 0 0 bnew) < 16777216
  · rw [ite_eq_left hs] at h ⊢
    obtain ⟨r, g1, g2⟩ := t161_sound L' 16777216 (t'.length + 1) 0 false false bnew (by simp) (by simp) (fun h => by cases h) h
    have g2 : t161 16777216 t' 0 0 bnew = r := by simpa [bnew] using g2
    have hl : (t161 16777216 t' 0 0 bnew).length < 16777216 := by
      have := go_len _ _ _ _ _ g1; rw [← g2] at this; simp at this
      rw [UInt64.lt_iff_toNat_lt] at hs; simp [bsize] at hs; omega
    refine ⟨?_, hl⟩
    rw [g2] at hl ⊢
    unfold dots; simp only [UInt64.toNat_zero, List.drop_zero] at g1
    rw [d1, Option.bind_some, g1, Option.bind_some, ite_eq_left (by simpa using hl)]
  · rw [ite_eq_right hs] at h; exact absurd rfl h

end DotSpec
