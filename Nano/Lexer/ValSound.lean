/- Nano/Lexer/ValSound: the stage of the comparisons that are values, `C.t344` (Nano/Lexer/Dsg.lean), meets its specification `ValSpec.vals` (Nano/Lexer/ValSpec.lean): `t344_sound`. -/
import Nano.Lexer.CmpSound
import Nano.Lexer.DotSound
import Nano.Lexer.ValTok
namespace ValSpec
open C DsSpec
open DotSpec (gt110)

/-! ### one word -/
/-- a statement on a word follows from the words below 256, if a larger word is like 255 -/
theorem word {P : UInt64 → Prop} (h : ∀ n : Fin 256, P (UInt64.ofNat n.val)) (hb : ∀ k : UInt64, 256 ≤ k.toNat → P k) (k : UInt64) : P k := by
  by_cases a : k.toNat < 256
  · have := h ⟨k.toNat, a⟩; simpa using this
  · exact hb k (by omega)
theorem big {k : UInt64} (h : 256 ≤ k.toNat) (n : UInt64) (hn : n.toNat < 256) : (k == n) = false ∧ n < k ∧ ¬ k < n ∧ ¬ k ≤ n ∧ k ≠ n := by
  refine ⟨by simpa using (fun e => by subst e; omega), UInt64.lt_iff_toNat_lt.2 (by omega), fun a => ?_, fun a => ?_, fun e => by subst e; omega⟩
  · have := UInt64.lt_iff_toNat_lt.1 a; omega
  · have := UInt64.le_iff_toNat_le.1 a; omega
macro "bigs" h:ident : tactic => `(tactic| simp [big $h 1 (by decide), big $h 7 (by decide), big $h 13 (by decide), big $h 15 (by decide), big $h 17 (by decide), big $h 18 (by decide), big $h 19 (by decide),
  big $h 20 (by decide), big $h 23 (by decide), big $h 32 (by decide), big $h 33 (by decide), big $h 34 (by decide), big $h 35 (by decide), big $h 38 (by decide), big $h 47 (by decide), big $h 48 (by decide),
  big $h 59 (by decide), big $h 60 (by decide), big $h 62 (by decide), big $h 63 (by decide), big $h 64 (by decide), big $h 65 (by decide), big $h 66 (by decide), big $h 67 (by decide), big $h 76 (by decide), big $h 77 (by decide),
  big $h 82 (by decide), big $h 83 (by decide), big $h 84 (by decide), big $h 101 (by decide), big $h 103 (by decide), big $h 105 (by decide), big $h 107 (by decide), big $h 14 (by decide)])

set_option maxRecDepth 20000 in
theorem t335_eq (k : UInt64) : t335 k = PropSpec.old k := by
  refine word (P := fun k => t335 k = PropSpec.old k) (by decide) (fun k h => ?_) k
  unfold t335 PropSpec.old; bigs h
set_option maxRecDepth 20000 in
theorem t336_eq (k : UInt64) : (t336 (t335 k)).toNat = lvl k ∧ lvl k ≤ 4 := by
  refine word (P := fun k => (t336 (t335 k)).toNat = lvl k ∧ lvl k ≤ 4) (by decide) (fun k h => ?_) k
  have : t335 k = k := by unfold t335; bigs h
  have o : PropSpec.old k = k := by rw [← t335_eq, this]
  rw [this]; unfold lvl; rw [o]; unfold t336 t25 isCmp; bigs h
set_option maxRecDepth 20000 in
theorem t337_eq (k : UInt64) : t337 k = if isBool k then 1 else 0 := by
  refine word (P := fun k => t337 k = if isBool k then 1 else 0) (by decide) (fun k h => ?_) k
  unfold t337 isBool; bigs h
set_option maxRecDepth 20000 in
theorem t339_eq (k : UInt64) : (t339 k == 1) = (k == 14 || (39 ≤ k && k ≤ 47)) := by
  refine word (P := fun k => (t339 k == 1) = (k == 14 || (39 ≤ k && k ≤ 47))) (by decide) (fun k h => ?_) k
  unfold t339; bigs h
/-- `t338` on a word that starts no name -/
def q338 (k : UInt64) : UInt64 := if k < 20 then (if k == 1 then 1 else if k == 7 then 1 else if k == 13 then 1 else if k == 15 then 1 else if 17 < k then 1 else 0)
  else if k < 35 then (if 32 < k then 1 else 0)
  else if k == 101 then 1 else if k == 103 then 1 else if k == 105 then 1 else if k == 107 then 1 else 0
set_option maxRecDepth 20000 in
theorem q338_eq (k : UInt64) : (q338 k == 1) = [1, 7, 13, 15, 18, 19, 33, 34, 101, 103, 105, 107].contains k := by
  refine word (P := fun k => (q338 k == 1) = [1, 7, 13, 15, 18, 19, 33, 34, 101, 103, 105, 107].contains k) (by decide) (fun k h => ?_) k
  unfold q338; bigs h

/-- the token `[i, e)` ends a value -/
theorem t338_eq (t : Buf) (i e : UInt64) (ht : t.length < 16777216) (h1 : i.toNat < e.toNat) (h2 : e.toNat ≤ t.length) :
    (t338 t i e == 1) = stops (slice t i.toNat e.toNat) := by
  have hh := slice_head t i.toNat e.toNat h1 h2
  rw [← BufL.bget_eq_getD] at hh
  have hd : (slice t i.toNat e.toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, hh]; rfl
  unfold stops; rw [hd]
  by_cases k : bget t i = 14
  · have : t338 t i e = t3 t i e := by unfold t338; simp only [k]; rfl
    rw [this, t3_eq t i e ht h1 h2, k]
    by_cases w : slice t i.toNat e.toNat = WITH
    · simp [w]
    · simp [w]
  · have : t338 t i e = q338 (bget t i) := by unfold t338 q338; simp only [bF k, Bool.false_eq_true, ite_false]
    rw [this, q338_eq]
    have : (slice t i.toNat e.toNat == WITH) = false := by
      simpa using fun w => k (by rw [w] at hh; simpa [WITH] using hh.symm)
    rw [this]; rfl

theorem isCall_eq (t : Buf) (e : UInt64) : (t339 (bget t e) == 1) = isCall (t.drop e.toNat) := by
  rw [t339_eq]
  cases h : t.drop e.toNat with
  | nil => have : bget t e = 0 := by rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
           rw [this]; rfl
  | cons k l => have : bget t e = k := by rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
                rw [this]; rfl

/-! ### `look` -/
def bv (b : Bool) : UInt64 := if b then 1 else 0
theorem bv1 (b : Bool) : (bv b == 1) = b := by cases b <;> rfl
/-- the word for a result of `look` -/
def enc (r : Nat × Bool) : Nat := r.1 + 8 * (if r.2 then 1 else 0)

theorem t340_eq (p : UInt64) (b z : Bool) (hp : p.toNat ≤ 4) : (t340 p (bv b) (bv z)).toNat = enc (kind p.toNat b z) := by
  have h : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by
    simp only [← UInt64.toNat_inj]; simp; omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases b <;> cases z <;> decide

theorem t341_eq : ∀ (m f : Nat) (t : Buf) (i d p : UInt64) (b z : Bool), t.length < 16777216 → i.toNat ≤ t.length →
    t.length - i.toNat < m → t.length - i.toNat < f → d.toNat ≤ i.toNat → p.toNat ≤ 4 →
    (t341 m t i d p (bv b) (bv z)).toNat = enc (look f (t.drop i.toNat) d.toNat p.toNat b z)
  | 0, _, _, _, _, _, _, _, _, _, hm, _, _, _ => by omega
  | m + 1, f, t, i, d, p, b, z, ht, hi, hm, hf, hd, hp => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize ht).1 hlt
      simp only [t341, ite_eq_left hlt, s25_1]
      by_cases c1 : t0 t i = 0
      · have ne : t.drop i.toNat ≠ [] := fun e => by have := congrArg List.length e; simp at this; omega
        simp [c1, look, t0_none t i ht hl c1, ne, enc]
      simp only [bF c1, Bool.false_eq_true, ite_false]
      obtain ⟨e1, e2, e3, hs, hh⟩ := tok_at t i ht hl c1
      have hst := t338_eq t i _ ht e1 e2
      have hma := t2_eq t i _ ht e1 e2
      generalize hE : t0 t i = E at *
      generalize hA : slice t i.toNat E.toNat = A at *
      have hdA : A.headD 0 = bget t i := by rw [List.headD_eq_head?_getD, hh]; rfl
      generalize hk : bget t i = k at *
      have sA : ∀ x : UInt64, x ≠ 5 → x ≠ 14 → (A = [x] ↔ k = x) := fun x a b => single_iff hh hs a b
      simp only [look, e3]
      have IH := fun d' p' b' z' (h1 : d'.toNat ≤ E.toNat) (h2 : p'.toNat ≤ 4) =>
        t341_eq m f t E d' p' b' z' ht e2 (by omega) (by omega) h1 h2
      by_cases k6 : k = 6
      · simp only [bT k6, ite_true, (sA 6 (by decide) (by decide)).2 k6]
        rw [IH _ _ _ _ (by rw [add1 (by omega)]; omega) hp, add1 (by omega)]
      simp only [bF k6, Bool.false_eq_true, ite_false, show ¬ A = [6] from fun e => k6 ((sA 6 (by decide) (by decide)).1 e)]
      by_cases d0 : d = 0
      case neg =>
        have h1 : ((if (d == 0) = true then k0 else 1) == 1) = true := by rw [ite_eq_right (bN d0)]; rfl
        rw [ite_eq_left h1, ite_eq_left (ne0 d0)]
        by_cases k7 : k = 7
        · rw [ite_eq_left (bT k7), ite_eq_left ((sA 7 (by decide) (by decide)).2 k7), IH _ _ _ _ (by rw [sub1 d0]; omega) hp, sub1 d0]
        · rw [ite_eq_right (bN k7), ite_eq_right (fun e => k7 ((sA 7 (by decide) (by decide)).1 e)), IH _ _ _ _ (by omega) hp]
      subst d0
      rw [ite_eq_right (show ¬ ((if ((0 : UInt64) == 0) = true then k0 else 1) == 1) = true by decide), ite_eq_right (show ¬ (0 : UInt64).toNat ≠ 0 by decide), hst]
      by_cases st : stops A = true
      · rw [ite_eq_left st, ite_eq_left st]; exact t340_eq p b z hp
      rw [ite_eq_right st, ite_eq_right st, hdA]
      obtain ⟨hv, hv4⟩ := t336_eq k
      generalize t336 (t335 k) = v at hv ⊢
      by_cases v0 : v = 0
      case neg =>
        rw [ite_eq_left (show ((if (v == 0) = true then k0 else 1) == 1) = true by rw [ite_eq_right (bN v0)]; rfl), ite_eq_left (show lvl k ≠ 0 by rw [← hv]; exact ne0 v0)]
        have hc : ((if (v == p) = true then (if 2 < p then (if (t337 k == bv b) = true then k0 else 1) else 0) else 0) == 1) = true ↔
            (lvl k = p.toNat ∧ 3 ≤ p.toNat ∧ isBool k ≠ b) := by
          by_cases a : v = p
          · rw [ite_eq_left (bT a)]
            have a' : lvl k = p.toNat := by rw [← hv, a]
            by_cases c : 2 < p
            · rw [ite_eq_left c, t337_eq]
              have c' : 3 ≤ p.toNat := by have := UInt64.lt_iff_toNat_lt.1 c; simp at this; omega
              cases hb : isBool k <;> cases b <;> simp [bv, a', c', k0]
            · rw [ite_eq_right c]
              have c' : ¬ 3 ≤ p.toNat := fun h => c (UInt64.lt_iff_toNat_lt.2 (by simp; omega))
              simp [c']
          · rw [ite_eq_right (bN a)]
            have a' : ¬ lvl k = p.toNat := fun h => a (UInt64.toNat_inj.1 (hv.trans h))
            simp [a']
        by_cases x : (lvl k = p.toNat ∧ 3 ≤ p.toNat ∧ isBool k ≠ b)
        · rw [ite_eq_left (hc.2 x), ite_eq_left x]; rfl
        rw [ite_eq_right (fun h => x (hc.1 h)), ite_eq_right x]
        have hlt' : p < v ↔ p.toNat < lvl k := by rw [UInt64.lt_iff_toNat_lt, hv]
        have eb : (if p < v then t337 k else bv b) = bv (if p.toNat < lvl k then isBool k else b) := by
          by_cases c : p < v
          · rw [ite_eq_left c, ite_eq_left (hlt'.1 c), t337_eq]; rfl
          · rw [ite_eq_right c, ite_eq_right (fun h => c (hlt'.2 h))]
        have ez : (if 2 < v then (if v < p then 0 else t339 (bget t E)) else 0) = bv (decide (3 ≤ lvl k ∧ p.toNat ≤ lvl k) && isCall (t.drop E.toNat)) := by
          have h9 : t339 (bget t E) = bv (isCall (t.drop E.toNat)) := by
            rw [← isCall_eq]; unfold t339
            repeat' split
            all_goals rfl
          by_cases c : 2 < v
          · have c' : 3 ≤ lvl k := by have := UInt64.lt_iff_toNat_lt.1 c; simp at this; omega
            rw [ite_eq_left c]
            by_cases q : v < p
            · have q' : ¬ p.toNat ≤ lvl k := by have := UInt64.lt_iff_toNat_lt.1 q; omega
              rw [ite_eq_left q]; simp [q', bv]
            · have q' : p.toNat ≤ lvl k := by have := mt UInt64.lt_iff_toNat_lt.2 q; omega
              rw [ite_eq_right q, h9]; simp [q', c']
          · have c' : ¬ 3 ≤ lvl k := fun h => c (UInt64.lt_iff_toNat_lt.2 (by simp; omega))
            rw [ite_eq_right c]; simp [c', bv]
        have em : (if p < v then v else p).toNat = max p.toNat (lvl k) := by
          by_cases c : p < v
          · have := hlt'.1 c; rw [ite_eq_left c, hv]; omega
          · have := mt hlt'.2 c; rw [ite_eq_right c]; omega
        rw [eb, ez, IH _ _ _ _ (by simp) (by rw [em]; omega), em]
      subst v0
      rw [ite_eq_right (show ¬ ((if ((0 : UInt64) == 0) = true then k0 else 1) == 1) = true by decide), ite_eq_right (show ¬ lvl k ≠ 0 by rw [← hv]; decide), hma]
      have ho := t26_eq hh
      by_cases x : isOpnd A = true ∧ A ≠ MATCH
      · rw [ite_eq_left (by rw [ite_eq_left (ho.trans x.1), ite_eq_right x.2]; rfl), ite_eq_left x, IH _ _ _ _ (by simp) hp]
      · rw [ite_eq_right (show ¬ ((if (q26 k == 1) = true then (if A = MATCH then (1 : UInt64) else 0) else 1) == 0) = true by
          rw [ho]
          by_cases a : isOpnd A = true
          · rw [ite_eq_left a, ite_eq_left (Decidable.not_not.1 fun c => x ⟨a, c⟩)]; decide
          · rw [ite_eq_right a]; decide), ite_eq_right x]
        by_cases p0 : p = 0
        · subst p0; rfl
        · rw [ite_eq_right (bN p0)]; simp only [enc]; rw [ite_eq_right (ne0 p0)]; rfl
    · have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      simp only [t341, ite_eq_right hlt, hiE, List.drop_length, look, splitTok, true_and]
      by_cases d0 : d = 0
      · subst d0; exact t340_eq p b z hp
      · rw [ite_eq_right (bN d0), ite_eq_right (ne0 d0)]; rfl

theorem look_le : ∀ (f : Nat) (ts : List UInt64) (d p : Nat) (b z : Bool), (look f ts d p b z).1 ≤ 4
  | 0, _, _, _, _, _ => by simp [look]
  | f + 1, ts, d, p, b, z => by
    have hk : ∀ p b z, (kind p b z).1 ≤ 4 := fun p b z => by unfold kind; dsimp only; repeat' split
                                                             all_goals omega
    unfold look
    split
    · split
      · exact hk _ _ _
      · simp
    · dsimp only
      repeat' split
      all_goals first
        | exact look_le f _ _ _ _ _
        | exact hk _ _ _
        | simp

/-- what `t343` reads off the result `v` of `t341` -/
theorem enc_and {v : UInt64} {r : Nat × Bool} (h : v.toNat = enc r) (h4 : r.1 ≤ 4) : (v &&& 7).toNat = r.1 ∧ (v < 8 ↔ r.2 = false) := by
  obtain ⟨n, b⟩ := r
  have hn : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by simp only at h4; omega
  have hv : v = UInt64.ofNat (enc (n, b)) := by rw [← h]; simp
  subst hv
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide

/-! ### the rewrite -/
/-- steps that take no word: the open values will be closed, and a value may start -/
def ind (cs : List Nat) (q : Nat) : Nat := cs.countP isV + if q = 1 then 2 else 0

theorem t342_eq (c : UInt64) (o : Buf) : t342 c o = o ++ (if c.toNat = 2 then [33] ++ T ++ [34] ++ F else if c.toNat = 6 then [34] ++ F else []) := by
  have b : ∀ (k : UInt64) (o : Buf), k = 111 ∨ k = 112 → t331 k o = o ++ DotSpec.bool k := by
    intro k o h; rcases h with rfl | rfl <;> simp [t331, DotSpec.bool, bpush]
  unfold t342 T F
  by_cases a : c = 2
  · subst a; simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat]
    rw [b 112 _ (.inr rfl), b 111 _ (.inl rfl)]; simp [bpush]
  · rw [ite_eq_right (bN a), ite_eq_right (show ¬ c.toNat = 2 from fun e => a (UInt64.toNat_inj.1 e))]
    by_cases a' : c = 6
    · subst a'; simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat]
      rw [b 112 _ (.inr rfl)]; simp [bpush]
    · rw [ite_eq_right (bN a'), ite_eq_right (show ¬ c.toNat = 6 from fun e => a' (UInt64.toNat_inj.1 e))]; simp

/-- `c` is an open value: the test of `t343` -/
theorem isV_eq (c : UInt64) : ((if c < 2 then k0 else if c < 7 then 1 else 0) == 1) = isV c.toNat := by
  unfold isV
  by_cases a : c < 2
  · have a' := UInt64.lt_iff_toNat_lt.1 a; rw [ite_eq_left a]
    exact (decide_eq_false (by simp at a' ⊢; omega)).symm
  · rw [ite_eq_right a]; have a' := mt UInt64.lt_iff_toNat_lt.2 a
    by_cases b : c < 7
    · have b' := UInt64.lt_iff_toNat_lt.1 b; rw [ite_eq_left b]
      exact (decide_eq_true (by simp at a' b' ⊢; omega)).symm
    · have b' := mt UInt64.lt_iff_toNat_lt.2 b; rw [ite_eq_right b]
      exact (decide_eq_false (by simp at a' b' ⊢; omega)).symm

theorem ind_push (x : Nat) (cs : List Nat) (q : Nat) (hx : isV x = false) : ind (x :: cs) q ≤ cs.countP isV + 2 := by
  unfold ind; rw [List.countP_cons, hx]; simp; split <;> omega

theorem look0 {t : Buf} {i : UInt64} (ht : t.length < 16777216) (hi : i.toNat ≤ t.length) :
    (t341 16777216 t i 0 0 0 0).toNat = enc (look ((t.drop i.toNat).length + 1) (t.drop i.toNat) 0 0 false false) := by
  have := t341_eq 16777216 ((t.drop i.toNat).length + 1) t i 0 0 false false ht hi (by omega) (by simp) (by simp) (by simp)
  simpa [bv] using this

theorem old_range (k : UInt64) : ((if 76 < k then (if k < 84 then k1 else 0) else 0) == 1) = true ↔ (77 ≤ k ∧ k ≤ 83) := by
  have a : 76 < k ↔ 77 ≤ k := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
  have b : k < 84 ↔ k ≤ 83 := by rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]; simp; omega
  by_cases x : 76 < k
  · by_cases y : k < 84
    · rw [ite_eq_left x, ite_eq_left y]; exact ⟨fun _ => ⟨a.1 x, b.1 y⟩, fun _ => rfl⟩
    · rw [ite_eq_left x, ite_eq_right y]; exact ⟨fun h => absurd h (by decide), fun h => absurd (b.2 h.2) y⟩
  · rw [ite_eq_right x]; exact ⟨fun h => absurd h (by decide), fun h => absurd (a.2 h.1) x⟩

theorem st_eq (k : UInt64) : (if (if (k == 9) = true then k1 else if (k == 19) = true then 1 else if (k == 34) = true then 1 else if (k == 13) = true then 1 else if (k == 15) = true then 1
      else if (k == 102) = true then 1 else 0) == 1 then (1 : UInt64) else if 1 < t336 (t335 k) then 2 else 0).toNat =
    if k = 9 ∨ k = 19 ∨ k = 34 ∨ k = 13 ∨ k = 15 ∨ k = 102 then 1 else if 2 ≤ lvl k then 2 else 0 := by
  by_cases h : k = 9 ∨ k = 19 ∨ k = 34 ∨ k = 13 ∨ k = 15 ∨ k = 102
  · rw [ite_eq_left h]; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [ite_eq_right h]; simp only [not_or] at h
    simp only [bF h.1, bF h.2.1, bF h.2.2.1, bF h.2.2.2.1, bF h.2.2.2.2.1, bF h.2.2.2.2.2, Bool.false_eq_true, ite_false, show ((0 : UInt64) == 1) = false by decide]
    have : 1 < t336 (t335 k) ↔ 2 ≤ lvl k := by rw [UInt64.lt_iff_toNat_lt, (t336_eq k).1]; simp; omega
    by_cases a : 1 < t336 (t335 k)
    · rw [ite_eq_left a, ite_eq_left (this.1 a)]; rfl
    · rw [ite_eq_right a, ite_eq_right (mt this.2 a)]; rfl

set_option maxHeartbeats 4000000 in
theorem t343_sound : ∀ (n : Nat) (t : Buf) (i d : UInt64) (s : Buf) (q : UInt64) (o : Buf) (cs : List Nat) (f : Nat),
    t.length < 16777216 → i.toNat ≤ t.length → Rep s d cs → bget s 0 = 0 → s.length ≤ 2 * i.toNat + 1 + (if q.toNat = 1 then 0 else 1) →
    3 * (t.length - i.toNat) + ind cs q.toNat < f → t343 n t i d s q o ≠ [] →
    ∃ out, go f (t.drop i.toNat) cs q.toNat = some out ∧ t343 n t i d s q o = o ++ out
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne => by simp [t343, bnew] at hne
  | n + 1, t, i, d, s, q, o, cs, f, ht, hi, hr, h0, hs, hf, hne => by
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hs29 : s.length < 2 ^ 29 := by split at hs <;> omega
    have IH : ∀ (e d' : UInt64) (s' : Buf) (q' : UInt64) (o' : Buf) (cs' : List Nat), e.toNat ≤ t.length → Rep s' d' cs' →
        bget s' 0 = 0 → s'.length ≤ 2 * e.toNat + 1 + (if q'.toNat = 1 then 0 else 1) → 3 * (t.length - e.toNat) + ind cs' q'.toNat < f →
        t343 n t e d' s' q' o' ≠ [] → ∃ out, go f (t.drop e.toNat) cs' q'.toNat = some out ∧ t343 n t e d' s' q' o' = o' ++ out :=
      fun e d' s' q' o' cs' a1 a2 a3 a4 a5 a6 => t343_sound n t e d' s' q' o' cs' f ht a1 a2 a3 a4 a5 a6
    obtain ⟨rest, hcs⟩ : ∃ rest, cs = (bget s d).toNat :: rest := ⟨_, rep_cons hr⟩
    subst hcs
    simp only [t343, s31_3] at hne ⊢
    unfold go; dsimp only [List.headD_cons]
    -- a value starts here
    have hL := look0 ht hi
    have h4 := look_le ((t.drop i.toNat).length + 1) (t.drop i.toNat) 0 0 false false
    generalize look ((t.drop i.toNat).length + 1) (t.drop i.toNat) 0 0 false false = L at hL h4 ⊢
    obtain ⟨v7, v8⟩ := enc_and hL h4
    generalize t341 16777216 t i 0 0 0 0 = v0 at hne v7 v8 ⊢
    by_cases hv : q.toNat = 1 ∧ L.1 ≠ 0
    · obtain ⟨q1, l0⟩ := hv
      obtain rfl : q = 1 := UInt64.toNat_inj.1 q1
      rw [ite_eq_left ⟨rfl, l0⟩]
      simp only [beq_self_eq_true, ite_true] at hne ⊢
      by_cases l1 : L.1 = 1
      · rw [ite_eq_left (show (v0 &&& 7 == 1) = true from bT (UInt64.toNat_inj.1 (show _ = (1 : UInt64).toNat from v7.trans l1)))] at hne; exact absurd rfl hne
      have n1 : ¬ v0 &&& 7 = 1 := fun e => l1 (by rw [← v7, e]; rfl)
      have n0 : ¬ v0 &&& 7 = 0 := fun e => l0 (by rw [← v7, e]; rfl)
      rw [ite_eq_right (bN n1), ite_eq_left (show ((if (v0 &&& 7 == 0) = true then k0 else 1) == 1) = true by rw [ite_eq_right (bN n0)]; rfl)] at hne ⊢
      rw [ite_eq_right l1]
      obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) (v0 &&& 7)
      rw [v7] at r1
      obtain ⟨out, g1, g2⟩ := IH i (d + 1) _ 2 _ _ hi r1 (r3 h0) (by simp at hs ⊢; omega) (by
        unfold ind at hf ⊢; rw [List.countP_cons]; simp at hf ⊢; split <;> omega) hne
      rw [g2]
      refine ⟨_, by rw [show (2 : Nat) = (2 : UInt64).toNat from rfl, g1]; rfl, ?_⟩
      cases b : L.2
      · rw [ite_eq_left (v8.2 b)]; simp [bpush]
      · rw [ite_eq_right (fun h => by rw [v8.1 h] at b; cases b)]; simp [bpush]
    rw [ite_eq_right hv]
    have v00 : (if (q == 1) = true then v0 else 0) &&& 7 = 0 := by
      by_cases a : q = 1
      · subst a; rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl)]; exact UInt64.toNat_inj.1 (v7.trans (Decidable.not_not.1 fun h => hv ⟨rfl, h⟩))
      · rw [ite_eq_right (bN a)]; rfl
    rw [v00, ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide), ite_eq_right (show ¬ ((if ((0 : UInt64) == 0) = true then k0 else 1) == 1) = true by decide)] at hne ⊢
    clear hL h4 v7 v8 v00 hv
    have hsl : s.length ≤ 2 * i.toNat + 2 := by split at hs <;> omega
    have hfl : 3 * (t.length - i.toNat) + ((bget s d).toNat :: rest).countP isV < f + 1 := by unfold ind at hf; omega
    -- a value ends here
    have pop : isV (bget s d).toNat = true → t343 n t i (d - 1) s 0 (t342 (bget s d) o) ≠ [] →
        ∃ out, (go f (t.drop i.toNat) rest 0).map ((if (bget s d).toNat = 2 then [33] ++ T ++ [34] ++ F else if (bget s d).toNat = 6 then [34] ++ F else []) ++ ·) = some out ∧
          t343 n t i (d - 1) s 0 (t342 (bget s d) o) = o ++ out := by
      intro hc h
      have dn : d ≠ 0 := by rintro rfl; rw [h0] at hc; cases hc
      obtain ⟨out, g1, g2⟩ := IH i (d - 1) s 0 _ _ hi (rep_dec hr dn) h0 (by simp; omega) (by
        rw [List.countP_cons, ite_eq_left hc] at hfl; unfold ind; simp; omega) h
      rw [g2, t342_eq]
      exact ⟨_, by rw [show (0 : Nat) = (0 : UInt64).toNat from rfl]; simp only [List.tail_cons] at g1; rw [g1]; rfl, by simp⟩
    by_cases hlt : i < bsize t
    case neg =>
      have hiE : i.toNat = t.length := by have := (not_congr (lt_bsize ht)).1 hlt; omega
      have hnil : t.drop i.toNat = [] := by rw [hiE, List.drop_length]
      rw [ite_eq_right hlt] at hne ⊢
      by_cases hc : isV (bget s d).toNat = true
      · rw [ite_eq_left ((isV_eq (bget s d)).trans hc)] at hne ⊢
        rw [ite_eq_left (show isV (bget s d).toNat = true ∧ atEnd (t.drop i.toNat) = true from ⟨hc, by rw [hnil]; rfl⟩)]; exact pop hc hne
      · have hc' : ¬ ((if bget s d < 2 then k0 else if bget s d < 7 then 1 else 0) == 1) = true := by rw [isV_eq]; exact hc
        rw [ite_eq_right hc'] at hne ⊢
        rw [ite_eq_right (show ¬ (isV (bget s d).toNat = true ∧ atEnd (t.drop i.toNat) = true) from fun h => hc h.1), ite_eq_left hnil]
        by_cases d0 : d = 0
        · subst d0
          have hr1 := (rep_len1 hr).2 rfl
          simp at hr1; subst hr1
          rw [h0]; exact ⟨[], rfl, by simp⟩
        · rw [ite_eq_right (bN d0)] at hne; exact absurd rfl hne
    have hl := (lt_bsize ht).1 hlt
    have hnn : t.drop i.toNat ≠ [] := fun e => by have := congrArg List.length e; simp at this; omega
    rw [ite_eq_left hlt] at hne ⊢
    have c1 : t0 t i ≠ 0 := by intro e; rw [ite_eq_left (bT e)] at hne; exact hne rfl
    rw [ite_eq_right (bN c1)] at hne ⊢
    obtain ⟨e1, e2, e3, hsg, hh⟩ := tok_at t i ht hl c1
    have hst := t338_eq t i _ ht e1 e2
    have cp : ∀ o' : Buf, t6 16777216 t i (t0 t i) o' = o' ++ slice t i.toNat (t0 t i).toNat := fun o' => t6_eq _ t _ _ _ ht e2 (by omega) (by omega)
    generalize hE : t0 t i = E at *
    generalize hA : slice t i.toNat E.toNat = A at *
    have hdA : A.headD 0 = bget t i := by rw [List.headD_eq_head?_getD, hh]; rfl
    generalize hk : bget t i = k at *
    have hat : atEnd (t.drop i.toNat) = stops A := by unfold atEnd; rw [e3]
    rw [hat, e3]; rw [Option.bind_some, ite_eq_right hnn]; dsimp only; rw [hdA]
    by_cases hc : isV (bget s d).toNat = true ∧ stops A = true
    · have hcp : ((if ((if bget s d < 2 then k0 else if bget s d < 7 then 1 else 0) == 1) = true then t338 t i E else 0) == 1) = true := by
        rw [ite_eq_left ((isV_eq (bget s d)).trans hc.1), hst]; exact hc.2
      rw [ite_eq_left hcp] at hne ⊢
      rw [ite_eq_left hc]; exact pop hc.1 hne
    have hcn : ¬ ((if ((if bget s d < 2 then k0 else if bget s d < 7 then 1 else 0) == 1) = true then t338 t i E else 0) == 1) = true := by
      by_cases a : isV (bget s d).toNat = true
      · rw [ite_eq_left ((isV_eq (bget s d)).trans a), hst]; exact fun b => hc ⟨a, b⟩
      · rw [ite_eq_right (by rw [isV_eq]; exact a)]; decide
    rw [ite_eq_right hcn] at hne ⊢
    rw [ite_eq_right hc]
    clear hcn hc pop hst
    have hcnt : rest.countP isV ≤ ((bget s d).toNat :: rest).countP isV := by rw [List.countP_cons]; omega
    have bs : ∀ c : Nat, 3 * (t.length - E.toNat) + 2 + ((bget s d).toNat :: rest).countP isV < f := fun _ => by omega
    have B := bs 0
    by_cases k6 : k = 6
    · subst k6
      rw [ite_eq_left (show ((6 : UInt64) == 6) = true from rfl)] at hne ⊢
      rw [ite_eq_left rfl]
      by_cases q2 : q = 2
      · subst q2
        simp only [beq_self_eq_true, ite_true, UInt64.reduceToNat] at hne ⊢
        obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 8
        obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ 2 _ _ e2 r1 (r3 h0) (by simp; omega) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (ind_push (8 : UInt64).toNat ((bget s d).toNat :: rest) _ (by decide)) _) (by omega)) hne
        rw [g2]; exact fin2 g1 (by simp [bpush])
      · have q2' : q.toNat ≠ 2 := fun e => q2 (UInt64.toNat_inj.1 e)
        simp only [bF q2, q2', Bool.false_eq_true, ite_false] at hne ⊢
        obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 7
        obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ 1 _ _ e2 r1 (r3 h0) (by simp; omega) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (ind_push (7 : UInt64).toNat ((bget s d).toNat :: rest) _ (by decide)) _) (by omega)) hne
        rw [g2]; exact fin2 g1 (by simp [bpush])
    rw [ite_eq_right (bN k6)] at hne ⊢; rw [ite_eq_right k6]
    by_cases k7 : k = 7
    · subst k7
      rw [ite_eq_left (show ((7 : UInt64) == 7) = true from rfl)] at hne ⊢
      rw [ite_eq_left rfl]
      by_cases c78 : bget s d = 7 ∨ bget s d = 8
      · have cn : (bget s d).toNat = 7 ∨ (bget s d).toNat = 8 := by rcases c78 with h | h <;> rw [h] <;> decide
        rw [ite_eq_left (show ((if (bget s d == 7) = true then k1 else if (bget s d == 8) = true then 1 else 0) == 1) = true by rcases c78 with h | h <;> rw [h] <;> rfl)] at hne ⊢
        rw [ite_eq_left cn]
        have dn : d ≠ 0 := by rintro rfl; rw [h0] at c78; rcases c78 with h | h <;> exact absurd h (by decide)
        obtain ⟨out, g1, g2⟩ := IH E (d - 1) s 0 _ _ e2 (rep_dec hr dn) h0 (by simp; omega) (by unfold ind; simp; omega) hne
        rw [g2]; exact fin2 g1 (by simp [bpush])
      · rw [ite_eq_right (show ¬ ((if (bget s d == 7) = true then k1 else if (bget s d == 8) = true then 1 else 0) == 1) = true by
          rw [ite_eq_right (bN fun h => c78 (.inl h)), ite_eq_right (bN fun h => c78 (.inr h))]; decide)] at hne
        exact absurd rfl hne
    rw [ite_eq_right (bN k7)] at hne ⊢; rw [ite_eq_right k7]
    by_cases k32 : k = 32
    · subst k32
      rw [ite_eq_left (show ((32 : UInt64) == 32) = true from rfl)] at hne ⊢
      rw [ite_eq_left rfl]
      obtain ⟨r1, r2, r3⟩ := rep_t30 hr (by omega) 1
      obtain ⟨out, g1, g2⟩ := IH E (d + 1) _ 2 _ _ e2 r1 (r3 h0) (by simp; omega) (Nat.lt_of_le_of_lt (Nat.add_le_add_left (ind_push (1 : UInt64).toNat ((bget s d).toNat :: rest) _ (by decide)) _) (by omega)) hne
      rw [g2]; exact fin2 g1 (by simp [bpush])
    rw [ite_eq_right (bN k32)] at hne ⊢; rw [ite_eq_right k32]
    by_cases k33 : k = 33
    · subst k33
      rw [ite_eq_left (show ((33 : UInt64) == 33) = true from rfl)] at hne ⊢
      rw [ite_eq_left rfl]
      by_cases c1' : bget s d = 1
      · rw [ite_eq_left (bT c1')] at hne ⊢
        rw [ite_eq_left (show (bget s d).toNat = 1 by rw [c1']; rfl)]
        have dn : d ≠ 0 := by rintro rfl; rw [h0] at c1'; exact absurd c1' (by decide)
        obtain ⟨out, g1, g2⟩ := IH E (d - 1) s 1 _ _ e2 (rep_dec hr dn) h0 (by simp; omega) (by unfold ind; simp; omega) hne
        rw [g2]; exact fin2 g1 (by simp [bpush])
      · rw [ite_eq_right (bN c1')] at hne; exact absurd rfl hne
    rw [ite_eq_right (bN k33)] at hne ⊢; rw [ite_eq_right k33]
    -- the last operator of a value with a call after it
    have hL2 := look0 ht e2
    have h42 := look_le ((t.drop E.toNat).length + 1) (t.drop E.toNat) 0 0 false false
    generalize look ((t.drop E.toNat).length + 1) (t.drop E.toNat) 0 0 false false = L2 at hL2 h42 ⊢
    obtain ⟨w7, -⟩ := enc_and hL2 h42
    generalize t341 16777216 t E 0 0 0 0 = v2 at hne w7 ⊢
    have c3n : bget s d = 3 ↔ (bget s d).toNat = 3 := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
    have c4n : bget s d = 4 ↔ (bget s d).toNat = 4 := ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
    have j1 : t335 k + 1 = 65 ↔ t335 k = 64 := ⟨fun h => by have := congrArg (· - 1) h; simpa using this, fun h => by rw [h]; rfl⟩
    have hT : ((if ((if (bget s d == 3) = true then t335 k else if (bget s d == 4) = true then t335 k + 1 else 0) == 65) = true then v2 &&& 7 else 1) == 0) = true ↔
        ((bget s d).toNat = 3 ∧ PropSpec.old k = 65 ∨ (bget s d).toNat = 4 ∧ PropSpec.old k = 64) ∧ L2.1 = 0 := by
      rw [← c3n, ← c4n, ← t335_eq, ← w7]
      have w0 : (v2 &&& 7 == 0) = true ↔ (v2 &&& 7).toNat = 0 := ⟨fun h => by rw [beq_iff_eq.1 h]; rfl, fun h => bT (UInt64.toNat_inj.1 h)⟩
      by_cases a : bget s d = 3
      · rw [a]; simp only [beq_self_eq_true, ite_true, show ¬ (3 : UInt64) = 4 by decide, false_and, or_false, true_and, beq_iff_eq]
        by_cases b : t335 k = 65
        · rw [ite_eq_left b, ← beq_iff_eq, w0]; simp [b]
        · rw [ite_eq_right b]; simp [b]
      · rw [ite_eq_right (bN a)]
        by_cases a4 : bget s d = 4
        · rw [a4]; simp only [beq_self_eq_true, ite_true, show ¬ (4 : UInt64) = 3 by decide, false_and, false_or, true_and, beq_iff_eq, j1]
          by_cases b : t335 k = 64
          · rw [ite_eq_left b, ← beq_iff_eq, w0]; simp [b]
          · rw [ite_eq_right b]; simp [b]
        · rw [ite_eq_right (bN a4)]; simp [a, a4]
    by_cases tl : ((bget s d).toNat = 3 ∧ PropSpec.old k = 65 ∨ (bget s d).toNat = 4 ∧ PropSpec.old k = 64) ∧ L2.1 = 0
    · rw [ite_eq_left (hT.2 tl)] at hne ⊢
      rw [ite_eq_left tl]
      have c34 : (bget s d).toNat = 3 ∨ (bget s d).toNat = 4 := by rcases tl.1 with h | h <;> omega
      have dn : d ≠ 0 := by rintro rfl; rw [h0] at c34; simp at c34
      have a2 : (bget s d + 2).toNat = (bget s d).toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
      obtain ⟨b1, b2, b3⟩ := rep_bset hr h0 dn (bget s d + 2)
      rw [a2] at b1
      obtain ⟨out, g1, g2⟩ := IH E d _ 0 _ _ e2 b1 b3 (by simp; omega) (by
        unfold ind; rw [List.countP_cons] at B ⊢; simp only [List.tail_cons, UInt64.toNat_zero, show ¬ (0 : Nat) = 1 by decide, ite_false]; split <;> split at B <;> simp_all [isV] <;> omega) hne
      rw [g2]
      refine fin2 g1 ?_
      by_cases a : bget s d = 3
      · rw [ite_eq_left (bT a), ite_eq_left (c3n.1 a)]; simp [t331, T, DotSpec.bool, bpush]
      · rw [ite_eq_right (bN a), ite_eq_right (mt c3n.2 a)]; simp [bpush]
    rw [ite_eq_right (mt hT.1 tl)] at hne ⊢
    rw [ite_eq_right tl]
    have hq := st_eq k
    generalize (if (if (k == 9) = true then k1 else if (k == 19) = true then 1 else if (k == 34) = true then 1 else if (k == 13) = true then 1 else if (k == 15) = true then 1
      else if (k == 102) = true then 1 else 0) == 1 then (1 : UInt64) else if 1 < t336 (t335 k) then 2 else 0) = q' at hne hq ⊢
    rw [← hq]
    have ho : (if ((if 76 < k then (if k < 84 then k1 else 0) else 0) == 1) = true then bpush o (t335 k) else t6 16777216 t i E o) =
        o ++ (if 77 ≤ k ∧ k ≤ 83 then [PropSpec.old k] else A) := by
      by_cases a : 77 ≤ k ∧ k ≤ 83
      · rw [ite_eq_left ((old_range k).2 a), ite_eq_left a, t335_eq]; rfl
      · rw [ite_eq_right (mt (old_range k).1 a), ite_eq_right a, cp]
    rw [ho] at hne ⊢
    obtain ⟨out, g1, g2⟩ := IH E d s q' _ _ e2 hr h0 (by split <;> omega) (by unfold ind; split <;> omega) hne
    rw [g2]; exact fin2 g1 (by simp)

/-! ### the stage -/
theorem map_len {g : List UInt64} {X : Option (List UInt64)} {out : List UInt64} (h : X.map (g ++ ·) = some out) : ∃ o, X = some o ∧ out.length = g.length + o.length := by
  obtain ⟨o, h1, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨o, h1, by simp⟩

theorem go_len : ∀ (f : Nat) (ts : List UInt64) (cs : List Nat) (q : Nat) (out : List UInt64), go f ts cs q = some out → out.length ≤ 24 * f + ts.length
  | 0, _, _, _, _, h => by simp [go] at h
  | f + 1, ts, cs, q, out, h => by
    have IH := fun ts' cs' q' o' (h' : go f ts' cs' q' = some o') => go_len f ts' cs' q' o' h'
    have lT : T.length = 10 := rfl
    have lF : F.length = 10 := rfl
    unfold go at h; dsimp only at h
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · obtain ⟨o, h1, h2⟩ := map_len h
        have := IH _ _ _ _ h1; rw [h2]; split <;> simp only [List.length_cons, List.length_nil] <;> omega
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o, h1, h2⟩ := map_len h
      have := IH _ _ _ _ h1; rw [h2]
      repeat' split
      all_goals (simp only [List.length_append, List.length_cons, List.length_nil, lT, lF]; omega)
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
      · cases h; simp
      · cases h
    obtain ⟨⟨a, r⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
    have la : ts.length = a.length + r.length := by rw [splitTok_app hs, List.length_append]
    dsimp only at h
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o, h1, h2⟩ := map_len h
      have := IH _ _ _ _ h1; rw [h2]; simp only [List.length_cons, List.length_nil]; omega
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨o, h1, h2⟩ := map_len h
        have := IH _ _ _ _ h1; rw [h2]; simp only [List.length_cons, List.length_nil]; omega
      · cases h
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o, h1, h2⟩ := map_len h
      have := IH _ _ _ _ h1; rw [h2]; simp only [List.length_cons, List.length_nil]; omega
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨o, h1, h2⟩ := map_len h
        have := IH _ _ _ _ h1; rw [h2]; simp only [List.length_cons, List.length_nil]; omega
      · cases h
    rcases DotSpec.ite_or h with ⟨-, h⟩ | ⟨-, h⟩
    · obtain ⟨o, h1, h2⟩ := map_len h
      have := IH _ _ _ _ h1; rw [h2]
      split <;> simp only [List.length_append, List.length_cons, List.length_nil, lT] <;> omega
    · obtain ⟨o, h1, h2⟩ := map_len h
      have := IH _ _ _ _ h1; rw [h2]
      split <;> (try simp only [List.length_cons, List.length_nil]) <;> omega

/-- `z` holds the open conditions and parentheses `S` (`noVal`), two bits each -/
inductive En : Nat → List Nat → Prop
  | nil : En 0 [0]
  | cons {c d m : Nat} {S : List Nat} (h : (c = 1 ∧ d = 1) ∨ (c = 7 ∧ d = 2) ∨ (c = 8 ∧ d = 3)) (H : En m S) : En (4 * m + d) (c :: S)
theorem En.top {z : Nat} {S : List Nat} (h : En z S) : (S.headD 0 = 1 ↔ z % 4 = 1) ∧ (S.headD 0 = 8 ↔ z % 4 = 3) ∧ ((S.headD 0 = 7 ∨ S.headD 0 = 8) ↔ 1 < z % 4) := by
  cases h with
  | nil => simp
  | cons h _ => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp <;> omega
theorem En.pop {z : Nat} {S : List Nat} (h : En z S) (hz : z ≠ 0) : En (z / 4) S.tail := by
  cases h with
  | nil => exact absurd rfl hz
  | @cons c d m S h H => rw [show (4 * m + d) / 4 = m by omega]; exact H
theorem En.zero {S : List Nat} (h : En 0 S) : S = [0] := by
  generalize e : 0 = z at h
  cases h with
  | nil => rfl
  | cons h _ => omega
theorem En.ban {z : Nat} {S : List Nat} (h : En z S) : En (if z % 4 = 3 then z - 1 else z) (ban S) := by
  cases h with
  | nil => exact .nil
  | @cons c d m S h H =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ite_eq_right (by omega)]; exact .cons (.inl ⟨rfl, rfl⟩) H
    · rw [ite_eq_right (by omega)]; exact .cons (.inr (.inl ⟨rfl, rfl⟩)) H
    · rw [ite_eq_left (by omega)]; exact .cons (c := 7) (d := 2) (.inr (.inl ⟨rfl, rfl⟩)) H

set_option maxRecDepth 10000 in
theorem cmp_eq (k : UInt64) : ((if (k == 20) = true then k1 else if (k == 23) = true then 1 else if 59 < k then (if k < 67 then 1 else 0) else 0) == 1) = true ↔ lvl k ≠ 0 ∧ k < 77 := by
  by_cases h : k < 77
  · exact word (P := fun k => k < 77 → (((if (k == 20) = true then k1 else if (k == 23) = true then 1 else if 59 < k then (if k < 67 then 1 else 0) else 0) == 1) = true ↔ lvl k ≠ 0 ∧ k < 77))
      (by decide +kernel) (fun k hb h => by rw [UInt64.lt_iff_toNat_lt] at h; simp at h; omega) k h
  · have n : ∀ m : UInt64, m < 77 → (k == m) = false := fun m hm => beq_eq_false_iff_ne.2 (by rintro rfl; exact h hm)
    have l : ¬ k < 67 := fun e => h (by rw [UInt64.lt_iff_toNat_lt] at e ⊢; simp at e ⊢; omega)
    simp [n 20 (by decide), n 23 (by decide), l, h, k1]
theorem lvl2 (k : UInt64) (h : lvl k ≠ 0) (h2 : k < 77) : 63 < k ↔ 2 ≤ lvl k :=
  word (P := fun k => lvl k ≠ 0 → k < 77 → (63 < k ↔ 2 ≤ lvl k)) (by decide +kernel) (fun k hb _ h => by rw [UInt64.lt_iff_toNat_lt] at h; simp at h; omega) k h h2
theorem sta_eq (k : UInt64) : ((if (k == 9) = true then k1 else if (k == 13) = true then 1 else if (k == 15) = true then 1 else if (k == 19) = true then 1 else if (k == 34) = true then 1 else 0) == 1) = true ↔
    (k = 9 ∨ k = 13 ∨ k = 15 ∨ k = 19 ∨ k = 34) := by
  by_cases a : k = 9 <;> by_cases b : k = 13 <;> by_cases c : k = 15 <;> by_cases d : k = 19 <;> by_cases e : k = 34 <;> simp [a, b, c, d, e, k1]
theorem and3 (z : UInt64) : (z &&& 3).toNat = z.toNat % 4 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 2
theorem and1 (z : UInt64) : (z &&& 1).toNat = z.toNat % 2 := by rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod z.toNat 1
theorem shr2 (z : UInt64) : (z >>> 2).toNat = z.toNat / 4 := by rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
theorem push4 {z d : UInt64} (h : z < 1152921504606846976) (hd : d.toNat < 4) : (4 * z + d).toNat = 4 * z.toNat + d.toNat := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have h : z.toNat < 1152921504606846976 := h
  rw [UInt64.toNat_add, UInt64.toNat_mul]; simp; omega

/-- **the scan**: where it says 1, the text is one that the stage leaves as it is -/
theorem t350_ok {t : Buf} (L : t.length < 16777216) : ∀ (n f : Nat) (i z q : UInt64) (S : List Nat), i.toNat ≤ t.length → t.length - i.toNat < f → En z.toNat S →
    t350 n t i z q = 1 → noVal f (t.drop i.toNat) S q.toNat = true
  | 0, _, _, _, _, _, _, _, _, h => by simp [t350] at h
  | _ + 1, 0, _, _, _, _, _, h, _, _ => by omega
  | n + 1, f + 1, i, z, q, S, hi, h1, E, h => by
    simp only [t350] at h
    by_cases hlt : i < bsize t
    · have hl := (lt_bsize L).1 hlt
      rw [ite_eq_left hlt] at h
      rcases DotSpec.tok0 L hl with ⟨n0, -⟩ | ⟨n0, a1, a2, a3, a4⟩
      · rw [ite_eq_left (DotSpec.bt n0)] at h; exact absurd h (by decide)
      rw [ite_eq_right (DotSpec.bn n0)] at h
      have IH := fun z q S E h => t350_ok L n f (t0 t i) z q S a2 (by omega) E h
      have hk : (slice t i.toNat (t0 t i).toNat).headD 0 = bget t i := by rw [List.headD_eq_head?_getD, a4]; rfl
      simp only [noVal, a3, hk]
      generalize bget t i = k at h
      obtain ⟨T1, T8, T78⟩ := E.top
      by_cases k14 : k = 14
      · subst k14; exact IH _ _ _ E h
      rw [ite_eq_right (DotSpec.bn k14)] at h
      by_cases k6 : k = 6
      · rw [ite_eq_left (DotSpec.bt k6)] at h; rw [ite_eq_left k6]
        split at h
        · rename_i hz
          by_cases q2 : q = 2
          · subst q2
            exact IH _ _ _ (by rw [push4 hz (by decide)]; exact .cons (.inr (.inr ⟨rfl, rfl⟩)) E) h
          · have q2' : ¬ q.toNat = 2 := fun e => q2 (UInt64.toNat_inj.1 e)
            rw [ite_eq_right (DotSpec.bn q2), ite_eq_right (DotSpec.bn q2)] at h; rw [ite_eq_right q2', ite_eq_right q2']
            exact IH _ _ _ (by rw [push4 hz (by decide)]; exact .cons (.inr (.inl ⟨rfl, rfl⟩)) E) h
        · exact absurd h (by decide)
      rw [ite_eq_right (DotSpec.bn k6)] at h; rw [ite_eq_right k6]
      by_cases k7 : k = 7
      · rw [ite_eq_left (DotSpec.bt k7)] at h; rw [ite_eq_left k7]
        split at h
        · rename_i hz; rw [UInt64.lt_iff_toNat_lt, and3] at hz
          have hz : 1 < z.toNat % 4 := hz
          rw [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
          exact ⟨T78.2 hz, IH _ _ _ (by rw [shr2]; exact E.pop (by omega)) h⟩
        · exact absurd h (by decide)
      rw [ite_eq_right (DotSpec.bn k7)] at h; rw [ite_eq_right k7]
      by_cases k32 : k = 32
      · rw [ite_eq_left (DotSpec.bt k32)] at h; rw [ite_eq_left k32]
        split at h
        · rename_i hz
          exact IH _ _ _ (by rw [push4 hz (by decide)]; exact .cons (.inl ⟨rfl, rfl⟩) E) h
        · exact absurd h (by decide)
      rw [ite_eq_right (DotSpec.bn k32)] at h; rw [ite_eq_right k32]
      by_cases k33 : k = 33
      · rw [ite_eq_left (DotSpec.bt k33)] at h; rw [ite_eq_left k33]
        split at h
        · rename_i hz; have hz := congrArg UInt64.toNat (beq_iff_eq.1 hz); rw [and3] at hz
          have hz : z.toNat % 4 = 1 := hz
          have E2 := (E.pop (by omega)).ban
          split at h
          · exact absurd h (by decide)
          rename_i h3
          have h3 : ¬ z.toNat / 4 % 4 = 1 := fun e => h3 (beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [and3, shr2]; exact e)))
          have ez : (if ((z >>> 2 &&& 3) == 3) = true then z >>> 2 - 1 else z >>> 2).toNat = if z.toNat / 4 % 4 = 3 then z.toNat / 4 - 1 else z.toNat / 4 := by
            by_cases e : z.toNat / 4 % 4 = 3
            · rw [ite_eq_left e, ite_eq_left (beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [and3, shr2]; exact e))), UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, shr2]; simp; omega), shr2]; rfl
            · rw [ite_eq_right e, ite_eq_right (fun x => e (by have := congrArg UInt64.toNat (beq_iff_eq.1 x); rw [and3, shr2] at this; exact this)), shr2]
          rw [← ez] at E2
          have T := E2.top.1
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
          refine ⟨⟨T1.2 hz, fun e => ?_⟩, IH _ _ _ E2 h⟩
          have := T.1 e; rw [ez] at this; split at this <;> omega
        · exact absurd h (by decide)
      rw [ite_eq_right (DotSpec.bn k33)] at h; rw [ite_eq_right k33]
      by_cases kc : lvl k ≠ 0 ∧ k < 77
      · rw [ite_eq_left ((cmp_eq k).2 kc)] at h; rw [ite_eq_left kc.1]
        split at h
        · rename_i hz; have hz := congrArg UInt64.toNat (beq_iff_eq.1 hz); rw [and1] at hz
          have hz : z.toNat % 2 = 1 := hz
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          refine ⟨⟨kc.2, ?_⟩, ?_⟩
          · rcases (show z.toNat % 4 = 1 ∨ z.toNat % 4 = 3 by omega) with e | e
            · exact .inl (T1.2 e)
            · exact .inr (T8.2 e)
          · have := IH _ _ _ E h
            by_cases l2 : 63 < k
            · rw [ite_eq_left l2] at this; rw [ite_eq_left ((lvl2 k kc.1 kc.2).1 l2)]; exact this
            · rw [ite_eq_right l2] at this; rw [ite_eq_right (mt (lvl2 k kc.1 kc.2).2 l2)]; exact this
        · exact absurd h (by decide)
      rw [ite_eq_right (mt (cmp_eq k).1 kc)] at h
      split at h
      · exact absurd h (by decide)
      rename_i k76
      have k77 : k < 77 := by rw [UInt64.lt_iff_toNat_lt] at k76 ⊢; simp at k76 ⊢; omega
      have l0 : ¬ lvl k ≠ 0 := fun e => kc ⟨e, k77⟩
      rw [ite_eq_right l0]
      by_cases ks : k = 9 ∨ k = 13 ∨ k = 15 ∨ k = 19 ∨ k = 34
      · rw [ite_eq_left ((sta_eq k).2 ks)] at h
        rw [ite_eq_left (by rcases ks with e | e | e | e | e <;> simp [e])]
        split at h
        · exact absurd h (by decide)
        rename_i hz
        have hz : ¬ z.toNat % 2 = 1 := fun e => hz (beq_iff_eq.2 (UInt64.toNat_inj.1 (by rw [and1]; exact e)))
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨⟨fun e => hz (by have := T1.1 e; omega), fun e => hz (by have := T8.1 e; omega)⟩, IH _ _ _ E h⟩
      · rw [ite_eq_right (mt (sta_eq k).1 ks)] at h
        have k102 : k ≠ 102 := by rintro rfl; exact absurd k77 (by decide)
        rw [ite_eq_right (by rintro (e | e | e | e | e | e) <;> simp_all)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨.inl k77, IH _ _ _ E h⟩
    · rw [ite_eq_right hlt] at h
      have e : t.drop i.toNat = [] := List.drop_eq_nil_of_le (by have := mt (lt_bsize L).2 hlt; omega)
      split at h
      · rename_i hz; rw [beq_iff_eq] at hz; subst hz
        rw [e, En.zero E]; rfl
      · exact absurd h (by decide)

theorem t353_sound (t : Buf) (L : t.length < 16777216) (h : t353 t ≠ []) : vals t = some (t353 t) ∧ (t353 t).length < 16777216 := by
  unfold t353 at h ⊢; simp only at h ⊢
  have h0 : t343 50331648 t 0 0 (bpush bnew 0) 0 bnew ≠ [] := by
    intro e; rw [e] at h; exact h rfl
  obtain ⟨r, g1, g2⟩ := t343_sound 50331648 t 0 0 (bpush bnew 0) 0 bnew [0] (3 * t.length + 3) L (by simp)
    ⟨by simp, by simp [bpush, bnew], fun k hk => by simp at hk; subst hk; rfl⟩ rfl (by simp [bpush, bnew]) (by simp [ind, isV]) h0
  have g2 : t343 50331648 t 0 0 (bpush bnew 0) 0 bnew = r := by simpa [bnew] using g2
  have hl := go_len _ _ _ _ _ g1; simp at hl
  rw [g2] at h ⊢
  have hr : r.length < 2 ^ 62 := by omega
  have hc : ((if bsize t < bsize r then (if (bget t 0 == 107) = true then (if (bget t 3 == 37) = true then k0 else 1) else 1) else 0) == 1) = true ↔
      (t.length < r.length ∧ ¬ (t.getD 0 0 = 107 ∧ t.getD 3 0 = 37)) := by
    have e1 : bsize t < bsize r ↔ t.length < r.length := by
      rw [UInt64.lt_iff_toNat_lt]; simp only [bsize]
      simp; rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have e2 : bget t 0 = t.getD 0 0 := BufL.bget_eq_getD t 0
    have e3 : bget t 3 = t.getD 3 0 := BufL.bget_eq_getD t 3
    rw [← e1, e2, e3]
    by_cases a : bsize t < bsize r <;> by_cases b : t.getD 0 0 = 107 <;> by_cases c : t.getD 3 0 = 37 <;> simp_all [k0]
  have hh : ∀ X Y : Buf, (if ((if bsize t < bsize r then (if (bget t 0 == 107) = true then (if (bget t 3 == 37) = true then k0 else 1) else 1) else 0) == 1) = true then X else Y) =
      if (t.length < r.length ∧ ¬ (t.getD 0 0 = 107 ∧ t.getD 3 0 = 37)) then X else Y := by
    intro X Y; by_cases a : (t.length < r.length ∧ ¬ (t.getD 0 0 = 107 ∧ t.getD 3 0 = 37))
    · rw [ite_eq_left (hc.2 a), ite_eq_left a]
    · rw [ite_eq_right (mt hc.1 a), ite_eq_right a]
  rw [hh] at h ⊢
  obtain ⟨a1, a2, -⟩ := DotSpec.pre_ok DotSpec.t332_nil (by decide) hr h
  rw [a1]
  refine ⟨?_, a2⟩
  simp only [UInt64.toNat_zero, List.drop_zero] at g1
  unfold vals
  rw [g1, Option.bind_some]
  simp only [ite_eq_left (show _ < 2 ^ 24 from a2)]

/-- **the stage meets its specification** -/
theorem t344_sound (t : Buf) (L : t.length < 16777216) (h : t344 t ≠ []) : vals t = some (t344 t) ∧ (t344 t).length < 16777216 := by
  unfold t344 at h ⊢
  split at h
  · rename_i e; rw [ite_eq_left e]
    have := t350_ok L 16777216 (t.length + 1) 0 0 0 [0] (by simp) (by simp) .nil (beq_iff_eq.1 e)
    simp only [UInt64.toNat_zero, List.drop_zero] at this
    exact ⟨vals_id this L, L⟩
  · rename_i e; rw [ite_eq_right e]; exact t353_sound t L h

end ValSpec
