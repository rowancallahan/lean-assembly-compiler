/- Nano/Lexer/SmlSound3: the code of the small forms (Nano/Lexer/Sml2.lean) against `SmlSpec`, part 3: what `body` asks about a part of the text: patterns, names, words outside parentheses. -/
import Nano.Lexer.Sml2
import Nano.Lexer.SmlSound2
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem tup_cons (a : W) (L : List W) : tup (a :: L) = match L with
    | [15] :: r => if isNm a then (tup r).map fun (w, r') => (a :: w, r') else none
    | [7] :: r => if isNm a then some ([a], r) else none
    | _ => none := by
  rw [tup.eq_def]; split <;> split <;> simp_all
theorem tup_ne : ∀ {L w R : List W}, tup L = some (w, R) → w ≠ []
  | [], _, _, h => by simp [tup] at h
  | a :: L, w, R, h => by
    rw [tup_cons] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨w', r'⟩, -, h2⟩ := h; simp only [Prod.mk.injEq] at h2; rw [← h2.1]; simp
      · cases h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]; simp
      · cases h
    · cases h

/-- a token that is a name, and what follows it -/
theorem next (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) {c : UInt64} (c5 : c ≠ 5) (c14 : c ≠ 14) (hc : bget t i = c) (hi : i < e) :
    ∃ L', L = [c] :: L' ∧ TokIn t e (i + 1) L' := by
  cases L with
  | nil => have h : i = e := h; subst h; exact absurd hi (UInt64.lt_irrefl _)
  | cons a L =>
    have e1 := (t0_one t i T h.1 (hc ▸ c5) (hc ▸ c14)).1
    have e2 : t0 t i = i + 1 := UInt64.toNat_inj.1 (by rw [e1, add1 (by have := h.1; omega)])
    exact ⟨L, by rw [(h.one T c c5 c14).2 hc], e2 ▸ h.2.2.2.2⟩

theorem t513_sound (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n : Nat) (L : List W) (i c : UInt64), TokIn t e i L → L.length < n → c.toNat + L.length < 16777216 →
    match tup L with
    | some (w, R) => if 3 ≤ c.toNat + w.length then TokIn t e (t513 n t e i c) R ∧ t513 n t e i c ≠ 0 else t513 n t e i c = 0
    | none => t513 n t e i c = 0
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, [], i, c, h, _, _ => by
    have h : i = e := h
    subst h; rw [t513, ite_eq_right (UInt64.lt_irrefl i)]; rfl
  | n + 1, a :: L, i, c, h, hn, hc => by
    simp only [List.length_cons] at hn hc
    have tl := h.2.2.2.2
    have w15 := wordAt T tl (c := 15) (by decide) (by decide) (by decide)
    have w7 := wordAt T tl (c := 7) (by decide) (by decide) (by decide)
    have nm := isNm_iff h
    rw [t513, ite_eq_left h.lt, tup_cons]
    dsimp only
    by_cases c14 : bget t i = 14
    · rw [ite_eq_left (bT c14)]
      by_cases k15 : ((if t0 t i < e then bget t (t0 t i) else 0) == 15) = true
      · obtain ⟨L', rfl, tl'⟩ := w15.1 k15
        rw [ite_eq_left k15]
        have c1 : (c + 1).toNat = c.toNat + 1 := add1 (by omega)
        have ih := t513_sound T he n L' (t0 t i + 1) (c + 1) tl' (by simp at hn; omega) (by simp at hc; omega)
        simp only [nm.2 c14, ite_true]
        cases hw : tup L' with
        | none => rw [hw] at ih; exact ih
        | some x =>
          obtain ⟨w, R⟩ := x
          rw [hw] at ih; simp only [c1] at ih
          simp only [Option.map_some, List.length_cons]
          split at ih <;> split <;> first | exact ih | omega
      · rw [ite_eq_right k15]
        by_cases k7 : ((if t0 t i < e then bget t (t0 t i) else 0) == 7) = true
        · obtain ⟨L', rfl, tl'⟩ := w7.1 k7
          rw [ite_eq_left k7]
          simp only [nm.2 c14, ite_true, List.length_cons, List.length_nil]
          have two : c < 2 ↔ ¬ 3 ≤ c.toNat + (0 + 1) := by rw [UInt64.lt_iff_toNat_lt]; simp; try omega
          by_cases c2 : c < 2
          · rw [ite_eq_right (two.1 c2), ite_eq_left c2]; rfl
          · rw [ite_eq_left (Decidable.not_not.1 (mt two.2 c2)), ite_eq_right c2]
            refine ⟨tl', fun z => ?_⟩
            have := add1_lt T tl; rw [show (t0 t i + 1) = 0 from z] at this; simp at this
        · rw [ite_eq_right k7]
          have : ∀ r, L ≠ [15] :: r := fun r e => by subst e; exact k15 (w15.2 ⟨r, rfl, (next T tl (by decide) (by decide) ((tl.one T 15 (by decide) (by decide)).1 rfl) tl.lt).choose_spec.2 |> fun _ => by
            obtain ⟨L', e1, e2⟩ := next T tl (c := 15) (by decide) (by decide) ((tl.one T 15 (by decide) (by decide)).1 rfl) tl.lt
            rw [(List.cons.inj e1).2]; exact e2⟩)
          have h7 : ∀ r, L ≠ [7] :: r := fun r e => by
            subst e
            obtain ⟨L', e1, e2⟩ := next T tl (c := 7) (by decide) (by decide) ((tl.one T 7 (by decide) (by decide)).1 rfl) tl.lt
            exact k7 (w7.2 ⟨L', e1, e2⟩)
          split
          · rename_i heq; split at heq <;> first | exact absurd rfl (this _) | exact absurd rfl (h7 _) | cases heq
          · rfl
    · rw [ite_eq_right (by simpa using c14)]
      have : isNm a = false := by simpa using mt nm.1 c14
      split
      · rename_i heq; simp only [this] at heq; split at heq <;> simp at heq
      · rfl

/-- the names of a pattern, and the places of the words behind each -/
theorem tup_at (T : t.length < 16777216) {e i : UInt64} {a : W} {L w R : List W} (h : TokIn t e i (a :: L)) (hw : tup (a :: L) = some (w, R)) :
    isNm a = true ∧ ((bget t (t0 t i) = 7 ∧ w = [a]) ∨ (bget t (t0 t i) = 15 ∧ ∃ L' w', L = [15] :: L' ∧ tup L' = some (w', R) ∧ w = a :: w' ∧ TokIn t e (t0 t i + 1) L')) := by
  have tl := h.2.2.2.2
  rw [tup_cons] at hw
  split at hw
  · rename_i r
    split at hw
    · rename_i nm
      simp only [Option.map_eq_some_iff] at hw; obtain ⟨⟨w', r'⟩, h1, h2⟩ := hw; simp only [Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
      have b := (tl.one T 15 (by decide) (by decide)).1 rfl
      obtain ⟨L', e1, e2⟩ := next T tl (c := 15) (by decide) (by decide) b tl.lt
      have e1 := (List.cons.inj e1).2; subst e1
      exact ⟨nm, .inr ⟨b, _, _, rfl, h1, rfl, e2⟩⟩
    · cases hw
  · split at hw
    · rename_i nm
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      exact ⟨nm, .inl ⟨(tl.one T 7 (by decide) (by decide)).1 rfl, hw.1.symm⟩⟩
    · cases hw
  · cases hw

theorem same (T : t.length < 16777216) {e i x y : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) (hxy : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length) :
    (t150 t i (t0 t i) x y == 1) = true ↔ a = slice t x.toNat y.toNat := by
  rw [beq_iff_eq, t150_eq t i _ x y T (by have := h.2.1; omega) h.2.2.1 hxy hy, ← h.2.2.2.1]

theorem t514_sound (T : t.length < 16777216) {e x y : UInt64} (hxy : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length) : ∀ (n : Nat) (L w R : List W) (i : UInt64), TokIn t e i L → tup L = some (w, R) → L.length < n →
    t514 n t x y i = if w.contains (slice t x.toNat y.toNat) then 1 else 0
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, [], _, _, _, _, hw, _ => by simp [tup] at hw
  | n + 1, a :: L, w, R, i, h, hw, hn => by
    have s := same T h hxy hy
    rw [t514]; dsimp only
    obtain ⟨-, ⟨b, rfl⟩ | ⟨b, L', w', rfl, h1, rfl, h2⟩⟩ := tup_at T h hw
    · by_cases c : a = slice t x.toNat y.toNat
      · rw [ite_eq_left (s.2 c)]; simp [c]
      · rw [ite_eq_right (mt s.1 c), b]; simp [Ne.symm c]
    · by_cases c : a = slice t x.toNat y.toNat
      · rw [ite_eq_left (s.2 c)]; simp [c]
      · rw [ite_eq_right (mt s.1 c), ite_eq_left (bT b), t514_sound T hxy hy n L' w' R _ h2 h1 (by simp at hn; omega)]
        simp [Ne.symm c]

theorem t515_sound (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (n : Nat) (L w R : List W) (i : UInt64), TokIn t e i L → tup L = some (w, R) → L.length < n →
    ((t515 n t i == 1) = true ↔ dist w = true)
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, [], _, _, _, _, hw, _ => by simp [tup] at hw
  | n + 1, a :: L, w, R, i, h, hw, hn => by
    rw [t515]; dsimp only
    obtain ⟨-, ⟨b, rfl⟩ | ⟨b, L', w', rfl, h1, rfl, h2⟩⟩ := tup_at T h hw
    · rw [b]; simp [dist]
    · have hl : L'.length < 16777216 := by have := h2.le; omega
      have ih := t515_sound T he n L' w' R _ h2 h1 (by simp at hn; omega)
      rw [ite_eq_left (bT b), t514_sound T (by have := h.2.1; omega) h.2.2.1 16777216 L' w' R _ h2 h1 hl, t4_eq t i _ T h.2.1 h.2.2.1, ← h.2.2.2.1]
      simp only [dist]
      by_cases c : a = WILD
      · subst c; simp only [ite_true, beq_self_eq_true]; rw [ih]; simp [WILD]
      · have c' : (a == [14, 1, 95, 0]) = false := by simpa [WILD] using c
        simp only [c, ite_false, c', Bool.false_or]
        by_cases d : w'.contains a = true
        · have dm : a ∈ w' := by simpa using d
          simp [dm]
        · have d : w'.contains a = false := by simpa using d
          simp only [d]; simpa using ih

theorem u6 (o : W) : t260 6 8040322695694 o = o ++ U := by simp [t260, t26, bpush, U]
theorem u7 (o : W) : t260 7 126108829889069582 o = o ++ (U ++ [7]) := by simp [t260, t26, bpush, U]
theorem tok_cp (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) (o : Buf) : t6 16777216 t i (t0 t i) o = o ++ a := by
  rw [t6_eq _ t i _ o T h.2.2.1 (by have := h.2.1; omega) (by have := h.2.2.1; omega), ← h.2.2.2.1]

theorem t516_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L w R : List W) (i : UInt64) (o : Buf), TokIn t e i L → tup L = some (w, R) → 2 ≤ w.length → L.length < n →
    t516 n t i o = o ++ (lets w).flatten
  | 0, _, _, _, _, _, _, _, _, h => by omega
  | n + 1, [], _, _, _, _, _, hw, _, _ => by simp [tup] at hw
  | n + 1, a :: L, w, R, i, o, h, hw, h2, hn => by
    obtain ⟨-, ⟨b, rfl⟩ | ⟨b, L', w', rfl, h1, rfl, h3⟩⟩ := tup_at T h hw
    · simp at h2
    · cases L' with
      | nil => simp [tup] at h1
      | cons a' L2 =>
        rw [t516]; dsimp only
        rw [tok_cp T h]
        obtain ⟨-, ⟨b', rfl⟩ | ⟨b', L3, w3, rfl, h4, rfl, h5⟩⟩ := tup_at T h3 h1
        · rw [b', ite_eq_right (by decide), tok_cp T h3, u6]
          simp [lets, LET, t26, bpush]
        · obtain ⟨c, w4, rfl⟩ := List.exists_cons_of_ne_nil (tup_ne h4)
          rw [ite_eq_left (bT b'), t516_sound T n _ _ R _ _ h3 h1 (by simp) (by simp at hn ⊢; omega), u7, u6]
          simp [lets, LET, t26, bpush]

/-! ### which words stand outside parentheses -/
def fl (L : List W) (d : Nat) : UInt64 :=
  (if occ [[LET]] L d then 1 else 0) ||| (if occ [[32], MATCH, [72], [73]] L d then 2 else 0) ||| (if occ LT L d then 4 else 0) ||| (if occ [[64], [65]] L d then 8 else 0)
theorem fl_bits (a b c d : Bool) : ((if a then (1 : UInt64) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) &&& 1 = 0 ↔ a = false := by revert a b c d; decide
theorem fl_4 (a b c d : Bool) : ((if a then (1 : UInt64) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) = 4 ↔ a = false ∧ b = false ∧ c = true ∧ d = false := by revert a b c d; decide
theorem fl_or (k : UInt64) (x : UInt64) (x1 x2 x3 x4 a b c d : Bool) (hx : x = (if x1 then (1 : UInt64) else if x2 then 2 else if x3 then 4 else if x4 then 8 else 0))
    (h12 : x1 = true → x2 = false ∧ x3 = false ∧ x4 = false) (h23 : x2 = true → x3 = false ∧ x4 = false) (h34 : x3 = true → x4 = false) :
    k ||| x ||| ((if a then (1 : UInt64) else 0) ||| (if b then 2 else 0) ||| (if c then 4 else 0) ||| (if d then 8 else 0)) =
    k ||| ((if x1 || a then (1 : UInt64) else 0) ||| (if x2 || b then 2 else 0) ||| (if x3 || c then 4 else 0) ||| (if x4 || d then 8 else 0)) := by
  subst hx; rw [UInt64.or_assoc]; congr 1; revert x1 x2 x3 x4 a b c d; decide

/-- a word belongs to one class at most -/
theorem cls (b : UInt64) (m : Bool) (h : m = true → b = 14) :
    ((if b == 2 then (1 : UInt64) else if (if b == 32 then k1 else if b == 72 then k1 else if b == 73 then k1 else if b == 14 then (if m = true then 1 else 0) else 0) == 1 then 2
      else if (if b == 20 then k1 else if b == 60 then k1 else if b == 61 then k1 else if b == 62 then k1 else if b == 77 then k1 else if b == 78 then k1 else if b == 79 then k1 else if b == 83 then 1 else 0) == 1 then 4
      else if (if b == 64 then k1 else if b == 65 then 1 else 0) == 1 then 8 else 0) =
      (if (b == 2) = true then (1 : UInt64) else if (b == 32 || b == 72 || b == 73 || m) = true then 2
        else if (b == 20 || b == 60 || b == 61 || b == 62 || b == 77 || b == 78 || b == 79 || b == 83) = true then 4 else if (b == 64 || b == 65) = true then 8 else 0)) ∧
    ((b == 2) = true → (b == 32 || b == 72 || b == 73 || m) = false ∧ (b == 20 || b == 60 || b == 61 || b == 62 || b == 77 || b == 78 || b == 79 || b == 83) = false ∧ (b == 64 || b == 65) = false) ∧
    ((b == 32 || b == 72 || b == 73 || m) = true → (b == 20 || b == 60 || b == 61 || b == 62 || b == 77 || b == 78 || b == 79 || b == 83) = false ∧ (b == 64 || b == 65) = false) ∧
    ((b == 20 || b == 60 || b == 61 || b == 62 || b == 77 || b == 78 || b == 79 || b == 83) = true → (b == 64 || b == 65) = false) := by
  by_cases c14 : b = 14
  · subst c14; revert m; decide
  · have hm : m = false := by simpa using mt h c14
    subst hm
    by_cases n2 : b = 2
    · subst n2; decide
    by_cases n32 : b = 32
    · subst n32; decide
    by_cases n72 : b = 72
    · subst n72; decide
    by_cases n73 : b = 73
    · subst n73; decide
    by_cases n20 : b = 20
    · subst n20; decide
    by_cases n60 : b = 60
    · subst n60; decide
    by_cases n61 : b = 61
    · subst n61; decide
    by_cases n62 : b = 62
    · subst n62; decide
    by_cases n77 : b = 77
    · subst n77; decide
    by_cases n78 : b = 78
    · subst n78; decide
    by_cases n79 : b = 79
    · subst n79; decide
    by_cases n83 : b = 83
    · subst n83; decide
    by_cases n64 : b = 64
    · subst n64; decide
    by_cases n65 : b = 65
    · subst n65; decide
    simp [c14, n2, n32, n72, n73, n20, n60, n61, n62, n77, n78, n79, n83, n64, n65]

theorem occ_cons (ks : List W) (a : W) (L : List W) (d : Nat) : occ ks (a :: L) d = ((d == 0 && ks.contains a) || occ ks L (dep a d)) := rfl

theorem t517_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L : List W) (i d f : UInt64), TokIn t e i L → L.length < n → d.toNat + L.length < 16777216 →
    t517 n t e i d f = f ||| fl L d.toNat
  | 0, _, _, _, _, _, h, _ => by omega
  | n + 1, [], i, d, f, h, _, _ => by
    have h : i = e := h
    subst h; rw [t517, ite_eq_right (UInt64.lt_irrefl i)]; simp [fl, occ]
  | n + 1, a :: L, i, d, f, h, hn, hd => by
    simp only [List.length_cons] at hn hd
    have e1 := t502_eq T h (d := d) (by omega); have e2 := dep_le a d.toNat
    have hm : t2 t i (t0 t i) = if a = MATCH then 1 else 0 := by rw [t2_eq t i _ T h.2.1 h.2.2.1, ← h.2.2.2.1]
    have o := fun (c : UInt64) (h1 : c ≠ 5) (h2 : c ≠ 14) => h.one T c h1 h2
    have m14 : a = MATCH → bget t i = 14 := by rintro rfl; have := h.head; simpa [MATCH] using this.symm
    rw [t517, ite_eq_left h.lt]; dsimp only
    rw [t517_sound T n L _ _ _ h.2.2.2.2 (by omega) (by rw [e1]; omega), e1]
    unfold fl
    have h0 : (d == 0) = (d.toNat == 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt64.toNat_inj.1 h⟩
    have x1 : ([[LET]] : List W).contains a = (bget t i == 2) := by
      rw [Bool.eq_iff_iff]; simp [LET, o 2 (by decide) (by decide)]
    have x2 : ([[32], MATCH, [72], [73]] : List W).contains a = (bget t i == 32 || bget t i == 72 || bget t i == 73 || (a == MATCH)) := by
      rw [Bool.eq_iff_iff]; simp [o 32 (by decide) (by decide), o 72 (by decide) (by decide), o 73 (by decide) (by decide)]
      generalize (bget t i = 32) = p, (bget t i = 72) = q, (bget t i = 73) = r, (a = MATCH) = m
      by_cases p <;> by_cases q <;> by_cases r <;> by_cases m <;> simp [*]
    have x3 : LT.contains a = (bget t i == 20 || bget t i == 60 || bget t i == 61 || bget t i == 62 || bget t i == 77 || bget t i == 78 || bget t i == 79 || bget t i == 83) := by
      rw [Bool.eq_iff_iff]
      simp [LT, o 20 (by decide) (by decide), o 60 (by decide) (by decide), o 61 (by decide) (by decide), o 62 (by decide) (by decide), o 77 (by decide) (by decide), o 78 (by decide) (by decide), o 79 (by decide) (by decide),
        o 83 (by decide) (by decide), or_assoc]
    have x4 : ([[64], [65]] : List W).contains a = (bget t i == 64 || bget t i == 65) := by
      rw [Bool.eq_iff_iff]; simp [o 64 (by decide) (by decide), o 65 (by decide) (by decide)]
    have m14' : (a == MATCH) = true → bget t i = 14 := fun h => m14 (by simpa using h)
    have hm' : t2 t i (t0 t i) = if (a == MATCH) = true then 1 else 0 := by rw [hm]; simp
    simp only [occ_cons, x1, x2, x3, x4, hm']
    clear x1 x2 x3 x4 hm hm' o e1 e2 h m14
    generalize bget t i = b at m14' ⊢; generalize (a == MATCH) = m at m14' ⊢
    have w := cls b m m14'
    by_cases d0 : d.toNat = 0
    · have d1 : (d == 0) = true := by rw [h0]; simpa using d0
      have d2 : (d.toNat == 0) = true := by simpa using d0
      simp only [d1, d2, ite_true, Bool.true_and]
      exact fl_or _ _ _ _ _ _ _ _ _ _ w.1 w.2.1 w.2.2.1 w.2.2.2
    · have d1 : (d == 0) = false := by rw [h0]; simpa using d0
      have d2 : (d.toNat == 0) = false := by simpa using d0
      simp only [d1, d2, Bool.false_and]
      exact fl_or _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)
end SmlSpec
