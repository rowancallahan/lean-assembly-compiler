/- Nano/Lexer/SmlSound4: the code of the small forms (Nano/Lexer/Sml2.lean) against `SmlSpec`, part 4: `only`, and `body`, the walk with a stack (`t519_sound`). -/
import Nano.Lexer.SmlSound3
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

theorem wordAt' (T : t.length < 16777216) {e i : UInt64} {L : List W} (h : TokIn t e i L) {c : UInt64} (c0 : c ≠ 0) (c5 : c ≠ 5) (c14 : c ≠ 14) :
    ((if i < e then bget t i else 0) == c) = true ↔ L.head? = some [c] := by
  constructor
  · intro x; obtain ⟨L', rfl, -⟩ := (wordAt T h c0 c5 c14).1 x; rfl
  · intro x
    cases L with
    | nil => cases x
    | cons a L => simp only [List.head?_cons, Option.some.injEq] at x; subst x; rw [ite_eq_left h.lt, (h.one T c c5 c14).1 rfl]; simp
theorem step1 (T : t.length < 16777216) {e i c : UInt64} {L : List W} (c5 : c ≠ 5) (c14 : c ≠ 14) (h : TokIn t e i ([c] :: L)) : t0 t i = i + 1 ∧ bget t i = c ∧ TokIn t e (i + 1) L := by
  have hc := (h.one T c c5 c14).1 rfl
  have e1 := (t0_one t i T h.1 (hc ▸ c5) (hc ▸ c14)).1
  have e2 : t0 t i = i + 1 := UInt64.toNat_inj.1 (by rw [e1, add1 (by have := h.1; omega)])
  exact ⟨e2, hc, e2 ▸ h.2.2.2.2⟩
theorem consm {e i m : UInt64} {a : W} {L A : List W} (h : TokIn t e i (a :: L)) (h2 : TokIn t m (t0 t i) A) : TokIn t m i (a :: A) := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h2⟩

/-- `p'` stands for the token `p` where only these words matter -/
def PW (p' : UInt64) (p : W) : Prop := ∀ k : UInt64, k ≠ 0 → k ≠ 5 → k ≠ 14 → (p = [k] ↔ p' = k)
theorem t518_sound (T : t.length < 16777216) {e x y : UInt64} (hxy : x.toNat ≤ y.toNat) (hy : y.toNat ≤ t.length) : ∀ (n : Nat) (L : List W) (i p' : UInt64) (p : W), TokIn t e i L → PW p' p → L.length < n →
    ((t518 n t e x y p' i == 1) = true ↔ only (slice t x.toNat y.toNat) p L = true)
  | 0, _, _, _, _, _, _, h => by omega
  | n + 1, [], i, _, _, h, _, _ => by
    have h : i = e := h
    subst h; rw [t518, ite_eq_right (UInt64.lt_irrefl i)]; simp [only]
  | n + 1, a :: L, i, p', p, h, hp, hn => by
    have s := same T h hxy hy
    have tl := h.2.2.2.2
    have ih := t518_sound T hxy hy n L (t0 t i) (bget t i) a tl (fun k _ k5 k14 => h.one T k k5 k14) (by simp at hn; omega)
    have w := fun (c : UInt64) (c0 : c ≠ 0) (c5 : c ≠ 5) (c14 : c ≠ 14) => wordAt' T tl c0 c5 c14
    rw [t518, ite_eq_left h.lt]; dsimp only
    generalize hk : (if t0 t i < e then bget t (t0 t i) else 0) = k at w ⊢
    have w33 := w 33 (by decide) (by decide) (by decide); have w64 := w 64 (by decide) (by decide) (by decide); have w65 := w 65 (by decide) (by decide) (by decide)
    have w13 := w 13 (by decide) (by decide) (by decide); have w9 := w 9 (by decide) (by decide) (by decide)
    have p32 := hp 32 (by decide) (by decide) (by decide); have p64 := hp 64 (by decide) (by decide) (by decide); have p65 := hp 65 (by decide) (by decide) (by decide)
    have p66 := hp 66 (by decide) (by decide) (by decide); have p2 := hp 2 (by decide) (by decide) (by decide)
    have bb : BB.contains p = (p' == 32 || p' == 64 || p' == 65 || p' == 66) := by rw [Bool.eq_iff_iff]; simp [BB, p32, p64, p65, p66, or_assoc]
    have be : (L.head?.any fun x => BE.contains x) = (k == 33 || k == 64 || k == 65 || k == 13) := by
      rw [Bool.eq_iff_iff]
      cases hL : L.head? with
      | none => rw [hL] at w33 w64 w65 w13; simp at w33 w64 w65 w13; simp [w33, w64, w65, w13]
      | some z => rw [hL] at w33 w64 w65 w13; simp at w33 w64 w65 w13; simp [BE, w33, w64, w65, w13, or_assoc]
    have bl : (p == [LET]) = (p' == 2) := by rw [Bool.eq_iff_iff]; simp [LET, p2]
    have b9 : (L.head? == some [9]) = (k == 9) := by rw [Bool.eq_iff_iff]; rw [w9]; simp
    simp only [only, bb, be, bl, b9]
    clear w w33 w64 w65 w13 w9 p32 p64 p65 p66 p2 bb be bl b9 hp hk
    by_cases c : a = slice t x.toNat y.toNat
    · rw [show (a != slice t x.toNat y.toNat) = false by simpa using c]
      simp only [s.2 c, ite_true, Bool.false_or]
      by_cases q : (p' == 32 || p' == 64 || p' == 65 || p' == 66) = true
      · have q' : ((if p' == 32 then k1 else if p' == 64 then k1 else if p' == 65 then k1 else if p' == 66 then 1 else 0) == 1) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq] at q; rcases q with ((q | q) | q) | q <;> subst q <;> decide
        have q2 : (p' == 2) = false := by simp only [Bool.or_eq_true, beq_iff_eq] at q; rcases q with ((q | q) | q) | q <;> subst q <;> decide
        rw [ite_eq_left q']; simp only [q, q2, Bool.true_and, Bool.false_and, Bool.or_false]
        by_cases r : (k == 33 || k == 64 || k == 65 || k == 13) = true
        · have r' : ((if k == 33 then k1 else if k == 64 then k1 else if k == 65 then k1 else if k == 13 then 1 else 0) == 1) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq] at r; rcases r with ((r | r) | r) | r <;> subst r <;> decide
          rw [ite_eq_left r', r, ih]; simp
        · have r' : ¬ ((if k == 33 then k1 else if k == 64 then k1 else if k == 65 then k1 else if k == 13 then 1 else 0) == 1) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, not_or] at r; simp [r]
          rw [ite_eq_right r']; simp only [Bool.not_eq_true] at r; simp [r]
      · have q' : ¬ ((if p' == 32 then k1 else if p' == 64 then k1 else if p' == 65 then k1 else if p' == 66 then 1 else 0) == 1) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at q; simp [q]
        rw [ite_eq_right q']; simp only [Bool.not_eq_true] at q; simp only [q, Bool.false_and, Bool.false_or]
        by_cases r : p' = 2 <;> by_cases r2 : k = 9 <;> simp_all
    · have s' := mt s.1 c
      have ne : (a != slice t x.toNat y.toNat) = true := by simpa using c
      rw [ite_eq_right s']; simp only [ne, Bool.true_or, Bool.true_and]
      simpa using ih

/-! ### the stack -/
theorem bget_app {s X : Buf} {k : UInt64} (h : k.toNat < s.length) : bget (s ++ X) k = bget s k := by
  rw [BufL.bget_eq_getD, BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem bget_new {s X : Buf} {a b c : UInt64} (h : s.length < 2 ^ 63) :
    bget (s ++ ([a, b, c] ++ X)) (bsize s) = a ∧ bget (s ++ ([a, b, c] ++ X)) (bsize s + 1) = b ∧ bget (s ++ ([a, b, c] ++ X)) (bsize s + 2) = c ∧ (bsize s).toNat = s.length ∧ (bsize s + 1).toNat = s.length + 1 ∧ (bsize s + 2).toNat = s.length + 2 := by
  have h0 : (bsize s).toNat = s.length := by simp only [bsize]; simp; omega
  have h1 : (bsize s + 1).toNat = s.length + 1 := by rw [UInt64.toNat_add, h0]; simp; omega
  have h2 : (bsize s + 2).toNat = s.length + 2 := by rw [UInt64.toNat_add, h0]; simp; omega
  refine ⟨?_, ?_, ?_, h0, h1, h2⟩
  · rw [BufL.bget_eq_getD, h0]; simp [List.getD_eq_getElem?_getD]
  · rw [BufL.bget_eq_getD, h1]; simp [List.getD_eq_getElem?_getD]
  · rw [BufL.bget_eq_getD, h2]; simp [List.getD_eq_getElem?_getD]

theorem body_plain {a : W} (h : a ≠ [2]) (f : Nat) (L : List W) : body (f + 1) (a :: L) = (body f L).map (a :: ·) := by
  rw [body.eq_def]; split <;> simp_all
theorem body_let (f : Nat) (L : List W) : body (f + 1) ([2] :: L) = match L with
    | [6] :: r => (match tup r with
      | some (a :: b :: c :: ns, [9] :: r1) =>
        let (E, r2) := upTo [[13]] r1 0
        if r2.head? = some [13] ∧ occ [[LET]] E 0 = false ∧ dist (a :: b :: c :: ns) = true then (body f E).bind fun E => (body f r2.tail).map fun S => [[LET], [6], a, [15], U, [7], [9]] ++ E ++ [[13]] ++ lets (b :: c :: ns) ++ S
        else none
      | _ => (body f r).map ([[LET], [6]] ++ ·))
    | c :: [9] :: r =>
      let (E, r2) := upTo [[13]] r 0
      if isNm c ∧ occ [[LET], [32], MATCH, [72], [73]] E 0 = false ∧ occ LT E 0 = true ∧ occ [[64], [65]] E 0 = false then
        if r2.head? = some [13] ∧ only c [] r2 then (body f E).bind fun E => (body f r2).map fun S => [[LET], c, [8], [113], [9]] ++ E ++ S else none
      else (body f r).map ([[LET], c, [9]] ++ ·)
    | _ => (body f L).map ([2] :: ·) := by
  split
  · rw [body]; rfl
  · rename_i c r h
    rw [body]
    exact h
  · rename_i h1 h2
    rw [body]
    · exact fun r _ e => h1 r e
    · exact fun c r _ e => h2 c r e

theorem body_cmp {c : W} (hc : c ≠ [6]) (f : Nat) (r : List W) : body (f + 1) ([2] :: c :: [9] :: r) =
    let (E, r2) := upTo [[13]] r 0
    if isNm c ∧ occ [[LET], [32], MATCH, [72], [73]] E 0 = false ∧ occ LT E 0 = true ∧ occ [[64], [65]] E 0 = false then
      if r2.head? = some [13] ∧ only c [] r2 then (body f E).bind fun E => (body f r2).map fun S => [[LET], c, [8], [113], [9]] ++ E ++ S else none
    else (body f r).map ([[LET], c, [9]] ++ ·) := by
  rw [body]; exact hc

theorem upTo_len (ks : List W) (L : List W) (d : Nat) : (upTo ks L d).1.length + (upTo ks L d).2.length = L.length := by
  have := congrArg List.length (upTo_app ks L d); rw [List.length_append] at this; exact this.symm
theorem ks13 (a : W) : (([[13]] : List W).contains a = true ∨ a = [7]) ↔ (a = [13] ∨ a = [13] ∨ a = [7]) := by simp

theorem tup_len : ∀ {L w R : List W}, tup L = some (w, R) → R.length + 2 ≤ L.length
  | [], _, _, h => by simp [tup] at h
  | [a], _, _, h => by simp [tup] at h
  | a :: b :: L, w, R, h => by
    rw [tup_cons] at h
    split at h
    · rename_i r heq
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨w', r'⟩, h1, h2⟩ := h; simp only [Prod.mk.injEq] at h2; obtain ⟨-, rfl⟩ := h2
        have := tup_len h1; have := congrArg List.length heq; simp at *; omega
      · cases h
    · rename_i r heq
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; have := congrArg List.length heq; simp at *; omega
      · cases h
    · cases h

theorem u3 (o : W) : t260 3 2417160 o = o ++ [8, 113, 9] := by simp [t260, t26, bpush]
theorem occ_split : ∀ (L : List W) (d : Nat), occ [[LET], [32], MATCH, [72], [73]] L d = false ↔ (occ [[LET]] L d = false ∧ occ [[32], MATCH, [72], [73]] L d = false)
  | [], _ => by simp [occ]
  | a :: L, d => by
    have ih := occ_split L (dep a d)
    simp only [occ_cons, Bool.or_eq_false_iff, ih, Bool.and_eq_false_iff, List.contains_cons, List.contains_nil, Bool.or_false]
    by_cases d0 : (d == 0) = false <;> simp_all <;> constructor <;> (intro h; simp_all)

/-- the walk over the tokens `L` of the region on top of the stack -/
theorem t519_run (T : t.length < 16777216) (f : Nat) : ∀ (L : List W) (n : Nat) (i k : UInt64) (s o : Buf), TokIn t (bget s (k + 1)) i L → (bget s (k + 1)).toNat ≤ t.length → (k + 1).toNat < s.length →
    s.length + 3 * L.length < 2 ^ 60 → L.length < f → t519 n t i s k o ≠ [] →
    ∃ R n' X, body f L = some R ∧ X.length ≤ 3 * L.length ∧ t519 n t i s k o = t519 n' t (bget s (k + 1)) (s ++ X) k (o ++ R.flatten) := by
  induction f using Nat.strongRecOn with
  | _ f IH =>
  intro L n i k s o h hr hk hs hf hne
  obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
  cases L with
  | nil => have h : i = _ := h; exact ⟨[], n, [], rfl, by simp, by rw [← h]; simp⟩
  | cons a L =>
  cases n with
  | zero => exact absurd rfl hne
  | succ n =>
  simp only [List.length_cons] at hs hf
  -- one or more tokens `A` go through as they are
  have go : ∀ (A L' : List W) (i' : UInt64) (o' : Buf) (g : Nat), g < f + 1 → TokIn t (bget s (k + 1)) i' L' → L'.length < g → L'.length ≤ L.length → o' = o ++ A.flatten → t519 n t i' s k o' ≠ [] →
      ∃ R n' X, (body g L').map (A ++ ·) = some R ∧ X.length ≤ 3 * (L.length + 1) ∧ t519 n t i' s k o' = t519 n' t (bget s (k + 1)) (s ++ X) k (o ++ R.flatten) := by
    intro A L' i' o' g hg h' hl hl2 ho hn'
    obtain ⟨R, n', X, r1, r2, r3⟩ := IH g hg L' n i' k s o' h' hr hk (by omega) hl hn'
    exact ⟨A ++ R, n', X, by rw [r1]; rfl, by omega, by rw [r3, ho]; simp⟩
  -- a region on top of the stack, and its `;`
  have inner : ∀ (E r3 : List W) (z a1 p : UInt64) (o1 : Buf), TokIn t z a1 E → TokIn t (bget s (k + 1)) z ([13] :: r3) → E.length + r3.length + 1 ≤ L.length → t519 n t a1 (t26 (t26 (t26 s k) z) p) (bsize s) o1 ≠ [] →
      ∃ R1 m X1, body f E = some R1 ∧ X1.length ≤ 3 * E.length ∧ t519 n t a1 (t26 (t26 (t26 s k) z) p) (bsize s) o1 =
        t519 m t (z + 1) (s ++ ([k, z, p] ++ X1)) k (if p == 0 then t26 (o1 ++ R1.flatten) 13 else t516 16777216 t p (t26 (o1 ++ R1.flatten) 13)) := by
    intro E r3 z a1 p o1 hE hz hl hn'
    have es : t26 (t26 (t26 s k) z) p = s ++ [k, z, p] := by simp [t26, bpush]
    rw [es] at hn' ⊢
    obtain ⟨-, b1, -, b0, b01, -⟩ := bget_new (s := s) (X := []) (a := k) (b := z) (c := p) (by omega)
    rw [List.append_nil] at b1
    obtain ⟨R1, n', X1, r1, r2, r3'⟩ := IH f (by omega) E n a1 (bsize s) (s ++ [k, z, p]) o1 (by rw [b1]; exact hE) (by rw [b1]; exact Nat.le_of_lt hz.1) (by rw [b01]; simp) (by simp; omega) (by omega) hn'
    rw [b1] at r3'
    cases n' with
    | zero => rw [r3'] at hn'; exact absurd rfl hn'
    | succ m =>
      refine ⟨R1, m, X1, r1, r2, ?_⟩
      obtain ⟨d0, d1, d2, -, -, -⟩ := bget_new (s := s) (X := X1) (a := k) (b := z) (c := p) (by omega)
      have nz : ¬ (bsize s == 0) = true := by
        intro x; have := congrArg UInt64.toNat (beq_iff_eq.1 x); rw [b0] at this; simp at this; rw [this] at hk; simp at hk
      rw [r3', List.append_assoc, t519]; dsimp only
      rw [d1, ite_eq_right (UInt64.lt_irrefl z), ite_eq_right nz, d0, d2]
  have tail : ∀ (g : Nat) (r3 : List W) (Y : Buf) (m : Nat) (i' : UInt64) (o2 : Buf), g < f + 1 → TokIn t (bget s (k + 1)) i' r3 → r3.length < g → Y.length + 3 * r3.length ≤ 3 * (L.length + 1) → t519 m t i' (s ++ Y) k o2 ≠ [] →
      ∃ R2 n' X, body g r3 = some R2 ∧ X.length ≤ 3 * (L.length + 1) ∧ t519 m t i' (s ++ Y) k o2 = t519 n' t (bget s (k + 1)) (s ++ X) k (o2 ++ R2.flatten) := by
    intro g r3 Y m i' o2 hg h' hl hY hn'
    have e := bget_app (X := Y) hk
    obtain ⟨R, n', X, r1, r2, r3'⟩ := IH g hg r3 m i' k (s ++ Y) o2 (by rw [e]; exact h') (by rw [e]; exact hr) (by rw [List.length_append]; omega) (by rw [List.length_append]; omega) hl hn'
    exact ⟨R, n', Y ++ X, r1, by simp; omega, by rw [r3', e, List.append_assoc]⟩
  have two := h.one T 2 (by decide) (by decide)
  rw [t519] at hne ⊢; dsimp only at hne ⊢
  rw [ite_eq_left h.lt] at hne ⊢
  by_cases c2 : ¬ bget t i = 2
  · rw [ite_eq_right (by simpa using c2)] at hne ⊢
    rw [body_plain (mt two.1 c2)]
    exact go [a] L _ _ f (by omega) h.2.2.2.2 (by omega) (by omega) (by rw [tok_cp T h]; simp) hne
  have c2 := Decidable.not_not.1 c2
  have a2 := two.2 c2; subst a2
  obtain ⟨j1, -, h1⟩ := step1 T (by decide) (by decide) h
  rw [ite_eq_left (bT c2), j1] at hne ⊢
  have w6 := wordAt' T h1 (c := 6) (by decide) (by decide) (by decide)
  have i1 := add1_lt T h
  by_cases c6 : ((if i + 1 < bget s (k + 1) then bget t (i + 1) else 0) == 6) = true
  · -- `let (`
    rw [body_let]
    rw [ite_eq_left c6] at hne ⊢
    obtain ⟨L2, rfl⟩ : ∃ L2, L = [6] :: L2 := by
      have := w6.1 c6; cases L with
      | nil => cases this
      | cons b L2 => simp at this; subst this; exact ⟨L2, rfl⟩
    obtain ⟨j2, -, h2⟩ := step1 T (by decide) (by decide) h1
    simp only [List.length_cons] at hs hf go inner tail ⊢
    have hl2 : L2.length < 16777216 := len_lt T h2 hr
    have tq := t513_sound T hr 16777216 L2 (i + 1 + 1) 0 h2 hl2 (by simpa using hl2)
    have pre : TokIn t (i + 1 + 1) i [[2], [6]] := consm h (by rw [j1]; exact consm h1 (by rw [j2]; exact rfl))
    have plain : t519 n t (i + 1 + 1) s k (t6 16777216 t i (i + 1 + 1) o) ≠ [] → ∃ R n' X, (body f L2).map ([[LET], [6]] ++ ·) = some R ∧ X.length ≤ 3 * (L2.length + 1 + 1) ∧
        t519 n t (i + 1 + 1) s k (t6 16777216 t i (i + 1 + 1) o) = t519 n' t (bget s (k + 1)) (s ++ X) k (o ++ R.flatten) :=
      go [[2], [6]] L2 _ _ f (by omega) h2 (by omega) (by omega) (cp T pre (by have := h2.le; omega) o)
    cases ht : tup L2 with
    | none =>
      rw [ht] at tq; simp only at tq
      have q0 : ¬ ((if t513 16777216 t (bget s (k + 1)) (i + 1 + 1) 0 == 0 then 0 else if t513 16777216 t (bget s (k + 1)) (i + 1 + 1) 0 < bget s (k + 1) then bget t (t513 16777216 t (bget s (k + 1)) (i + 1 + 1) 0) else 0) == 9) = true := by rw [tq]; simp
      rw [ite_eq_right q0] at hne ⊢; exact plain hne
    | some x =>
    obtain ⟨w, R⟩ := x
    rw [ht] at tq; simp only [UInt64.toNat_zero, Nat.zero_add] at tq
    generalize hq : t513 16777216 t (bget s (k + 1)) (i + 1 + 1) 0 = q at tq hne ⊢
    by_cases w3 : ¬ 3 ≤ w.length
    · rw [ite_eq_right w3] at tq
      have q0 : ¬ ((if q == 0 then 0 else if q < bget s (k + 1) then bget t q else 0) == 9) = true := by rw [tq]; simp
      rw [ite_eq_right q0] at hne ⊢
      have := plain hne
      split
      · rename_i heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.1] at w3; simp at w3
      · exact this
    have w3 := Decidable.not_not.1 w3
    rw [ite_eq_left w3] at tq
    obtain ⟨hR, qz⟩ := tq
    have qz' : ¬ (q == 0) = true := by simpa using qz
    rw [ite_eq_right qz'] at hne ⊢
    have w9 := wordAt' T hR (c := 9) (by decide) (by decide) (by decide)
    by_cases c9 : ¬ ((if q < bget s (k + 1) then bget t q else 0) == 9) = true
    · rw [ite_eq_right c9] at hne ⊢
      have := plain hne
      split
      · rename_i heq; simp only [Option.some.injEq, Prod.mk.injEq] at heq; rw [heq.2] at w9; exact absurd (w9.2 rfl) c9
      · exact this
    have c9 := Decidable.not_not.1 c9
    rw [ite_eq_left c9] at hne ⊢
    obtain ⟨r1, rfl⟩ : ∃ r1, R = [9] :: r1 := by
      have := w9.1 c9; cases R with
      | nil => cases this
      | cons b R => simp at this; subst this; exact ⟨R, rfl⟩
    obtain ⟨a, b, c, ns, rfl⟩ : ∃ a b c ns, w = a :: b :: c :: ns := by
      match w, w3 with
      | a :: b :: c :: ns, _ => exact ⟨a, b, c, ns, rfl⟩
    obtain ⟨-, -, hr1⟩ := step1 T (by decide) (by decide) hR
    have lR : r1.length + 1 < 16777216 := by have := len_lt T hR hr; simpa using this
    have len2 := tup_len ht; simp only [List.length_cons] at len2
    obtain ⟨g1, g2⟩ := t501_sound T (c1 := 13) (c2 := 13) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ks13 16777216 r1 (q + 1) 0 hr1 (by omega) (by simp; omega)
    have ul := upTo_len [[13]] r1 0
    simp only [UInt64.toNat_zero] at g1 g2
    generalize hz : t501 16777216 t (bget s (k + 1)) 13 13 (q + 1) 0 = z at g1 g2 hne ⊢
    simp only
    generalize upTo [[13]] r1 0 = u at g1 g2 ul ⊢
    obtain ⟨E, r2⟩ := u
    simp only at g1 g2 ul ⊢
    have fE := t517_sound T 16777216 E (q + 1) 0 0 g1 (by omega) (by simp; omega)
    have h2' := h2
    have cd : ((if (if z < bget s (k + 1) then bget t z else 0) == 13 then (if t517 16777216 t z (q + 1) 0 0 &&& 1 == 0 then t515 16777216 t (i + 1 + 1) else 0) else 0) == 1) = true ↔
        (r2.head? = some [13] ∧ occ [[LET]] E 0 = false ∧ dist (a :: b :: c :: ns) = true) := by
      have d1 := wordAt' T g2 (c := 13) (by decide) (by decide) (by decide)
      have d2 : (t517 16777216 t z (q + 1) 0 0 &&& 1 == 0) = true ↔ occ [[LET]] E 0 = false := by
        rw [fE, UInt64.zero_or, beq_iff_eq]; exact fl_bits _ _ _ _
      have d3 := t515_sound T hr 16777216 L2 _ _ _ h2 ht hl2
      by_cases x1 : ((if z < bget s (k + 1) then bget t z else 0) == 13) = true
      · rw [ite_eq_left x1]
        by_cases x2 : (t517 16777216 t z (q + 1) 0 0 &&& 1 == 0) = true
        · rw [ite_eq_left x2, d3]; exact ⟨fun h => ⟨d1.1 x1, d2.1 x2, h⟩, fun h => h.2.2⟩
        · rw [ite_eq_right x2]; exact ⟨fun h => by simp at h, fun h => absurd (d2.2 h.2.1) x2⟩
      · rw [ite_eq_right x1]; exact ⟨fun h => by simp at h, fun h => absurd (d1.2 h.1) x1⟩
    by_cases x : ¬ (r2.head? = some [13] ∧ occ [[LET]] E 0 = false ∧ dist (a :: b :: c :: ns) = true)
    · rw [ite_eq_right (mt cd.1 x)] at hne; exact absurd rfl hne
    have x := Decidable.not_not.1 x
    rw [ite_eq_left (cd.2 x)] at hne ⊢; rw [ite_eq_left x]
    obtain ⟨r3, rfl⟩ : ∃ r3, r2 = [13] :: r3 := by
      have := x.1; cases r2 with
      | nil => cases this
      | cons b r2 => simp at this; subst this; exact ⟨r2, rfl⟩
    simp only [List.length_cons] at ul
    obtain ⟨-, -, hr3⟩ := step1 T (by decide) (by decide) g2
    -- the first name and the comma
    cases L2 with
    | nil => simp [tup] at ht
    | cons a0 L3 =>
    obtain ⟨-, ⟨-, e⟩ | ⟨b15, L4, w', rfl, h4, e, h5⟩⟩ := tup_at T h2 ht
    · simp at e
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    obtain ⟨j4, -, -⟩ := step1 T (by decide) (by decide) h2.2.2.2.2
    have lt4 : (t0 t (i + 1 + 1) + 1).toNat = (t0 t (i + 1 + 1)).toNat + 1 := add1_lt T h2.2.2.2.2
    have pre4 : TokIn t (t0 t (i + 1 + 1) + 1) i [[2], [6], a, [15]] := consm h (by rw [j1]; exact consm h1 (by rw [j2]; exact consm h2 (consm h2.2.2.2.2 (by rw [j4]; exact rfl))))
    obtain ⟨R1, m, X1, p1, p2, p3⟩ := inner E r3 z (q + 1) _ _ g1 g2 (by omega) hne
    rw [p3] at hne ⊢
    simp only [List.length_cons] at len2 hs hf tail ⊢
    have pz : ¬ (t0 t (i + 1 + 1) + 1 == 0) = true := by
      intro x; have := congrArg UInt64.toNat (beq_iff_eq.1 x); rw [lt4] at this; simp at this
    rw [ite_eq_right pz, cp T pre4 (by have := h5.le; omega), u7, t516_sound T 16777216 L4 _ _ _ _ h5 h4 (by simp) (by have := len_lt T h5 hr; omega)] at hne ⊢
    obtain ⟨R2, n', X, q1, q2, q3⟩ := tail f r3 _ m (z + 1) _ (by omega) hr3 (by omega) (by rw [show ([k, z, t0 t (i + 1 + 1) + 1] ++ X1).length = X1.length + 3 by simp; try omega]; omega) hne
    refine ⟨_, n', X, by rw [p1]; simp only [Option.bind_some, List.tail_cons, q1, Option.map_some]; rfl, q2, ?_⟩
    rw [q3]; simp [t26, bpush, LET, List.append_assoc]
  · -- `let` and something else
    rw [ite_eq_right c6] at hne ⊢
    have n6 : ∀ r, L ≠ [6] :: r := fun r e => by subst e; exact c6 (w6.2 rfl)
    have plain1 : t519 n t (i + 1) s k (t26 o 2) ≠ [] → ∃ R n' X, (body f L).map ([2] :: ·) = some R ∧ X.length ≤ 3 * (L.length + 1) ∧
        t519 n t (i + 1) s k (t26 o 2) = t519 n' t (bget s (k + 1)) (s ++ X) k (o ++ R.flatten) :=
      go [[2]] L _ _ f (by omega) h1 (by omega) (by omega) (by simp [t26, bpush])
    cases L with
    | nil =>
      have e1 : i + 1 = bget s (k + 1) := h1
      have q0 : ¬ ((if (if i + 1 < bget s (k + 1) then t0 t (i + 1) else bget s (k + 1)) < bget s (k + 1) then bget t (if i + 1 < bget s (k + 1) then t0 t (i + 1) else bget s (k + 1)) else 0) == 9) = true := by
        rw [e1]; simp
      rw [ite_eq_right q0] at hne ⊢; rw [body_let]; exact plain1 hne
    | cons c L2 =>
    rw [ite_eq_left h1.lt] at hne ⊢
    have h2 := h1.2.2.2.2
    have w9 := wordAt' T h2 (c := 9) (by decide) (by decide) (by decide)
    by_cases c9 : ¬ ((if t0 t (i + 1) < bget s (k + 1) then bget t (t0 t (i + 1)) else 0) == 9) = true
    · rw [ite_eq_right c9] at hne ⊢
      have := plain1 hne
      rw [body_let]; split
      · rename_i heq; exact absurd heq (n6 _)
      · rename_i heq; rw [(List.cons.inj heq).2] at w9; exact absurd (w9.2 rfl) c9
      · exact this
    have c9 := Decidable.not_not.1 c9
    rw [ite_eq_left c9] at hne ⊢
    obtain ⟨r1, rfl⟩ : ∃ r1, L2 = [9] :: r1 := by
      have := w9.1 c9; cases L2 with
      | nil => cases this
      | cons b R => simp at this; subst this; exact ⟨R, rfl⟩
    have cn : c ≠ [6] := fun e => n6 _ (by rw [e])
    obtain ⟨j9, -, hr1⟩ := step1 T (by decide) (by decide) h2
    simp only [List.length_cons] at hs hf go inner tail ⊢
    have lR : r1.length < 16777216 := len_lt T hr1 hr
    obtain ⟨g1, g2⟩ := t501_sound T (c1 := 13) (c2 := 13) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ks13 16777216 r1 (t0 t (i + 1) + 1) 0 hr1 (by omega) (by simp; omega)
    have ul := upTo_len [[13]] r1 0
    simp only [UInt64.toNat_zero] at g1 g2
    have pre : TokIn t (t0 t (i + 1) + 1) i [[2], c, [9]] := consm h (by rw [j1]; exact consm h1 (consm h2 (by rw [j9]; exact rfl)))
    have pre2 : TokIn t (t0 t (i + 1)) i [[2], c] := consm h (by rw [j1]; exact consm h1 rfl)
    have plain : t519 n t (t0 t (i + 1) + 1) s k (t6 16777216 t i (t0 t (i + 1) + 1) o) ≠ [] → ∃ R n' X, (body f r1).map ([[LET], c, [9]] ++ ·) = some R ∧ X.length ≤ 3 * (r1.length + 1 + 1 + 1) ∧
        t519 n t (t0 t (i + 1) + 1) s k (t6 16777216 t i (t0 t (i + 1) + 1) o) = t519 n' t (bget s (k + 1)) (s ++ X) k (o ++ R.flatten) :=
      go [[2], c, [9]] r1 _ _ f (by omega) hr1 (by omega) (by omega) (cp T pre (by have := hr1.le; omega) o)
    rw [body_cmp cn]
    generalize hz : t501 16777216 t (bget s (k + 1)) 13 13 (t0 t (i + 1) + 1) 0 = z at g1 g2 hne ⊢
    simp only
    generalize upTo [[13]] r1 0 = u at g1 g2 ul ⊢
    obtain ⟨E, r2⟩ := u
    simp only at g1 g2 ul ⊢
    have fE := t517_sound T 16777216 E _ 0 0 g1 (by omega) (by simp; omega)
    have lc := h1.2.1; have lc2 := h1.2.2.1
    have cf : ((if bget t (i + 1) == 14 then t517 16777216 t z (t0 t (i + 1) + 1) 0 0 else 0) == 4) = true ↔
        (isNm c = true ∧ occ [[LET], [32], MATCH, [72], [73]] E 0 = false ∧ occ LT E 0 = true ∧ occ [[64], [65]] E 0 = false) := by
      have d2 : (t517 16777216 t z (t0 t (i + 1) + 1) 0 0 == 4) = true ↔ (occ [[LET]] E 0 = false ∧ occ [[32], MATCH, [72], [73]] E 0 = false ∧ occ LT E 0 = true ∧ occ [[64], [65]] E 0 = false) := by
        rw [fE, UInt64.zero_or, beq_iff_eq]; exact fl_4 _ _ _ _
      have nm := isNm_iff h1
      by_cases c14 : bget t (i + 1) = 14
      · rw [ite_eq_left (bT c14), d2, occ_split]; simp [nm.2 c14, and_assoc]
      · rw [ite_eq_right (by simpa using c14)]; exact ⟨fun h => by simp at h, fun h => absurd (nm.1 h.1) c14⟩
    by_cases x : ¬ (isNm c = true ∧ occ [[LET], [32], MATCH, [72], [73]] E 0 = false ∧ occ LT E 0 = true ∧ occ [[64], [65]] E 0 = false)
    · rw [ite_eq_right (mt cf.1 x)] at hne ⊢; rw [ite_eq_right x]; exact plain hne
    have x := Decidable.not_not.1 x
    rw [ite_eq_left (cf.2 x)] at hne ⊢; rw [ite_eq_left x]
    have co : ((if (if z < bget s (k + 1) then bget t z else 0) == 13 then t518 16777216 t (bget s (k + 1)) (i + 1) (t0 t (i + 1)) 0 z else 0) == 1) = true ↔ (r2.head? = some [13] ∧ only c [] r2 = true) := by
      have d1 := wordAt' T g2 (c := 13) (by decide) (by decide) (by decide)
      have d2 := t518_sound T (x := i + 1) (y := t0 t (i + 1)) (by omega) lc2 16777216 r2 z 0 [] g2 (fun k k0 _ _ => by simp [Ne.symm k0]) (by omega)
      rw [← h1.2.2.2.1] at d2
      by_cases x1 : ((if z < bget s (k + 1) then bget t z else 0) == 13) = true
      · rw [ite_eq_left x1, d2]; exact ⟨fun h => ⟨d1.1 x1, h⟩, fun h => h.2⟩
      · rw [ite_eq_right x1]; exact ⟨fun h => by simp at h, fun h => absurd (d1.2 h.1) x1⟩
    by_cases y : ¬ (r2.head? = some [13] ∧ only c [] r2 = true)
    · rw [ite_eq_right (mt co.1 y)] at hne; exact absurd rfl hne
    have y := Decidable.not_not.1 y
    rw [ite_eq_left (co.2 y)] at hne ⊢; rw [ite_eq_left y]
    obtain ⟨r3, rfl⟩ : ∃ r3, r2 = [13] :: r3 := by
      have := y.1; cases r2 with
      | nil => cases this
      | cons b r2 => simp at this; subst this; exact ⟨r2, rfl⟩
    simp only [List.length_cons] at ul
    obtain ⟨-, -, hr3⟩ := step1 T (by decide) (by decide) g2
    obtain ⟨R1, m, X1, p1, p2, p3⟩ := inner E r3 z (t0 t (i + 1) + 1) _ _ g1 g2 (by omega) hne
    rw [p3] at hne ⊢
    rw [ite_eq_left (by rfl), cp T pre2 (by omega), u3] at hne ⊢
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨R2, n', X, q1, q2, q3⟩ := tail g r3 _ m (z + 1) _ (by omega) hr3 (by omega) (by rw [show ([k, z, 0] ++ X1).length = X1.length + 3 by simp; try omega]; omega) hne
    refine ⟨_, n', X, by rw [p1, body_plain (by decide), q1]; rfl, q2, ?_⟩
    rw [q3]; simp [t26, bpush, LET, List.append_assoc]

/-- **`t519` on the tokens `L` from `i` to `e`: if it gives anything, it is `body`'s text** -/
theorem t519_sound (T : t.length < 16777216) {e i : UInt64} (he : e.toNat ≤ t.length) {L : List W} (n : Nat) (o : Buf) (h : TokIn t e i L) (hne : t519 n t i [0, e, 0] 0 o ≠ []) :
    ∃ R, body (L.length + 1) L = some R ∧ t519 n t i [0, e, 0] 0 o = o ++ R.flatten := by
  have b : bget ([0, e, 0] : Buf) (0 + 1) = e := rfl
  obtain ⟨R, n', X, r1, -, r3⟩ := t519_run T (L.length + 1) L n i 0 [0, e, 0] o h he (show 1 < 3 by decide) (by have := len_lt T h he; simp; omega) (by omega) hne
  rw [b] at r3
  refine ⟨R, r1, ?_⟩
  cases n' with
  | zero => rw [r3] at hne; exact absurd rfl hne
  | succ m =>
    rw [r3, t519]; dsimp only
    rw [show bget ([0, e, 0] ++ X) (0 + 1) = e from rfl, ite_eq_right (UInt64.lt_irrefl e), ite_eq_left (by rfl)]
end SmlSpec
