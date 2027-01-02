/- Nano/Lexer/SmlSound10: the code of the small forms (Nano/Lexer/Sml.lean) against `SmlSpec`, part 10: the pairs of a text with hidden structures (`t552_sound`). -/
import Nano.Lexer.SmlSound8
import Nano.Lexer.SmlLen
namespace SmlSpec
open C DsSpec FunSpec CtrSpec
variable {t : Buf}

/-! ### brackets -/
theorem t546_sound (T : t.length < 16777216) {e i : UInt64} {a : W} {L : List W} (h : TokIn t e i (a :: L)) :
    t546 (bget t i) = if opB a = true then 1 else if clB a = true then 2 else 0 := by
  have o := fun c (h5 : c ≠ 5) (h14 : c ≠ 14) => h.one T c h5 h14
  have e1 : opB a = (bget t i == 6 || bget t i == 30 || bget t i == 100 || bget t i == 102) := by
    unfold opB; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq]
    rw [o 6 (by decide) (by decide), o 30 (by decide) (by decide), o 100 (by decide) (by decide), o 102 (by decide) (by decide)]
  have e2 : clB a = (bget t i == 7 || bget t i == 31 || bget t i == 101 || bget t i == 103) := by
    unfold clB; rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, beq_iff_eq]
    rw [o 7 (by decide) (by decide), o 31 (by decide) (by decide), o 101 (by decide) (by decide), o 103 (by decide) (by decide)]
  rw [e1, e2, t546]
  generalize bget t i = b
  by_cases c1 : b = 6; · simp [c1, k1]
  by_cases c2 : b = 30; · simp [c2, k1]
  by_cases c3 : b = 100; · simp [c3, k1]
  by_cases c4 : b = 102; · simp [c4, k1]
  by_cases c5 : b = 7; · simp [c5]
  by_cases c6 : b = 31; · simp [c6]
  by_cases c7 : b = 101; · simp [c7]
  by_cases c8 : b = 103; · simp [c8]
  simp [c1, c2, c3, c4, c5, c6, c7, c8]

theorem t547_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L : List W) (i d : UInt64), TokIn t e i L → L.length < n → d.toNat + L.length < 16777216 →
    ((t547 n t e i d == 1) = true ↔ comma d.toNat L = true)
  | 0, _, _, _, _, h, _ => by omega
  | n + 1, [], i, d, h, _, _ => by have h : i = e := h; subst h; rw [t547, ite_eq_right (UInt64.lt_irrefl i)]; simp [comma]
  | n + 1, a :: L, i, d, h, hn, hd => by
    have tl := h.2.2.2.2
    simp only [List.length_cons] at hn hd
    have d0 : d.toNat = 0 ↔ d = 0 := ⟨fun h => UInt64.toNat_inj.1 (by simpa using h), fun h => by rw [h]; rfl⟩
    have d1 : (d + 1).toNat = d.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    rw [t547, ite_eq_left h.lt, comma]; dsimp only
    rw [t546_sound T h]
    by_cases o : opB a = true
    · rw [ite_eq_left o, ite_eq_left (by rfl), ite_eq_left o, ← d1]; exact t547_sound T n L _ _ tl (by omega) (by omega)
    rw [ite_eq_right o, ite_eq_right o]
    by_cases c : clB a = true
    · rw [ite_eq_left c, ite_eq_right (by decide), ite_eq_left (by rfl), ite_eq_left c]
      by_cases z : d = 0
      · rw [ite_eq_left (bT z), d0.2 z]; simp
      · have z' := mt d0.1 z
        have dm : (d - 1).toNat = d.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
        rw [ite_eq_right (by simpa using z), ← dm, t547_sound T n L _ _ tl (by omega) (by omega)]; simp [z']
    rw [ite_eq_right c, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right c]
    have o15 := h.one T 15 (by decide) (by decide)
    by_cases z : d = 0
    · rw [ite_eq_left (bT z)]
      by_cases k : bget t i = 15
      · rw [ite_eq_left (bT k), o15.2 k]; simp [z]
      · rw [ite_eq_right (by simpa using k), t547_sound T n L _ _ tl (by omega) (by omega)]; simp [mt o15.1 k]
    · rw [ite_eq_right (c := (d == 0) = true) (by simpa using z), ite_eq_right (by decide), t547_sound T n L _ _ tl (by omega) (by omega)]; simp [mt d0.1 z]

/-! ### the words that are written -/
theorem t548_sound (T : t.length < 16777216) {e : UInt64} : ∀ (n : Nat) (L w R : List W) (i : UInt64) (o : Buf), TokIn t e i L → tup L = some (w, R) → L.length < n →
    t548 n t i o = o ++ (parts w).flatten
  | 0, _, _, _, _, _, _, _, h => by omega
  | n + 1, [], _, _, _, _, _, hw, _ => by simp [tup] at hw
  | n + 1, a :: L, w, R, i, o, h, hw, hn => by
    obtain ⟨-, ⟨b, rfl⟩ | ⟨b, L', w', rfl, h1, rfl, h3⟩⟩ := tup_at T h hw
    · rw [t548]; dsimp only
      rw [b, ite_eq_right (by decide), tok_cp T h]
      simp [parts, LET, PT, t260, t26, bpush]
    · obtain ⟨c, w4, rfl⟩ := List.exists_cons_of_ne_nil (tup_ne h1)
      rw [t548]; dsimp only
      rw [ite_eq_left (bT b), tok_cp T h, t548_sound T n _ _ R _ _ h3 h1 (by simp at hn; omega)]
      simp [parts, LET, PT, PY, PZ, t260, t26, bpush]
theorem t549_sound : ∀ (n : Nat) (k : UInt64) (o : Buf), k.toNat ≤ n → t549 n k o = o ++ (List.replicate k.toNat ([101] : W)).flatten
  | 0, k, o, h => by have : k.toNat = 0 := by omega
                     rw [this]; simp [t549]
  | n + 1, k, o, h => by
    rw [t549]
    by_cases z : k = 0
    · subst z; simp
    · have k0 : k.toNat ≠ 0 := fun h => z (UInt64.toNat_inj.1 (by simpa using h))
      have dm : (k - 1).toNat = k.toNat - 1 := by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega))]; rfl
      rw [ite_eq_right (by simpa using z), t549_sound n (k - 1) _ (by omega), dm]
      obtain ⟨m, hm⟩ : ∃ m, k.toNat = m + 1 := ⟨k.toNat - 1, by omega⟩
      rw [hm, List.replicate_succ]; simp [t26, bpush]
theorem open_eq (o : Buf) : t550 o = o ++ ([[100], FA, [9]] : List W).flatten := by simp [t550, t260, t26, bpush, FA]
theorem next_eq (o : Buf) : t26 (t260 7 4292567080639503 o) 9 = o ++ ([[15], FB, [9]] : List W).flatten := by simp [t260, t26, bpush, FB]

/-! ### the stack -/
/-- the entry at `k` of `s` and those below are `st`; `B` bounds the counts -/
def Stk (t : Buf) (e : UInt64) (s : Buf) : List Fr → UInt64 → Nat → Prop
  | [], k, _ => k.toNat + 2 < s.length ∧ bget s (k + 1) = 2
  | .br n :: st, k, B => k.toNat + 2 < s.length ∧ bget s (k + 1) = 0 ∧ (bget s (k + 2)).toNat = n ∧ n ≤ B ∧ Stk t e s st (bget s k) B
  | .lt ns :: st, k, B => k.toNat + 2 < s.length ∧ bget s (k + 1) = 1 ∧ (∃ L R, TokIn t e (bget s (k + 2)) L ∧ tup L = some (ns, R)) ∧ Stk t e s st (bget s k) B
theorem kadd {s : Buf} {k : UInt64} (hs : s.length < 2 ^ 60) (h : k.toNat + 2 < s.length) : k.toNat < s.length ∧ (k + 1).toNat < s.length ∧ (k + 2).toNat < s.length := by
  have h1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have h2 : (k + 2).toNat = k.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  omega
theorem Stk.app {e : UInt64} {s : Buf} (hs : s.length < 2 ^ 60) (X : Buf) : ∀ {st : List Fr} {k : UInt64} {B B' : Nat}, B ≤ B' → Stk t e s st k B → Stk t e (s ++ X) st k B'
  | [], k, _, _, _, ⟨h1, h2⟩ => by obtain ⟨a, b, c⟩ := kadd hs h1; exact ⟨by rw [List.length_append]; omega, by rw [bget_app b]; exact h2⟩
  | .br n :: st, k, B, B', hB, ⟨h1, h2, h3, h4, h5⟩ => by
    obtain ⟨a, b, c⟩ := kadd hs h1
    exact ⟨by rw [List.length_append]; omega, by rw [bget_app b]; exact h2, by rw [bget_app c]; exact h3, by omega, by rw [bget_app a]; exact Stk.app hs X hB h5⟩
  | .lt ns :: st, k, B, B', hB, ⟨h1, h2, h3, h4⟩ => by
    obtain ⟨a, b, c⟩ := kadd hs h1
    exact ⟨by rw [List.length_append]; omega, by rw [bget_app b]; exact h2, by rw [bget_app c]; exact h3, by rw [bget_app a]; exact Stk.app hs X hB h4⟩
theorem push_eq (s : Buf) (k g p : UInt64) : t551 s k g p = s ++ [k, g, p] := by simp [t551, t26, bpush]
theorem Stk.br {e : UInt64} {s : Buf} (hs : s.length < 2 ^ 60) {st : List Fr} {k : UInt64} {B B' : Nat} (hB : B ≤ B') (h : Stk t e s st k B) {p : UInt64} (hp : p.toNat ≤ B') :
    Stk t e (t551 s k 0 p) (.br p.toNat :: st) (bsize s) B' := by
  obtain ⟨b0, b1, b2, l0, l1, l2⟩ := bget_new (s := s) (X := []) (a := k) (b := 0) (c := p) (by omega)
  rw [List.append_nil] at b0 b1 b2
  rw [push_eq]; exact ⟨by rw [l0]; simp, b1, by rw [b2], hp, by rw [b0]; exact h.app hs _ hB⟩
theorem Stk.lt {e : UInt64} {s : Buf} (hs : s.length < 2 ^ 60) {st : List Fr} {k : UInt64} {B B' : Nat} (hB : B ≤ B') (h : Stk t e s st k B) {p : UInt64} {ns : List W} (hp : ∃ L R, TokIn t e p L ∧ tup L = some (ns, R)) :
    Stk t e (t551 s k 1 p) (.lt ns :: st) (bsize s) B' := by
  obtain ⟨b0, b1, b2, l0, l1, l2⟩ := bget_new (s := s) (X := []) (a := k) (b := 1) (c := p) (by omega)
  rw [List.append_nil] at b0 b1 b2
  rw [push_eq]; exact ⟨by rw [l0]; simp, b1, by rw [b2]; exact hp, by rw [b0]; exact h.app hs _ hB⟩
/-- the kind of the top entry -/
def tag : List Fr → UInt64
  | [] => 2 | .br _ :: _ => 0 | .lt _ :: _ => 1
theorem Stk.tag {e : UInt64} {s : Buf} : ∀ {st : List Fr} {k : UInt64} {B : Nat}, Stk t e s st k B → bget s (k + 1) = tag st
  | [], _, _, h => h.2
  | .br _ :: _, _, _, h => h.2.1
  | .lt _ :: _, _, _, h => h.2.1

/-- the two or more names behind `(`: where the code finds them -/
theorem tup_two (T : t.length < 16777216) {e i : UInt64} (he : e.toNat ≤ t.length) {L : List W} (h : TokIn t e i L) (i0 : 0 < i.toNat) {c : UInt64} (c0 : c ≠ 0) (c5 : c ≠ 5) (c14 : c ≠ 14) :
    (((if t513 16777216 t e i 1 == 0 then 0 else if t513 16777216 t e i 1 < e then bget t (t513 16777216 t e i 1) else 0) == c) = true ↔ ∃ x y ns R, tup L = some (x :: y :: ns, [c] :: R)) ∧
    ∀ x y ns R, tup L = some (x :: y :: ns, [c] :: R) → TokIn t e (t513 16777216 t e i 1 + 1) R ∧ TokIn t e (t513 16777216 t e i 1) ([c] :: R) := by
  have hl := len_lt T h he
  have s := t513_sound T he 16777216 L i 1 h hl (by have := h.le; simp; omega)
  cases ht : tup L with
  | none =>
    rw [ht] at s; have s : t513 16777216 t e i 1 = 0 := s
    rw [s, ite_eq_left (by rfl)]
    exact ⟨⟨fun x => absurd (beq_iff_eq.1 x).symm c0, fun ⟨_, _, _, _, x⟩ => by cases x⟩, fun _ _ _ _ x => by cases x⟩
  | some v =>
    obtain ⟨w, R⟩ := v
    rw [ht] at s; dsimp only at s
    by_cases h3 : 3 ≤ (1 : UInt64).toNat + w.length
    · rw [ite_eq_left h3] at s
      obtain ⟨s1, s2⟩ := s
      rw [ite_eq_right (by simpa using s2)]
      obtain ⟨x, y, ns, rfl⟩ : ∃ x y ns, w = x :: y :: ns := by
        match w, h3 with
        | [], h3 => simp at h3
        | [_], h3 => simp at h3
        | x :: y :: ns, _ => exact ⟨x, y, ns, rfl⟩
      have wd := wordAt T s1 c0 c5 c14
      refine ⟨wd.trans ⟨fun ⟨R', e1, _⟩ => ⟨x, y, ns, R', by rw [e1]⟩, fun ⟨x', y', ns', R', e1⟩ => ?_⟩, fun x' y' ns' R' e1 => ?_⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at e1; obtain ⟨-, rfl⟩ := e1; exact ⟨R', rfl, (step1 T c5 c14 s1).2.2⟩
      · simp only [Option.some.injEq, Prod.mk.injEq] at e1; obtain ⟨-, rfl⟩ := e1; exact ⟨(step1 T c5 c14 s1).2.2, s1⟩
    · rw [ite_eq_right h3] at s
      rw [s, ite_eq_left (by rfl)]
      have no : ∀ x y ns R', some (w, R) = some (x :: y :: ns, R') → False := by
        intro x y ns R' e1; simp only [Option.some.injEq, Prod.mk.injEq] at e1; rw [e1.1] at h3; simp at h3; omega
      exact ⟨⟨fun x => absurd (beq_iff_eq.1 x).symm c0, fun ⟨x, y, ns, R', e1⟩ => (no _ _ _ _ e1).elim⟩, fun _ _ _ _ e1 => (no _ _ _ _ e1).elim⟩

theorem tup2 {L R : List W} {x y : W} (h : tup L = some ([x, y], R)) : L = x :: [15] :: y :: [7] :: R := by
  match L, h with
  | [], h => simp [tup] at h
  | [_], h => simp [tup] at h
  | a :: b :: L, h =>
    rw [tup_cons] at h
    split at h
    · rename_i r heq
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨w', r'⟩, h3, h4⟩ := h; simp only [Prod.mk.injEq, List.cons.injEq] at h4; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
        rw [heq]
        match r, h3 with
        | [], h3 => simp [tup] at h3
        | [_], h3 => simp [tup] at h3
        | c :: d :: r, h3 =>
          rw [tup_cons] at h3
          split at h3
          · rename_i r2 heq2
            split at h3
            · simp only [Option.map_eq_some_iff] at h3; obtain ⟨⟨w', r'⟩, h5, h4⟩ := h3; simp only [Prod.mk.injEq, List.cons.injEq] at h4; exact absurd h4.1.2 (tup_ne h5)
            · cases h3
          · rename_i r2 heq2
            split at h3
            · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at h3; obtain ⟨rfl, rfl⟩ := h3; rw [heq2]
            · cases h3
          · cases h3
      · cases h
    · split at h
      · simp at h
      · cases h
    · cases h
theorem TokIn.uniq {e i j : UInt64} {L : List W} (h1 : TokIn t e i L) (h2 : TokIn t e j L) (he : e.toNat ≤ t.length) : i = j := by
  have := h1.pos he; have := h2.pos he; exact UInt64.toNat_inj.1 (by omega)

theorem t552_run (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) : ∀ (f : Nat) (L : List W) (n : Nat) (i k : UInt64) (s o : Buf) (st : List Fr) (B : Nat), TokIn t e i L → Stk t e s st k B →
    B + L.length < 16777216 → s.length + 3 * L.length < 2 ^ 60 → L.length < f → t552 n t e i s k o ≠ [] → ∃ R, prs f st L = some R ∧ t552 n t e i s k o = o ++ R.flatten
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, h, _ => by omega
  | f + 1, L, 0, _, _, _, _, _, _, _, _, _, _, _, hne => absurd rfl hne
  | f + 1, [], n + 1, i, k, s, o, st, B, h, hk, _, _, _, hne => by
    have h : i = e := h
    subst h
    rw [t552] at hne ⊢; dsimp only at hne ⊢
    rw [ite_eq_right (UInt64.lt_irrefl i), hk.tag] at hne ⊢
    cases st with
    | nil => exact ⟨[], rfl, by simp [tag]⟩
    | cons fr st => cases fr <;> exact absurd rfl hne
  | f + 1, a :: L, n + 1, i, k, s, o, st, B, h, hk, hB, hs, hf, hne => by
    simp only [List.length_cons] at hB hs hf
    have tl := h.2.2.2.2
    have tg := hk.tag
    have hs0 : s.length < 2 ^ 60 := by omega
    have j0 : 0 < (t0 t i).toNat := by have := h.2.1; omega
    have he1 := len_lt T tl he
    have go : ∀ (A L' : List W) (i' k' : UInt64) (s' o' : Buf) (st' : List Fr), TokIn t e i' L' → Stk t e s' st' k' (B + 1) → L'.length ≤ L.length → s'.length ≤ s.length + 3 → o' = o ++ A.flatten → t552 n t e i' s' k' o' ≠ [] →
        ∃ R, (prs f st' L').map (A ++ ·) = some R ∧ t552 n t e i' s' k' o' = o ++ R.flatten := by
      intro A L' i' k' s' o' st' h1 h2 h3 h4 h5 h6
      obtain ⟨R, r1, r2⟩ := t552_run T he f L' n i' k' s' o' st' (B + 1) h1 h2 (by omega) (by omega) (by omega) h6
      exact ⟨A ++ R, by rw [r1]; rfl, by rw [r2, h5]; simp⟩
    have l3 : ∀ k g p, (t551 s k g p).length = s.length + 3 := fun k g p => by rw [push_eq]; simp
    have keep : Stk t e s st k (B + 1) := by have := hk.app hs0 [] (Nat.le_succ B); simpa using this
    have cm := fun (j : UInt64) (L' : List W) (h' : TokIn t e j L') (hl : L'.length ≤ L.length) => t547_sound T 16777216 L' j 0 h' (by omega) (by simp; omega)
    have o1 := fun c (h5 : c ≠ 5) (h14 : c ≠ 14) => h.one T c h5 h14
    rw [t552] at hne ⊢; dsimp only at hne ⊢
    rw [ite_eq_left h.lt, tg] at hne ⊢
    have kd := t546_sound T h
    generalize t546 (bget t i) = K at kd hne ⊢
    have one : ∀ c, bget t i = c → c ≠ 5 → c ≠ 14 → a = [c] := fun c hc h5 h14 => (o1 c h5 h14).2 hc
    rw [prs.eq_def]; dsimp only
    by_cases c6 : bget t i = 6
    · have ea := one 6 c6 (by decide) (by decide); subst ea
      rw [ite_eq_left (bT c6)] at hne ⊢; rw [ite_eq_left rfl]
      by_cases c : comma 0 L = true
      · rw [ite_eq_left ((cm _ L tl (Nat.le_refl _)).2 c)] at hne ⊢; rw [ite_eq_left c]
        exact go _ L _ _ _ _ _ tl (Stk.br hs0 (Nat.le_succ B) hk (p := 1) (by simp)) (Nat.le_refl _) (by rw [l3]; exact Nat.le_refl _) (open_eq o) hne
      · rw [ite_eq_right (mt (cm _ L tl (Nat.le_refl _)).1 c)] at hne ⊢; rw [ite_eq_right c]
        exact go [[6]] L _ _ _ _ _ tl (Stk.br hs0 (Nat.le_succ B) hk (p := 0) (by simp)) (Nat.le_refl _) (by rw [l3]; exact Nat.le_refl _) (by simp [t26, bpush]) hne
    have a6 : a ≠ [6] := mt (o1 6 (by decide) (by decide)).1 c6
    rw [ite_eq_right (c := (bget t i == 6) = true) (by simpa using c6)] at hne ⊢; rw [ite_eq_right a6]
    by_cases co : opB a = true
    · rw [ite_eq_left co] at kd; subst kd
      rw [ite_eq_left (c := ((1 : UInt64) == 1) = true) (by rfl)] at hne ⊢; rw [ite_eq_left co]
      have ea : a = [bget t i] := by
        unfold opB at co; simp only [Bool.or_eq_true, beq_iff_eq] at co
        rcases co with ((c | c) | c) | c <;> (rw [c]; rw [(o1 _ (by decide) (by decide)).1 c])
      exact go [a] L _ _ _ _ _ tl (Stk.br hs0 (Nat.le_succ B) hk (p := 0) (by simp)) (Nat.le_refl _) (by rw [l3]; exact Nat.le_refl _) (by rw [ea]; simp [t26, bpush]) hne
    rw [ite_eq_right co] at kd; rw [ite_eq_right co]
    by_cases cc : clB a = true
    · rw [ite_eq_left cc] at kd; subst kd
      rw [ite_eq_right (c := ((2 : UInt64) == 1) = true) (by decide), ite_eq_left (c := ((2 : UInt64) == 2) = true) (by rfl)] at hne ⊢; rw [ite_eq_left cc]
      have ea : a = [bget t i] := by
        unfold clB at cc; simp only [Bool.or_eq_true, beq_iff_eq] at cc
        rcases cc with ((c | c) | c) | c <;> (rw [c]; rw [(o1 _ (by decide) (by decide)).1 c])
      cases st with
      | nil => exact absurd rfl hne
      | cons fr st =>
        cases fr with
        | lt ns => exact absurd rfl hne
        | br m =>
          obtain ⟨-, -, hm, hmB, hk'⟩ := hk
          have keep' : Stk t e s st (bget s k) (B + 1) := by have := hk'.app hs0 [] (Nat.le_succ B); simpa using this
          rw [ite_eq_left (c := (tag (Fr.br m :: st) == 0) = true) rfl] at hne ⊢; dsimp only
          by_cases m0 : bget s (k + 2) = 0
          · have m0' : m = 0 := by rw [← hm, m0]; rfl
            rw [ite_eq_left (bT m0)] at hne ⊢; rw [ite_eq_left m0']
            exact go [a] L _ _ _ _ _ tl keep' (Nat.le_refl _) (by omega) (by rw [ea]; simp [t26, bpush]) hne
          · have m0' : m ≠ 0 := fun x => m0 (UInt64.toNat_inj.1 (by rw [hm, x]; rfl))
            rw [ite_eq_right (c := (bget s (k + 2) == 0) = true) (by simpa using m0)] at hne ⊢; rw [ite_eq_right m0']
            by_cases c7 : bget t i = 7
            · rw [ite_eq_left (bT c7)] at hne ⊢; rw [ite_eq_left ((o1 7 (by decide) (by decide)).2 c7)]
              exact go _ L _ _ _ _ _ tl keep' (Nat.le_refl _) (by omega) (by rw [t549_sound _ _ _ (by omega), hm]) hne
            · rw [ite_eq_right (c := (bget t i == 7) = true) (by simpa using c7)] at hne; exact absurd rfl hne
    rw [ite_eq_right cc] at kd; subst kd
    rw [ite_eq_right (c := ((0 : UInt64) == 1) = true) (by decide), ite_eq_right (c := ((0 : UInt64) == 2) = true) (by decide)] at hne ⊢; rw [ite_eq_right cc]
    have same1 : ∀ c, bget t i = c → c ≠ 5 → c ≠ 14 → t26 o c = o ++ ([a] : List W).flatten := fun c hc h5 h14 => by rw [one c hc h5 h14]; simp [t26, bpush]
    by_cases c15 : bget t i = 15
    · rw [ite_eq_left (bT c15)] at hne ⊢; rw [ite_eq_left ((o1 15 (by decide) (by decide)).2 c15)]
      have plainc : t552 n t e (t0 t i) s k (t26 o 15) ≠ [] → ∃ R, (prs f st L).map (a :: ·) = some R ∧ t552 n t e (t0 t i) s k (t26 o 15) = o ++ R.flatten := fun h6 =>
        go [a] L _ _ _ _ _ tl keep (Nat.le_refl _) (by omega) (same1 15 c15 (by decide) (by decide)) h6
      cases st with
      | nil => rw [ite_eq_left (by rfl)] at hne ⊢; exact plainc hne
      | cons fr st =>
        cases fr with
        | lt ns => rw [ite_eq_left (by rfl)] at hne ⊢; exact plainc hne
        | br m =>
          have hk0 := hk
          obtain ⟨-, -, hm, hmB, hk'⟩ := hk
          rw [ite_eq_left (c := (tag (Fr.br m :: st) == 0) = true) rfl] at hne ⊢
          cases m with
          | zero => rw [ite_eq_left (bT (UInt64.toNat_inj.1 (by rw [hm]; rfl)))] at hne ⊢; exact plainc hne
          | succ m =>
            rw [ite_eq_right (by simp only [beq_iff_eq]; intro x; rw [x] at hm; simp at hm)] at hne ⊢
            dsimp only
            by_cases c : comma 0 L = true
            · rw [ite_eq_left ((cm _ L tl (Nat.le_refl _)).2 c)] at hne ⊢; rw [ite_eq_left c]
              have p1 : (bget s (k + 2) + 1).toNat = m + 2 := by rw [UInt64.toNat_add, hm]; simp; omega
              have ss := Stk.br hs0 (Nat.le_succ B) hk' (p := bget s (k + 2) + 1) (by omega)
              rw [p1] at ss
              exact go _ L _ _ _ _ _ tl ss (Nat.le_refl _) (by rw [l3]; exact Nat.le_refl _) (by rw [open_eq, next_eq]; simp) hne
            · rw [ite_eq_right (mt (cm _ L tl (Nat.le_refl _)).1 c)] at hne ⊢; rw [ite_eq_right c]
              exact go _ L _ _ _ _ _ tl keep (Nat.le_refl _) (by omega) (next_eq o) hne
    rw [ite_eq_right (c := (bget t i == 15) = true) (by simpa using c15)] at hne ⊢; rw [ite_eq_right (mt (o1 15 (by decide) (by decide)).1 c15)]
    by_cases c13 : bget t i = 13
    · rw [ite_eq_left (bT c13)] at hne ⊢; rw [ite_eq_left ((o1 13 (by decide) (by decide)).2 c13)]
      have pl : t552 n t e (t0 t i) s k (t26 o 13) ≠ [] → ∃ R, (prs f st L).map (a :: ·) = some R ∧ t552 n t e (t0 t i) s k (t26 o 13) = o ++ R.flatten := fun h6 =>
        go [a] L _ _ _ _ _ tl keep (Nat.le_refl _) (by omega) (same1 13 c13 (by decide) (by decide)) h6
      cases st with
      | nil => exact pl hne
      | cons fr st =>
        cases fr with
        | br m => exact pl hne
        | lt ns =>
          obtain ⟨-, -, ⟨L', R', h1, h2⟩, hk'⟩ := hk
          rw [ite_eq_left (c := (tag (Fr.lt ns :: st) == 1) = true) rfl] at hne ⊢
          have keep' : Stk t e s st (bget s k) (B + 1) := by have := hk'.app hs0 [] (Nat.le_succ B); simpa using this
          exact go ([13] :: parts ns) L _ _ _ _ _ tl keep' (Nat.le_refl _) (by omega) (by rw [t548_sound T _ L' ns R' _ _ h1 h2 (len_lt T h1 he)]; simp [t26, bpush]) hne
    rw [ite_eq_right (c := (bget t i == 13) = true) (by simpa using c13)] at hne ⊢; rw [ite_eq_right (mt (o1 13 (by decide) (by decide)).1 c13)]
    have w6 := wordAt T tl (c := 6) (by decide) (by decide) (by decide)
    by_cases c2 : bget t i = 2
    · have ea := one 2 c2 (by decide) (by decide); subst ea
      rw [ite_eq_left (bT c2)] at hne ⊢; rw [ite_eq_left rfl]
      have j1 : t0 t i = i + 1 := (step1 T (by decide) (by decide) h).1
      -- behind the kind of the top entry
      have rest : (if ((if t0 t i < e then bget t (t0 t i) else 0) == 6) = true then
            (if (if (if t513 16777216 t e (t0 t i + 1) 1 == 0 then 0 else if t513 16777216 t e (t0 t i + 1) 1 < e then bget t (t513 16777216 t e (t0 t i + 1) 1) else 0) == 9 then t515 16777216 t (t0 t i + 1) else 0) == 1 then
              (if (if t513 16777216 t e (t0 t i + 1) 0 == 0 then (if (if t513 16777216 t e (t0 t i + 1) 1 + 1 < e then bget t (t513 16777216 t e (t0 t i + 1) 1 + 1) else 0) == 6 then t547 16777216 t e (t513 16777216 t e (t0 t i + 1) 1 + 2) 0 else 0) else 0) == 1 then
                t552 n t e (t513 16777216 t e (t0 t i + 1) 1 + 2) (t551 s k 0 0) (bsize s) (t6 16777216 t i (t513 16777216 t e (t0 t i + 1) 1 + 2) o)
              else t552 n t e (t513 16777216 t e (t0 t i + 1) 1 + 1) (t551 s k 1 (t0 t i + 1)) (bsize s) (t26 (t260 7 4081460848106498 o) 9))
            else bnew)
          else t552 n t e (t0 t i) s k (t26 o 2)) ≠ [] →
          ∃ R, (match L with
            | [6] :: r1 => match tup r1 with
              | some (x :: y :: ns, [9] :: r2) =>
                if dist (x :: y :: ns) = false then none
                else if plain ns r2 then (prs f (.br 0 :: st) r2.tail).map ([[LET], [6], x, [15], y, [7], [9], [6]] ++ ·)
                else (prs f (.lt (x :: y :: ns) :: st) r2).map ([[LET], PT, [9]] ++ ·)
              | _ => none
            | _ => (prs f st L).map ([2] :: ·)) = some R ∧
          (if ((if t0 t i < e then bget t (t0 t i) else 0) == 6) = true then
            (if (if (if t513 16777216 t e (t0 t i + 1) 1 == 0 then 0 else if t513 16777216 t e (t0 t i + 1) 1 < e then bget t (t513 16777216 t e (t0 t i + 1) 1) else 0) == 9 then t515 16777216 t (t0 t i + 1) else 0) == 1 then
              (if (if t513 16777216 t e (t0 t i + 1) 0 == 0 then (if (if t513 16777216 t e (t0 t i + 1) 1 + 1 < e then bget t (t513 16777216 t e (t0 t i + 1) 1 + 1) else 0) == 6 then t547 16777216 t e (t513 16777216 t e (t0 t i + 1) 1 + 2) 0 else 0) else 0) == 1 then
                t552 n t e (t513 16777216 t e (t0 t i + 1) 1 + 2) (t551 s k 0 0) (bsize s) (t6 16777216 t i (t513 16777216 t e (t0 t i + 1) 1 + 2) o)
              else t552 n t e (t513 16777216 t e (t0 t i + 1) 1 + 1) (t551 s k 1 (t0 t i + 1)) (bsize s) (t26 (t260 7 4081460848106498 o) 9))
            else bnew)
          else t552 n t e (t0 t i) s k (t26 o 2)) = o ++ R.flatten := by
        intro hne
        by_cases h6 : ((if t0 t i < e then bget t (t0 t i) else 0) == 6) = true
        · obtain ⟨L1, rfl, tl1⟩ := w6.1 h6
          rw [ite_eq_left h6] at hne ⊢
          have a1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1_lt T tl
          obtain ⟨w1, w2⟩ := tup_two T he tl1 (by omega) (c := 9) (by decide) (by decide) (by decide)
          have s0 := t513_sound T he 16777216 L1 (t0 t i + 1) 0 tl1 (len_lt T tl1 he) (by have := len_lt T tl1 he; simpa using this)
          generalize t513 16777216 t e (t0 t i + 1) 1 = z at w1 w2 hne ⊢
          generalize t513 16777216 t e (t0 t i + 1) 0 = z0 at s0 hne ⊢
          generalize (if z == 0 then 0 else if z < e then bget t z else 0) = q at w1 hne ⊢
          by_cases q9 : (q == 9) = true
          case neg => rw [ite_eq_right q9] at hne; exact absurd rfl hne
          rw [ite_eq_left q9] at hne ⊢
          obtain ⟨x, y, ns, R0, ht⟩ := w1.1 q9
          obtain ⟨t2, t1⟩ := w2 x y ns R0 ht
          have ds := t515_sound T he 16777216 L1 _ _ _ tl1 ht (len_lt T tl1 he)
          have tz := tup_len ht
          simp only [List.length_cons] at tz hB hs hf he1 go
          by_cases d : (t515 16777216 t (t0 t i + 1) == 1) = true
          case neg => rw [ite_eq_right d] at hne; exact absurd rfl hne
          rw [ite_eq_left d] at hne ⊢
          simp only [ht]
          rw [ite_eq_right (by rw [ds.1 d]; simp)]
          have zz : (z + 1).toNat = z.toNat + 1 := add1_lt T t1
          have z2 : z + 2 = z + 1 + 1 := by rw [UInt64.add_assoc]; rfl
          have pln : ((if z0 == 0 then (if (if z + 1 < e then bget t (z + 1) else 0) == 6 then t547 16777216 t e (z + 2) 0 else 0) else 0) == 1) = true ↔ plain ns R0 = true := by
            have e0 : (z0 == 0) = true ↔ ns = [] := by
              rw [ht] at s0; dsimp only at s0
              cases ns with
              | nil => rw [ite_eq_right (by simp)] at s0; simp [s0]
              | cons c ns => rw [ite_eq_left (by simp)] at s0; simpa using s0.2
            have w7 := wordAt T t2 (c := 6) (by decide) (by decide) (by decide)
            have pq : plain ns R0 = true ↔ (ns = [] ∧ R0.head? = some [6]) ∧ comma 0 R0.tail = true := by unfold plain; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq]
            rw [pq]
            by_cases n0 : ns = []
            case neg => rw [ite_eq_right (mt e0.1 n0)]; simp [n0]
            rw [ite_eq_left (e0.2 n0)]
            by_cases c : ((if z + 1 < e then bget t (z + 1) else 0) == 6) = true
            · obtain ⟨R1, rfl, t3⟩ := w7.1 c
              simp only [List.length_cons] at tz
              rw [ite_eq_left c, z2]; simpa [n0] using cm _ R1 t3 (by simp; omega)
            · rw [ite_eq_right c]
              have : R0.head? ≠ some [6] := fun x => c ((wordAt' T t2 (by decide) (by decide) (by decide)).2 x)
              simp [this]
          by_cases p : plain ns R0 = true
          · rw [ite_eq_left (pln.2 p)] at hne ⊢; rw [ite_eq_left p]
            unfold plain at p; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at p
            obtain ⟨⟨rfl, p1⟩, -⟩ := p
            obtain ⟨R1, rfl⟩ : ∃ R1, R0 = [6] :: R1 := by
              cases R0 with
              | nil => cases p1
              | cons c R1 => exact ⟨R1, by simpa using p1⟩
            have t3 := (step1 T (by decide) (by decide) t2).2.2
            have f2 := tup2 ht
            have h8 := h; rw [f2] at h8
            obtain ⟨m, m1, m2⟩ := (TokIn.app (A := [[2], [6], x, [15], y, [7], [9], [6]]) (B := R1)).1 h8
            have := m2.uniq t3 he; subst this
            rw [z2] at hne ⊢
            simp only [List.length_cons] at tz
            exact go [[LET], [6], x, [15], y, [7], [9], [6]] R1 _ _ _ _ _ t3 (Stk.br hs0 (Nat.le_succ B) hk (p := 0) (by simp)) (by omega) (by rw [l3]; exact Nat.le_refl _) (cp T m1 (by have := t3.le; omega) o) hne
          · rw [ite_eq_right (mt pln.1 p)] at hne ⊢; rw [ite_eq_right p]
            exact go [[LET], PT, [9]] R0 _ _ _ _ _ t2 (Stk.lt hs0 (Nat.le_succ B) hk ⟨L1, _, tl1, ht⟩) (by omega) (by rw [l3]; exact Nat.le_refl _) (by simp [t26, t260, bpush, LET, PT]) hne
        · rw [ite_eq_right h6] at hne ⊢
          have no : ∀ r1, L ≠ [6] :: r1 := fun r1 x => h6 (w6.2 ⟨r1, x, by subst x; exact (step1 T (by decide) (by decide) tl).2.2⟩)
          split
          · rename_i r1 _; exact (no _ rfl).elim
          · exact go [[2]] L _ _ _ _ _ tl keep (Nat.le_refl _) (by omega) (same1 2 c2 (by decide) (by decide)) hne
      cases st with
      | nil => exact rest hne
      | cons fr st =>
        cases fr with
        | br m => exact rest hne
        | lt ns => exact absurd rfl hne
    rw [ite_eq_right (c := (bget t i == 2) = true) (by simpa using c2)] at hne ⊢; rw [ite_eq_right (mt (o1 2 (by decide) (by decide)).1 c2)]
    by_cases c18 : bget t i = 18
    · rw [ite_eq_left (bT c18)] at hne ⊢; rw [ite_eq_left ((o1 18 (by decide) (by decide)).2 c18)]
      have pl : t552 n t e (t0 t i) s k (t26 o 18) ≠ [] → ∃ R, (prs f st L).map (a :: ·) = some R ∧ t552 n t e (t0 t i) s k (t26 o 18) = o ++ R.flatten := fun h6 =>
        go [a] L _ _ _ _ _ tl keep (Nat.le_refl _) (by omega) (same1 18 c18 (by decide) (by decide)) h6
      by_cases h6 : ((if t0 t i < e then bget t (t0 t i) else 0) == 6) = true
      · obtain ⟨L1, rfl, tl1⟩ := w6.1 h6
        rw [ite_eq_left h6] at hne ⊢
        have a1 : (t0 t i + 1).toNat = (t0 t i).toNat + 1 := add1_lt T tl
        obtain ⟨w1, w2⟩ := tup_two T he tl1 (by omega) (c := 19) (by decide) (by decide) (by decide)
        generalize t513 16777216 t e (t0 t i + 1) 1 = z at w1 w2 hne ⊢
        generalize (if z == 0 then 0 else if z < e then bget t z else 0) = q at w1 hne ⊢
        by_cases q9 : (q == 19) = true
        · rw [ite_eq_left q9] at hne ⊢
          obtain ⟨x, y, ns, R0, ht⟩ := w1.1 q9
          obtain ⟨t2, t1⟩ := w2 x y ns R0 ht
          have ds := t515_sound T he 16777216 L1 _ _ _ tl1 ht (len_lt T tl1 he)
          have tz := tup_len ht
          simp only [List.length_cons] at tz
          by_cases d : (t515 16777216 t (t0 t i + 1) == 1) = true
          case neg => rw [ite_eq_right d] at hne; exact absurd rfl hne
          rw [ite_eq_left d] at hne ⊢
          simp only [ht]
          rw [ite_eq_left (ds.1 d)]
          exact go ([[18], PT, [19]] ++ parts (x :: y :: ns)) R0 _ _ _ _ _ t2 keep (by simp; omega) (by omega) (by rw [t548_sound T _ L1 _ _ _ _ tl1 ht (len_lt T tl1 he)]; simp [t26, t260, bpush, PT]) hne
        · rw [ite_eq_right q9] at hne ⊢
          have no : ∀ x y ns R, tup L1 ≠ some (x :: y :: ns, [19] :: R) := fun x y ns R e1 => q9 (w1.2 ⟨x, y, ns, R, e1⟩)
          split
          · rename_i r1 e0
            have e0 := (List.cons.inj e0).2; subst e0
            split
            · rename_i x y ns r2 e1; exact (no _ _ _ _ e1).elim
            · exact pl hne
          · exact pl hne
      · rw [ite_eq_right h6, ite_eq_right (by simp)] at hne ⊢
        have no : ∀ r1, L ≠ [6] :: r1 := fun r1 x => h6 (w6.2 ⟨r1, x, by subst x; exact (step1 T (by decide) (by decide) tl).2.2⟩)
        split
        · rename_i r1 _; exact (no _ rfl).elim
        · exact pl hne
    rw [ite_eq_right (c := (bget t i == 18) = true) (by simpa using c18)] at hne ⊢; rw [ite_eq_right (mt (o1 18 (by decide) (by decide)).1 c18)]
    exact go [a] L _ _ _ _ _ tl keep (Nat.le_refl _) (by omega) (by rw [tok_cp T h]; simp) hne
/-- **the pairs: if `t553` gives anything, it is `prs` of the text** -/
theorem t552_sound (T : t.length < 16777216) {e : UInt64} (he : e.toNat ≤ t.length) {L : List W} (h : TokIn t e 0 L) (hne : t552 16777216 t e 0 (t551 bnew 0 2 0) 0 bnew ≠ []) :
    ∃ R, prs (L.length + 1) [] L = some R ∧ t552 16777216 t e 0 (t551 bnew 0 2 0) 0 bnew = R.flatten := by
  have hl := len_lt T h he
  obtain ⟨R, r1, r2⟩ := t552_run T he (L.length + 1) L 16777216 0 0 (t551 bnew 0 2 0) bnew [] 0 h ⟨by decide, by decide⟩ (by omega) (by show 3 + _ < _; omega) (by omega) hne
  exact ⟨R, r1, r2⟩

/-! ### how long it can get -/
theorem tup_tks : ∀ {L w R : List W}, tup L = some (w, R) → Tks L → Tks w ∧ Tks R
  | [], _, _, h, _ => by simp [tup] at h
  | [a], _, _, h, _ => by simp [tup] at h
  | a :: b :: L, w, R, h, hL => by
    obtain ⟨h1, h2⟩ := tks_cons.1 hL
    rw [tup_cons] at h
    split at h
    · rename_i r heq
      split at h
      · simp only [Option.map_eq_some_iff] at h; obtain ⟨⟨w', r'⟩, h3, h4⟩ := h; simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
        rw [heq] at h2
        obtain ⟨i1, i2⟩ := tup_tks h3 (tks_cons.1 h2).2
        exact ⟨tks_cons.2 ⟨h1, i1⟩, i2⟩
      · cases h
    · rename_i r heq
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        rw [heq] at h2; exact ⟨tks_cons.2 ⟨h1, tks_nil⟩, (tks_cons.1 h2).2⟩
      · cases h
    · cases h
/-- what the open brackets and lets still bring -/
def pot : List Fr → Nat
  | [] => 0
  | .br n :: st => n + pot st
  | .lt ns :: st => 40 * (sz ns + ns.length) + pot st
theorem parts_sz : ∀ ns : List W, sz (parts ns) ≤ sz ns + 40 * ns.length
  | a :: b :: r => by
    have := parts_sz (b :: r)
    rw [parts, sz_app]; simp only [sz_cons, sz_nil, List.length_cons, List.length_nil, LET, PT, PY, PZ] at this ⊢; omega
  | [a] => by rw [parts]; simp only [sz_cons, sz_nil, List.length_cons, List.length_nil, LET, PT]; omega
  | [] => by simp [parts, sz]
theorem prs_sz : ∀ (f : Nat) (st : List Fr) (L R : List W), prs f st L = some R → Tks L → sz R ≤ 40 * sz L + pot st
  | 0, _, _, _, h, _ => by simp [prs] at h
  | f + 1, st, [], R, h, _ => by
    rw [prs.eq_def] at h; dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp [sz]
    · cases h
  | f + 1, st, a :: r, R, h, hL => by
    obtain ⟨ta, tr⟩ := tks_cons.1 hL
    have la := List.length_pos_iff.2 (tkW_ne ta)
    have pl : ∀ (A : List W) (st' : List Fr) (r' : List W) (R : List W), (prs f st' r').map (A ++ ·) = some R → Tks r' → sz A + pot st' + 40 * sz r' ≤ 40 * sz (a :: r) + pot st → sz R ≤ 40 * sz (a :: r) + pot st := by
      intro A st' r' R h h1 h2; obtain ⟨o, h3, rfl⟩ := Option.map_eq_some_iff.1 h
      have := prs_sz f _ _ _ h3 h1; rw [sz_app]; omega
    rw [prs.eq_def] at h; dsimp only at h
    have tail : ∀ {w r' : List W}, tup r.tail = some (w, r') → Tks r' := fun h => (tup_tks h (fun x hx => tr x (List.mem_of_mem_tail hx))).2
    split at h
    · rename_i e; subst e
      split at h
      · exact pl _ _ _ _ h tr (by simp only [sz_cons, sz_nil, pot, FA, List.length_cons, List.length_nil]; omega)
      · exact pl [[6]] _ _ _ h tr (by simp only [sz_cons, sz_nil, pot, List.length_cons, List.length_nil]; omega)
    split at h
    · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil, pot]; omega)
    split at h
    · split at h
      · rename_i n st
        split at h
        · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil, pot]; omega)
        split at h
        · refine pl _ _ _ _ h tr ?_
          have : sz (List.replicate n ([101] : W)) = n := by simp [sz]
          rw [this]; simp only [sz_cons, pot]; omega
        · cases h
      · cases h
    split at h
    · split at h
      · split at h
        · exact pl _ _ _ _ h tr (by simp only [sz_cons, sz_nil, pot, FA, FB, List.length_cons, List.length_nil]; omega)
        · exact pl _ _ _ _ h tr (by simp only [sz_cons, sz_nil, pot, FB, List.length_cons, List.length_nil]; omega)
      · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil]; omega)
    split at h
    · split at h
      · rename_i ns st
        have := parts_sz ns
        exact pl ([13] :: parts ns) _ _ _ h tr (by simp only [sz_cons, pot, List.length_cons, List.length_nil]; omega)
      · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil]; omega)
    split at h
    · split at h
      · cases h
      split at h
      · rename_i r1 _
        split at h
        · rename_i x y ns r2 ht
          have ts := tup_sz ht
          have t2 : Tks r2 := (tks_cons.1 (tail ht)).2
          simp only [sz_cons, List.length_cons, List.length_nil] at ts
          split at h
          · cases h
          split at h
          · rename_i p
            unfold plain at p; simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at p
            obtain ⟨⟨rfl, p1⟩, -⟩ := p
            obtain ⟨r3, rfl⟩ : ∃ r3, r2 = [6] :: r3 := by
              cases r2 with
              | nil => cases p1
              | cons c r3 => exact ⟨r3, by simpa using p1⟩
            exact pl _ _ _ _ h (tks_cons.1 t2).2 (by simp only [sz_cons, sz_nil, pot, LET, List.length_cons, List.length_nil, List.tail_cons] at ts ⊢; omega)
          · exact pl _ _ _ _ h t2 (by simp only [sz_cons, sz_nil, pot, LET, PT, List.length_cons, List.length_nil] at ts ⊢; omega)
        · cases h
      · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil]; omega)
    split at h
    · split at h
      · rename_i r1 _
        split at h
        · rename_i x y ns r2 ht
          have ts := tup_sz ht
          have t2 : Tks r2 := (tks_cons.1 (tail ht)).2
          have := parts_sz (x :: y :: ns)
          split at h
          · exact pl _ _ _ _ h t2 (by simp only [sz_app, sz_cons, sz_nil, PT, List.length_cons, List.length_nil] at ts this ⊢; omega)
          · cases h
        · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil]; omega)
      · exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil]; omega)
    exact pl [a] _ _ _ h tr (by simp only [sz_cons, sz_nil]; omega)
end SmlSpec
