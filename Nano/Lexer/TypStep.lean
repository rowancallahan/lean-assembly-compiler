/- Nano/Lexer/TypStep: a step where an operand must come: numbers and primitives (`t225`), all cases (`t224`). -/
import Nano.Lexer.TypArm
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem t225_ok (k : UInt64) : t225 k = if isOp k then 1 else 0 := by
  have E : ∀ n : UInt64, k = n ↔ k.toNat = n.toNat := fun n => UInt64.toNat_inj.symm
  simp only [t225, isOp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, E, UInt64.reduceToNat]
  generalize k.toNat = n
  repeat' split
  all_goals first | rfl | omega

/-- a token at `i` that is one word -/
theorem tok_one {i k : UInt64} (ht : t.length < 16777216) (h : bget t i = k) (h0 : k ≠ 0) (h5 : k ≠ 5) (h14 : k ≠ 14) :
    (t0 t i).toNat = i.toNat + 1 ∧ i.toNat < t.length ∧ t0 t i = i + 1 ∧ splitTok (t.drop i.toNat) = some ([k], t.drop (t0 t i).toNat) := by
  obtain ⟨a, b, c⟩ := word_at h h0 ht
  have e : t0 t i = i + 1 := by simp [t0, h, h5, h14]
  exact ⟨by rw [e, b], a, e, by rw [e, c]; simp [splitTok, h5, h14]⟩

theorem t221_ok (k : UInt64) : match prim k with
    | none => t221 k = 9
    | some n => n ≤ 3 ∧ t221 k = UInt64.ofNat n ∧ (n = 0 ↔ k = 43) := by
  have E : ∀ n : UInt64, k = n ↔ k.toNat = n.toNat := fun n => UInt64.toNat_inj.symm
  have m : k - 129 < 3 ↔ (k = 129 ∨ k = 130 ∨ k = 131) := by
    have := k.toNat_lt
    simp only [E, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, UInt64.reduceToNat]; omega
  simp only [t221, prim, beq_iff_eq, m]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, E, UInt64.reduceToNat]
  generalize k.toNat = n
  by_cases a : n = 43
  · simp [a]
  by_cases b : n = 39
  · simp [b]
  by_cases c : n = 41
  · simp [c]
  by_cases d : n = 44
  · simp [d]
  by_cases e : n = 46
  · simp [e]
  simp only [a, b, c, d, e, false_or, ite_false]
  by_cases f : n < 40
  · simp [f, show ¬ (40 ≤ n ∧ n ≤ 47) by omega, show ¬ (n = 129 ∨ n = 130 ∨ n = 131) by omega]
  by_cases g : n < 48
  · simp [f, g, show (40 ≤ n ∧ n ≤ 47) by omega, show ¬ (n = 129 ∨ n = 130 ∨ n = 131) by omega]
  by_cases h : n = 129 ∨ n = 130 ∨ n = 131
  · simp [f, g, h]
  · simp [f, g, show ¬ (40 ≤ n ∧ n ≤ 47) by omega, h]

theorem t220_rej (t u : Buf) (r i w ia m : UInt64) (o : Buf) : Rej u (t220 t u r i 0 w ia m o).1 := by
  simp only [t220]
  generalize t312 t u (bget u (r + 5)) w (i + 1) = p
  obtain ⟨e, x⟩ := p
  simp only [ite_self]
  repeat' split
  all_goals first
    | exact t212_rej _ _ _ _
    | exact t209_rej _ _ _ _ _ _ _ _

/-- the arguments of a primitive: the row of the plain types -/
theorem prim_ok (Wd : World t ss P u) {n : Nat} (h0 : n ≠ 0) (h3 : n ≤ 3) :
    KR t ss P u (.args (List.replicate n 1) 1 0) 8 10 (10 - UInt64.ofNat n * 2) 0 := by
  have B := Wd.base
  generalize bget u 0 = g0 at B
  have e : ∀ (a b c : List UInt64), At u 0 (a ++ b ++ c) → At u a.length b := fun a b c h => by simpa using h.left.right
  have T : TyR P 1 10 := .inl (.inl ⟨rfl, rfl⟩)
  have r8 : Rows (ParR P) u 8 10 [1] := .cons (x := 0) (e [g0, 3, 256, 0, 0, 10, 0, 10] [0, 10] _ B) T .nil
  have r6 : Rows (ParR P) u 6 10 [1, 1] := .cons (x := 0) (e [g0, 3, 256, 0, 0, 10] [0, 10] _ B) T r8
  have r4 : Rows (ParR P) u 4 10 [1, 1, 1] := .cons (x := 0) (e [g0, 3, 256, 0] [0, 10] _ B) T r6
  refine ⟨rfl, by simpa using h0, ⟨rfl, by omega⟩, 0, 0, 9, 10, 10, 10, e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10] [0, 0, 9, 10, 10] _ B, T, ?_, fun _ => e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10] [10] _ B, by omega⟩
  match n, h0, h3 with
  | 1, _, _ => exact r8
  | 2, _, _ => exact r6
  | 3, _, _ => exact r4

/-- **a step where an operand must come**; the text does not end after a `(` -/
theorem t224_ok (ht : Txt t) (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    (hc0 : s.c = 0) {i : UInt64} (hend : bget t i = 6 → i.toNat + 1 < t.length) (hi : i.toNat ≤ t.length) (o : W) :
    StepOk t ss P ds u o i (opnd ss ds s (t.drop i.toNat)) (t224 t u r i (t0 t i) o) := by
  have L := ht.1
  obtain ⟨q', g, a, b, p, h, ex, cu, i0, A, S, hh, he, g8, W1, W2⟩ := H.look hu
  have r1 := A.rd (by omega) 1 (by simp); have r3 := A.rd (by omega) 3 (by simp); have r4 := A.rd (by omega) 4 (by simp)
  have r5 := A.rd (by omega) 5 (by simp); have r6 := A.rd (by omega) 6 (by simp); have r7 := A.rd (by omega) 7 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r3 r4 r5 r6 r7
  have T1 : TyR P 1 10 := .inl (.inl ⟨rfl, rfl⟩)
  simp only [t224, r1, r3, r4, r6, r7, beq_iff_eq]
  have Z : (if g = 8 then (if p = 0 then 0 else if (if g = 8 then bget u (b + 1) else ex) = 47 then k1 else if (if g = 8 then bget u (b + 1) else ex) = 60 then k1 else if lb s.l = 1 then k1 else 0) else 0) = if (inFld s && (want s == 4 || want s == 5 || s.l == 1)) = true then (1 : UInt64) else 0 := by
    simp only [lb_one, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ← W2, W1.n4 Wd, W1.n5 Wd]
    by_cases e8 : g = 8
    · by_cases e : p = 0
      · simp [e]
      · by_cases e4 : want s = 4 <;> by_cases e5 : want s = 5 <;> by_cases e1 : s.l = 1 <;> simp [e8, e, e4, e5, e1, k1]
    · simp [e8]
  have Z1 : (if g = 8 then (if p = 0 then 0 else if (if g = 8 then bget u (b + 1) else ex) = 47 then k1 else if (if g = 8 then bget u (b + 1) else ex) = 60 then k1 else if lb s.l = 1 then k1 else 0) else 0) = if (inFld s && (want s == 4 || want s == 5 || s.l == 1) && norm 1 == 1) = true then (1 : UInt64) else 0 := by simpa [norm] using Z
  generalize (if g = 8 then (if p = 0 then 0 else if (if g = 8 then bget u (b + 1) else ex) = 47 then k1 else if (if g = 8 then bget u (b + 1) else ex) = 60 then k1 else if lb s.l = 1 then k1 else 0) else 0) = z at Z Z1 ⊢
  by_cases q5 : bget t i = 5
  · simp only [q5, ite_true]
    have hl := lt_of_ne (t := t) (i := i) (by rw [q5]; decide)
    by_cases h0 : t0 t i = 0
    · have : opnd ss ds s (t.drop i.toNat) = none := by simp only [opnd, t0_none t i L hl h0, Option.bind_none]
      rw [this, h0]; exact t212_rej _ _ _ _
    · obtain ⟨a1, a2, a3⟩ := t0_sound t i L hl h0
      have hd : (slice t i.toNat (t0 t i).toNat).head? = some 5 := by
        rw [splitTok_head a3, drop_cons' hl, ← BufL.bget_eq_getD, q5]; rfl
      generalize et : slice t i.toNat (t0 t i).toNat = w at a3 hd
      have n1 : ∀ k : UInt64, k ≠ 5 → w ≠ [k] := by rintro k hk rfl; simp at hd; exact hk hd
      rw [copy_ok ht (Nat.le_of_lt a1) a2, et]
      simp only [opnd, a3, Option.bind_some, n1 2 (by decide), n1 32 (by decide), n1 ARM (by decide), n1 PRP (by decide), n1 6 (by decide), ite_false, hd, ite_true]
      exact atom_ok hu Wd H T1 a1 a2 o _ W1 Z1
  simp only [q5, ite_false]
  by_cases q14 : bget t i = 14
  · simp only [q14, ite_true]
    have ia : (if g = 8 then (1 : UInt64) else 0) = if inArgs s = true then 1 else 0 := by simp only [g8]
    rw [ia]
    rcases name_ok ht q14 with ⟨h0, hn⟩ | ⟨h0, h1, h2, h3, m, hn, hsl, hm⟩
    · rw [h0]; exact step_rej (t220_rej _ _ _ _ _ _ _ _)
    · obtain ⟨a1, a2, a3⟩ := t0_sound t i L (by omega) h0
      rw [hsl] at a3; rw [opnd_name s a3]
      exact t220_ok ht hu Wd H (by omega) h2 h3 hsl hm W1 o Z
  simp only [q14, ite_false]
  by_cases q6 : bget t i = 6
  · simp only [q6, ite_true]; exact t217_ok ht hu Wd H W1 q6 (hend q6) o
  simp only [q6, ite_false]
  by_cases q0 : bget t i = 0
  · -- the end of the text, or a word 0
    have : opnd ss ds s (t.drop i.toNat) = none := by
      rcases Nat.lt_or_ge i.toNat t.length with hl | hl
      · rw [drop_cons' hl, ← BufL.bget_eq_getD, q0]; simp [opnd, splitTok, prim, ARM, PRP]
      · rw [List.drop_eq_nil_of_le hl]; rfl
    rw [this]; simp only [q0, show ¬ ((0 : UInt64) = 30) by decide, show ¬ ((0 : UInt64) = 43) by decide, show ¬ ((0 : UInt64) = 115) by decide, show ¬ ((0 : UInt64) = 2) by decide,
      show ¬ ((0 : UInt64) = 32) by decide, show ¬ ((0 : UInt64) = 109) by decide, ite_false, show t221 0 = 9 by decide, ite_true]
    split
    · exact rej0 _
    · exact t209_rej _ _ _ _ _ _ _ _
  obtain ⟨e1, hl, e2, a3⟩ := tok_one L rfl q0 q5 q14
  have bound : (t0 t i).toNat ≤ t.length := by omega
  by_cases q30 : bget t i = 30
  · simp only [q30, ite_true]
    rw [q30] at a3
    simp only [opnd, a3, Option.bind_some, show ¬ (([30] : W) = [2]) by decide, show ¬ (([30] : W) = [32]) by decide, show ¬ (([30] : W) = [ARM]) by decide, show ¬ (([30] : W) = [PRP]) by decide, show ¬ (([30] : W) = [6]) by decide, ite_false,
      List.head?_cons, Option.some.injEq, show ¬ ((30 : UInt64) = 5) by decide, ite_true]
    by_cases k : bget t (t0 t i) = 31
    · obtain ⟨x1, x2, x3⟩ := word_at k (by decide) L
      rw [x3]; simp only [k, ite_true]
      have : ∀ v, t26 (t26 (t219 v z o) 30) 31 = t219 v z o ++ [30, 31] := fun v => by simp [bpush]
      rw [this]; exact atom_ok hu Wd H T1 (by omega) (by omega) o _ W1 Z1
    · simp only [k, ite_false]
      split
      · rename_i r1 e; exact absurd e (word_no k)
      · exact t212_rej _ _ _ _
  simp only [q30, ite_false]
  -- what the rules do at a word that is none of the above
  have O : bget t i ≠ 2 → bget t i ≠ 32 → bget t i ≠ ARM → bget t i ≠ PRP → opnd ss ds s (t.drop i.toNat) = (prim (bget t i)).bind fun n =>
      if n = 0 then atom ss s [bget t i] 1 (t.drop (t0 t i).toNat)
      else if inArgs s then none else some ([bget t i], push s (.args (List.replicate n 1) 1 0) 0 0, t.drop (t0 t i).toNat) := by
    intro q2 q32 q9 q11
    generalize bget t i = k at *
    simp only [opnd, a3, Option.bind_some, List.cons.injEq, and_true, q2, q32, q9, q11, q6, q30, ite_false, List.head?_cons, Option.some.injEq, q5, q14, atom]
  have T := t221_ok (bget t i)
  by_cases q43 : bget t i = 43
  · rw [O (by rw [q43]; decide) (by rw [q43]; decide) (by rw [q43]; decide) (by rw [q43]; decide)]
    simp only [q43, ite_true, show prim 43 = some 0 by decide, Option.bind_some]
    exact atom_ok hu Wd H T1 (by omega) bound o _ W1 Z1
  simp only [q43, ite_false]
  by_cases q115 : bget t i = 115
  · rw [q115] at a3
    have IB := t322_ok L (by omega) Wd W1
    rw [r5]
    simp only [q115, ite_true, opnd, a3, Option.bind_some, show ¬ (([115] : W) = [2]) by decide, show ¬ (([115] : W) = [ARM]) by decide, show ([115] : W) = [PRP] from rfl, ite_false, IB]
    by_cases hB : isB ss (want s) = true
    · simp only [hB, ite_true]
      have es : (⟨s.env, s.stk, s.e, 0, s.l⟩ : St) = s := by cases s; simp_all
      have G := goes_same hu H S hh he (.inl ⟨rfl, rfl⟩) (t0 t i) (fun _ _ _ h => ⟨h, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      rw [es] at G
      exact .inr ⟨by simp, _, G, by omega, bound, rfl⟩
    · simp only [hB, Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact t210_sh _ _ _ _ _
  simp only [q115, ite_false]
  by_cases hia : inArgs s = true
  · simp only [g8.2 hia, ite_true]
    by_cases q2 : bget t i = 2
    · rw [q2] at a3; simp only [opnd, a3, Option.bind_some, ite_true, hia, true_or]; exact rej0 _
    by_cases q32 : bget t i = 32
    · rw [q32] at a3; simp only [opnd, a3, Option.bind_some, ite_true, hia, show ¬ (([32] : W) = [2]) by decide, ite_false]; exact rej0 _
    by_cases q9 : bget t i = ARM
    · rw [q9] at a3; simp only [opnd, a3, Option.bind_some, ite_true, hia, show ¬ (([ARM] : W) = [2]) by decide, ite_false, true_or]; exact rej0 _
    rw [O q2 q32 q9 q115]
    cases ea : prim (bget t i) with
    | none => exact rej0 _
    | some n => rw [ea] at T; simp only [Option.bind_some, T.2.2, q43, ite_false, hia, ite_true]; exact rej0 _
  have g8' : g ≠ 8 := fun h => hia (g8.1 h)
  simp only [Bool.not_eq_true] at hia
  simp only [g8', ite_false]
  by_cases q2 : bget t i = 2
  · simp only [q2, ite_true, lb_two]
    by_cases l1 : 1 < s.l
    · obtain ⟨-, -, -, a3⟩ := tok_one L q2 (by decide) (by decide) (by decide)
      simp only [l1, ite_true, opnd, a3, Option.bind_some, or_true]; exact rej0 _
    · simp only [l1, ite_false]; exact t215_ok ht hu Wd H q2 hia (by omega) o
  simp only [q2, ite_false]
  by_cases q32 : bget t i = 32
  · rw [q32] at a3; simp only [opnd, a3, Option.bind_some, ite_true, hia, show ¬ (([32] : W) = [2]) by decide, ite_false, q32, Bool.false_eq_true]
    exact .inr ⟨rfl, _, goes_push hu H (k := .cond) rfl (by simp) (.inl ⟨rfl, rfl⟩) (by simp [isArg]) 0 _, by omega, bound, rfl⟩
  simp only [q32, ite_false]
  by_cases q9 : bget t i = 109
  · simp only [q9, ite_true]; rw [e2]; exact t320_ok ht hu Wd H hc0 hia q9 o
  simp only [q9, ite_false]
  rw [O q2 q32 q9 q115]
  cases ea : prim (bget t i) with
  | none => rw [ea] at T; simp only [T, ite_true, Option.bind_none]; exact t209_rej _ _ _ _ _ _ _ _
  | some n =>
    rw [ea] at T; obtain ⟨n3, T2, T3⟩ := T
    have n0 : n ≠ 0 := fun h => q43 (T3.1 h)
    have n9 : ¬ UInt64.ofNat n = 9 := by intro h; have := congrArg UInt64.toNat h; simp at this; omega
    simp only [T2, n9, ite_false, Option.bind_some, n0, hia, Bool.false_eq_true]
    exact .inr ⟨rfl, _, goes_push hu H (prim_ok Wd n0 n3) (by simp) (.inl ⟨rfl, rfl⟩) (fun _ => rfl) 0 _, by omega, bound, rfl⟩
end TypSound
