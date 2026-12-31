/- Nano/Lexer/TypLoop: the loop over an expression (`t230`) against `TypSpec.expr`. -/
import Nano.Lexer.TypOper
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-- the last word is 0: rejected (and the buffer is shorter than `B`, so that its size is one) -/
def BadB (B : Nat) (u : Buf) : Prop := (∃ v, u = v ++ [0]) ∧ u.length < B
abbrev Bad (u : Buf) : Prop := BadB (2 ^ 56) u
theorem bad_push {B : Nat} {u : Buf} (h : u.length + 1 < B) : BadB B (t26 u 0) := ⟨⟨u, rfl⟩, by simp [bpush]; omega⟩
/-- the step of the loop -/
def stepC (t u : Buf) (o : Buf) : Buf × Buf :=
  let r := bsize u - 10
  let i := bget u (r + 9)
  let q := bget t i
  let y := bget u (r + 1)
  let a := bget u (r + 2)
  let c := bget u (r + 8)
  let s := bget u r
  if c == 0 then t224 t u r i (t0 t i) o
        else if t225 q == 1 then
          (t210 u r (bget u (r + 5)) 10 0 (if (if c == 10 then 1 else if c == 60 then 1 else 0) == 1 then (if bget u (r + 6) < 11 then i + 1 else if bget u (r + 6) == 60 then i + 1 else 0) else 0), t26 o q)
        else if y == 6 then (t210 u s (bget u (s + 5)) (bget u (s + 6)) a (if t276 a c == 1 then i else 0), o)
        else t228 t u r s i q c y a (bget u (r + 3)) o
theorem t230_eq (n : Nat) (t u o : Buf) : t230 (n + 1) t u o =
    if bget u (bsize u - 10 + 9) == 0 then (t26 u 0, o)
    else if 16777216 < bsize u - 10 then (t26 u 0, o)
    else if (if bget u (bsize u - 10 + 8) == 0 then 0 else if t225 (bget t (bget u (bsize u - 10 + 9))) == 1 then 0
      else if bget u (bsize u - 10 + 1) == 1 then t229 t (bget u (bsize u - 10 + 9)) (bget t (bget u (bsize u - 10 + 9))) else 0) == 1 then (u, o)
    else t230 n t (stepC t u o).1 (stepC t u o).2 := rfl

theorem bad_last {v : W} (h : 10 ≤ (v ++ [0]).length) (hu : (v ++ [(0 : UInt64)]).length < 33554432) : bget (v ++ [0]) (bsize (v ++ [0]) - 10 + 9) = 0 := by
  have e : (bsize (v ++ [(0 : UInt64)])).toNat = v.length + 1 := by simp [bsize] at *; omega
  have : (bsize (v ++ [(0 : UInt64)]) - 10 + 9).toNat = v.length := by
    simp at h hu
    rw [toU] <;> rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp; omega), e] <;> simp <;> omega
  rw [BufL.bget_eq_getD, this]; simp
/-- a rejected state stays one -/
theorem t230_bad {B : Nat} (n : Nat) (u o : Buf) (h : ∃ v, u = v ++ [0]) (h10 : 10 ≤ u.length) (hu : u.length < 33554432) (hB : u.length + 1 < B) : BadB B (t230 n t u o).1 := by
  cases n with
  | zero => exact bad_push hB
  | succ n =>
    obtain ⟨v, rfl⟩ := h
    rw [t230_eq, bad_last h10 hu]; exact bad_push hB

/-! ### the rules -/
theorem oper_end {s : St} (h : noEls s.stk = true) {k : UInt64} {r : W} (hk : k = 0 ∨ k = 18 ∨ k = 1 ∨ k = STR ∨ k = IND) : oper ss s k r = none := by
  have op : isOp k = false := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> rfl
  simp only [oper, op, Bool.false_eq_true, ite_false, close_id h, Option.bind_some]
  have n : k ≠ 13 ∧ k ≠ 60 ∧ k ≠ 23 ∧ k ≠ 20 ∧ k ≠ 33 ∧ k ≠ 34 ∧ k ≠ 7 ∧ k ≠ 15 ∧ k ≠ RA ∧ k ≠ RB ∧ k ≠ ARN ∧ k ≠ TST := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨n1, n0, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩ := n
  obtain ⟨env, stk, e, c, l⟩ := s
  rcases stk with _ | ⟨⟨k, _, _, _⟩, _⟩
  · rfl
  · cases k <;> simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, ne_eq, not_false_eq_true, true_or, ite_true, or_self, false_and, ite_false]
    · rename_i c i; cases row ss c with
      | none => rfl
      | some t' => simp only [Option.bind_some]; repeat' split
                   all_goals rfl
    · rename_i c i; cases row ss c with
      | none => rfl
      | some t' => simp only [Option.bind_some]; repeat' split
                   all_goals rfl
    · rename_i c i _; cases row ss c <;> rfl
/-- an `else` part ends with its operand -/
theorem expr_els {f : Nat} {s : St} {c e n : Nat} {l : Nat} {fs : List Fr} (hs : s.stk = ⟨.els c, e, n, l⟩ :: fs) (h0 : s.c ≠ 0) {ts : W} (hop : isOp (ts.headD 0) = false) :
    expr ss ds f s ts = if norm s.c = norm c then expr ss ds f { back s ⟨.els c, e, n, l⟩ fs with c := c } ts else none := by
  cases f with
  | zero => simp [expr]
  | succ f =>
    have C : close s.stk s = if norm s.c = norm c then close fs { back s ⟨.els c, e, n, l⟩ fs with c := c } else none := by rw [hs]; rfl
    by_cases hc : norm s.c = norm c
    · have c0 : c ≠ 0 := fun h => h0 (by rw [h] at hc; exact norm_zero.1 hc)
      have C' : close s.stk s = close fs { back s ⟨.els c, e, n, l⟩ fs with c := c } := by rw [C]; simp [hc]
      simp only [expr, h0, ite_false, hc, ite_true, c0, C']
      cases ts with
      | nil => rfl
      | cons k r =>
        simp only [List.headD_cons] at hop
        have : oper ss s k r = oper ss { back s ⟨.els c, e, n, l⟩ fs with c := c } k r := by
          unfold oper; simp only [hop, Bool.false_eq_true, ite_false, C']; rfl
        simp only [this]
        rfl
    · have C' : close s.stk s = none := by rw [C]; simp [hc]
      simp only [expr, h0, ite_false, hc, C', Option.bind_none]
      cases ts with
      | nil => rfl
      | cons k r =>
        simp only [List.headD_cons] at hop
        simp only [oper, hop, Bool.false_eq_true, ite_false, C', Option.bind_none, ite_self]

theorem t217_end (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {i w : UInt64} (hw : ExR P (want s) w) (hend : t.length ≤ (i + 1).toNat) (o : W) : ∃ l' o',
    t217 t u r i w o = (t209 u r 7 0 0 0 w (lb l') (i + 1), o ++ o') ∧ Goes t ss P ds u (t209 u r 7 0 0 0 w (lb l') (i + 1)) (push s .par (want s) l') (i + 1) := by
  obtain ⟨q, g, a, b, p, h, ex, cu, i0, A, -⟩ := H.top
  have r7 := A.rd (by omega) 7 (by simp)
  simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r7
  have z : bget t (i + 1) = 0 := by rw [BufL.bget_eq_getD, getD_none hend]
  have G := fun l' => goes_push hu H (k := .par) (a := 0) (b := 0) (p := 0) rfl (by simp) hw (by simp [isArg]) l' (i + 1) (c := s.c)
  have K : ∀ b : UInt64, (b = 0 ∨ b = 1) → ∃ l' o', (t209 u r 7 0 0 0 w (if b = 1 then 2 else lb s.l) (i + 1), t26 (t219 w b o) 6) =
      (t209 u r 7 0 0 0 w (lb l') (i + 1), o ++ o') ∧ Goes t ss P ds u (t209 u r 7 0 0 0 w (lb l') (i + 1)) (push s .par (want s) l') (i + 1) := by
    rintro b (rfl | rfl)
    · exact ⟨s.l, [6], by simp [t219, bpush], G _⟩
    · refine ⟨2, opn (want s) true ++ [6], ?_, G _⟩
      rw [ite_eq_left rfl, show (1 : UInt64) = if true = true then 1 else 0 from rfl, t219_ok Wd hw true, t26, bpush, List.append_assoc]; rfl
  have K2 : t257 u r w = 0 ∨ t257 u r w = 1 := by
    unfold t257; repeat (first | exact .inl rfl | exact .inr rfl | split)
  simp only [t217, z, show (0 : UInt64) < 100 by decide, ite_true, r7, beq_iff_eq]
  refine K _ ?_
  split
  · split
    · exact .inl rfl
    · exact K2
  · exact .inl rfl

/-- **the loop**: it rejects, or it does what `expr` does -/
def LoopOk (t : Buf) (ss : List S) (ds : List D) (u : Buf) (o : W) (i : UInt64) (res : Option (W × W)) (p : Buf × Buf) : Prop :=
  Bad p.1 ∨ ∃ w ext v j, res = some (w, t.drop j.toNat) ∧ p.2 = o ++ w ∧ p.1 = u ++ ext ∧ p.1 = v ++ [j] ∧ p.1.length ≤ 16777226 ∧ i.toNat ≤ j.toNat ∧ j.toNat ≤ t.length

theorem t230_ok (ht : Txt t) : ∀ (n : Nat) (u : Buf) (o : W) (s : St) (i : UInt64) (f : Nat), World t ss P u → Rep t ss P ds u s i → Wf s → u.length < 33553000 →
    i.toNat ≤ t.length → t.length - i.toNat < f → LoopOk t ss ds u o i (expr ss ds f s (t.drop i.toNat)) (t230 n t u o)
  | 0, u, o, _, _, _, _, _, _, hu, _, _ => .inl (bad_push (by omega))
  | n + 1, u, o, s, i, f, Wd, R, hw, hu, hi, hf => by
    have L := ht.1
    obtain ⟨h10, r, cu, hr, H, hc, A8⟩ := R
    have er : bsize u - 10 = r := by
      apply UInt64.toNat_inj.1
      have e : (bsize u).toNat = u.length := by simp [bsize]; omega
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp; omega), e, hr]; rfl
    have rr : ∀ k : UInt64, k.toNat < 10 → (r + k).toNat = r.toNat + k.toNat := fun k hk => toU (by omega)
    have r8 : bget u (r + 8) = cu := by
      rw [BufL.bget_eq_getD, rr 8 (by decide)]; exact A8.get 0 (by simp)
    have r9 : bget u (r + 9) = i := by
      rw [BufL.bget_eq_getD, rr 9 (by decide)]; exact A8.get 1 (by simp)
    rw [t230_eq]; simp only [er, r8, r9, beq_iff_eq]
    by_cases i0 : i = 0
    · simp only [i0, ite_true]; exact .inl (bad_push (by omega))
    by_cases big : 16777216 < r
    · simp only [big, i0, ite_false, ite_true]; exact .inl (bad_push (by omega))
    simp only [i0, big, ite_false]
    have small : u.length ≤ 16777226 := by
      rw [UInt64.lt_iff_toNat_lt] at big; simp at big; omega
    have hu' : u.length < 33554000 := by omega
    have rowT : ∀ {c s}, row ss c = some s → ∃ p, TyR P c p := fun {c s} h => by
      have hc : 6 ≤ c := by
        rcases Nat.lt_or_ge c 6 with h' | h'
        · simp [row, h'] at h
        · exact h'
      have h' : ss[c - 6]? = some s := by simpa [row, show ¬ c < 6 by omega] using h
      exact ⟨_, .inr ⟨hc, List.getElem?_eq_getElem (by rw [Wd.len]; exact (List.getElem?_eq_some_iff.1 h').1)⟩⟩
    have hne : ∀ c s, row ss c = some s → isM ss c = false → s.flds ≠ [] := fun c s h hM => by
      obtain ⟨p, T⟩ := rowT h
      obtain ⟨s', -, -, r', _, _, _, _, -, -, -, -, -, -, E, -⟩ := T.en Wd (by
        rcases Nat.lt_or_ge c 6 with h' | h'
        · simp [row, h'] at h
        · exact h')
      rw [h] at r'; injection r' with r'; subst r'
      intro f; rw [ite_eq_left f] at E; exact E.1 (by simpa [isM, h] using hM)
    have hpa : ∀ c i, isM ss c = true → arity ss c i ≠ 0 → part ss c i 1 ≠ [] := fun c i hM ha => by
      obtain ⟨s, r⟩ : ∃ s, row ss c = some s := by
        cases r : row ss c with
        | none => simp [isM, r] at hM
        | some s => exact ⟨s, rfl⟩
      obtain ⟨p, T⟩ := rowT r
      obtain ⟨s', _, _, _, _, r', -, -, -, -, -, -, -, -, -, -, hs⟩ := T.ctr Wd hM
      rw [r] at r'; injection r' with r'; subst r'
      have := sum_le s.ars (i + 1); rw [at_sum] at this
      simp only [arity, r] at ha
      intro e; have := congrArg List.length e
      simp only [part, r, show ¬ (1 = 0) by decide, ite_false, ite_true, List.length_take, List.length_drop, List.length_map, List.length_nil] at this; omega
    -- the rest of the loop after a step
    have rest : ∀ {p : Buf × Buf} {res : Option (W × St × W)} {f' : Nat}, t.length - i.toNat < f' + 1 → StepOk t ss P ds u o i res p → (∀ w s' r, res = some (w, s', r) → Wf s') →
        LoopOk t ss ds u o i (res.bind fun (w, s', r) => (expr ss ds f' s' r).map fun (o, r') => (w ++ o, r')) (t230 n t p.1 p.2) := by
      intro p res f' hf' St wf
      have bad : Rej u p.1 → LoopOk t ss ds u o i (res.bind fun (w, s', r) => (expr ss ds f' s' r).map fun (o, r') => (w ++ o, r')) (t230 n t p.1 p.2) := by
        rintro ⟨⟨w, h1, h2⟩, h3⟩
        exact .inl (t230_bad n _ _ h3 (by rw [h1]; simp; omega) (by rw [h1]; simp; omega) (by rw [h1]; simp; omega))
      cases res with
      | none => exact bad St
      | some q =>
        obtain ⟨w, s', r'⟩ := q
        rcases St with St | ⟨e2, j, ⟨⟨w', g1, g2⟩, g3, g4⟩, j1, j2, rfl⟩
        · exact bad St
        by_cases j0 : j = 0
        · subst j0; simp at j1
        have IH := t230_ok ht n p.1 p.2 s' j f' (by rw [g1]; exact Wd.app _) (g4 j0) (wf _ _ _ rfl) (by rw [g1]; simp; omega) j2 (by omega)
        rcases IH with IH | ⟨w2, ext, v, j', a1, a2, a3, a4, a5, a6, a7⟩
        · exact .inl IH
        · refine .inr ⟨w ++ w2, w' ++ ext, v, j', ?_, by rw [a2, e2]; simp, by rw [a3, g1]; simp, a4, a5, by omega, a7⟩
          simp only [Option.bind_some, a1, Option.map_some]
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have cz : cu = 0 ↔ s.c = 0 := hc.zero Wd
    by_cases c0 : s.c = 0
    · -- an operand must come
      have cu0 := cz.2 c0
      simp only [cu0, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]
      have ES : stepC t u o = t224 t u r i (t0 t i) o := by simp only [stepC, er, r8, r9, cu0]; rfl
      have EX : expr ss ds (f + 1) s (t.drop i.toNat) = (opnd ss ds s (t.drop i.toNat)).bind fun (w, s', r) => (expr ss ds f s' r).map fun (o, r') => (w ++ o, r') := by
        simp only [expr, c0, ite_true]
      rw [ES, EX]
      by_cases hend : bget t i = 6 → i.toNat + 1 < t.length
      · exact rest hf (t224_ok ht hu' Wd H c0 hend hi o) (fun w s' r h => opnd_wf hne hpa hw h)
      · -- the text ends after `(`
        have q6 : bget t i = 6 := by
          rcases Classical.em (bget t i = 6) with h | h
          · exact h
          · exact absurd (fun h' => absurd h' h) hend
        have hend : t.length ≤ i.toNat + 1 := by
          rcases Nat.lt_or_ge (i.toNat + 1) t.length with h | h
          · exact absurd (fun _ => h) hend
          · exact h
        obtain ⟨x1, x2, x3⟩ := word_at q6 (by decide) L
        have e : ∀ s' : St, s'.c = 0 → ∀ f, expr ss ds f s' (t.drop (i + 1).toNat) = none := by
          intro s' h f; rw [List.drop_eq_nil_of_le (by omega)]
          cases f with
          | zero => rfl
          | succ f => simp only [expr, h, ite_true]; rfl
        obtain ⟨q', g, a, b, p, h, ex, cu', i', A, S, hh, he, g8, W1, W2⟩ := H.look hu'
        have r1 := A.rd (by omega) 1 (by simp); have r3 := A.rd (by omega) 3 (by simp); have r6 := A.rd (by omega) 6 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r3 r6
        obtain ⟨l', o', E1, E2⟩ := t217_end (i := i) hu' Wd H W1 (by omega) o
        have E : t224 t u r i (t0 t i) o = (t209 u r 7 0 0 0 (if g = 8 then bget u (b + 1) else ex) (lb l') (i + 1), o ++ o') := by
          rw [← E1]
          simp only [t224, r1, r3, r6, q6, beq_iff_eq, show ¬ ((6 : UInt64) = 5) by decide, show ¬ ((6 : UInt64) = 14) by decide, ite_false, ite_true]
        have St : StepOk t ss P ds u o i (some (o', push s .par (want s) l', t.drop (i + 1).toNat)) (t224 t u r i (t0 t i) o) := by
          rw [E]; exact .inr ⟨rfl, i + 1, E2, by omega, by omega, rfl⟩
        have := rest hf St (fun w s' r h => by injection h with h; injection h with _ h; injection h with h _; subst h; exact push_wf hw trivial)
        simp only [Option.bind_some, e (push s .par (want s) l') rfl, Option.map_none] at this
        rcases this with this | ⟨_, _, _, _, h, _⟩
        · exact .inl this
        · cases h
    -- a complete operand
    have cu0 : ¬ cu = 0 := fun h => c0 (cz.1 h)
    have T : TyR P s.c cu := hc.get c0
    have D : t.drop i.toNat = [] ∧ bget t i = 0 ∨ i.toNat < t.length ∧ t.drop i.toNat = bget t i :: t.drop (i + 1).toNat := by
      rcases Nat.lt_or_ge i.toNat t.length with h | h
      · right; refine ⟨h, ?_⟩; rw [drop_cons' h, ← BufL.bget_eq_getD, show (i + 1).toNat = i.toNat + 1 from add1 (by omega)]
      · left; exact ⟨List.drop_eq_nil_of_le h, by rw [BufL.bget_eq_getD, getD_none h]⟩
    by_cases op : isOp (bget t i) = true
    · -- an operator
      have T1 : t225 (bget t i) = 1 := by rw [t225_ok, op]; rfl
      obtain ⟨q', g, a, b, p, h, ex, cu', i', A, S, hh, he⟩ := H.top
      have r5 := A.rd (by omega) 5 (by simp); have r6 := A.rd (by omega) 6 (by simp)
      simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r5 r6
      have ES : stepC t u o = (t210 u r h 10 0 (if (if cu = 10 then (1 : Nat) else if cu = 60 then 1 else 0) = 1 then (if ex < 11 then i + 1 else if ex = 60 then i + 1 else 0) else 0), o ++ [bget t i]) := by
        simp only [stepC, er, r8, r9, T1, r5, r6, beq_iff_eq, cu0, ite_false, ite_true]; rfl
      simp only [cu0, T1, ite_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
      rcases D with ⟨-, D⟩ | ⟨hl, D⟩
      · rw [D] at op; cases op
      have en : ends (bget t i :: t.drop (i + 1).toNat) = false := by
        cases h : ends (bget t i :: t.drop (i + 1).toNat) with
        | false => rfl
        | true =>
          simp only [ends, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with ((h | h) | h) | h <;> rw [h] at op <;> exact absurd op (by decide)
      have x2 : (i + 1).toNat = i.toNat + 1 := add1 (by omega)
      have EX : expr ss ds (f + 1) s (t.drop i.toNat) = (oper ss s (bget t i) (t.drop (i + 1).toNat)).bind fun (w, s', r) => (expr ss ds f s' r).map fun (o, r') => (w ++ o, r') := by
        rw [D]; simp only [expr, c0, ite_false, en, Bool.false_eq_true]
      rw [ES, EX]
      refine rest hf ?_ (fun w s' r h => oper_wf hw h)
      have O : oper ss s (bget t i) (t.drop (i + 1).toNat) = if (s.c = 1 ∨ s.c = 5) ∧ (s.e < 2 ∨ s.e = 5) then some ([bget t i], { s with e := 1, c := 0 }, t.drop (i + 1).toNat) else none := by
        simp only [oper, op, ite_true]
      have c10 : cu = 10 ↔ s.c = 1 := T.eq_iff Wd (.inl (.inl ⟨rfl, rfl⟩))
      have G : (if (if cu = 10 then (1 : Nat) else if cu = 60 then 1 else 0) = 1 then (if ex < 11 then i + 1 else if ex = 60 then i + 1 else 0) else 0) = if (s.c = 1 ∨ s.c = 5) ∧ (s.e < 2 ∨ s.e = 5) then i + 1 else 0 := by
        simp only [c10, T.n5 Wd, ex_one Wd he, he.n5 Wd]
        by_cases h1 : s.c = 1 <;> by_cases h2 : s.c = 5 <;> by_cases h3 : s.e < 2 <;> by_cases h4 : s.e = 5 <;> simp [h1, h2, h3, h4]
      rw [O, G]
      by_cases h1 : (s.c = 1 ∨ s.c = 5) ∧ (s.e < 2 ∨ s.e = 5)
      · rw [ite_eq_left h1, ite_eq_left h1]
        refine .inr ⟨rfl, i + 1, ?_, by omega, by omega, rfl⟩
        have nt := hw.2 c0
        exact goes_same hu' H S hh (.inr (.inl (.inl ⟨rfl, rfl⟩))) (.inl ⟨rfl, rfl⟩) _ (fun _ _ _ h => ⟨h, rfl⟩) (fun f fs h h2 => by rw [h] at nt; simp only [topArg] at nt; rw [nt] at h2; cases h2)
      · rw [ite_eq_right h1, ite_eq_right h1]; exact t210_sh _ _ _ _ _
    simp only [Bool.not_eq_true] at op
    have T1 : ¬ t225 (bget t i) = 1 := by rw [t225_ok, op]; decide
    simp only [cu0, T1, ite_false]
    have x2 : i.toNat < t.length → (i + 1).toNat = i.toNat + 1 := fun h => add1 (by omega)
    -- not the end of the body
    have go : noEls s.stk = true → bget u (r + 1) ≠ 6 → (ends (t.drop i.toNat) = true → ∀ fr, s.stk = [fr] → fr.k ≠ .body) →
        LoopOk t ss ds u o i (expr ss ds (f + 1) s (t.drop i.toNat)) (t230 n t (stepC t u o).1 (stepC t u o).2) := by
      intro ne y6 nb
      have ES : stepC t u o = t228 t u r (bget u r) i (bget t i) cu (bget u (r + 1)) (bget u (r + 2)) (bget u (r + 3)) o := by
        simp only [stepC, er, r8, r9, beq_iff_eq, cu0, T1, y6, ite_false]
      have EX : expr ss ds (f + 1) s (t.drop i.toNat) = (oper ss s (bget t i) (t.drop (i + 1).toNat)).bind fun (w, s', r) => (expr ss ds f s' r).map fun (o, r') => (w ++ o, r') := by
        have stop : ends (t.drop i.toNat) = true → expr ss ds (f + 1) s (t.drop i.toNat) = none := by
          intro en
          have nb := nb en
          simp only [expr, c0, ite_false, en, ite_true, close_id ne, Option.bind_some]
          split
          · rename_i h; exact absurd rfl (nb _ h)
          · rfl
        rcases D with ⟨D, q0⟩ | ⟨hl, D⟩
        · rw [stop (by rw [D]; rfl), oper_end ne (.inl q0)]; rfl
        · cases en : ends (t.drop i.toNat) with
          | true =>
            rw [stop en]
            rw [D] at en; simp only [ends, Bool.or_eq_true, beq_iff_eq] at en
            rw [oper_end ne (by rcases en with ((h | h) | h) | h <;> simp [h])]; rfl
          | false => rw [D] at en ⊢; simp only [expr, c0, ite_false, en, Bool.false_eq_true]
      rw [ES, EX]
      exact rest hf (t228_ok ht hu (by omega) Wd H hw c0 T op ne o) (fun w s' r h => oper_wf hw h)
    cases es : s.stk with
    | nil => rw [es] at H; cases H
    | cons fr fs =>
    by_cases hb : fr.k = .body
    · have H1 := H
      rw [es] at H1
      cases H1 with
      | part _ _ _ _ _ _ h => exact absurd hb h
      | body A =>
        have r1 := A.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1
        simp only [r1, ite_true]
        have ne : noEls s.stk = true := by rw [es]; simp [noEls, hb]
        have E9 : t229 t i (bget t i) = if ends (t.drop i.toNat) = true then 1 else 0 := by
          have lt : i < bsize t ↔ i.toNat < t.length := by rw [UInt64.lt_iff_toNat_lt]; simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]
          simp only [t229, lt]
          rcases D with ⟨D, -⟩ | ⟨hl, D⟩
          · have : ¬ i.toNat < t.length := by rw [List.drop_eq_nil_iff] at D; omega
            simp only [this, ite_false, D]; rfl
          · rw [D]; simp only [hl, ite_true, ends, beq_iff_eq, Bool.or_eq_true, STR, IND]
            by_cases a : bget t i = 18
            · simp [a]
            by_cases b : bget t i = 1
            · simp [b]
            by_cases c : bget t i = 105
            · simp [c]
            by_cases d : bget t i = 107
            · simp [d]
            · simp [a, b, c, d]
        rw [E9]
        by_cases en : ends (t.drop i.toNat) = true
        · simp only [en, ite_true]
          obtain ⟨x, y, h1, h2⟩ := A8
          have yn : y = [] := by
            have := congrArg List.length h1; simp at this
            exact List.eq_nil_of_length_eq_zero (by omega)
          refine .inr ⟨[], [], x ++ [cu], i, ?_, by simp, by simp, by rw [yn] at h1; simp only [h1]; simp, small, Nat.le_refl _, hi⟩
          obtain ⟨k, e, m, l⟩ := fr
          simp only at hb; subst hb
          have C := close_id ne; rw [es] at C
          simp only [expr, c0, ite_false, en, ite_true, es, C, Option.bind_some]
        · simp only [en, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
          exact go ne (by rw [r1]; decide) (fun h => absurd h en)
    obtain ⟨r', g, a, b, p, h, ex, cu1, i1, A, KK, he, hn, H'⟩ := H.pop es hb
    have r0 := A.rd0 (by simp); have r1 := A.rd (by omega) 1 (by simp); have r2 := A.rd (by omega) 2 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r0 r1 r2
    have g1 : ¬ g = 1 := by
      intro h; subst h
      obtain ⟨k, e, m, l⟩ := fr
      cases k <;> simp only [KR] at KK <;> first
        | exact hb rfl
        | exact absurd KK (by decide)
        | exact absurd KK.1 (by decide)
    simp only [r1, g1, ite_false, show ¬ ((0 : UInt64) = 1) by decide]
    by_cases ne : noEls s.stk = true
    · refine go ne ?_ (fun _ fr' h => by rw [es] at h; injection h with h _; subst h; exact hb)
      rw [r1]; intro h; subst h; rw [es] at ne
      obtain ⟨k, e, m, l⟩ := fr
      cases k <;> simp only [KR] at KK <;> first
        | exact hb rfl
        | (cases ne; done)
        | exact absurd KK (by decide)
        | exact absurd KK.1 (by decide)
    · -- an `else` ends here too
      obtain ⟨k, e, m, l⟩ := fr
      rw [es] at ne
      cases k with
      | els c =>
        obtain ⟨rfl, Ta⟩ := KK
        obtain ⟨q2, g2, a2, b2, p2, h', ex', cu', i2, A', S', hh', he'⟩ := H'.top
        have s5 := A'.rd (by omega) 5 (by simp); have s6 := A'.rd (by omega) 6 (by simp)
        simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at s5 s6
        have ES : stepC t u o = (t210 u r' h' ex' a (if t276 a cu = 1 then i else 0), o) := by
          simp only [stepC, er, r8, r9, beq_iff_eq, cu0, T1, r0, r1, r2, s5, s6, ite_false, ite_true]
        have hd : isOp ((t.drop i.toNat).headD 0) = false := by rw [headD_drop]; exact op
        have ac := Ta.same Wd T
        rw [ES, expr_els es c0 hd]
        have WW := hw.1; rw [es] at WW
        by_cases ec : norm s.c = norm c
        · simp only [ac, ec, ite_true]
          have G := goes_same (e' := (back s ⟨.els c, e, m, l⟩ fs).e) (c' := c) hu' H' S' hh' he' (.inr Ta) i (fun _ _ _ h => ⟨h, rfl⟩) (fun _ _ _ _ => ⟨rfl, rfl⟩)
          obtain ⟨⟨w', g1, g2⟩, -, g4⟩ := G
          have IH := t230_ok ht n _ o _ i (f + 1) (by rw [g1]; exact Wd.app _) (g4 i0) ⟨WW.2, fun _ => WW.1⟩ (by rw [g1]; simp; omega) hi hf
          rcases IH with IH | ⟨w2, ext, v, j', a1, a2, a3, a4, a5, a6, a7⟩
          · exact .inl IH
          · exact .inr ⟨w2, w' ++ ext, v, j', a1, a2, by rw [a3, g1]; simp, a4, a5, a6, a7⟩
        · have : ¬ t276 a cu = 1 := by rw [ac]; exact fun h => ec h.symm
          simp only [this, ite_false]
          obtain ⟨⟨w', g1, g2⟩, g3⟩ := t210_sh u r' h' ex' a
          exact .inl (t230_bad n _ _ g3 (by rw [g1]; simp; omega) (by rw [g1]; simp; omega) (by rw [g1]; simp; omega))
      | _ => exact absurd rfl ne
end TypSound
