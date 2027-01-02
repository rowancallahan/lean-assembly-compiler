/- Nano/Lexer/SmlId: a text without any small form stays as it is (`sml_id`); one look at every token is enough (`tst`, with the state `St`).  Used for the compiler's own text (Scan.lean). -/
import Nano.Lexer.SmlTok
namespace SmlSpec
open DsSpec FunSpec

/-- `b`: a type may start here.  `g`: 1 behind `def`, 2 behind its name, 3 in a def with parameters in front of the `:`.  `p`: 1 behind `(`, 2 in a def with `(a`, 3 then behind `)`.  `l`: behind `let` 1, `let (` 2, `let (a` 3, `let (a,` 4, `let (a, b` 5, `let a` 6.
`e`: in the value of `let a := ..`, at the depth `d`, no comparison seen -/
structure St where
  b : Bool
  g : Nat
  p : Nat
  l : Nat
  e : Bool
  d : Nat
def s0 : St := ⟨false, 0, 0, 0, false, 0⟩
def ENDE : List W := [[13], [7], [32], MATCH, [72], [73], [64], [65]]
def tst (s : St) (a : W) : Bool :=
  a != [67] && !(OpSpec.fn a).isSome && !(s.b && (isNm a || a == [113])) && !(s.g == 3 && a == [18]) && !(s.p == 3 && a == [17]) && !(s.l == 5 && a == [15]) &&
    !(s.e && ((s.d == 0 && LT.contains a) || (s.d != 0 && a == [2]) || a == [1]))
def nxt (s : St) (a : W) : St where
  b := a == [8] || a == [17] || a == [16] || (a == [6] && s.b)
  g := if a = [1] then 1 else if s.g = 1 then 2 else if s.g = 2 then (if a = [6] then 3 else 0) else s.g
  p := if a = [1] then 0 else if s.p ≤ 1 then (if s.p = 1 ∧ isNm a = true then 2 else if a = [6] then 1 else 0) else if a = [7] then 3 else 2
  l := if a = [2] then 1 else if s.l = 1 then (if a = [6] then 2 else if isNm a then 6 else 0) else if s.l = 2 then (if isNm a then 3 else 0) else if s.l = 3 then (if a = [15] then 4 else 0)
    else if s.l = 4 then (if isNm a then 5 else 0) else 0
  e := if a = [1] ∨ a = [2] then false else if s.l = 6 ∧ a = [9] then true else s.e && !(s.d == 0 && ENDE.contains a)
  d := if s.l = 6 ∧ a = [9] then 0 else if s.e then dep a s.d else 0
def chk : St → List W → Bool
  | _, [] => true
  | s, a :: r => tst s a && chk (nxt s a) r

/-- behind the word `def` the state is always the same -/
theorem nxt_def {s : St} (h : s.e = false) : nxt s [1] = nxt s0 [1] := by
  unfold nxt s0; rw [h]; simp; rcases s with ⟨_, _, _, l, _, _⟩; dsimp only; split <;> simp [isNm]
theorem chk_app : ∀ (A B : List W) (s : St), chk s (A ++ B) = true → chk s A = true ∧ ∃ s', chk s' B = true
  | [], _, s, h => ⟨rfl, s, h⟩
  | a :: A, B, s, h => by
    simp only [List.cons_append, chk, Bool.and_eq_true] at h ⊢
    obtain ⟨h1, h2⟩ := chk_app A B _ h.2
    exact ⟨⟨h.1, h1⟩, h2⟩
theorem chk_mem {Q : W → Prop} (hQ : ∀ s a, tst s a = true → Q a) : ∀ (L : List W) (s : St), chk s L = true → ∀ a ∈ L, Q a
  | [], _, _, _, h => by cases h
  | x :: L, s, h, a, ha => by
    simp only [chk, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hQ _ _ h.1
    · exact chk_mem hQ L _ h.2 a ha

/-! ### `@&`, `min` and `max` -/
theorem ampK_id : ∀ (L : List W) (k : Bool), (∀ a ∈ L, a ≠ [67]) → ampK k L = some L
  | [], _, _ => rfl
  | a :: L, k, h => by
    have h1 := h a (by simp)
    simp only [ampK]; rw [ite_eq_right h1, ampK_id L _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]; rfl
theorem mm_id : ∀ (f : Nat) (p : W) (L : List W), (∀ a ∈ L, (OpSpec.fn a).isSome = false) → L.length < f → mm f p L = some L
  | 0, _, _, _, h => by omega
  | _ + 1, _, [], _, _ => rfl
  | f + 1, p, a :: L, h, hl => by
    have h1 := h a (by simp)
    rw [mm, ite_eq_right (by rw [h1]; simp), mm_id f _ L (fun b hb => h b (List.mem_cons_of_mem _ hb)) (by simp at hl; omega)]; rfl

/-! ### the lets -/
/-- behind a `let` no value is being read -/
def Inv (s : St) : Prop := s.l ≠ 0 → s.e = false
theorem inv_nxt {s : St} (h : Inv s) (a : W) : Inv (nxt s a) := by
  unfold Inv nxt at *; dsimp only
  intro hl
  by_cases c2 : a = [2]
  · rw [ite_eq_left (.inr c2)]
  rw [ite_eq_right c2] at hl
  have l0 : s.l ≠ 0 := by intro c; rw [c] at hl; simp at hl
  by_cases c6 : s.l = 6 ∧ a = [9]
  · rw [c6.1] at hl; simp at hl
  rw [ite_eq_right c6, h l0]; simp
theorem chk_inv : ∀ (A B : List W) (s : St), Inv s → chk s (A ++ B) = true → ∃ s', Inv s' ∧ chk s' B = true
  | [], _, s, i, h => ⟨s, i, h⟩
  | a :: A, B, s, i, h => by
    simp only [List.cons_append, chk, Bool.and_eq_true] at h
    exact chk_inv A B _ (inv_nxt i a) h.2
/-- `s'` asks for less than `s` -/
def Le (s' s : St) : Prop := (s'.b = false ∨ s'.b = s.b) ∧ (s'.g = s.g) ∧ (s'.p = s.p) ∧ (s'.l = 0 ∨ s'.l = s.l) ∧ (s'.e = false ∨ (s'.e = s.e ∧ s'.d = s.d)) ∧ Inv s
theorem chk_mono : ∀ (L : List W) (s s' : St), Le s' s → chk s L = true → chk s' L = true
  | [], _, _, _, _ => rfl
  | a :: L, s, s', h, hc => by
    simp only [chk, Bool.and_eq_true] at hc ⊢
    obtain ⟨h1, h2, h3, h4, h5, h7⟩ := h
    have t : tst s' a = true := by
      have t := hc.1
      unfold tst at t ⊢; rw [h2, h3]
      simp only [Bool.and_eq_true] at t ⊢
      refine ⟨⟨⟨⟨⟨t.1.1.1.1.1, ?_⟩, t.1.1.1.2⟩, t.1.1.2⟩, ?_⟩, ?_⟩
      · rcases h1 with h1 | h1 <;> rw [h1]
        · simp
        · exact t.1.1.1.1.2
      · rcases h4 with h4 | h4 <;> rw [h4]
        · simp
        · exact t.1.2
      · rcases h5 with h5 | ⟨h5, h6⟩
        · rw [h5]; simp
        · rw [h5, h6]; exact t.2
    refine ⟨t, chk_mono L _ _ ?_ hc.2⟩
    refine (fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, inv_nxt h7 a⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ → _) ?_
    unfold nxt; dsimp only; rw [h2, h3]
    refine ⟨?_, rfl, rfl, ?_, ?_⟩
    · rcases h1 with h1 | h1 <;> rw [h1]
      · by_cases c : a = [8] ∨ a = [17] ∨ a = [16]
        · right; rcases c with c | c | c <;> simp [c]
        · left; simp only [not_or] at c; simp [c.1, c.2.1, c.2.2]
      · exact .inr rfl
    · rcases h4 with h4 | h4 <;> rw [h4]
      · by_cases c : a = [2] <;> simp [c]
      · exact .inr rfl
    · by_cases c : a = [1] ∨ a = [2]
      · left; rw [ite_eq_left c]
      rw [ite_eq_right c, ite_eq_right c]
      by_cases c6 : s'.l = 6 ∧ a = [9]
      · have : s.l = 6 := by rcases h4 with h4 | h4 <;> rw [h4] at c6 <;> simp_all
        rw [ite_eq_left c6, ite_eq_left ⟨this, c6.2⟩, ite_eq_left c6, ite_eq_left ⟨this, c6.2⟩]; exact .inr ⟨rfl, rfl⟩
      rw [ite_eq_right c6, ite_eq_right c6]
      rcases h5 with h5 | ⟨h5, h6⟩
      · left; rw [h5]; rfl
      by_cases e0 : s'.e = false
      · left; rw [e0]; rfl
      by_cases c7 : s.l = 6 ∧ a = [9]
      · left; rw [h5, h7 (by rw [c7.1]; decide)]; rfl
      · right; rw [ite_eq_right c7, ite_eq_right c7, h5, h6]; exact ⟨rfl, rfl⟩
/-- the state with nothing open -/
def Ne (g : Nat) (p : Nat) : St := ⟨false, g, p, 0, false, 0⟩
theorem chk_ne {s : St} (i : Inv s) {L : List W} (h : chk s L = true) : chk (Ne s.g s.p) L = true := chk_mono L s _ ⟨.inl rfl, rfl, rfl, .inl rfl, .inl rfl, i⟩ h

/-- a tuple pattern of three names is seen -/
theorem tup_no {s : St} (hl : s.l = 2) {r : List W} (h : chk s r = true) {a b c : W} {ns R : List W} (ht : tup r = some (a :: b :: c :: ns, R)) : False := by
  obtain ⟨r1, r2, e, na, nb⟩ : ∃ r1 r2, r = a :: [15] :: b :: r1 :: r2 ∧ isNm a = true ∧ isNm b = true ∧ r1 = [15] := by
    match r, ht with
    | [], ht => simp [tup] at ht
    | [x], ht => simp [tup] at ht
    | x :: y :: L, ht =>
      rw [tup_cons] at ht
      split at ht
      · rename_i L' heq
        simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
        split at ht
        · rename_i nx
          simp only [Option.map_eq_some_iff] at ht; obtain ⟨⟨w', r'⟩, h3, h4⟩ := ht; simp only [Prod.mk.injEq, List.cons.injEq] at h4; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h4
          match L, h3 with
          | [], h3 => simp [tup] at h3
          | [x], h3 => simp [tup] at h3
          | x2 :: y2 :: L2, h3 =>
            rw [tup_cons] at h3
            split at h3
            · rename_i L' heq
              simp only [List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
              split at h3
              · rename_i nx2
                simp only [Option.map_eq_some_iff] at h3; obtain ⟨⟨w', r'⟩, -, h4⟩ := h3; simp only [Prod.mk.injEq, List.cons.injEq] at h4; obtain ⟨⟨rfl, -⟩, -⟩ := h4
                exact ⟨_, _, rfl, nx, nx2, rfl⟩
              · cases h3
            · split at h3 <;> simp at h3
            · cases h3
        · cases ht
      · split at ht <;> simp at ht
      · cases ht
  obtain ⟨nb, rfl⟩ := nb
  subst e
  have na2 : a ≠ [2] := by rintro rfl; cases na
  have nb2 : b ≠ [2] := by rintro rfl; cases nb
  have e1 : (nxt s a).l = 3 := by simp [nxt, hl, na, na2]
  have e2 : (nxt (nxt s a) [15]).l = 4 := by simp [nxt, hl, na, na2]
  have e3 : (nxt (nxt (nxt s a) [15]) b).l = 5 := by rw [nxt]; simp only [e2]; simp [nb, nb2]
  simp only [chk, Bool.and_eq_true] at h
  have := h.2.2.2.1
  unfold tst at this; rw [e3] at this; simp at this

/-- the value of a `let` is no comparison -/
theorem cmp_no : ∀ (r : List W) (s : St), Inv s → s.e = true → chk s r = true →
    ¬ (occ [[LET], [32], MATCH, [72], [73]] (upTo [[13]] r s.d).1 s.d = false ∧ occ LT (upTo [[13]] r s.d).1 s.d = true ∧ occ [[64], [65]] (upTo [[13]] r s.d).1 s.d = false)
  | [], s, _, _, _, h => by simp [upTo, occ] at h
  | a :: r, s, i, he, hc, h => by
    simp only [chk, Bool.and_eq_true] at hc
    rw [upTo] at h
    by_cases c : s.d = 0 ∧ (([[13]] : List W).contains a = true ∨ a = [7])
    · rw [ite_eq_left c] at h; simp [occ] at h
    rw [ite_eq_right c] at h
    have key : (if a = [6] ∨ a = [30] then s.d + 1 else if a = [7] ∨ a = [31] then s.d - 1 else s.d) = dep a s.d := rfl
    rw [key] at h; dsimp only at h
    simp only [occ_cons, Bool.or_eq_false_iff, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := h
    have t := hc.1
    unfold tst at t; rw [he] at t; simp only [Bool.and_eq_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at t
    have t := t.2
    have n2 : a ≠ [2] := by
      rintro rfl
      by_cases d0 : s.d = 0
      · rw [d0] at h1; exact absurd h1 (by decide)
      · have := t.1.2; simp [d0] at this
    have n1 : a ≠ [1] := by simpa using t.2
    have h3 : occ LT (upTo [[13]] r (dep a s.d)).1 (dep a s.d) = true := h3.resolve_left (by rw [t.1.1]; simp)
    have e' : (nxt s a).e = true ∧ (nxt s a).d = dep a s.d := by
      unfold nxt; dsimp only
      rw [ite_eq_right (by simp [n1, n2])]
      by_cases c6 : s.l = 6 ∧ a = [9]
      · have := i (by rw [c6.1]; decide); rw [he] at this; cases this
      rw [ite_eq_right c6, ite_eq_right c6, he]; refine ⟨?_, rfl⟩
      simp only [Bool.true_and, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      refine (Classical.em (s.d = 0)).elim (fun d0 => .inr (Bool.eq_false_iff.2 fun m => ?_)) .inl
      simp only [ENDE, List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at m
      rw [d0] at h1 h4 c
      rcases m with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c ⟨rfl, .inl (by decide)⟩
      · exact c ⟨rfl, .inr rfl⟩
      iterate 4 exact absurd h1 (by decide)
      iterate 2 exact absurd h4 (by decide)
    have := cmp_no r _ (inv_nxt i a) e'.1 hc.2
    rw [e'.2] at this
    exact this ⟨h2, h3, h5⟩

theorem body_id : ∀ (f : Nat) (L : List W) (s : St), Inv s → chk s L = true → L.length < f → body f L = some L
  | 0, _, _, _, _, h => by omega
  | _ + 1, [], _, _, _, _ => rfl
  | f + 1, a :: L, s, i, h, hl => by
    simp only [List.length_cons] at hl
    have h0 := h
    simp only [chk, Bool.and_eq_true] at h
    have i1 := inv_nxt i a
    by_cases c : a = [2]
    case neg => rw [body_plain c, body_id f L _ i1 h.2 (by omega)]; rfl
    subst c
    have l1 : (nxt s [2]).l = 1 := by simp [nxt]
    rw [body_let]
    split
    · rename_i r
      simp only [List.length_cons] at hl
      have h2 := h.2; simp only [chk, Bool.and_eq_true] at h2
      have pl : (body f r).map ([[LET], [6]] ++ ·) = some ([2] :: [6] :: r) := by rw [body_id f r _ (inv_nxt i1 _) h2.2 (by omega)]; rfl
      split
      · rename_i ht; exact (tup_no (by rw [nxt]; simp [l1]) h2.2 ht).elim
      · exact pl
    · rename_i c r _
      simp only [List.length_cons] at hl
      have h2 := h.2; simp only [chk, Bool.and_eq_true] at h2
      have i2 := inv_nxt i1 c; have i3 := inv_nxt i2 [9]
      have no : ¬ (isNm c = true ∧ occ [[LET], [32], MATCH, [72], [73]] (upTo [[13]] r 0).1 0 = false ∧ occ LT (upTo [[13]] r 0).1 0 = true ∧ occ [[64], [65]] (upTo [[13]] r 0).1 0 = false) := by
        rintro ⟨n, h3⟩
        have n2 : c ≠ [2] := by rintro rfl; cases n
        have n6 : c ≠ [6] := by rintro rfl; cases n
        have l6 : (nxt (nxt s [2]) c).l = 6 := by rw [nxt]; simp [l1, n, n2, n6]
        have e : (nxt (nxt (nxt s [2]) c) [9]).e = true ∧ (nxt (nxt (nxt s [2]) c) [9]).d = 0 := by rw [nxt]; simp [l6]
        have := cmp_no r _ i3 e.1 h2.2.2
        rw [e.2] at this; exact this h3
      dsimp only
      rw [ite_eq_right no, body_id f r _ i3 h2.2.2 (by omega)]; rfl
    · rw [body_id f L _ i1 h.2 (by omega)]; rfl

/-! ### defs -/
theorem adj3 : ∀ (A Y : List W) (s : St), 2 ≤ s.p → s.p ≤ 3 → (∀ a ∈ A, a ≠ [1]) → chk s (A ++ [7] :: [17] :: Y) = true → False
  | [], Y, s, h1, h2, _, h => by
    simp only [List.nil_append, chk, Bool.and_eq_true] at h
    have := h.2.1; unfold tst at this
    have e : (nxt s [7]).p = 3 := by unfold nxt; dsimp only; rw [ite_eq_right (by decide), ite_eq_right (by omega), ite_eq_left rfl]
    rw [e] at this; simp at this
  | a :: A, Y, s, h1, h2, ha, h => by
    simp only [List.cons_append, chk, Bool.and_eq_true] at h
    have e : (nxt s a).p = 2 ∨ (nxt s a).p = 3 := by
      unfold nxt; dsimp only; rw [ite_eq_right (ha a (by simp)), ite_eq_right (by omega)]; split <;> simp
    exact adj3 A Y _ (by omega) (by omega) (fun b hb => ha b (List.mem_cons_of_mem _ hb)) h.2
/-- `( n .. ) →` is seen -/
def Nog (L : List W) : Prop := ∀ X n A Y, isNm n = true → L ≠ X ++ [6] :: n :: (A ++ [7] :: [17] :: Y)
theorem adj : ∀ (X : List W) (n : W) (A Y : List W) (s : St), s.p ≤ 3 → isNm n = true → (∀ a ∈ A, a ≠ [1]) → chk s (X ++ [6] :: n :: (A ++ [7] :: [17] :: Y)) = true → False
  | [], n, A, Y, s, h3, hn, ha, h => by
    simp only [List.nil_append, chk, Bool.and_eq_true] at h
    have n1 : n ≠ [1] := by rintro rfl; cases hn
    have n7 : n ≠ [7] := by rintro rfl; cases hn
    have e1 : (nxt s [6]).p = 1 ∨ (nxt s [6]).p = 2 := by
      unfold nxt; dsimp only; rw [ite_eq_right (by decide)]; split
      · left; rw [ite_eq_right (by simp [isNm]), ite_eq_left rfl]
      · right; rw [ite_eq_right (by decide)]
    have e2 : (nxt (nxt s [6]) n).p = 2 := by
      generalize nxt s [6] = s1 at e1
      unfold nxt; dsimp only; rw [ite_eq_right n1]
      rcases e1 with e1 | e1
      · rw [ite_eq_left (by omega), ite_eq_left ⟨e1, hn⟩]
      · rw [ite_eq_right (by omega), ite_eq_right n7]
    exact adj3 A Y _ (by omega) (by omega) ha h.2.2
  | a :: X, n, A, Y, s, h3, hn, ha, h => by
    simp only [List.cons_append, chk, Bool.and_eq_true] at h
    refine adj X n A Y _ ?_ hn ha h.2
    unfold nxt; dsimp only; (repeat' split) <;> omega
theorem grp_ne {L ns A R : List W} (h : grp L = some (ns, A, R)) : ns ≠ [] := by
  unfold grp at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · split at h
        · cases h
        · rename_i c; simp only [Option.some.injEq, Prod.mk.injEq] at h; intro e; exact c (.inl (h.1.trans e))
      · cases h
    · cases h
  · cases h
theorem arrows_id : ∀ (f : Nat) (L : List W), Nog L → arrows f L = L
  | 0, _, _ => rfl
  | f + 1, L, h => by
    have rest : (let (T, r) := upTo [[17]] L 0; match r with | [17] :: r' => T ++ [17] :: arrows f r' | _ => T ++ r) = L := by
      have u := upTo_app [[17]] L 0
      generalize upTo [[17]] L 0 = x at u
      obtain ⟨T, r⟩ := x; dsimp only at u ⊢
      split
      · rename_i r'
        rw [arrows_id f r' (fun X n A Y hn e => h (T ++ [17] :: X) n A Y hn (by rw [u, e]; simp))]; exact u.symm
      · exact u.symm
    rw [arrows]
    split
    · rename_i ns T r e
      obtain ⟨n, ns', rfl⟩ := List.exists_cons_of_ne_nil (grp_ne e)
      exact (h [] n (ns' ++ [8] :: T) r ((grp_full e).2 n (by simp)) (by rw [(grp_full e).1]; simp)).elim
    · exact rest
/-- in a def with parameters in front of the `:` no `|` follows -/
theorem no_bar : ∀ (L : List W) (s : St), s.g = 3 → chk s L = true → (∀ a ∈ L, notDecl a = true) → [18] ∉ L
  | [], _, _, _, _ => by simp
  | a :: L, s, hg, h, hd => by
    simp only [chk, Bool.and_eq_true] at h
    have h1 : a ≠ [18] := by rintro rfl; have := h.1; unfold tst at this; simp [hg] at this
    have h2 : a ≠ [1] := by rintro rfl; have := hd [1] (by simp); revert this; decide
    have := no_bar L _ (by unfold nxt; simp [h2, hg]) h.2 (fun b hb => hd b (List.mem_cons_of_mem _ hb))
    simp only [List.mem_cons, not_or]; exact ⟨fun e => h1 e.symm, this⟩
theorem defn_id {D : List W} {s : St} (hg : s.g = 1) (hp : s.p ≤ 3) (h : chk s D = true) (hd : ∀ a ∈ D, notDecl a = true) : defn D = D := by
  cases D with
  | nil => rfl
  | cons nm r =>
    obtain ⟨X, hX⟩ := groups_app r.length r
    have g0 : (groups r.length r).1 ≠ [] → r.head? = some [6] := by
      intro h; cases r with
      | nil => simp [groups] at h
      | cons a r =>
        rw [List.length_cons, groups] at h
        cases e : grp (a :: r) with
        | none => rw [e] at h; exact absurd rfl h
        | some v => obtain ⟨ns, T, r'⟩ := v; have := (grp_full e).1; simp only [List.cons_append, List.cons.injEq] at this; rw [this.1]; rfl
    rw [defn]
    generalize groups r.length r = x at hX g0
    obtain ⟨gs, r1⟩ := x; dsimp only at hX g0 ⊢
    split
    · rename_i r2
      have u := upTo_app [[18], [9]] r2 0
      generalize upTo [[18], [9]] r2 0 = y at u
      obtain ⟨T, b⟩ := y; dsimp only at u ⊢
      have a : arrows T.length T = T := arrows_id _ _ fun P n A B hn e => adj (nm :: X ++ [8] :: P) n A (B ++ b) s hp hn
        (fun a ha x => by have := hd a (by rw [hX, u, e]; simp [ha]); rw [x] at this; revert this; decide) (by rw [hX, u, e] at h; simpa using h)
      rw [a]
      have bar : ¬ (b.head? = some [18] ∧ hasNat true T.flatten = true ∧ gs ≠ []) := by
        rintro ⟨h1, -, h2⟩
        have h3 := g0 h2
        cases r with
        | nil => cases h3
        | cons c r =>
          simp only [List.head?_cons, Option.some.injEq] at h3; subst h3
          have n1 : nm ≠ [1] := by rintro rfl; have := hd [1] (by simp); revert this; decide
          simp only [chk, Bool.and_eq_true] at h
          have g2 : (nxt s nm).g = 2 := by unfold nxt; simp [n1, hg]
          have := no_bar r (nxt (nxt s nm) [6]) (by rw [nxt]; simp [g2]) h.2.2 (fun a ha => hd a (by simp [ha]))
          apply this
          have hb : [18] ∈ b := List.mem_of_mem_head? (by rw [h1]; rfl)
          have : ([18] : W) ∈ ([6] : W) :: r := by rw [hX]; exact List.mem_append_right _ (List.mem_cons_of_mem _ (by rw [u]; exact List.mem_append_right _ hb))
          simpa using this
      rw [ite_eq_right bar]
      have : r.take (r.length - r2.length) = X ++ [[8]] := by
        have e : r = (X ++ [[8]]) ++ r2 := by rw [hX]; simp
        rw [e]; exact List.take_left' (by simp; omega)
      rw [this]; conv => rhs; rw [hX, u]
      simp
    · rfl

theorem go_id : ∀ (f : Nat) (L : List W) (s : St), Inv s → chk s L = true → L.length < f → go f L = some L
  | 0, _, _, _, _, h => by omega
  | _ + 1, [], _, _, _, _ => rfl
  | f + 1, a :: r, s, i, h, hl => by
    simp only [List.length_cons] at hl
    simp only [chk, Bool.and_eq_true] at h
    rw [go, span_eq]
    have ud := (List.takeWhile_append_dropWhile (p := notDecl) (l := r))
    have hd : ∀ x ∈ r.takeWhile notDecl, notDecl x = true := fun x hx => List.all_eq_true.1 List.all_takeWhile x hx
    have h2 := h.2
    generalize r.takeWhile notDecl = D at ud hd ⊢
    generalize r.dropWhile notDecl = R at ud ⊢
    dsimp only
    rw [← ud] at h2
    have hl2 : D.length + R.length = r.length := by rw [← ud, List.length_append]
    obtain ⟨c1, -⟩ := chk_app D R _ h2
    obtain ⟨s', i', c2⟩ := chk_inv D R _ (inv_nxt i a) h2
    have e : (if a = [1] then defn D else D) = D := by
      split
      · rename_i e; subst e; exact defn_id (by simp [nxt]) (by simp [nxt]) c1 hd
      · rfl
    rw [e, mm_id _ _ D (fun x hx => by simpa using chk_mem (Q := fun a => (OpSpec.fn a).isSome = false) (fun s a h => by unfold tst at h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h; exact h.1.1.1.1.1.2) D _ c1 x hx) (by omega),
      Option.bind_some, body_id _ D _ (inv_nxt i a) c1 (by omega), Option.bind_some, go_id f R s' i' c2 (by omega), Option.map_some, List.cons_append, ud]

/-! ### types -/
def GA (A : List W) : Prop := ∀ a ∈ A, badW a = false
def GT (t : Tab) : Prop := ∀ p ∈ t, GA p.1 ∧ GA p.2
theorem ga_tn (k : Nat) : GA [tn k] := by intro a ha; rw [List.mem_singleton.1 ha]; simp [badW, tn, T0, isNm]
theorem tst_b {s : St} {a : W} (h : tst s a = true) (b : s.b = true) : badW a = false ∧ isNm a = false := by
  unfold tst at h; rw [b] at h
  simp only [Bool.and_eq_true, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff] at h
  have h := h.1.1.1.1.2; unfold badW; rw [h.1, h.2]; exact ⟨rfl, rfl⟩
theorem ty_pl : ∀ (f : Nat) (c : Bool) (t : Tab) (L A : List W) (t' : Tab) (R : List W) (s : St), ty f c t L = some (A, t', R) → s.b = true → chk s L = true → GT t → GA A ∧ GT t' ∧ ∃ s', chk s' R = true
  | 0, _, _, _, _, _, _, _, h, _, _, _ => by simp [ty] at h
  | f + 1, true, t, L, A, t', R, s, h, b, hL, ht => by
    rw [ty] at h
    obtain ⟨⟨A0, t0, r0⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a1, a2, s1, a3⟩ := ty_pl f false t L _ _ _ s h1 b hL ht
    dsimp only at h
    split at h
    · rename_i r
      obtain ⟨⟨B, t2, r2⟩, h2, h⟩ := Option.map_eq_some_iff.1 h
      simp only [chk, Bool.and_eq_true] at a3
      obtain ⟨b1, b2, b3⟩ := ty_pl f true t0 _ _ _ _ _ h2 (by simp [nxt]) a3.2 a2
      dsimp only at h
      split at h
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨ga_tn _, b2, b3⟩
      · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨ga_tn _, fun p hp => ?_, b3⟩
        rcases List.mem_append.1 hp with hp | hp
        · exact b2 p hp
        · rw [List.mem_singleton.1 hp]; exact ⟨a1, b1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨a1, a2, s1, a3⟩
  | f + 1, false, t, L, A, t', R, s, h, b, hL, ht => by
    rw [ty.eq_def] at h; dsimp only at h
    split at h
    · simp only [chk, Bool.and_eq_true] at hL
      obtain ⟨⟨A0, t0, r0⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨a1, a2, s1, a3⟩ := ty_pl f true t _ _ _ _ _ h1 (by simp [nxt, b]) hL.2 ht
      dsimp only at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [chk, Bool.and_eq_true] at a3; exact ⟨a1, a2, _, a3.2⟩
      · cases h
    · simp only [chk, Bool.and_eq_true] at hL
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨fun a ha => by rcases (by simpa using ha) with rfl | rfl <;> decide, ht, _, hL.2.2⟩
    · rename_i a r _ _
      simp only [chk, Bool.and_eq_true] at hL
      obtain ⟨g1, g2⟩ := tst_b hL.1 b
      split at h
      · rename_i e; subst e; cases g2
      · split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact g1, ht, _, hL.2⟩
        · cases h
    · cases h
theorem tys_pl : ∀ (f : Nat) (t : Tab) (L : List W) (s : St), chk s L = true → GT t → GT (tys f t L).2
  | 0, _, _, _, _, ht => ht
  | _ + 1, _, [], _, _, ht => ht
  | f + 1, t, a :: r, s, h, ht => by
    simp only [chk, Bool.and_eq_true] at h
    rw [tys]; split
    · rename_i c
      split
      · rename_i A t1 r1 h1
        obtain ⟨-, a2, s1, a3⟩ := ty_pl _ _ _ _ _ _ _ _ h1 (by rcases c with c | c <;> simp [nxt, c]) h.2 ht
        exact tys_pl f t1 r1 s1 a3 a2
      · exact tys_pl f t r _ h.2 ht
    · exact tys_pl f t r _ h.2 ht

/-! ### the text -/
theorem sml_chk {L : List W} (hL : Tks L) {s : St} (i : Inv s) (h : chk s L = true) : sml L.flatten = some L.flatten := by
  have ln : ∀ L : List W, Tks L → L.length ≤ L.flatten.length := by
    intro L hT; induction L with
    | nil => simp
    | cons a L ih =>
      obtain ⟨h1, h2⟩ := tks_cons.1 hT
      have := List.length_pos_iff.2 (tkW_ne h1); have := ih h2; simp at *; omega
  have n : ¬ nomT L = true := by
    have g := tys_pl (L.length + 1) [] L s h (by intro p hp; cases hp)
    unfold nomT
    simp only [List.any_eq_true, not_exists, not_and]
    intro p hp a ha
    rcases List.mem_append.1 ha with ha | ha
    · have := (g p hp).1 a ha; unfold badW at this; rw [this]; simp
    · have := (g p hp).2 a ha; unfold badW at this; rw [this]; simp
  unfold sml
  rw [toks_flat L _ hL (by have := ln L hL; omega), Option.bind_some, ← ampK_eq,
    ampK_id L _ (fun a ha => by simpa using chk_mem (Q := fun a => a ≠ [67]) (fun s a h => by unfold tst at h; simp only [Bool.and_eq_true] at h; simpa using h.1.1.1.1.1.1) L s h a ha), Option.bind_some]
  rw [ite_eq_right n, go_id _ L s i h (by omega)]; rfl
/-- the same look over the words -/
def noSml : Nat → St → W → Bool
  | 0, _, _ => false
  | f + 1, s, ts => match splitTok ts with | some (a, r) => tst s a && noSml f (nxt s a) r | none => true
theorem noSml_chk : ∀ (L : List W) (f : Nat) (s : St), Tks L → noSml f s L.flatten = true → chk s L = true
  | [], _, _, _, _ => rfl
  | _ :: _, 0, _, _, h => by cases h
  | a :: L, f + 1, s, hL, h => by
    obtain ⟨h1, h2⟩ := tks_cons.1 hL
    rw [List.flatten_cons, noSml, h1] at h
    simp only [Bool.and_eq_true] at h
    simp only [chk, Bool.and_eq_true]; exact ⟨h.1, noSml_chk L f _ h2 h.2⟩
/-- **a text without small forms stays as it is** -/
theorem sml_id {ts : W} (h0 : ∃ L, Tks L ∧ L.flatten = ts) {f : Nat} (h : noSml f s0 ts = true) : sml ts = some ts := by
  obtain ⟨L, hL, rfl⟩ := h0
  exact sml_chk hL (s := s0) (by simp [Inv, s0]) (noSml_chk L f _ hL h)
end SmlSpec
