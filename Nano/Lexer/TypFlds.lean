/- Nano/Lexer/TypFlds: the fields of a declaration (`t245`, `t246`) against `TypSpec.decls`. -/
import Nano.Lexer.TypTmpl
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-- the first characters of a name, packed -/
def pack : Nat → W → UInt64 → UInt64
  | n + 1, 1 :: c :: r, a => pack n r (a * 256 + c)
  | _, _, a => a
theorem t258_ok (L : t.length < 16777216) : ∀ (n : Nat) (i : UInt64) (m r : W) (a : UInt64), identTok (t.drop i.toNat) = some (m, r) → t258 n t i a = pack n m a
  | 0, i, m, r, a, _ => by simp [t258, pack]
  | n + 1, i, m, r, a, h => by
    obtain ⟨-, C⟩ := name_cases L h
    rcases C with ⟨c0, rfl⟩ | ⟨b, m1, c1, c2, rfl, c3, c4, h4⟩
    · simp [t258, c0, pack]
    · simp only [t258, c1, c2, beq_self_eq_true, ite_true, pack]; exact t258_ok L n (i + 2) m1 r _ h4
theorem t245_ok (L : t.length < 16777216) {i : UInt64} {m r : W} (h : identTok (t.drop i.toNat) = some (m, r)) (hb : t245 t i ≠ 1) : (14 :: m) ∉ badFld := by
  intro hm
  apply hb
  simp only [t245, t258_ok L 5 i m r 0 h]
  have : ∀ x ∈ badFld, (let v := pack 5 (x.drop 1) 0
      if v == 28011 then (1 : UInt64) else if v == 427155223109 then 1 else if v == 7497059 then 1 else if v == 491327278958 then 1 else if v == 426836714867 then 1
  else if v == 427155223113 then 1 else if v == 474313092974 then 1 else if v == 409958185573 then 1 else if v == 478457782644 then 1 else 0) = 1 := by decide
  exact this _ hm

/-- a field of `mkS` -/
def mkF (ss : List S) (q : W × Nat) : Fld := { name := q.1, ty := q.2, val := valW ss q.2 (dot q.1) }

/-- `t278`: the type of a field at `i` -/
theorem t278_ok (ht : Txt t) (hu : u.length < 33554432) (Wd : World t ss P u) {i h : UInt64} {env : List (W × Nat)} (Sc : Scope t ss P ds u h env) (hh : h.toNat < 33554432) (hi : i.toNat ≤ t.length)
    (r0 : (t278 t u h i).1 ≠ 0) : ∃ cn, TyR P cn (t278 t u h i).2 ∧ i.toNat < (t278 t u h i).1.toNat ∧ (t278 t u h i).1.toNat ≤ t.length ∧
      fldTy ss (t.drop i.toNat) = some (cn, t.drop (t278 t u h i).1.toNat) := by
  have L := ht.1
  simp only [t278, show k0 + 10 = 10 from rfl, show k0 + 27 = 27 from rfl, show k0 + 37 = 37 from rfl, show k0 + 47 = 47 from rfl, show k0 + 60 = 60 from rfl, beq_iff_eq] at r0 ⊢
  by_cases k14 : bget t i = 14 ∨ bget t i = 121
  · have kk : (if bget t i = 14 then 1 else if bget t i = 121 then 1 else 0) = 1 := by rcases k14 with h | h <;> simp [h]
    simp only [kk, ite_true] at r0 ⊢
    have T := t232_ok ht hu Wd (i := i) Sc hh hi
    have D : fldTy ss (t.drop i.toNat) = named ss (t.drop i.toNat) := by
      have h0 : bget t i ≠ 0 := by rcases k14 with h | h <;> rw [h] <;> decide
      obtain ⟨_, _, D3⟩ := word_at (t := t) (i := i) rfl h0 L
      rw [D3]; rcases k14 with h | h <;> rw [h] <;> rfl
    unfold ty at T
    rw [ite_eq_left (by rw [head_drop (by decide), head_drop (by decide)]; exact k14)] at T
    rw [D]
    cases ec : named ss (t.drop i.toNat) with
    | none => rw [ec] at T; exact absurd T r0
    | some cr => rw [ec] at T; exact ⟨cr.1, T.1, T.2.1, T.2.2.1, by rw [← T.2.2.2.1]⟩
  have kk : ¬ (if bget t i = 14 then 1 else if bget t i = 121 then 1 else 0) = 1 := by simp only [not_or] at k14; simp [k14]
  simp only [kk, ite_false] at r0 ⊢
  by_cases k35 : bget t i = 35
  · obtain ⟨z1, z2, z3⟩ := word_at k35 (by decide) L
    simp only [k35, ite_true]
    exact ⟨4, .inl (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))), by omega, by omega, by rw [z3]; rfl⟩
  simp only [k35, ite_false] at r0 ⊢
  by_cases k36 : bget t i = 36
  · obtain ⟨z1, z2, z3⟩ := word_at k36 (by decide) L
    simp only [k36, ite_true]
    exact ⟨2, .inl (.inr (.inl ⟨rfl, rfl⟩)), by omega, by omega, by rw [z3]; rfl⟩
  simp only [k36, ite_false] at r0 ⊢
  by_cases k37 : bget t i = 37
  · obtain ⟨z1, z2, z3⟩ := word_at k37 (by decide) L
    simp only [k37, ite_true] at r0 ⊢
    by_cases k38 : bget t (i + 1) = 38
    · obtain ⟨y1, y2, y3⟩ := word_at k38 (by decide) L
      have j2 : i + 1 + 1 = i + 2 := by rw [UInt64.add_assoc]; rfl
      rw [j2] at y2 y3
      simp only [k38, ite_true]
      exact ⟨3, .inl (.inr (.inr (.inl ⟨rfl, rfl⟩))), by omega, by omega, by rw [z3, y3]; rfl⟩
    · simp only [k38, ite_false] at r0; exact absurd rfl r0
  simp only [k37, ite_false] at r0 ⊢
  by_cases k4 : bget t i = 4
  · obtain ⟨z1, z2, z3⟩ := word_at k4 (by decide) L
    simp only [k4, ite_true]
    exact ⟨3, .inl (.inr (.inr (.inl ⟨rfl, rfl⟩))), by omega, by omega, by rw [z3]; rfl⟩
  simp only [k4, ite_false] at r0 ⊢
  by_cases k38 : bget t i = 38
  · obtain ⟨z1, z2, z3⟩ := word_at k38 (by decide) L
    simp only [k38, ite_true]
    exact ⟨5, .inl (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))), by omega, by omega, by rw [z3]; rfl⟩
  simp only [k38, ite_false] at r0 ⊢
  by_cases k3 : bget t i = 3
  · obtain ⟨z1, z2, z3⟩ := word_at k3 (by decide) L
    simp only [k3, ite_true]
    exact ⟨1, .inl (.inl ⟨rfl, rfl⟩), by omega, by omega, by rw [z3]; rfl⟩
  · simp only [k3, ite_false] at r0; exact absurd rfl r0

theorem t246_ok (ht : Txt t) {h a : UInt64} (hh : h.toNat < 33554432) (ha : 0 < a.toNat) : ∀ (n : Nat) (i : UInt64) (u : Buf) (F : Nat) (fl : List Fld), World t ss P u → Scope t ss P ds u h [] →
    t.length - i.toNat < n → t.length - i.toNat < F → i.toNat ≤ t.length → Rows (FldR t ss P) u a (bsize u) fl → u.length + t.length ≤ 33554430 + i.toNat →
    (t246 n t h i a u).1 = 0 ∨ ∃ fs w', decls ss F (t.drop i.toNat) = some (fs, t.drop (t246 n t h i a u).1.toNat) ∧ (t246 n t h i a u).2 = u ++ w' ∧
      Rows (FldR t ss P) (u ++ w') a (bsize (u ++ w')) (fl ++ fs.map (mkF ss)) ∧ (t246 n t h i a u).1.toNat ≤ t.length ∧ cost (fs.map (mkF ss)) + i.toNat ≤ (t246 n t h i a u).1.toNat ∧
      w'.length + i.toNat ≤ (t246 n t h i a u).1.toNat ∧ ∀ q ∈ fs, ∀ f ∈ fl, f.name ≠ q.1
  | 0, _, _, _, _, _, _, h, _, _, _, _ => by omega
  | n + 1, i, u, 0, _, _, _, _, h2, _, _, _ => by omega
  | n + 1, i, u, F + 1, fl, Wd, Sc, h1, h2, hi, R, hu => by
    have L := ht.1
    have stop : decls ss (F + 1) (t.drop i.toNat) = some ([], t.drop i.toNat) → ∃ fs w', decls ss (F + 1) (t.drop i.toNat) = some (fs, t.drop i.toNat) ∧ u = u ++ w' ∧
      Rows (FldR t ss P) (u ++ w') a (bsize (u ++ w')) (fl ++ fs.map (mkF ss)) ∧ i.toNat ≤ t.length ∧ cost (fs.map (mkF ss)) + i.toNat ≤ i.toNat ∧
      w'.length + i.toNat ≤ i.toNat ∧ ∀ q ∈ fs, ∀ f ∈ fl, f.name ≠ q.1 := fun h => ⟨[], [], h, by simp, by simpa using R, hi, by simp [cost], by simp, by simp⟩
    simp only [t246, beq_iff_eq]
    by_cases h14 : bget t i = 14
    rotate_left
    · simp only [h14, ite_false, show ¬ ((0 : UInt64) = 8) by decide]
      exact .inr (stop (by simp only [decls, name_no h14]))
    simp only [h14, ite_true]
    rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
    · simp only [h0, ht.zero, show ¬ ((0 : UInt64) = 8) by decide, ite_false]
      exact .inr (stop (by simp only [decls, hn]))
    generalize t0 t i = j at *
    by_cases h8 : bget t j = 8
    rotate_left
    · simp only [h8, ite_false]
      refine .inr (stop ?_)
      simp only [decls, hn]
      split
      · rename_i e; injection e with e; injection e with _ e; exact absurd e (word_no h8)
      · rfl
    obtain ⟨y1, y2, y3⟩ := word_at h8 (by decide) L
    simp only [h8, ite_true]
    have x0 : i + 1 ≠ 0 := fun e => by rw [e] at g3; simp at g3
    have ln : (14 :: m).length = j.toNat - i.toNat := by rw [← hsl]; exact slice_len (by omega) g2
    have TT := t278_ok ht (by omega) Wd Sc hh (i := j + 1) (by omega)
    generalize t278 t u h (j + 1) = rc at TT ⊢
    obtain ⟨r, c⟩ := rc
    simp only at TT ⊢
    generalize hz : (if r = 0 then (0 : UInt64) else _) = z
    by_cases z1 : z = 1
    rotate_left
    · simp only [z1, ite_false]; exact .inl trivial
    subst z1
    simp only [ite_true]
    have r0 : ¬ r = 0 := fun h => by simp [h] at hz
    simp only [r0, ite_false] at hz
    have b5 : t245 t (i + 1) ≠ 1 := fun h => by simp only [h, ite_true] at hz; exact absurd hz (by decide)
    simp only [b5, ite_false] at hz
    have b3 : t203 16777216 t u (i + 1) a (bsize u) = 0 := by
      rcases Classical.em (t203 16777216 t u (i + 1) a (bsize u) = 0) with h | h
      · exact h
      · simp only [h, ite_false] at hz; exact absurd hz (by decide)
    simp only [b3, ite_true] at hz
    have ov : okVar ss (14 :: m) = true := by
      have T3 := t211_ok L (by omega) (i := i + 1) (by omega) hm Sc hh
      rw [hz] at T3
      rcases Classical.em (okVar ss (14 :: m) = true) with h | h
      · exact h
      · rw [ite_eq_right h] at T3; exact absurd T3 (by decide)
    have pc : (pieces m).length = 1 := by simp only [okVar, List.tail_cons, Bool.and_eq_true, beq_iff_eq] at ov; exact ov.2
    have po := pieces_one hm pc
    obtain ⟨cn, T1, T2, T3, T4⟩ := TT r0
    have LF := R.lt (by omega)
    have su : (bsize u).toNat = u.length := size_nat (by omega)
    have FR := t203_ok L (by omega) (by omega) hm po fl 16777216 a (bsize u) (by omega) ha R
    rw [b3] at FR
    have FN : ∀ f ∈ fl, f.name ≠ 14 :: m := by
      cases ef : fl.findIdx? (fun f => f.name == 14 :: m) with
      | none => intro f hf e; have := List.findIdx?_eq_none_iff.1 ef f hf; simp [e] at this
      | some k => rw [ef] at FR; obtain ⟨_, _, _, _, h, _⟩ := FR; exact absurd rfl h
    have hb : t26 (t26 u (i + 1)) c = u ++ [i + 1, c] := by simp [bpush]
    have one : Rows (FldR t ss P) (u ++ [i + 1, c]) (bsize u) (bsize (u ++ [i + 1, c])) [mkF ss (14 :: m, cn)] := by
      rw [size_two (by omega)]; exact .cons (at_last su) ⟨x0, ⟨m, _, rfl, hm, po⟩, T1, rfl⟩ .nil
    have IH := t246_ok ht hh ha n r (u ++ [i + 1, c]) F (fl ++ [mkF ss (14 :: m, cn)]) (Wd.app _) (Sc.app _) (by omega) (by omega) T3 ((R.app _).append one) (by simp; omega)
    rw [hb]
    rcases IH with IH | ⟨fs, w', d1, d2, d3, d4, d5, d6, d7⟩
    · exact .inl IH
    · refine .inr ⟨(14 :: m, cn) :: fs, [i + 1, c] ++ w', ?_, by rw [d2, List.append_assoc], ?_, d4, ?_, by rw [List.length_append]; simp; omega, ?_⟩
      · have nd : (fs.any fun q => q.1 == 14 :: m) = false := by
          simp only [List.any_eq_false, beq_iff_eq]
          intro q hq e; exact d7 q hq (mkF ss (14 :: m, cn)) (by simp) (by simp [mkF, e])
        have D : decls ss (F + 1) (t.drop i.toNat) = (fldTy ss (t.drop (j + 1).toNat)).bind fun (c, r1) => (decls ss F r1).bind fun (l, r2) =>
            if (14 :: m) ∈ badFld ∨ okVar ss (14 :: m) = false ∨ (l.any fun q => q.1 == 14 :: m) = true then none else some ((14 :: m, c) :: l, r2) := by
          simp only [decls, hn, y3]
        rw [D, T4]
        simp only [Option.bind_some, d1, ov, t245_ok L hm b5, nd, Bool.true_eq_false, or_self, Bool.false_eq_true, ite_false]
      · rw [← List.append_assoc]; simpa using d3
      · have : cost (((14 :: m, cn) :: fs).map (mkF ss)) = (14 :: m).length + 2 + cost (fs.map (mkF ss)) := by simp [cost, mkF]
        rw [this, ln]; omega
      · intro q hq f hf
        rcases List.mem_cons.1 hq with rfl | hq
        · exact FN f hf
        · exact d7 q hq f (by simp [hf])
end TypSound
