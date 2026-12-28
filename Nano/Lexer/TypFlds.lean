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
    simp only [t246, show k0 + 10 = 10 from rfl, beq_iff_eq]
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
    -- the type
    have TT : ∀ r c, (if bget t (j + 1) = 14 then t232 t u h (j + 1) else (j + 2, 10)) = (r, c) → (if r = 0 then (0 : UInt64) else if (if bget t (j + 1) = 3 then 14 else bget t (j + 1)) = 14 then 1 else 0) = 1 →
        ∃ cn, TyR P cn c ∧ j.toNat + 1 < r.toNat ∧ r.toNat ≤ t.length ∧
          (match t.drop (j + 1).toNat with | 3 :: r1 => some (1, r1) | _ => (name (t.drop (j + 1).toNat)).bind fun (T, r1) => (codeOf ss T).map (·, r1)) = some (cn, t.drop r.toNat) := by
      intro r c e hz
      by_cases k14 : bget t (j + 1) = 14
      · simp only [k14, ite_true] at e
        have T := t232_ok ht (by omega) Wd (i := j + 1) Sc hh (by omega)
        rw [e] at T
        have D : (match t.drop (j + 1).toNat with | 3 :: r1 => some (1, r1) | _ => (name (t.drop (j + 1).toNat)).bind fun (T, r1) => (codeOf ss T).map (·, r1)) =
            (name (t.drop (j + 1).toNat)).bind fun (T, r1) => (codeOf ss T).map (·, r1) := by
          split
          · rename_i e; exact absurd e (word_no (by rw [k14]; decide))
          · rfl
        rw [D]
        have r0 : ¬ r = 0 := fun h => by simp [h] at hz
        rcases name_ok ht k14 with ⟨n0, nn⟩ | ⟨n0, q1, q2, q3, m2, nn, q4, q5⟩
        · exfalso
          simp only [ty, nn] at T
          obtain ⟨_, _, D3⟩ := word_at k14 (by decide) L
          rw [D3] at T; simp [plainTy] at T; exact r0 T
        · simp only [ty, nn] at T
          cases ec : codeOf ss (14 :: m2) with
          | none => rw [ec] at T; exact absurd T r0
          | some cn =>
            rw [ec] at T; simp only [Option.map_some] at T
            exact ⟨cn, T.1, by omega, T.2.2.1, by rw [nn]; simp [ec, T.2.2.2.1]⟩
      · simp only [k14, ite_false] at e
        injection e with e1 e2; subst e1 e2
        have k3 : bget t (j + 1) = 3 := by
          rcases Classical.em (bget t (j + 1) = 3) with h | h
          · exact h
          · simp [h, k14] at hz
        obtain ⟨z1, z2, z3⟩ := word_at k3 (by decide) L
        have j2 : j + 1 + 1 = j + 2 := by rw [UInt64.add_assoc]; rfl
        rw [j2] at z2 z3
        exact ⟨1, .inl ⟨rfl, rfl⟩, by omega, by omega, by rw [z3]; rfl⟩
    generalize hrc : (if bget t (j + 1) = 14 then t232 t u h (j + 1) else (j + 2, 10)) = rc at TT ⊢
    obtain ⟨r, c⟩ := rc
    simp only
    generalize hz : (if r = 0 then (0 : UInt64) else if (if bget t (j + 1) = 3 then 14 else bget t (j + 1)) = 14 then _ else 0) = z
    by_cases z1 : z = 1
    rotate_left
    · simp only [z1, ite_false]; exact .inl trivial
    subst z1
    simp only [ite_true]
    have r0 : ¬ r = 0 := fun h => by simp [h] at hz
    have k3 : (if bget t (j + 1) = 3 then 14 else bget t (j + 1)) = 14 := by
      rcases Classical.em ((if bget t (j + 1) = 3 then 14 else bget t (j + 1)) = 14) with h | h
      · exact h
      · simp only [h, r0, ite_false] at hz; exact absurd hz (by decide)
    simp only [r0, k3, ite_false, ite_true] at hz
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
    obtain ⟨cn, T1, T2, T3, T4⟩ := TT r c rfl (by simp only [r0, k3, ite_false, ite_true])
    have LF := R.lt (by omega)
    have su : (bsize u).toNat = u.length := size_nat (by omega)
    have FR := t203_ok L (by omega) (by omega) hm po fl 16777216 a (bsize u) (by omega) ha R
    rw [b3] at FR
    have FN : ∀ f ∈ fl, f.name ≠ 14 :: m := by
      cases ef : fl.findIdx? (fun f => f.name == 14 :: m) with
      | none => intro f hf e; have := List.findIdx?_eq_none_iff.1 ef f hf; simp [e] at this
      | some k => rw [ef] at FR; obtain ⟨_, _, _, _, h, _⟩ := FR; exact absurd rfl h
    have hb : bpush (bpush u (i + 1)) c = u ++ [i + 1, c] := by simp [bpush]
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
        have D : decls ss (F + 1) (t.drop i.toNat) = (match t.drop (j + 1).toNat with | 3 :: r1 => some (1, r1) | _ => (name (t.drop (j + 1).toNat)).bind fun (T, r1) => (codeOf ss T).map (·, r1)).bind fun (c, r1) => (decls ss F r1).bind fun (l, r2) =>
            if (14 :: m) ∈ badFld ∨ okVar ss (14 :: m) = false ∨ (l.any fun q => q.1 == 14 :: m) = true then none else some ((14 :: m, c) :: l, r2) := by
          simp only [decls, hn, y3]; rfl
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
