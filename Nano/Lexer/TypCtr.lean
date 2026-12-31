/- Nano/Lexer/TypCtr: the constructors of an `inductive` with their fields (`t378` to `t380`, `t310`) and the row of an enum (`t321`, Typ.lean)
against `two`, `cflds`, `ctrF`, `ctrsOk`, `mkE` (TypSpec.lean). -/
import Nano.Lexer.TypTab
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem ctrsOk_cons {x : W} {r : List W} : ctrsOk (x :: r) = true ↔ x ∉ badFld ∧ (pieces x.tail).length = 1 ∧ x ∉ r ∧ ctrsOk r = true := by
  simp only [ctrsOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]
theorem Rows.snoc {α} {R : α → UInt64 → UInt64 → Prop} {a : UInt64} {l : List α} {f : α} {x p : UInt64} (hu : u.length < 2 ^ 62) (H : Rows R u a (bsize u) l) (h : R f x p) :
    Rows R (u ++ [x, p]) a (bsize (u ++ [x, p])) (l ++ [f]) := by
  rw [size_two hu]; exact (H.app _).append (.cons (at_last (size_nat (by omega))) h .nil)

/-! ### the fields of a constructor -/
/-- the field names `xs` stand from `i` to `j`, each after the user's name of the field -/
inductive TwoAt (t : Buf) : UInt64 → UInt64 → List W → Prop
  | nil {i} : TwoAt t i i []
  | cons {i j m r xs} : i.toNat + 1 < (t0 t i).toNat → (t0 t i).toNat + 1 < (t0 t (t0 t i)).toNat → (t0 t i + 1).toNat = (t0 t i).toNat + 1 → m.length + 1 = (t0 t (t0 t i)).toNat - (t0 t i).toNat →
      identTok (t.drop (t0 t i + 1).toNat) = some (m, r) → pieces m = [14 :: m] → TwoAt t (t0 t (t0 t i)) j xs → TwoAt t i j ((14 :: m) :: xs)
theorem TwoAt.le {i j xs} (H : TwoAt t i j xs) : i.toNat + 4 * xs.length ≤ j.toNat := by
  induction H with
  | nil => simp
  | cons _ _ _ _ _ _ _ ih => simp only [List.length_cons]; omega
theorem t378_ok (ht : Txt t) (hu : u.length < 33554432) {h : UInt64} (Sc : Scope t ss P ds u h []) (hh : h.toNat < 33554432) : ∀ (n : Nat) (i : UInt64) (F : Nat), t.length - i.toNat < n → t.length - i.toNat < F → i.toNat ≤ t.length →
    t378 n t u h i = 0 ∨ ∃ xs, TwoAt t i (t378 n t u h i) xs ∧ (t378 n t u h i).toNat ≤ t.length ∧ two ss F (t.drop i.toNat) = some (xs, t.drop (t378 n t u h i).toNat)
  | 0, _, _, h, _, _ => by omega
  | n + 1, i, 0, _, h, _ => by omega
  | n + 1, i, F + 1, h1, h2, hi => by
    have L := ht.1
    have Z : ∀ n, t378 n t u h 0 = 0 := fun n => by cases n <;> simp [t378, ht.zero]
    simp only [t378, two, beq_iff_eq]
    by_cases h14 : bget t i = 14
    rotate_left
    · simp only [h14, ite_false, name_no h14]; exact .inr ⟨[], .nil, hi, rfl⟩
    simp only [h14, ite_true]
    rcases name_ok ht h14 with ⟨h0, -⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
    · simp only [h0, ht.zero, show ¬ ((0 : UInt64) = 14) by decide, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; exact .inl trivial
    simp only [hn]
    by_cases k14 : bget t (t0 t i) = 14
    rotate_left
    · simp only [k14, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    simp only [k14, ite_true]
    rcases name_ok ht k14 with ⟨h0', -⟩ | ⟨h0', g1', g2', g3', m', hn', hsl', hm'⟩
    · rw [h0', Z]; left; rw [ite_self]
    have T1 := t201_ok L 16777216 (t0 t i + 1) m' _ (by omega) hm'
    have T2 := t211_ok L hu (i := i + 1) (by omega) hm Sc hh
    rw [T1, T2]
    by_cases po : (pieces m').length = 1
    rotate_left
    · simp only [po, ite_false, ite_true, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    by_cases ov : okVar ss (14 :: m) = true
    rotate_left
    · simp only [ov, Bool.false_eq_true, ite_false, ite_self, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    simp only [po, ov, ite_true, show ¬ ((1 : UInt64) = 0) by decide, ite_false]
    rcases t378_ok ht hu Sc hh n (t0 t (t0 t i)) F (by omega) (by omega) g2' with IH | ⟨xs, a1, a2, a3⟩
    · exact .inl IH
    · refine .inr ⟨(14 :: m') :: xs, .cons g1 g1' g3' ?_ hm' (pieces_one hm' po) a1, a2, ?_⟩
      · have := congrArg List.length hsl'; rw [slice_len (by omega) g2'] at this; simp only [List.length_cons] at this; omega
      · simp only [hn', Option.bind_some, List.tail_cons, po, ov, beq_self_eq_true, Bool.and_self, ite_true, a3, Option.map_some]
/-- `t379`: they become field rows -/
theorem t379_ok {c : UInt64} {cn : Nat} (hc : TyR P cn c) {j : UInt64} : ∀ {i xs} (_ : TwoAt t i j xs) (n : Nat) (u : Buf), xs.length < n → u.length + 2 * xs.length < 2 ^ 62 →
    ∃ w, t379 n t i j c u = u ++ w ∧ w.length = 2 * xs.length ∧ Rows (FldR t ss P) (u ++ w) (bsize u) (bsize (u ++ w)) ((xs.map (·, cn)).map (mkF ss)) ∧ cost ((xs.map (·, cn)).map (mkF ss)) + i.toNat ≤ j.toNat := by
  intro i xs H
  induction H with
  | nil =>
    intro n u hn hu; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact ⟨[], by simp [t379, UInt64.lt_iff_toNat_lt], rfl, by simpa using Rows.nil, by simp [cost]⟩
  | @cons i j m r xs h1 h2 h3 h4 h5 h6 H ih =>
    intro n u hn hu; obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [List.length_cons] at hn hu
    have le := H.le
    obtain ⟨w, a1, a2, a3, a4⟩ := ih n (u ++ [t0 t i + 1, c]) (by omega) (by simp; omega)
    have lt : i < j := by rw [UInt64.lt_iff_toNat_lt]; omega
    refine ⟨[t0 t i + 1, c] ++ w, by simp only [t379, lt, ite_true]; rw [show t26 (t26 u (t0 t i + 1)) c = u ++ [t0 t i + 1, c] by simp [bpush], a1]; simp, by simp [a2]; omega, ?_, ?_⟩
    · rw [← List.append_assoc]
      refine .cons (x := t0 t i + 1) (p := c) (((at_last (size_nat (by omega))).app _)) ⟨fun e => by rw [e] at h3; simp at h3, ⟨m, r, rfl, h5, h6⟩, hc, rfl⟩ ?_
      rw [← size_two (by omega) (t0 t i + 1) c]; exact a3
    · have : cost ((((14 :: m) :: xs).map (·, cn)).map (mkF ss)) = m.length + 3 + cost ((xs.map (·, cn)).map (mkF ss)) := by simp [cost, mkF]
      rw [this]; omega
theorem cost_app (l l' : List Fld) : cost (l ++ l') = cost l + cost l' := by simp [cost]
/-- `t380`: the groups of fields -/
theorem t380_ok (ht : Txt t) {h : UInt64} (hh : h.toNat < 33554432) : ∀ (n : Nat) (i : UInt64) (u : Buf) (F : Nat), World t ss P u → Scope t ss P ds u h [] → t.length - i.toNat < n → t.length - i.toNat < F →
    i.toNat ≤ t.length → u.length + t.length ≤ 33554430 + i.toNat →
    (t380 n t h i u).1 = 0 ∨ ∃ fs w', cflds ss F (t.drop i.toNat) = some (fs, t.drop (t380 n t h i u).1.toNat) ∧ (t380 n t h i u).2 = u ++ w' ∧ w'.length = 2 * fs.length ∧
      Rows (FldR t ss P) (u ++ w') (bsize u) (bsize (u ++ w')) (fs.map (mkF ss)) ∧ (t380 n t h i u).1.toNat ≤ t.length ∧ cost (fs.map (mkF ss)) + i.toNat ≤ (t380 n t h i u).1.toNat
  | 0, _, _, _, _, _, h, _, _, _ => by omega
  | n + 1, i, u, 0, _, _, _, h2, _, _ => by omega
  | n + 1, i, u, F + 1, Wd, Sc, h1, h2, hi, hu => by
    have L := ht.1
    simp only [t380, beq_iff_eq]
    by_cases h6 : bget t i = 6
    rotate_left
    · simp only [h6, ite_false]
      refine .inr ⟨[], [], ?_, by simp, rfl, by simpa using Rows.nil, hi, by simp [cost]⟩
      unfold cflds; split
      · rename_i e; cases e
      · rename_i e; exact absurd e (word_no h6)
      · rfl
    obtain ⟨x1, x2, x3⟩ := word_at h6 (by decide) L
    simp only [h6, ite_true]
    have TW := t378_ok ht (by omega) Sc hh 16777216 (i + 1) (F + 1) (by omega) (by omega) (by omega)
    generalize t378 16777216 t u h (i + 1) = j at *
    by_cases h8 : bget t j = 8
    rotate_left
    · simp only [h8, ite_false, show ¬ ((0 : UInt64) = 7) by decide]; exact .inl trivial
    obtain ⟨y1, y2, y3⟩ := word_at h8 (by decide) L
    rcases TW with rfl | ⟨xs, a1, a2, a3⟩
    · rw [ht.zero] at h8; cases h8
    have TT := t278_ok ht (by omega) Wd Sc hh (i := j + 1) (by omega)
    simp only [h8, ite_true]
    generalize t278 t u h (j + 1) = rc at TT ⊢
    obtain ⟨r, c⟩ := rc
    simp only at TT ⊢
    by_cases r0 : r = 0
    · simp only [r0, ite_true, show ¬ ((0 : UInt64) = 7) by decide, ite_false]; exact .inl trivial
    obtain ⟨cn, T1, T2, T3, T4⟩ := TT r0
    have c2 : c = 27 ↔ cn = 2 := T1.eq_iff Wd (.inl (.inr (.inl ⟨rfl, rfl⟩)))
    have c3 : c = 37 ↔ cn = 3 := T1.eq_iff Wd (.inl (.inr (.inr (.inl ⟨rfl, rfl⟩))))
    simp only [r0, ite_false, c2, c3, T1.n4 Wd]
    by_cases e2 : cn = 2
    · simp only [e2, ite_true, show ¬ ((0 : UInt64) = 7) by decide, ite_false]; exact .inl trivial
    by_cases e3 : cn = 3
    · simp only [e3, ite_true, ite_self, show ¬ ((0 : UInt64) = 7) by decide, ite_false]; exact .inl trivial
    by_cases e4 : cn = 4
    · simp only [e4, ite_true, ite_self, show ¬ ((0 : UInt64) = 7) by decide, ite_false]; exact .inl trivial
    simp only [e2, e3, e4, ite_false]
    by_cases h7 : bget t r = 7
    rotate_left
    · simp only [h7, ite_false]; exact .inl trivial
    obtain ⟨z1, z2, z3⟩ := word_at h7 (by decide) L
    simp only [h7, ite_true]
    have le := a1.le
    obtain ⟨w1, b1, b2, b3, b4⟩ := t379_ok (ss := ss) T1 a1 16777216 u (by omega) (by omega)
    rw [b1]
    rcases t380_ok ht hh n (r + 1) (u ++ w1) F (Wd.app _) (Sc.app _) (by omega) (by omega) (by omega) (by rw [List.length_append]; omega) with IH | ⟨fs, w2, d1, d2, d3, d4, d5, d6⟩
    · exact .inl IH
    · refine .inr ⟨xs.map (·, cn) ++ fs, w1 ++ w2, ?_, by rw [d2, List.append_assoc], by simp [b2, d3]; omega, ?_, d5, ?_⟩
      · rw [x3]; simp only [cflds, a3, Option.bind_some, y3, T4, z3, e2, e3, e4, or_self, ite_false, d1, Option.map_some]
      · rw [← List.append_assoc, List.map_append]; exact (b3.app w2).append d4
      · rw [List.map_append, cost_app]; omega

/-! ### the constructors -/
theorem cends_app (b : Nat) (cs cs' : List W) : ∀ (ar ar' : List Nat), ar.length = cs.length → cends b (cs ++ cs') (ar ++ ar') = cends b cs ar ++ cends (b + 2 * ar.sum) cs' ar' := by
  induction cs generalizing b with
  | nil => intro ar ar' h; have := List.eq_nil_of_length_eq_zero h; subst this; simp [cends]
  | cons c cs ih =>
    intro ar ar' h
    cases ar with
    | nil => simp at h
    | cons a ar =>
      simp only [List.cons_append, cends, List.headD_cons, List.tail_cons, List.sum_cons]
      rw [ih _ _ _ (by simpa using h)]; congr 3; omega
theorem cends_fst (b : Nat) (cs : List W) (ar : List Nat) : (cends b cs ar).map (·.1) = cs := by
  induction cs generalizing b ar with
  | nil => rfl
  | cons c cs ih => simp only [cends, List.map_cons, ih]
theorem cends_zero (b : Nat) (cs : List W) : ∀ ar : List Nat, ar.sum = 0 → cends b cs ar = cends b cs [] := by
  induction cs generalizing b with
  | nil => intro ar _; rfl
  | cons c cs ih =>
    intro ar h
    have h1 : ar.headD 0 = 0 ∧ ar.tail.sum = 0 := by cases ar <;> simp at h ⊢; exact h
    simp only [cends, h1.1, List.headD_nil, List.tail_nil, Nat.mul_zero, Nat.add_zero, ih _ _ h1.2]
/-- `t310`: the constructors from `i` on, after those of `cl`; `z`: their rows, `u` ends with their fields -/
theorem t310_ok (ht : Txt t) {h : UInt64} (hh : h.toNat < 33554432) : ∀ (n : Nat) (i : UInt64) (u z : Buf) (F : Nat) (cl : List (W × Nat)), World t ss P u → Scope t ss P ds u h [] → t.length - i.toNat < n → t.length - i.toNat < F → i.toNat ≤ t.length →
    Rows (CtrR t) z 2 (bsize z) cl → u.length + t.length ≤ 33554430 + i.toNat → z.length + t.length ≤ 33554430 + i.toNat →
    (t310 n t h i u z).1 = 0 ∨ ∃ (cs : List (W × List (W × Nat))) (w' zw : W), ctrF ss F (t.drop i.toNat) = some (cs, t.drop (t310 n t h i u z).1.toNat) ∧ (t310 n t h i u z).2.1 = u ++ w' ∧ (t310 n t h i u z).2.2 = z ++ zw ∧
      zw.length = 2 * cs.length ∧ w'.length = 2 * (cs.flatMap (·.2)).length ∧ Rows (FldR t ss P) (u ++ w') (bsize u) (bsize (u ++ w')) ((cs.flatMap (·.2)).map (mkF ss)) ∧
      Rows (CtrR t) (z ++ zw) 2 (bsize (z ++ zw)) (cl ++ cends u.length (cs.map (·.1)) (cs.map (·.2.length))) ∧
      (t310 n t h i u z).1.toNat ≤ t.length ∧ cost ((cs.flatMap (·.2)).map (mkF ss)) + zw.length + i.toNat ≤ (t310 n t h i u z).1.toNat ∧ ctrsOk (cs.map (·.1)) = true ∧ ∀ c ∈ cs.map (·.1), c ∉ cl.map (·.1)
  | 0, _, _, _, _, _, _, _, h, _, _, _, _, _ => by omega
  | n + 1, i, u, z, 0, _, _, _, _, h2, _, _, _, _ => by omega
  | n + 1, i, u, z, F + 1, cl, Wd, Sc, h1, h2, hi, R, hu, hz => by
    have L := ht.1
    simp only [t310, beq_iff_eq]
    by_cases h14 : bget t i = 14
    rotate_left
    · simp only [h14, ite_false]
      exact .inr ⟨[], [], [], by simp only [ctrF, name_no h14], by simp, by simp, rfl, rfl, by simpa using Rows.nil, by simpa [cends] using R, hi, by simp [cost], rfl, by simp⟩
    simp only [h14, ite_true]
    rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
    · -- a malformed name
      simp only [h0]
      have E : ∀ u' : Buf, t380 16777216 t h 0 u' = (0, u') := fun u' => by rw [show (16777216 : Nat) = 16777215 + 1 from rfl, t380]; simp [ht.zero]
      simp only [E, ite_true]; left; rw [ite_self]
    have T1 := t201_ok L 16777216 (i + 1) m _ (by omega) hm
    by_cases b1 : t245 t (i + 1) = 1
    · simp only [b1, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; exact .inl trivial
    simp only [b1, ite_false, T1]
    by_cases b3 : (pieces m).length = 1
    rotate_left
    · simp only [b3, ite_false, ite_self, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    have po := pieces_one hm b3
    have LL := R.lt (by omega)
    have sz : (bsize z).toNat = z.length := size_nat (by omega)
    have G := t203_gen (key := Prod.fst) (fun _ _ _ h => h.2.1) L (by omega) (i := i + 1) (by omega) hm po cl 16777216 2 (bsize z) (by omega) (by decide) R
    by_cases b2 : t203 16777216 t z (i + 1) 2 (bsize z) = 0
    rotate_left
    · simp only [b2, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    simp only [b2, ite_true, b3]
    have nw : (14 :: m) ∉ cl.map (·.1) := by
      intro hc; obtain ⟨f, hf, e'⟩ := List.mem_map.1 hc
      cases e : cl.findIdx? (fun f => f.1 == 14 :: m) with
      | none => rw [List.findIdx?_eq_none_iff] at e; have := e _ hf; simp [e'] at this
      | some k => rw [e] at G; obtain ⟨_, _, _, -, h, -⟩ := G; exact h b2
    have C := t380_ok (ds := ds) ht hh 16777216 (t0 t i) u (F + 1) Wd Sc (by omega) (by omega) g2 (by omega)
    generalize t380 16777216 t h (t0 t i) u = ju at C ⊢
    obtain ⟨j, u1⟩ := ju
    simp only at C ⊢
    by_cases j0 : j = 0
    · simp only [j0, ite_true]; exact .inl trivial
    simp only [j0, ite_false]
    rcases C with C | ⟨fs, w1, c1, rfl, c3, c4, c5, c6⟩
    · exact absurd C j0
    have ln : fs.length ≤ cost (fs.map (mkF ss)) := by have := cost_ge (fs.map (mkF ss)); rw [List.length_map] at this; omega
    have ln2 := cost_ge (fs.map (mkF ss)); rw [List.length_map] at ln2
    have hb : t26 (t26 z (i + 1)) (bsize (u ++ w1)) = z ++ [i + 1, bsize (u ++ w1)] := by simp [bpush]
    have s1 : (bsize (u ++ w1)).toNat = u.length + 2 * fs.length := by rw [size_nat (by rw [List.length_append]; omega), List.length_append, c3]
    rw [hb]
    have IH := t310_ok ht hh n j (u ++ w1) (z ++ [i + 1, bsize (u ++ w1)]) F (cl ++ [(14 :: m, u.length + 2 * fs.length)]) (Wd.app _) (Sc.app _) (by omega) (by omega) c5
      (R.snoc (by omega) ⟨fun e => by rw [e] at g3; simp at g3, ⟨m, _, rfl, hm, po⟩, s1⟩) (by rw [List.length_append]; omega) (by simp; omega)
    rcases IH with IH | ⟨cs, w', zw, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11⟩
    · exact .inl IH
    · refine .inr ⟨(14 :: m, fs) :: cs, w1 ++ w', [i + 1, bsize (u ++ w1)] ++ zw, ?_, by rw [d2, List.append_assoc], by rw [d3, List.append_assoc], by simp [d4]; omega, by simp [c3, d5]; omega, ?_, ?_, d8, ?_, ?_, ?_⟩
      · simp only [ctrF, hn, c1, Option.bind_some, d1, Option.map_some]
      · rw [← List.append_assoc]; simp only [List.flatMap_cons, List.map_append]; exact (c4.app w').append d6
      · rw [← List.append_assoc]; rw [List.length_append, c3] at d7
        simpa [cends] using d7
      · simp only [List.flatMap_cons, List.map_append, cost_app, List.length_append, List.length_cons, List.length_nil]; omega
      · refine ctrsOk_cons.2 ⟨t245_ok L hm b1, b3, fun h => d11 _ h (by simp), d10⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact nw
        · intro h; exact d11 c hc (by rw [List.map_append]; exact List.mem_append_left _ h)

/-- `t321`: the tables with a new enum -/
theorem t321_ok (Wd : World t ss P u) {h x k : UInt64} {n : W} {cs : List W} {q : Bool} {z : Buf} (Sc : Scope t ss P ds u h []) (x0 : x ≠ 0) (N : Nm t x n) (hd : ds.find? (fun d => d.name == n) = none)
    (h47 : 60 ≤ u.length) (hu : u.length < 33554000) (h0 : cs ≠ []) (h62 : cs.length ≤ 244) (hk : k = if q then 4 else 3) (hz : 2 ≤ z.length ∧ z.length ≤ 600) (C : Rows (CtrR t) z 2 (bsize z) (cends u.length cs []))
    (fl : ss = [] → bget u 0 = 0) :
    (t321 h x k z u).length = u.length + z.length + 11 ∧ (∃ w, t321 h x k z u = u ++ w) ∧
      World t (ss ++ [mkE n cs q]) (P ++ [bsize (t321 h x k z u) - 13]) (t321 h x k z u) ∧ Scope t (ss ++ [mkE n cs q]) (P ++ [bsize (t321 h x k z u) - 13]) ds (t321 h x k z u) (bsize (t321 h x k z u) - 13) [] := by
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  have sz : (bsize z).toNat = z.length := size_nat (by omega)
  generalize hzc : z.drop 2 = zc
  have lz : zc.length + 2 = z.length := by rw [← hzc, List.length_drop]; omega
  have CP : t6 16777216 z 2 (bsize z) u = u ++ zc := t6_any _ _ _ _ _ ⟨z.take 2, [], by rw [← hzc]; simp, by simp; omega⟩ (by rw [sz]; simp; omega) (by omega) (by omega)
  have E : t321 h x k z u = u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k]) := by simp [t321, t205_eq, bpush, CP]
  rw [E]
  have K : k = knd (mkE n cs q) := by rw [hk]; cases q <;> simp [knd, mkE, h0]
  have s1 : (bsize (u ++ zc)).toNat = u.length + zc.length := by rw [size_nat (by rw [List.length_append]; omega), List.length_append]
  have ln : (u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])).length = u.length + zc.length + 13 := by simp; omega
  have hp : bsize (u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])) - 13 = bsize (u ++ zc) := by
    apply UInt64.toNat_inj.1
    have e := size_nat (u := u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])) (by omega)
    rw [ln] at e
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e, s1]; simp
  rw [hp]
  refine ⟨by rw [ln]; omega, ⟨_, rfl⟩, ?_⟩
  have B := (Wd.app (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])).base
  generalize bget (u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])) 0 = g0 at B
  have e : ∀ (a b c : List UInt64), At (u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])) 0 (a ++ b ++ c) → At (u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])) a.length b := fun a b c h => by simpa using h.left.right
  refine newT (s := mkE n cs q) (fa := bsize u) (b := bsize u) (p0 := 1) (p1 := 2) (p2 := 4) (p3 := 4) (c0 := bsize u) (c1 := bsize (u ++ zc)) Wd Sc x0 N hd h47 (by omega) ?_ (by omega) ?_ (e [g0] [3] _ B) (e [g0, 3] [256, 0] _ B) (e [g0, 3, 256, 0] [] _ B)
    rfl rfl rfl (by decide) (by omega) ?_ h62 ⟨h0, rfl⟩ (fun _ => rfl) (fun _ => rfl) (fun h => by cases h) (fun h => by cases h) (fun h => by rw [fl h]; rfl) ?_ (by simp [mkE]) ?_ (by simp only [mkE, h0, ite_false]; exact Nat.zero_le _)
  · rw [← K, s1]; exact ⟨u ++ zc, [], by simp, by simp⟩
  · simp only [mkE, h0, ite_false]; exact .nil
  · rw [su]
    have M := C.move (by omega) (v := u ++ (zc ++ [h, x, 2, bsize (u ++ zc), bsize u, bsize u, 1, 2, 4, 4, bsize u, bsize (u ++ zc), k])) (q := bsize u) (by rw [su]; exact ⟨u, _, by rw [← hzc]; simp only [List.append_assoc]; rfl, rfl⟩) (by omega)
    have LC := (C.lt (by omega)).1
    have : bsize u + UInt64.ofNat (2 * (cends u.length cs []).length) = bsize (u ++ zc) := by
      apply UInt64.toNat_inj.1
      rw [sz] at LC; simp only [UInt64.reduceToNat] at LC
      have e : (UInt64.ofNat (2 * (cends u.length cs []).length)).toNat = 2 * (cends u.length cs []).length := by simp; omega
      rw [toU (by omega), e, s1, su]; omega
    rwa [this] at M
  · intro w hw; simp only [mkE, List.mem_singleton] at hw; rw [hw]; decide
  · simp [mkE]
end TypSound
