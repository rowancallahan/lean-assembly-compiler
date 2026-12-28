/- Nano/Lexer/TypTab: a new structure or def in the tables (`t252`; `World`, `Glob`). -/
import Nano.Lexer.TypFlds
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### one more structure changes nothing for the others -/
theorem row_old {s : S} {c : Nat} (h : c < ss.length + 2) : row (ss ++ [s]) c = row ss c := by
  unfold row; split
  · rfl
  · rw [List.getElem?_append_left (by omega)]
theorem row_new {s : S} : row (ss ++ [s]) (ss.length + 2) = some s := by simp [row]
theorem TyR.more {c : Nat} {q p : UInt64} (h : TyR P c q) : TyR (P ++ [p]) c q :=
  h.imp id fun ⟨a, b⟩ => ⟨a, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b⟩
theorem TyR.old {c : Nat} {q : UInt64} (hl : P.length = ss.length) (h : TyR P c q) : c < ss.length + 2 := by
  rcases h with ⟨rfl, _⟩ | ⟨a, b⟩
  · omega
  · have := (List.getElem?_eq_some_iff.1 b).1; omega
theorem Rows.mono {α} {R R' : α → UInt64 → UInt64 → Prop} {a b l} (h : ∀ f x p, R f x p → R' f x p) (H : Rows R u a b l) : Rows R' u a b l := by
  induction H with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons h1 (h _ _ _ h2) ih
theorem FldR.more (hl : P.length = ss.length) {s : S} {p : UInt64} {f : Fld} {x q : UInt64} (h : FldR t ss P f x q) : FldR t (ss ++ [s]) (P ++ [p]) f x q :=
  ⟨h.1, h.2.1, h.2.2.1.more, by rw [h.2.2.2]; unfold valW; rw [row_old (h.2.2.1.old hl)]⟩
theorem TyRow.more (hl : P.length = ss.length) {s : S} {p : UInt64} {c : Nat} {q : UInt64} (hc : c < ss.length + 2) (h : TyRow t ss P u c q) : TyRow t (ss ++ [s]) (P ++ [p]) u c q := by
  obtain ⟨a1, a2, a3, a, b, a0, b1, b2, b3, h1, h2, h3, h4⟩ := h
  refine ⟨a1, a2, a3, a, b, a0, b1, b2, b3, h1, h2, ?_, ?_⟩
  · have : flds (ss ++ [s]) c = flds ss c := by unfold flds; rw [row_old hc]
    rw [this]; exact h3.mono fun _ _ _ h => h.more hl
  · have e1 : tyW (ss ++ [s]) c = tyW ss c := by unfold tyW; rw [row_old hc]
    have e2 : valT (ss ++ [s]) c = valT ss c := by unfold valT; rw [row_old hc]
    have e3 : splT (ss ++ [s]) c = splT ss c := by unfold splT; rw [row_old hc]
    rw [e1, e2, e3]; exact h4

theorem codeOf_app {s : S} {n : W} : codeOf (ss ++ [s]) n = match codeOf ss n with | some c => some c | none => if s.name = n then some (ss.length + 2) else none := by
  simp only [codeOf, List.findIdx?_append]
  cases ss.findIdx? fun s => s.name == n with
  | some k => simp
  | none => by_cases h : s.name = n <;> simp [h, List.findIdx?_cons]
theorem DefR.more {d : D} {q p : UInt64} (h : DefR P u d q) : DefR (P ++ [p]) u d q := by
  obtain ⟨h, x, p', a, b, h1, h2, h3⟩ := h
  exact ⟨h, x, p', a, b, h1, h2.more, h3.mono fun _ _ _ h => h.more⟩
theorem Glob.newS {s : S} {p h x r : UInt64} {g} (hl : P.length = ss.length) (G : Glob ss P ds u g) (hc : codeOf ss s.name = none) (hd : ds.find? (fun d => d.name == s.name) = none) (A : At u p.toNat [h, x, 2, r]) :
    Glob (ss ++ [s]) (P ++ [p]) ds u ((s.name, p) :: g) := by
  intro n
  have T : TyR (P ++ [p]) (ss.length + 2) p := .inr ⟨by omega, by simp [← hl]⟩
  by_cases e : n = s.name
  · subst e
    refine ⟨fun q hq => .inr ⟨ss.length + 2, by rw [codeOf_app, hc]; simp, ?_, by omega, hd, ?_⟩, fun h => by simp at h⟩
    · simp at hq; subst hq; exact T
    · simp at hq; subst hq; exact ⟨h, x, r, A⟩
  · have E : codeOf (ss ++ [s]) n = codeOf ss n := by
      rw [codeOf_app]; cases codeOf ss n with
      | some c => rfl
      | none => simp [Ne.symm e]
    have L : ((s.name, p) :: g).lookup n = g.lookup n := by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]
    rw [E, L]
    refine ⟨fun q hq => ?_, (G n).2⟩
    rcases (G n).1 q hq with ⟨d, h1, h2, h3⟩ | ⟨c, h1, h2, h3, h4, h5⟩
    · exact .inl ⟨d, h1, h2, h3.more⟩
    · exact .inr ⟨c, h1, h2.more, h3, h4, h5⟩
theorem Glob.newD {d : D} {p : UInt64} {g} (G : Glob ss P ds u g) (hc : codeOf ss d.name = none) (hd : ds.find? (fun e => e.name == d.name) = none) (A : DefR P u d p) :
    Glob ss P (ds ++ [d]) u ((d.name, p) :: g) := by
  intro n
  by_cases e : n = d.name
  · subst e
    refine ⟨fun q hq => .inl ⟨d, hc, by rw [List.find?_append, hd]; simp, ?_⟩, fun h => by simp at h⟩
    simp at hq; subst hq; exact A
  · have E : (ds ++ [d]).find? (fun d => d.name == n) = ds.find? (fun d => d.name == n) := by
      rw [List.find?_append]; cases ds.find? (fun d => d.name == n) with
      | some d => rfl
      | none => simp [Ne.symm e]
    have L : ((d.name, p) :: g).lookup n = g.lookup n := by rw [List.lookup_cons, beq_eq_false_iff_ne.2 e]
    rw [E, L]; exact G n
/-- a new row in front of the scope -/
theorem Scope.newG {ss' : List S} {P' : List UInt64} {ds' : List D} {h x p y z : UInt64} {n : W} (S0 : Scope t ss P ds u h []) (le : h.toNat + 4 ≤ p.toNat) (N : Nm t x n) (A : At u p.toNat [h, x, y, z])
    (G' : ∀ g, Glob ss P ds u g → Glob ss' P' ds' u ((n, p) :: g)) : Scope t ss' P' ds' u p [] := by
  obtain ⟨l, g, C, L, G⟩ := S0
  cases L
  exact ⟨[], (n, p) :: g, .cons (by omega) le (At.left (b := [y, z]) A) N C, .nil, G' g G⟩

/-! ### the row and the templates of a structure -/
theorem cost_ge (l : List Fld) : 2 * l.length ≤ cost l := by
  induction l with
  | nil => simp [cost]
  | cons f l ih => simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
theorem cost2_le (l : List Fld) : cost2 l ≤ 2 * cost l + 134217728 * l.length := by
  induction l with
  | nil => rw [cost2]; exact Nat.zero_le _
  | cons f l ih => rw [cost2_cons]; simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

theorem t252_ok (ht : Txt t) (Wd : World t ss P u) {h x a : UInt64} {n : W} {fs : List (W × Nat)} (Sc : Scope t ss P ds u h []) (N : Nm t x n) (hc : codeOf ss n = none) (hd : ds.find? (fun d => d.name == n) = none)
    (h10 : 20 ≤ u.length) (ha : 10 ≤ a.toNat) (R : Rows (FldR t ss P) u a (bsize u) (fs.map (mkF ss))) (hu : u.length < 33554432) (hf : fs ≠ []) (hco : cost (fs.map (mkF ss)) ≤ t.length) :
    (t252 t h x a (bsize u) u).length < 2 ^ 62 ∧ u.length + 10 ≤ (t252 t h x a (bsize u) u).length ∧ ((t252 t h x a (bsize u) u).length ≤ 16777216 →
      World t (ss ++ [mkS ss n fs]) (P ++ [bsize (t252 t h x a (bsize u) u) - 10]) (t252 t h x a (bsize u) u) ∧
      Scope t (ss ++ [mkS ss n fs]) (P ++ [bsize (t252 t h x a (bsize u) u) - 10]) ds (t252 t h x a (bsize u) u) (bsize (t252 t h x a (bsize u) u) - 10) []) := by
  have L := ht.1
  have LR := R.lt hu
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  rw [su] at LR
  have c1 := cost_ge (fs.map (mkF ss))
  have c2 := cost2_le (fs.map (mkF ss))
  have fl0 : fs.map (mkF ss) ≠ [] := by simpa using hf
  generalize hfl : fs.map (mkF ss) = fl at *
  -- the four parts
  obtain ⟨A1, A2⟩ := t247_ok ht 0 (.inl rfl) fl 16777216 (u ++ [6]) a (bsize u) (by omega) (Wd.app _) (R.app _) (by omega) (by omega) (by omega) (by simp; omega)
  simp only [ite_true] at A1 A2
  generalize hT : sep (16 - 0) (fl.map fun f => tyW ss f.ty) = T at A1 A2
  have E1 : (u ++ [6] ++ T) ++ [7] = u ++ ([6] ++ T ++ [7]) := by simp
  obtain ⟨B1, B2⟩ := t247_ok ht 1 (.inr rfl) fl 16777216 (u ++ ([6] ++ T ++ [7]) ++ [6]) a (bsize u) (by omega) ((Wd.app _).app _) ((R.app _).app _) (by omega) (by omega) (by omega) (by simp; omega)
  simp only [show ¬ ((1 : UInt64) = 0) by decide, ite_false] at B1 B2
  generalize hV : sep (16 - 1) (fl.map fun f => f.val) = V at B1 B2
  have E2 : (u ++ ([6] ++ T ++ [7]) ++ [6] ++ V) ++ [7] = u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) := by simp
  obtain ⟨C1, C2⟩ := t249_ok ht fl 16777216 (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7])) a (bsize u) 0 fl0 (by omega) ((R.app _).app _) (by omega) (by omega) (by simp; omega) (by simp; omega)
  generalize hX : splits (0 : UInt64).toNat (curN (0 : UInt64).toNat) fl = X at C1 C2
  obtain ⟨D1, D2⟩ := t250_ok ht fl 16777216 (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) ++ X) a (bsize u) (by omega) (((Wd.app _).app _).app _) (((R.app _).app _).app _) (by omega) (by omega) (by simp; omega)
  generalize hY : (fl.map fun f => splitW ss f.ty (dot f.name)).flatten = Y at D1 D2
  have E : t252 t h x a (bsize u) u = u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) ++ X ++ Y ++ [h, x, 2, bsize (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) ++ X ++ Y), a, bsize u, bsize u,
      bsize (u ++ ([6] ++ T ++ [7])), bsize (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7])), bsize (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) ++ X ++ Y)] := by
    simp only [t252, show ∀ (b : Buf) (w : UInt64), bpush b w = b ++ [w] from fun _ _ => rfl, A1, E1, B1, E2, C1, D1, t205_eq]
    simp
  generalize hw1 : [6] ++ T ++ [7] = w1 at E
  generalize hw2 : [6] ++ V ++ [7] = w2 at E
  have l1 : w1.length ≤ 16777217 * cost fl + 2 := by rw [← hw1]; simp; omega
  have l2 : w2.length ≤ 16777217 * cost fl + 2 := by rw [← hw2]; simp; omega
  generalize hw : w1 ++ w2 ++ X ++ Y = w
  have lw : w.length = w1.length + w2.length + X.length + Y.length := by rw [← hw]; simp only [List.length_append]
  have E' : t252 t h x a (bsize u) u = u ++ w ++ [h, x, 2, bsize (u ++ w), a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)] := by
    rw [E, ← hw]; simp only [List.append_assoc]
  rw [E']
  have len : (u ++ w ++ [h, x, 2, bsize (u ++ w), a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)]).length = u.length + w.length + 10 := by simp only [List.length_append, List.length_cons, List.length_nil]
  have b62 : u.length + w.length + 10 < 2 ^ 62 := by omega
  rw [len]
  refine ⟨b62, by omega, fun small => ?_⟩
  -- the row
  have sw : (bsize (u ++ w)).toNat = u.length + w.length := by rw [size_nat (by rw [List.length_append]; omega), List.length_append]
  have hp : bsize (u ++ w ++ [h, x, 2, bsize (u ++ w), a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)]) - 10 = bsize (u ++ w) := by
    apply UInt64.toNat_inj.1
    have e : (bsize (u ++ w ++ [h, x, 2, bsize (u ++ w), a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)])).toNat = u.length + w.length + 10 := by rw [size_nat (by rw [len]; omega), len]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e, sw]; simp
  rw [hp]
  generalize hrow : [h, x, 2, bsize (u ++ w), a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)] = row0
  have A : At (u ++ w ++ row0) (bsize (u ++ w)).toNat row0 := by rw [sw, ← List.length_append]; exact at_end _ _
  have Sm : (mkS ss n fs).type = w1 ∧ (mkS ss n fs).val = w2 ∧ (mkS ss n fs).split = X ++ Y ∧ (mkS ss n fs).flds = fl := by
    refine ⟨?_, ?_, ?_, hfl⟩
    · rw [← hw1, ← hT, ← hfl]; simp [mkS, mkF, Function.comp_def]
    · rw [← hw2, ← hV, ← hfl]; simp [mkS, mkF, Function.comp_def]
    · rw [← hX, ← hY, ← hfl, List.map_map]; rfl
  obtain ⟨m1, m2, m3, m4⟩ := Sm
  have le := Sc.le (by omega)
  have Wd' : World t ss P (u ++ w ++ row0) := (Wd.app w).app row0
  have oldp : ∀ (k : Nat) (p : UInt64), P[k]? = some p → p.toNat + 10 ≤ u.length := fun k p h => by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, hh, -⟩ := Wd.row k p h; have := at_len hh (by simp); simpa using this
  have parts : u ++ w ++ row0 = u ++ (w1 ++ (w2 ++ ((X ++ Y) ++ row0))) := by rw [← hw]; simp only [List.append_assoc]
  constructor
  · refine ⟨Wd'.base, by simp [Wd.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k p hk
      rcases Nat.lt_or_ge k P.length with hk' | hk'
      · rw [List.getElem?_append_left hk'] at hk
        exact ⟨(Wd'.row k p hk).1, (Wd'.row k p hk).2.more Wd.len (by have := Wd.len; omega)⟩
      · rw [List.getElem?_append_right hk'] at hk
        have k0 : k = P.length := by
          rcases Nat.lt_or_ge 0 (k - P.length) with h' | h'
          · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
          · omega
        subst k0
        simp at hk; subst hk
        refine ⟨by rw [sw]; omega, h, x, 2, a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w), by rw [hrow]; exact A, ha, ?_, ?_⟩
        · have : flds (ss ++ [mkS ss n fs]) (P.length + 2) = fl := by rw [Wd.len]; simp only [flds, row_new, m4]
          rw [this]; exact ((R.app w).app row0).mono fun _ _ _ h => h.more Wd.len
        · have e1 : tyW (ss ++ [mkS ss n fs]) (P.length + 2) = w1 := by rw [Wd.len]; simp only [tyW, row_new, m1]
          have e2 : valT (ss ++ [mkS ss n fs]) (P.length + 2) = w2 := by rw [Wd.len]; simp only [valT, row_new, m2]
          have e3 : splT (ss ++ [mkS ss n fs]) (P.length + 2) = X ++ Y := by rw [Wd.len]; simp only [splT, row_new, m3]
          have lxy : w.length = w1.length + w2.length + (X ++ Y).length := by rw [lw, List.length_append]; omega
          have s1 : (bsize (u ++ w1)).toNat = u.length + w1.length := by rw [size_nat (by rw [List.length_append]; omega), List.length_append]
          have s2 : (bsize (u ++ (w1 ++ w2))).toNat = u.length + (w1.length + w2.length) := by rw [size_nat (by simp only [List.length_append]; omega)]; simp only [List.length_append]
          rw [e1, e2, e3, s1, s2, sw, su]
          refine ⟨⟨u, w2 ++ ((X ++ Y) ++ row0), by rw [parts]; simp only [List.append_assoc], rfl⟩, ⟨u ++ w1, (X ++ Y) ++ row0, by rw [parts]; simp only [List.append_assoc], List.length_append⟩, ⟨u ++ (w1 ++ w2), row0, by rw [parts]; simp only [List.append_assoc], by simp only [List.length_append]⟩, rfl, by omega, by omega, by omega⟩
    · intro j k p hj hk
      have lt : ∀ i, (P ++ [bsize (u ++ w)])[i]? = some p → i < P.length ∧ P[i]? = some p ∨ i = P.length ∧ p = bsize (u ++ w) := by
        intro i hi
        rcases Nat.lt_or_ge i P.length with h | h
        · rw [List.getElem?_append_left h] at hi; exact .inl ⟨h, hi⟩
        · rw [List.getElem?_append_right h] at hi
          rcases Nat.lt_or_ge 0 (i - P.length) with h' | h'
          · rw [List.getElem?_eq_none (by simp; omega)] at hi; cases hi
          · have : i = P.length := by omega
            subst this; simp at hi; exact .inr ⟨rfl, hi.symm⟩
      rcases lt j hj with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases lt k hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact Wd.inj j k p a2 b2
      · have := oldp _ _ a2; rw [b2, sw] at this; omega
      · have := oldp _ _ b2; rw [a2, sw] at this; omega
      · omega
    · intro k p s hp' hk
      rcases Nat.lt_or_ge k P.length with hk' | hk'
      · rw [List.getElem?_append_left hk'] at hp'; rw [List.getElem?_append_left (by rw [← Wd.len]; exact hk')] at hk
        exact Wd'.en k p s hp' hk
      · rw [List.getElem?_append_right hk'] at hp'; rw [List.getElem?_append_right (by rw [← Wd.len]; exact hk')] at hk
        have k0 : k - P.length = 0 := by
          rcases Nat.lt_or_ge 0 (k - P.length) with h' | h'
          · rw [List.getElem?_eq_none (by simp; omega)] at hp'; cases hp'
          · omega
        rw [k0] at hp'; rw [← Wd.len, k0] at hk; simp at hp' hk; subst hp' hk
        refine .inl ⟨rfl, by rw [m4]; exact fl0, bsize u, ?_, fun e => by rw [e] at su; simp at su; omega⟩
        have := A
        rw [← hrow] at this ⊢
        exact At.left (b := [bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)]) (At.right (a := [h, x, 2, bsize (u ++ w), a, bsize u]) this)
    · intro k p s hp' hk
      rcases Nat.lt_or_ge k P.length with hk' | hk'
      · rw [List.getElem?_append_left hk'] at hp'; rw [List.getElem?_append_left (by rw [← Wd.len]; exact hk')] at hk
        exact Wd'.nam k p s hp' hk
      · rw [List.getElem?_append_right hk'] at hp'; rw [List.getElem?_append_right (by rw [← Wd.len]; exact hk')] at hk
        have k0 : k - P.length = 0 := by
          rcases Nat.lt_or_ge 0 (k - P.length) with h' | h'
          · rw [List.getElem?_eq_none (by simp; omega)] at hp'; cases hp'
          · omega
        rw [k0] at hp'; rw [← Wd.len, k0] at hk; simp at hp' hk; subst hp' hk
        exact ⟨h, x, by rw [← hrow] at A ⊢; exact At.left (b := [2, bsize (u ++ w), a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)]) A, N⟩
    · intro k p s hp' hk hs
      rcases Nat.lt_or_ge k P.length with hk' | hk'
      · rw [List.getElem?_append_left hk'] at hp'; rw [List.getElem?_append_left (by rw [← Wd.len]; exact hk')] at hk
        exact Wd'.qf k p s hp' hk hs
      · rw [List.getElem?_append_right hk'] at hp'; rw [List.getElem?_append_right (by rw [← Wd.len]; exact hk')] at hk
        have k0 : k - P.length = 0 := by
          rcases Nat.lt_or_ge 0 (k - P.length) with h' | h'
          · rw [List.getElem?_eq_none (by simp; omega)] at hp'; cases hp'
          · omega
        rw [k0] at hp'; rw [← Wd.len, k0] at hk; simp at hp' hk; subst hp' hk
        exact absurd rfl hs
    all_goals
      intro k s hk
      have lt : ss[k]? = some s ∨ s = mkS ss n fs := by
        rcases Nat.lt_or_ge k ss.length with h | h
        · rw [List.getElem?_append_left h] at hk; exact .inl hk
        · rw [List.getElem?_append_right h] at hk
          rcases Nat.lt_or_ge 0 (k - ss.length) with h' | h'
          · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
          · have : k - ss.length = 0 := by omega
            rw [this] at hk; simp at hk; exact .inr hk.symm
    · rcases lt with h | rfl
      · exact Wd.dot _ _ h
      · obtain ⟨m, r, rfl, -, po⟩ := N; simp only [mkS, List.tail_cons, po, List.length_singleton]
    · rcases lt with h | rfl
      · exact Wd.th _ _ h
      · rw [m1, ← hw1, ← hT]
        have sepm : ∀ (l : List W), (∀ x ∈ l, ∀ w ∈ x, w ≠ 256) → ∀ w ∈ sep (16 - 0) l, w ≠ 256 := by
          intro l; induction l with
          | nil => intro _ w hw; simp [sep] at hw
          | cons y l ih =>
            intro hl w hw
            cases l with
            | nil => exact hl y (by simp) w (by simpa [sep] using hw)
            | cons z l =>
              simp only [sep, List.mem_append, List.mem_singleton] at hw
              rcases hw with (hw | hw) | hw
              · exact hl y (by simp) w hw
              · rw [hw]; decide
              · exact ih (fun x hx => hl x (by simp [hx])) w hw
        intro w hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with (hw | hw) | hw
        · rw [hw]; decide
        · refine sepm _ ?_ w hw
          intro x hx; obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx; exact tyW_noH Wd f.ty
        · rw [hw]; decide
    · rcases lt with h | rfl
      · exact Wd.sum _ _ h
      · rw [m2, m4, ← hw2, ← hV]
        have sepl : ∀ (l : List Fld), l ≠ [] → (l.map fun f => f.val.length + 1).sum = (sep (16 - 1) (l.map fun f => f.val)).length + 1 := by
          intro l; induction l with
          | nil => intro h; exact absurd rfl h
          | cons y l ih =>
            intro _
            cases l with
            | nil => simp [sep]
            | cons z l => have := ih (by simp); simp only [List.map_cons, List.sum_cons, sep, List.length_append, List.length_singleton] at this ⊢; omega
        rw [sepl fl fl0]; simp
  · refine ((Sc.app w).app row0).newG (y := 2) (z := bsize (u ++ w)) (by rw [sw]; omega) N (At.left (b := [a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)]) (by rw [← hrow] at A ⊢; exact A)) ?_
    intro g G
    exact Glob.newS (s := mkS ss n fs) Wd.len G hc hd (At.left (b := [a, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w)]) (by rw [← hrow] at A ⊢; exact A))
end TypSound
