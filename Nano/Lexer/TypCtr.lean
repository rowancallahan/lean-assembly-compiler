/- Nano/Lexer/TypCtr: the constructors of an `inductive` (`t310`) and its row in the tables (`t321`, Typ.lean) against `names`, `ctrsOk`, `mkE` (TypSpec.lean). -/
import Nano.Lexer.TypTab
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

theorem ctrsOk_cons {x : W} {r : List W} : ctrsOk (x :: r) = true ↔ x ∉ badFld ∧ (pieces x.tail).length = 1 ∧ x ∉ r ∧ ctrsOk r = true := by
  simp only [ctrsOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.contains_eq_mem, decide_eq_false_iff_not, and_assoc]
theorem Rows.snoc {α} {R : α → UInt64 → UInt64 → Prop} {a : UInt64} {l : List α} {f : α} {x p : UInt64} (hu : u.length < 2 ^ 62) (H : Rows R u a (bsize u) l) (h : R f x p) :
    Rows R (u ++ [x, p]) a (bsize (u ++ [x, p])) (l ++ [f]) := by
  rw [size_two hu]; exact (H.app _).append (.cons (at_last (size_nat (by omega))) h .nil)

/-- `t310`: the constructors from `i` on, after those of `cl` -/
theorem t310_ok (ht : Txt t) {a : UInt64} (ha : 0 < a.toNat) : ∀ (n : Nat) (i : UInt64) (u : Buf) (F : Nat) (cl : List W), t.length - i.toNat < n → t.length - i.toNat < F → i.toNat ≤ t.length →
    Rows (CtrR t) u a (bsize u) cl → u.length + t.length ≤ 33554430 + i.toNat →
    (t310 n t i a u).1 = 0 ∨ ∃ cs w', names F (t.drop i.toNat) = (cs, t.drop (t310 n t i a u).1.toNat) ∧ (t310 n t i a u).2 = u ++ w' ∧ Rows (CtrR t) (u ++ w') a (bsize (u ++ w')) (cl ++ cs) ∧
      i.toNat ≤ (t310 n t i a u).1.toNat ∧ (t310 n t i a u).1.toNat ≤ t.length ∧ w'.length + i.toNat ≤ (t310 n t i a u).1.toNat ∧ ctrsOk cs = true ∧ ∀ c ∈ cs, c ∉ cl
  | 0, _, _, _, _, h, _, _, _, _ => by omega
  | n + 1, i, u, 0, _, _, h2, _, _, _ => by omega
  | n + 1, i, u, F + 1, cl, h1, h2, hi, R, hu => by
    have L := ht.1
    simp only [t310, names, beq_iff_eq]
    by_cases h14 : bget t i = 14
    rotate_left
    · simp only [h14, ite_false, name_no h14]
      exact .inr ⟨[], [], rfl, by simp, by simpa using R, Nat.le_refl _, hi, by simp, rfl, by simp⟩
    simp only [h14, ite_true]
    rcases name_ok ht h14 with ⟨h0, hn⟩ | ⟨h0, g1, g2, g3, m, hn, hsl, hm⟩
    · simp only [h0]
      have Z : ∀ v : Buf, (t310 n t 0 a v).1 = 0 := fun v => by
        cases n with
        | zero => rfl
        | succ n => simp [t310, ht.zero]
      generalize (if t245 t (i + 1) = 1 then (0 : UInt64) else if t203 16777216 t u (i + 1) a (bsize u) = 0 then t201 16777216 t (i + 1) else 0) = q
      by_cases q1 : q = 1
      · rw [ite_eq_left q1]; exact .inl (Z _)
      · rw [ite_eq_right q1]; exact .inl rfl
    have T1 := t201_ok L 16777216 (i + 1) m _ (by omega) hm
    by_cases b1 : t245 t (i + 1) = 1
    · simp only [b1, ite_true, show ¬ ((0 : UInt64) = 1) by decide, ite_false]; exact .inl trivial
    simp only [b1, ite_false, T1]
    by_cases b3 : (pieces m).length = 1
    rotate_left
    · simp only [b3, ite_false, ite_self, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    have po := pieces_one hm b3
    have LL := R.lt (by omega)
    have G := t203_gen (key := id) (fun _ _ _ h => h.2) L (by omega) (i := i + 1) (by omega) hm po cl 16777216 a (bsize u) (by have := size_nat (u := u) (by omega); omega) ha R
    by_cases b2 : t203 16777216 t u (i + 1) a (bsize u) = 0
    rotate_left
    · simp only [b2, ite_false, show ¬ ((0 : UInt64) = 1) by decide]; exact .inl trivial
    simp only [b2, ite_true, b3]
    have nw : (14 :: m) ∉ cl := by
      intro hc
      cases e : cl.findIdx? (fun f => id f == 14 :: m) with
      | none => rw [List.findIdx?_eq_none_iff] at e; have := e _ hc; simp at this
      | some k => rw [e] at G; obtain ⟨_, _, _, -, h, -⟩ := G; exact h b2
    have hb : bpush (bpush u (i + 1)) 0 = u ++ [i + 1, 0] := by simp [bpush]
    rw [hb, hn]
    have IH := t310_ok ht ha n (t0 t i) (u ++ [i + 1, 0]) F (cl ++ [14 :: m]) (by omega) (by omega) g2
      (R.snoc (by omega) ⟨fun e => by rw [e] at g3; simp at g3, m, _, rfl, hm, po⟩) (by simp; omega)
    rcases IH with IH | ⟨cs, w', d1, d2, d3, d4, d5, d6, d7, d8⟩
    · exact .inl IH
    · refine .inr ⟨(14 :: m) :: cs, [i + 1, 0] ++ w', by simp only [d1], by rw [d2, List.append_assoc], ?_, by omega, d5, by rw [List.length_append]; simp; omega, ?_, ?_⟩
      · rw [← List.append_assoc]; simpa using d3
      · exact ctrsOk_cons.2 ⟨t245_ok L hm b1, b3, fun h => d8 _ h (by simp), d7⟩
      · intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact nw
        · intro h; exact d8 c hc (by simp [h])

/-- `t321`: the tables with the new enum -/
theorem t321_ok (Wd : World t ss P u) {h x a : UInt64} {n : W} {cs : List W} (Sc : Scope t ss P ds u h []) (N : Nm t x n) (hc : codeOf ss n = none) (hd : ds.find? (fun d => d.name == n) = none)
    (h20 : 47 ≤ u.length) (ha : 10 ≤ a.toNat) (R : Rows (CtrR t) u a (bsize u) cs) (hu : u.length < 33554000) (h0 : cs ≠ []) (h62 : cs.length ≤ 62) {v : UInt64} {q : Bool} (hv : v = if q then 11 else 10) :
    (t321 h x a (bsize u) v u).length = u.length + 12 ∧ bsize (t321 h x a (bsize u) v u) - 12 = bsize u ∧
      World t (ss ++ [mkE n cs q]) (P ++ [bsize u]) (t321 h x a (bsize u) v u) ∧ Scope t (ss ++ [mkE n cs q]) (P ++ [bsize u]) ds (t321 h x a (bsize u) v u) (bsize u) [] := by
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  have E : t321 h x a (bsize u) v u = u ++ [h, x, 2, bsize u, v, v, 1, 2, 4, 4, a, bsize u] := by simp [t321, t205_eq, bpush]
  rw [E]
  generalize hrow : [h, x, 2, bsize u, v, v, 1, 2, 4, 4, a, bsize u] = row0
  have A : At (u ++ row0) (bsize u).toNat row0 := by rw [su]; exact at_end _ _
  have ln : (u ++ row0).length = u.length + 12 := by rw [← hrow]; simp
  have Wd' : World t ss P (u ++ row0) := Wd.app row0
  have oldp : ∀ (k : Nat) (p : UInt64), P[k]? = some p → p.toNat + 10 ≤ u.length := fun k p h => by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, hh, -⟩ := Wd.row k p h; have := at_len hh (by simp); simpa using this
  -- the last one, or an old one
  have two : ∀ {α : Type} {l : List α} {y z : α} {k : Nat}, (l ++ [y])[k]? = some z → (k < l.length ∧ l[k]? = some z) ∨ (k = l.length ∧ z = y) := by
    intro α l y z k hk
    rcases Nat.lt_or_ge k l.length with h | h
    · rw [List.getElem?_append_left h] at hk; exact .inl ⟨h, hk⟩
    · rw [List.getElem?_append_right h] at hk
      rcases Nat.lt_or_ge 0 (k - l.length) with h' | h'
      · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
      · have e : k = l.length := by omega
        subst e; simp at hk; exact .inr ⟨rfl, hk.symm⟩
  refine ⟨ln, ?_, ⟨Wd'.base, by simp [Wd.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · apply UInt64.toNat_inj.1
    have e : (bsize (u ++ row0)).toNat = u.length + 12 := by rw [size_nat (by omega), ln]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e, su]; simp
  · intro k p hk
    rcases two hk with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · exact ⟨(Wd'.row k p h2).1, (Wd'.row k p h2).2.more Wd.len (by have := Wd.len; omega)⟩
    · have B := Wd'.base
      have e : ∀ (a b c : List UInt64), At (u ++ row0) 0 (a ++ b ++ c) → At (u ++ row0) a.length b := fun a b c h => by simpa using h.left.right
      have e0 : row (ss ++ [mkE n cs q]) (P.length + 4) = some (mkE n cs q) := by rw [Wd.len]; exact row_new
      refine ⟨by rw [su]; omega, h, x, 2, v, v, 1, 2, 4, 4, ?_, by rw [hv]; cases q <;> decide, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← hrow] at A ⊢; exact At.left (b := [a, bsize u]) A
      · simp only [flds, e0]; exact .nil
      · simp only [tyW, e0]; exact e [0] [3] _ B
      · simp only [valT, e0]; exact e [0, 3] [256, 0] _ B
      · simp only [splT, e0]; exact e [0, 3, 256, 0] [] _ B
      · simp only [tyW, valT, splT, e0]; exact ⟨rfl, rfl, rfl, by decide⟩
  · intro j k p hj hk
    rcases two hj with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases two hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd.inj j k p a2 b2
    · have := oldp _ _ a2; rw [b2, su] at this; omega
    · have := oldp _ _ b2; rw [a2, su] at this; omega
    · omega
  · intro k p s hp hk
    have hl := Wd.len
    rcases two hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases two hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd'.en k p s a2 b2
    · omega
    · omega
    · subst a2 b2
      refine .inr ⟨h0, rfl, ?_, a, bsize u, ?_, ha, R.app _, h62⟩
      · rw [← hrow] at A ⊢; exact At.left (b := [2, 4, 4, a, bsize u]) (At.right (a := [h, x, 2, bsize u, v, v]) A)
      · rw [← hrow] at A ⊢; exact At.right (a := [h, x, 2, bsize u, v, v, 1, 2, 4, 4]) A
  · intro k p s hp hk
    have hl := Wd.len
    rcases two hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases two hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd'.nam k p s a2 b2
    · omega
    · omega
    · subst a2 b2
      exact ⟨h, x, by rw [← hrow] at A ⊢; exact At.left (b := [2, bsize u, v, v, 1, 2, 4, 4, a, bsize u]) A, N⟩
  · intro k p s hp hk hs
    have hl := Wd.len
    rcases two hp with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases two hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd'.qf k p s a2 b2 hs
    · omega
    · omega
    · subst a2 b2
      show At _ _ [if q = true then 11 else 10]
      rw [← hv]
      rw [← hrow] at A ⊢; exact At.left (b := [v, 1, 2, 4, 4, a, bsize u]) (At.right (a := [h, x, 2, bsize u]) A)
  · intro k s hk
    rcases two hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.dot _ _ h
    · obtain ⟨m, r, rfl, -, po⟩ := N; simp only [mkE, List.tail_cons, po, List.length_singleton]
  · intro k s hk
    rcases two hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.th _ _ h
    · intro w hw; simp only [mkE, List.mem_singleton] at hw; rw [hw]; decide
  · intro k s hk
    rcases two hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.sum _ _ h
    · simp [mkE]
  · have le := Sc.le (by omega)
    have A4 : At (u ++ row0) (bsize u).toNat [h, x, 2, bsize u] := by rw [← hrow] at A ⊢; exact At.left (b := [v, v, 1, 2, 4, 4, a, bsize u]) A
    exact (Sc.app row0).newG (y := 2) (z := bsize u) (by rw [su]; omega) N A4 fun g G => Glob.newS (s := mkE n cs q) Wd.len G hc hd A4
end TypSound
