/- Nano/Lexer/TypOpnd: a step where an operand must come: names (`t220`), numbers and primitives. -/
import Nano.Lexer.TypRead
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### rejecting, whatever the arguments are -/
theorem t209_sh (u : Buf) (r g a b p ex cl i : UInt64) : t209 u r g a b p ex cl i = u ++ [r, g, a, b, p, bget u (r + 5), ex, cl, 0, i] := by
  simp [t209, t205_eq, bpush]
theorem t244_sh : ∀ (m k : Nat) (u : Buf) (a b : UInt64), b.toNat - a.toNat ≤ m → m ≤ k → ∃ w, t244 k bnew a b 0 u = u ++ w ∧ w.length ≤ m
  | m, 0, u, a, b, _, _ => ⟨[], by simp [t244], by simp⟩
  | m, k + 1, u, a, b, h, hk => by
    by_cases hl : a < b
    · have hl' := UInt64.lt_iff_toNat_lt.1 hl
      have e : (a + 1).toNat = a.toNat + 1 := by have := b.toNat_lt; rw [toU (by simp; omega)]; rfl
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have : ∃ x, (if (bget u a == 256) = true then t204 bnew 0 (bpush u 256) else bpush u (bget u a)) = u ++ [x] := by
        split
        · exact ⟨256, by simp [t204, bpush]⟩
        · exact ⟨_, rfl⟩
      obtain ⟨x, hx⟩ := this
      obtain ⟨w, h1, h2⟩ := t244_sh m k (u ++ [x]) (a + 1) b (by omega) (by omega)
      exact ⟨x :: w, by simp only [t244, hl, ite_true, hx, h1]; simp, by simp; omega⟩
    · exact ⟨[], by simp [t244, hl], by simp⟩
theorem t210_sh (u : Buf) (r h ex cu : UInt64) : Rej u (t210 u r h ex cu 0) := by
  have : (r + 5).toNat - r.toNat ≤ 5 := by rw [UInt64.toNat_add]; have := r.toNat_lt; simp; omega
  obtain ⟨w, h1, h2⟩ := t244_sh 5 16777216 u r (r + 5) this (by omega)
  simp only [t210, h1]
  exact ⟨⟨w ++ [h, ex, bget u (r + 7), cu, 0], by simp [bpush], by simp; omega⟩, u ++ w ++ [h, ex, bget u (r + 7), cu], by simp [bpush]⟩
theorem t209_rej (u : Buf) (r g a b p ex cl : UInt64) : Rej u (t209 u r g a b p ex cl 0) := by
  rw [t209_sh]; exact ⟨⟨_, rfl, by simp⟩, u ++ [r, g, a, b, p, bget u (r + 5), ex, cl, 0], by simp⟩
theorem t212_rej (u : Buf) (r c : UInt64) (o : W) : Rej u (t212 u r c 0 o).1 := by
  have z : ∀ b : Bool, (if b = true then (0 : UInt64) else 0) = 0 := by intro b; cases b <;> rfl
  simp only [t212, z]
  split
  · split
    · exact t209_rej _ _ _ _ _ _ _ _
    · exact t210_sh _ _ _ _ _
  · exact t210_sh _ _ _ _ _

/-- a step of the code (`p`: the new `u` and `o`) does what the step `res` of the rules does, from the position `i` on, or rejects -/
def StepOk (t : Buf) (ss : List S) (P : List UInt64) (ds : List D) (u : Buf) (o : W) (i : UInt64) (res : Option (W × St × W)) (p : Buf × Buf) : Prop :=
  match res with
  | none => Rej u p.1
  | some (w, s', rest) => Rej u p.1 ∨ (p.2 = o ++ w ∧ ∃ j, Goes t ss P ds u p.1 s' j ∧ i.toNat < j.toNat ∧ j.toNat ≤ t.length ∧ rest = t.drop j.toNat)
theorem step_rej {o : W} {i res} {p : Buf × Buf} (h : Rej u p.1) : StepOk t ss P ds u o i res p := by
  cases res with
  | none => exact h
  | some q => exact .inl h
/-- a step that ends with a complete operand -/
theorem fin_ok (hu : u.length < 33554000) (Wd : World t ss P u) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk)
    {c : UInt64} {cn : Nat} (hc : TyR P cn c) {i j : UInt64} (hij : i.toNat < j.toNat) (hj : j.toNat ≤ t.length) (o w : W) :
    StepOk t ss P ds u o i ((done s cn).map fun (w', s2) => (w ++ w', s2, t.drop j.toNat)) (t212 u r c j (o ++ w)) := by
  have T := t212_ok hu Wd H hc j (o ++ w)
  cases e : done s cn with
  | none => rw [e] at T; exact T
  | some q => obtain ⟨w', s'⟩ := q; rw [e] at T; exact .inr ⟨by rw [T.1]; simp, j, T.2, hij, hj, rfl⟩

/-! ### what the innermost row says -/
theorem lb_eq (l : Bool) : lb l = 0 ↔ l = false := by cases l <;> simp [lb]
theorem Stk.look (hu : u.length < 33554000) {r : UInt64} {s : St} (H : Stk t ss P ds u r s.env s.e s.l s.stk) : ∃ q g a b p h ex cu i,
    At u r.toNat [q, g, a, b, p, h, ex, lb s.l, cu, i] ∧ Scope t ss P ds u h s.env ∧ h.toNat < 33554432 ∧ ExR P s.e ex ∧ (g = 8 ↔ inArgs s = true) ∧
    ExR P (want s) (if g = 8 then bget u (b + 1) else ex) ∧
    ((if g = 8 then p = 1 else ¬ g < 9) ↔ inFld s = true) ∧ (g = 8 → p = 1 ∨ p = 0) := by
  obtain ⟨env, stk, e, c0, l⟩ := s
  simp only at H
  cases H with
  | @body _ q a b p h ex cu i0 _ _ _ f B B1 B2 B3 B4 B5 =>
    obtain ⟨k, _, _, _⟩ := f
    have B4' : k = .body := B4
    subst B4'
    exact ⟨q, 1, a, b, p, h, ex, cu, i0, B, B1, B2, B3, by simp [inArgs], by simpa [want] using B3, by simp [inFld], by simp⟩
  | @part _ r' g a b p h ex cu i0 _ _ _ f stk B B1 B2 B3 B4 B5 B6 Ba B7 =>
    obtain ⟨k, e1, n1, l1⟩ := f
    refine ⟨r', g, a, b, p, h, ex, cu, i0, B, B2, B3, B4, ?_⟩
    cases k <;> simp only [KR] at B1
    case body => exact absurd rfl B6
    case args ps res mk =>
      obtain ⟨rfl, hps, hp, q1, x1, k1, v, fs, fe, A1, hv, R⟩ := B1
      cases R with
      | nil => exact absurd rfl hps
      | cons R1 R2 R3 =>
        have b1 := R1.rd (by omega) 1 (by simp); simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at b1
        refine ⟨by simp [inArgs], by simp only [ite_true, want, b1]; exact .inr R2, ?_, fun _ => by rw [hp]; cases mk <;> simp⟩
        rw [hp]; cases mk <;> simp [inFld]
    all_goals
      have hg : ∃ n, g = n ∧ n ≠ 8 := by first | exact ⟨_, B1, by decide⟩ | exact ⟨_, B1.1, by decide⟩
      obtain ⟨n, rfl, hg⟩ := hg
      refine ⟨by simp [inArgs, hg], by simpa [want, hg] using B4, ?_, fun h => absurd h hg⟩
      first
        | (rw [B1]; simp [inFld]; done)
        | (rw [B1.1]; simp [inFld])

/-! ### `P.mk` -/
theorem mk_iff {l m r : W} (h : identTok l = some (m, r)) : pieces m = [MK] ↔ m = [1, 109, 1, 107, 0] := by
  constructor
  · intro e; have := pieces_one h (by rw [e]; rfl); rw [e] at this; injection this with this; injection this with _ this; exact this.symm
  · rintro rfl; rfl
theorem byte_at (ht : Txt t) {i : UInt64} (h : i.toNat < t.length) : (bget t i).toNat < 256 := by
  rw [BufL.bget_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact ht.2.1 _ (List.getElem_mem h)
/-- `t218`: `.mk` and the end of the name -/
theorem t218_ok (ht : Txt t) {j : UInt64} {ps : List W} (H : PathAt t j ps) : t218 t j = if ps = [MK] then 1 else 0 := by
  obtain ⟨-, jl, h⟩ := H
  have L := ht.1
  have z : ∀ a : UInt64, ∀ k, a ≠ 3042667 → t258 k t j 0 = a → k = 4 → t218 t j = 0 := fun a k h1 h2 h3 => by subst h3; simp [t218, h2, h1]
  rcases h with ⟨h1, rfl⟩ | ⟨m, r, h1, h2, h3, rfl⟩
  · rw [ite_eq_right (by simp)]; exact z 0 4 (by decide) (by simp [t258, h1]) rfl
  have step : ∀ (n : Nat) (i a : UInt64), bget t i = 1 → t258 (n + 1) t i a = t258 n t (i + 2) (a * 256 + bget t (i + 1)) := fun n i a h => by simp [t258, h]
  have stop : ∀ (n : Nat) (i a : UInt64), bget t i = 0 → t258 n t i a = a := fun n i a h => by cases n <;> simp [t258, h]
  have s0 := step 3 j 0 h1; rw [h2] at s0
  simp only [mk_iff h3]
  obtain ⟨l1, C⟩ := name_cases L h3
  rcases C with ⟨c0, rfl⟩ | ⟨b1, m1, c1, c2, rfl, c3, c4, h4⟩
  · rw [ite_eq_right (by simp)]; exact z (0 * 256 + 46) 4 (by decide) (by rw [s0, stop _ _ _ c0]) rfl
  have B1 := byte_at ht (i := j + 2 + 1) (by rw [add1 (by omega)]; omega); rw [c2] at B1
  rw [step 2 _ _ c1, c2] at s0
  obtain ⟨l2, C⟩ := name_cases L h4
  rcases C with ⟨d0, rfl⟩ | ⟨b2, m2, d1, d2, rfl, d3, d4, h5⟩
  · rw [ite_eq_right (by simp)]
    refine z _ 4 ?_ (by rw [s0, stop _ _ _ d0]) rfl
    intro e; have := congrArg UInt64.toNat e; simp [UInt64.toNat_add, UInt64.toNat_mul] at this; omega
  have B2 := byte_at ht (i := j + 2 + 2 + 1) (by rw [add1 (by omega)]; omega); rw [d2] at B2
  rw [step 1 _ _ d1, d2] at s0
  obtain ⟨l3, C⟩ := name_cases L h5
  rcases C with ⟨e0, rfl⟩ | ⟨b3, m3, e1, e2, rfl, e3, e4, h6⟩
  · rw [stop _ _ _ e0] at s0
    by_cases hb : b1 = 109 ∧ b2 = 107
    · obtain ⟨rfl, rfl⟩ := hb; rw [ite_eq_left rfl]; simp only [t218, s0]; decide
    · rw [ite_eq_right (by intro e; injection e with _ e; injection e with e3 e; injection e with _ e; injection e with e4 _; exact hb ⟨e3, e4⟩)]
      refine z _ 4 ?_ s0 rfl
      intro e; have := congrArg UInt64.toNat e; simp [UInt64.toNat_add, UInt64.toNat_mul] at this
      exact hb ⟨UInt64.toNat_inj.1 (by simp; omega), UInt64.toNat_inj.1 (by simp; omega)⟩
  · have B3 := byte_at ht (i := j + 2 + 2 + 2 + 1) (by rw [add1 (by omega)]; omega); rw [e2] at B3
    rw [step 0 _ _ e1, e2] at s0
    rw [ite_eq_right (by simp)]
    refine z _ 4 ?_ s0 rfl
    simp only [t258]
    intro e; have := congrArg UInt64.toNat e; simp [UInt64.toNat_add, UInt64.toNat_mul] at this; omega

/-! ### names -/
theorem copy_ok (ht : Txt t) {i j : UInt64} (h1 : i.toNat ≤ j.toNat) (h2 : j.toNat ≤ t.length) (o : W) :
    t6 16777216 t i j o = o ++ slice t i.toNat j.toNat := t6_eq _ t i j o ht.1 h2 h1 (by have := ht.1; omega)
/-- what `opnd` does at the name `14 :: m` with the pieces `ps` that does not start with a local, `r` behind it -/
def glbR (ss : List S) (ds : List D) (s : St) (m r : W) : List W → Option (W × St × W)
  | [n] => if (s.env.lookup n).isSome then none else
      (ds.find? fun d => d.name == n).bind fun d =>
        if d.ps = [] then (done s d.res).map fun (w', s2) => (14 :: m ++ w', s2, r)
        else if inArgs s then none else some (14 :: m, push s (.args d.ps d.res false) 0 false, r)
  | [n, m'] => if (s.env.lookup n).isSome ∨ m' ≠ MK ∨ inArgs s = true then none else
      (codeOf ss n).bind fun c => (row ss c).map fun t => ([6], push s (.args (t.flds.map (·.ty)) c true) 0 s.l, r)
  | _ => none
/-- what `opnd` does at the name `14 :: m` -/
def nameR (ss : List S) (ds : List D) (s : St) (m r : W) : Option (W × St × W) :=
  match local? ss s.env (14 :: m) with
  | some c => (done s c).map fun (w', s2) => (valW ss c (14 :: m) ++ w', s2, r)
  | none => glbR ss ds s m r (pieces m)
theorem opnd_name (s : St) {ts m r : W} (h : splitTok ts = some (14 :: m, r)) : opnd ss ds s ts = nameR ss ds s m r := by
  simp only [opnd, h, Option.bind_some, nameR]
  simp only [List.cons.injEq, show ¬ ((14 : UInt64) = 2) by decide, show ¬ ((14 : UInt64) = 32) by decide, show ¬ ((14 : UInt64) = 6) by decide,
    show ¬ ((14 : UInt64) = 30) by decide, false_and, ite_false, List.head?_cons, Option.some.injEq, show ¬ ((14 : UInt64) = 5) by decide, ite_true, List.tail_cons]
  cases local? ss s.env (14 :: m) with
  | some c => rfl
  | none => rcases pieces m with _ | ⟨n, _ | ⟨m', _ | ⟨_, _⟩⟩⟩ <;> rfl

theorem Rows.map {l a b} (H : Rows (FldR t ss P) u a b l) : Rows (ParR P) u a b (l.map (·.ty)) := by
  induction H with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons h1 h2.2.2.1 ih
theorem codeOf_row {n : W} {c : Nat} (h : codeOf ss n = some c) : 2 ≤ c ∧ ∃ s, row ss c = some s ∧ ss[c - 2]? = some s := by
  simp only [codeOf, Option.map_eq_some_iff] at h
  obtain ⟨k, h, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨by omega, ss[k], by simp [row], by simp⟩
end TypSound
