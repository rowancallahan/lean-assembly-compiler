/- Nano/Lexer/TypSize: the rules write at most 2^35 words per word they read (`expr_len` and the heads of declarations), as long as the
templates are shorter than 2^24.  What an open part may still write is counted when it is opened (`phi`). -/
import Nano.Lexer.TypTop
namespace TypSound
open C DsSpec TypSpec
variable {ss : List S} {ds : List D}

/-- the templates are short -/
structure Small (ss : List S) : Prop where
  ty : ∀ c, (tyW ss c).length ≤ 16777216
  val : ∀ c s, row ss c = some s → s.val.length ≤ 16777216 ∧ s.split.length ≤ 16777216 ∧ (s.flds.map fun f => f.val.length + 1).sum ≤ 16777216
  zer : ∀ c, ((flds ss c).map fun f => (zeroW ss f.ty).length + 1).sum ≤ 536870912
  nam : ∀ c s, row ss c = some s → s.name.length ≤ 16777216
  spl : ∀ c, ((flds ss c).map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length).sum ≤ 16777216
  vls : ∀ c, ((flds ss c).map fun f => f.val.length + 1).sum ≤ 16777216

theorem sub_len {n : W} (hn : 1 ≤ n.length) (T : W) : (sub n T).length ≤ T.length * n.length := by
  induction T with
  | nil => simp [sub]
  | cons k T ih =>
    have : (sub n (k :: T)).length = (if k = H then n.dropLast else [k]).length + (sub n T).length := by simp [sub]
    rw [this, List.length_cons, Nat.add_mul]
    split <;> simp <;> omega
theorem name_len {ts n r : W} (h : name ts = some (n, r)) : ts.length = n.length + r.length ∧ 1 ≤ n.length := by
  simp only [name, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨a, b, h1, h2⟩ := h
  split at h2
  · injection h2 with h2; injection h2 with h2 h3; subst h2 h3
    have := splitTok_app h1; have l := splitTok_len h1
    exact ⟨by rw [this, List.length_append], l⟩
  · cases h2
theorem valW_len (Q : Small ss) (c : Nat) {n : W} (hn : 1 ≤ n.length) : (valW ss c n).length ≤ 16777216 * n.length := by
  unfold valW; cases e : row ss c with
  | none => simp only; omega
  | some s => exact Nat.le_trans (sub_len hn _) (Nat.mul_le_mul_right _ (Q.val c s e).1)
theorem path_len : ∀ (ps : List W) {c c' : Nat} {w : W}, path ss c ps = some (c', w) → w.length ≤ 1 + (ps.map fun p => p.length + 257).sum
  | [], c, c', w, h => by simp only [path, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp
  | x :: ps, c, c', w, h => by
    simp only [path, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨f, ef, c2, w2, ep, rfl, rfl⟩ := h
    have ih := path_len ps ep
    have : f.name.length ≤ x.length + 255 := by
      unfold proj at ef; split at ef
      · simp only [fld, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.exists, Prod.mk.injEq] at ef
        obtain ⟨_, f', ⟨st, -, i, hi, g, hg, rfl, rfl⟩, rfl⟩ := ef
        obtain ⟨h1, h2, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hi
        rw [List.getElem?_eq_getElem h1] at hg; injection hg with hg; subst hg
        have := beq_iff_eq.1 h2; rw [this]; omega
      · have := Option.filter_eq_some_iff.1 ef; have := this.2; simp at this; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_dropLast, List.length_drop, List.map_cons, List.sum_cons]; omega
theorem local_len {env : List (W × Nat)} {a n : W} {c : Nat} (h : local? ss env a = some (c, n)) : 1 ≤ n.length ∧ n.length ≤ 512 * a.length + 600 := by
  unfold local? at h
  split at h
  · rename_i b r hp
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨c0, -, c1, w, ep, rfl, rfl⟩ := h
    have h1 := pieces_sum a.tail; have h2 := path_len r ep
    have h3 : (r.map fun p => p.length + 257).sum ≤ 258 * (r.map (·.length)).sum := by
      have : ∀ p ∈ r, 1 ≤ p.length := fun p hp' => h1.2 p (by rw [hp]; simp [hp'])
      clear hp h1 h2 ep
      induction r with
      | nil => simp
      | cons p r ih => have := ih fun q hq => this q (by simp [hq]); have := ‹∀ p' ∈ p :: r, 1 ≤ p'.length› p (by simp); simp only [List.map_cons, List.sum_cons]; omega
    have w1 : 1 ≤ w.length := by cases r <;> simp only [path, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq, Option.some.injEq] at ep <;>
      first | (rw [← ep.2]; simp) | (obtain ⟨_, -, _, _, -, -, rfl⟩ := ep; simp)
    rw [hp] at h1; simp only [List.map_cons, List.sum_cons, List.length_tail] at h1
    simp only [List.length_append, List.length_dropLast]; omega
  · cases h
theorem splitW_len (Q : Small ss) (c : Nat) {n : W} (hn : 1 ≤ n.length) : (splitW ss c n).length ≤ 16777216 * n.length := by
  unfold splitW; cases e : row ss c with
  | none => simp
  | some s => exact Nat.le_trans (sub_len hn _) (Nat.mul_le_mul_right _ (Q.val c s e).2.1)

/-- what the values of the fields `l` of the variable `p` cost, each with a `,` -/
def fc (p : W) (l : List Fld) : Nat := (l.map fun f => (sub p f.val).length + 1).sum
theorem fc_app (p : W) (a b : List Fld) : fc p (a ++ b) = fc p a + fc p b := by simp [fc]
theorem fc_drop (p : W) (l : List Fld) (n : Nat) : fc p (l.take n) + fc p (l.drop (n + 1)) ≤ fc p l := by
  have e := fc_app p (l.take n) (l.drop n); rw [List.take_append_drop] at e
  have e2 := fc_app p ((l.drop n).take 1) ((l.drop n).drop 1); rw [List.take_append_drop, List.drop_drop] at e2
  omega
theorem fc_all {p : W} (hp : 1 ≤ p.length) (l : List Fld) : fc p l ≤ p.length * (l.map fun f => f.val.length + 1).sum := by
  induction l with
  | nil => simp [fc]
  | cons f l ih =>
    have := sub_len hp f.val
    rw [Nat.mul_comm] at this
    simp only [fc, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢; omega
theorem keep_len (s : S) (p : W) (i j : Nat) : (keep s p i j).length = fc p ((s.flds.drop i).take (j - i)) := by
  simp [keep, fc, List.length_flatMap]
theorem tail_len (s : S) (p : W) (i : Nat) : (tail s p i).length = fc p (s.flds.drop i) := by
  simp [tail, fc, List.length_flatMap, Nat.add_comm]

/-- all fields of a type, with the number of a sum's constructor -/
def afl (ss : List S) (c : Nat) : List Fld := match row ss c with | some s => s.flds | none => []
/-! the words of a constructor of a sum, the test of an arm, the name of an identity -/
theorem ctrW_len (i : Nat) : (ctrW i).length = 17 := by simp [ctrW, LexSpec.le8, AscSpec.IDN]
theorem part_len (Q : Small ss) (c i t : Nat) : ((part ss c i t).flatMap fun t => [15] ++ zeroW ss t).length ≤ 536870912 := by
  unfold part
  cases e : row ss c with
  | none => simp
  | some s =>
    have q := Q.zer c
    have ef : flds ss c = if s.ctrs = [] then s.flds else s.flds.tail := by simp only [flds, e]
    have T : ∀ l : List Nat, l.Sublist ((flds ss c).map (·.ty)) → (l.flatMap fun t => [15] ++ zeroW ss t).length ≤ 536870912 := fun l h => by
      have h1 := sub_sum (h.map fun t => (zeroW ss t).length + 1)
      rw [List.map_map] at h1
      have e : (l.flatMap fun t => [15] ++ zeroW ss t).length = (l.map fun t => (zeroW ss t).length + 1).sum := by
        simp [List.length_flatMap, Nat.add_comm]
      rw [e]; exact Nat.le_trans h1 q
    have T0 : (s.flds.tail.map (·.ty)).Sublist ((flds ss c).map (·.ty)) := by
      rw [ef]; split
      · exact (List.tail_sublist _).map _
      · exact .refl _
    simp only
    split
    · exact T _ ((List.take_sublist _ _).trans T0)
    split
    · exact T _ (((List.take_sublist _ _).trans (List.drop_sublist _ _)).trans T0)
    · exact T _ ((List.drop_sublist _ _).trans T0)
theorem conA_len (Q : Small ss) (c i : Nat) : (conA ss c i).length ≤ 536870931 := by
  have := part_len Q c i 0
  unfold conA; split
  · simp only [List.length_append, ctrW_len, List.length_singleton]; split <;> simp only [List.length_nil, List.length_singleton] <;> omega
  · rw [ctrW_len]; omega
theorem conZ_len (Q : Small ss) (c i : Nat) : (conZ ss c i).length ≤ 536870913 := by
  have := part_len Q c i 2
  unfold conZ; split
  · simp only [List.length_append, List.length_singleton]; omega
  · simp
theorem tid_len (Q : Small ss) (c : Nat) : (tid ss c).length ≤ 16777232 := by
  have N : ∀ c s, row ss c = some s → (s.name.drop 1).length ≤ 16777216 := fun c s e => by have := Q.nam c s e; simp only [List.length_drop]; omega
  unfold tid
  cases e1 : row ss c <;> cases e2 : row ss (c - 1) <;> simp only [e1, e2]
  all_goals
    try have n1 := N _ _ e1
    try have n2 := N _ _ e2
    split
    · split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
theorem tagW_len (Q : Small ss) (c : Nat) : (tagW ss c).length ≤ 67108880 := by
  unfold tagW
  have m : MUW.length = 4 := rfl
  cases e : row ss c with
  | none => simp [m]
  | some s =>
    simp only
    split
    · have := Q.nam c s e
      have h := sub_len (n := MUW) (by decide) (dot s.name)
      have d : (dot s.name).length ≤ s.name.length + 3 := by unfold dot; simp
      rw [m] at h; omega
    · rw [m]; omega

theorem copy_len (Q : Small ss) (c : Nat) {x y : W} (hx : 1 ≤ x.length) (hy : 1 ≤ y.length) : (copy ss c x y).length ≤ 134217728 * (x.length + y.length) := by
  have q1 := Q.spl c; have q2 := Q.vls c
  have A : ((flds ss c).flatMap fun f => [2] ++ sub x (dot f.name) ++ [9] ++ sub y f.val ++ [13] ++ sub x (splitW ss f.ty (dot f.name))).length ≤
      x.length * ((flds ss c).map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length).sum + (3 * x.length + 3 * y.length) * ((flds ss c).map fun f => f.val.length + 1).sum := by
    generalize flds ss c = l; induction l with
    | nil => simp
    | cons f l ih =>
      have d : (dot f.name).length ≤ f.name.length + 3 := by unfold dot; simp
      have h1 := Nat.le_trans (sub_len hx (dot f.name)) (Nat.mul_le_mul_right _ d)
      have h2 := sub_len hy f.val; have h3 := sub_len hx (splitW ss f.ty (dot f.name))
      simp only [List.flatMap_cons, List.length_append, List.length_singleton, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one] at ih h1 ⊢
      rw [Nat.mul_comm] at h1 h2 h3
      have h4 : f.name.length * x.length = x.length * f.name.length := Nat.mul_comm _ _
      have h5 : 0 ≤ x.length * f.val.length := Nat.zero_le _
      simp only [Nat.mul_add, Nat.mul_assoc] at h1 ih ⊢
      generalize x.length * f.name.length = a1 at *; generalize y.length * f.val.length = a2 at *; generalize x.length * (splitW ss f.ty (dot f.name)).length = a3 at *; generalize x.length * f.val.length = a4 at *
      omega
  have B1 := Nat.mul_le_mul_left x.length q1
  have B2 := Nat.mul_le_mul_left (3 * x.length + 3 * y.length) q2
  have C : (if isM ss c then match row ss c with | some s => [2] ++ sub x (dot s.name) ++ [9] ++ sub y (dot s.name) ++ [13] | none => [] else []).length ≤ 16777223 * x.length + 16777223 * y.length := by
    split
    · split
      · rename_i s e
        have n := Q.nam c s e
        have d : (dot s.name).length ≤ 16777219 := by unfold dot; simp; omega
        have h1 := Nat.le_trans (sub_len hx (dot s.name)) (Nat.mul_le_mul_right _ d)
        have h2 := Nat.le_trans (sub_len hy (dot s.name)) (Nat.mul_le_mul_right _ d)
        simp only [List.length_append, List.length_singleton]; omega
      · simp
    · simp
  unfold copy; rw [List.length_append]; exact Nat.le_trans (Nat.add_le_add C A) (by omega)
theorem whole_len {env : List (W × Nat)} {ts y r : W} {c : Nat} (h : whole ss env ts = some (y, c, r)) : ts.length = y.length + 1 + r.length ∧ 1 ≤ y.length := by
  simp only [whole, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨x, r1, h1, h⟩ := h
  have l := name_len h1
  split at h
  · split at h
    · cases h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨_, -, h⟩ := h
      split at h
      · cases h
      · cases h; simp only [List.length_cons] at l; omega
  · cases h

/-- what the open parts may still write -/
def phiK (ss : List S) : K → Nat
  | .letv x _ => 16777216 * x.length
  | .wth c i p => fc p ((afl ss c).drop (i + 1))
  | .args _ res mk => if mk < 2 then 0 else (conZ ss res (mk - 2)).length
  | _ => 0
def phi (ss : List S) (st : List Fr) : Nat := (st.map fun f => phiK ss f.k).sum
theorem phi_cons (f : Fr) (st : List Fr) : phi ss (f :: st) = phiK ss f.k + phi ss st := by simp [phi]
/-- names in open `let`s and `with`s are not empty -/
def okK : K → Prop | .letv x _ => 1 ≤ x.length | _ => True
def okS (st : List Fr) : Prop := ∀ f ∈ st, okK f.k

theorem done_len {s : St} {c : Nat} {w : W} {s' : St} (h : done ss s c = some (w, s')) : w.length + phi ss s'.stk ≤ phi ss s.stk + 1 ∧ (okS s.stk → okS s'.stk) := by
  obtain ⟨env, stk, e, c0, l⟩ := s
  unfold done at h
  split at h
  · cases h
  · split at h
    · rename_i p ps res mk e1 n l1 r hs
      simp only at hs; subst hs
      split at h
      · injection h with h; injection h with h1 h2; subst h1 h2
        refine ⟨by simp only [phi_cons, phiK]; split <;> simp <;> omega, fun h f hf => ?_⟩
        simp only [List.mem_cons] at hf
        rcases hf with rfl | hf
        · trivial
        · exact h f (by simp [hf])
      · split at h
        · cases h
        · injection h with h; injection h with h1 h2; subst h1 h2
          refine ⟨?_, fun h f hf => h f (by simp only [back] at hf; simp [hf])⟩
          simp only [phi_cons, phiK, back]
          by_cases m0 : mk = 0
          · simp [m0]
          by_cases m1 : mk = 1
          · simp [m1]; omega
          · simp only [m0, m1, ite_false, show ¬ mk < 2 by omega]; omega
    · injection h with h; injection h with h1 h2; subst h1 h2
      exact ⟨by simp, fun h => h⟩
theorem fin_len {s : St} {c : Nat} {w0 r0 w r : W} {s' : St} (h : ((done ss s c).map fun (w', s2) => (w0 ++ w', s2, r0)) = some (w, s', r)) :
    w.length + phi ss s'.stk ≤ w0.length + phi ss s.stk + 1 ∧ (okS s.stk → okS s'.stk) ∧ r = r0 := by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨a, b, h1, rfl, rfl, rfl⟩ := h
  obtain ⟨g1, g3⟩ := done_len (ss := ss) h1
  exact ⟨by simp; omega, g3, rfl⟩
theorem opn_len (c : Nat) (b : Bool) : (opn c b).length ≤ 18 := by
  unfold opn; repeat' split
  all_goals decide
theorem shut_len (b : Bool) : (shut b).length ≤ 2 := by cases b <;> decide
/-- a step reads `n` words, writes `w` -/
def StepLen (ss : List S) (s s' : St) (n : Nat) (w r : W) : Prop :=
  r.length < n ∧ w.length + phi ss s'.stk ≤ phi ss s.stk + 34359738368 * (n - r.length) ∧ okS s'.stk
theorem push_len {s : St} (ok : okS s.stk) {k : K} {e : Nat} {l : Nat} (hk : okK k) {n : Nat} {w r : W} (h1 : r.length < n) (h2 : w.length + phiK ss k ≤ 34359738368 * (n - r.length)) :
    StepLen ss s (push s k e l) n w r := by
  refine ⟨h1, ?_, ?_⟩
  · simp only [push, phi_cons]; omega
  · intro f hf; simp only [push, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hk
    · exact ok f hf
theorem fin_step {s : St} (ok : okS s.stk) {c : Nat} {w0 r0 w r : W} {s' : St} {n : Nat} (h : ((done ss s c).map fun (w', s2) => (w0 ++ w', s2, r0)) = some (w, s', r))
    (h1 : r0.length < n) (h2 : w0.length + 1 ≤ 34359738368 * (n - r0.length)) : StepLen ss s s' n w r := by
  obtain ⟨g1, g3, rfl⟩ := fin_len (ss := ss) h
  exact ⟨h1, by omega, g3 ok⟩

theorem fldEq_len {c : Nat} {ts r : W} {i : Nat} {f : Fld} (h : fldEq ss c ts = some (i, f, r)) : r.length < ts.length ∧ (flds ss c)[i]? = some f := by
  simp only [fldEq, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨x, r1, h1, h⟩ := h
  have l1 := name_len h1
  split at h
  · simp only [fld, Option.map_eq_some_iff, Option.bind_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨i', f', ⟨s, hs, k, -, f2, h3, rfl, rfl⟩, rfl, rfl, rfl⟩ := h
    simp only [List.length_cons] at l1
    exact ⟨by omega, by simp only [flds, hs]; exact h3⟩
  · cases h
theorem fc_small (Q : Small ss) {c : Nat} {s : S} (hs : row ss c = some s) {p : W} (hp : 1 ≤ p.length) : fc p s.flds ≤ 16777216 * p.length := by
  have := fc_all hp s.flds
  have h := Nat.mul_le_mul_left p.length (Q.val c s hs).2.2
  rw [Nat.mul_comm p.length 16777216] at h; omega

theorem arm_len {env : List (W × Nat)} {c : Nat} : ∀ (f : Nat) {seen l : List Nat} {ts r : W}, arm ss env c f seen ts = some (l, r) → r.length + l.length + 1 ≤ ts.length + seen.length ∧ seen.length ≤ l.length
  | 0, _, _, _, _, h => by cases h
  | f + 1, seen, l, ts, r, h => by
    simp only [arm, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, c', i, -, h⟩ := h
    have nl := name_len h1
    have dw := (List.dropWhile_sublist (l := r1) (· == 8)).length_le
    split at h
    · cases h
    split at h
    · rename_i e; rw [e] at dw; injection h with h; injection h with h2 h3; subst h2 h3; simp only [List.length_cons] at nl dw ⊢; omega
    · rename_i e; rw [e] at dw; have := arm_len f h; simp only [List.length_cons] at nl dw this; omega
    · cases h
theorem le8_len {n : Nat} : (LexSpec.le8 n).length = 8 := by simp [LexSpec.le8]
theorem orW_len (m : W) (l : List Nat) : (orW m l).length ≤ (40 + 2 * m.length) * l.length := by
  induction l with
  | nil => simp [orW]
  | cons i l ih =>
    rw [List.length_cons, Nat.mul_add, Nat.mul_one]
    cases l with
    | nil => simp [orW, le8_len]; omega
    | cons j l =>
      generalize (40 + 2 * m.length) * (j :: l).length = z at ih ⊢
      simp only [orW, List.length_append, List.length_cons, List.length_nil, le8_len] at ih ⊢; omega
theorem armW_len (Q : Small ss) (c : Nat) (l : List Nat) : (armW (tagW ss c) l).length ≤ 134217800 * l.length + 67108900 := by
  have m := tagW_len Q c
  have := orW_len (tagW ss c) l
  have k : (40 + 2 * (tagW ss c).length) * l.length ≤ 134217800 * l.length := Nat.mul_le_mul_right _ (by omega)
  unfold armW; split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
/-- the same for an operand of `opnd`, with what may stand around it -/
theorem atom_step {s : St} (ok : okS s.stk) {b : Bool} {c d : Nat} {w0 r0 w r : W} {s' : St} {n : Nat}
    (h : ((done ss s c).map fun (w', s2) => (opn d b ++ w0 ++ shut b ++ w', s2, r0)) = some (w, s', r)) (h1 : r0.length < n) (h2 : w0.length + 21 ≤ 34359738368 * (n - r0.length)) :
    StepLen ss s s' n w r := by
  have o1 := opn_len d b; have o2 := shut_len b
  exact fin_step ok h h1 (by simp only [List.length_append]; omega)

theorem named_len {ts r : W} {c : Nat} (h : named ss ts = some (c, r)) : r.length < ts.length := by
  unfold named at h; split at h
  · split at h
    · injection h with h; injection h with _ h; subst h; simp only [List.length_cons]; omega
    · cases h
  · simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨T, r1, h1, c1, -, h⟩ := h
    have := name_len h1
    split at h
    · injection h with h; injection h with _ h; subst h; simp only [List.length_cons]; omega
    · cases h
  · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists, Prod.mk.injEq] at h
    obtain ⟨T, r1, h1, c1, -, -, rfl⟩ := h
    have := name_len h1; omega
theorem opnd_len (Q : Small ss) {s : St} (ok : okS s.stk) {ts w r : W} {s' : St} (H : opnd ss ds s ts = some (w, s', r)) : StepLen ss s s' ts.length w r := by
  unfold opnd at H
  replace H := Option.bind_eq_some_iff.1 H
  obtain ⟨⟨a, r0⟩, h0, H⟩ := H
  simp only at H
  have ta := splitTok_app h0; have la := splitTok_len h0
  have tl : ts.length = a.length + r0.length := by rw [ta, List.length_append]
  clear ta h0
  replace H := ite_some H
  rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · subst ha; simp only [List.length_singleton] at tl
    split at H
    · cases H
    · split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, h1, H⟩ := H
        have l1 := name_len h1
        split at H
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨y, r3, h3, H⟩ := H
          have l3 := name_len h3
          split at H
          · split at H
            · cases H
            · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
              simp only [List.length_cons] at l1 l3 tl
              exact push_len ok (by trivial) (by omega) (by simp [phiK]; omega)
          · cases H
        · cases H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨x, r1, h1, H⟩ := H
        have l1 := name_len h1
        split at H
        · cases H
        split at H
        · split at H
          · rename_i e; cases H
            have w := whole_len e
            simp only [List.length_cons] at l1
            have := copy_len Q ‹Nat› (x := x) l1.2 w.2
            exact ⟨by omega, by show _ + phi ss s.stk ≤ _; omega, ok⟩
          injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          simp only [List.length_cons] at l1
          exact push_len ok (by exact l1.2) (by omega) (by simp [phiK]; omega)
        · simp only [Option.bind_eq_some_iff, Prod.exists] at H
          obtain ⟨c, r3, h3, H⟩ := H
          have l3 := named_len h3
          split at H
          · simp only [List.length_cons] at l1 l3
            have u3 : UID.length = 4 := rfl
            have u4 := tid_len Q c
            split at H
            rotate_left
            split at H
            all_goals
              injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
              exact push_len ok (by exact l1.2) (by omega) (by simp [phiK, u3]; omega)
          · cases H
        · cases H
  replace H := ite_some H
  rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · subst ha; simp only [List.length_singleton] at tl
    split at H
    · cases H
    split at H
    · split at H
      · cases H
      · rename_i _ c _ _ _
        simp only [Option.map_eq_some_iff, Prod.exists] at H
        obtain ⟨l, r1, h1, H⟩ := H
        have al := arm_len _ h1
        have tl : ts.length = 1 + r0.length := tl
        simp only [List.length_nil] at al
        split at H
        · injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          exact ⟨by omega, by simp, ok⟩
        · injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          have := armW_len Q c (new [] l)
          simp only [new, List.length_reverse, List.length_take, List.length_nil] at this
          exact push_len ok (by trivial) (by omega) (by simp only [new, phiK, List.length_nil] at this ⊢; omega)
    · cases H
  replace H := ite_some H
  rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · subst ha; simp only [List.length_singleton] at tl
    split at H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
      exact ⟨by omega, by simp, ok⟩
    · cases H
  replace H := ite_some H
  rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · subst ha; simp only [List.length_singleton] at tl
    split at H
    · cases H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
      exact push_len ok (by trivial) (by omega) (by simp [phiK]; omega)
  replace H := ite_some H
  rcases H with ⟨ha, H⟩ | ⟨-, H⟩
  · subst ha; simp only [List.length_singleton] at tl
    split at H
    · simp only [List.length_cons] at tl
      split at H
      · cases H
      split at H
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at H
        obtain ⟨_, -, _, -, H⟩ := H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
        exact push_len ok (by trivial) (by omega) (by have := @opn_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
      split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, hf, H⟩ := H
        split at H
        · cases H
        · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          have l1 := (fldEq_len hf).1
          exact push_len ok (by trivial) (by omega) (by have := @opn_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
      split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨p, r2, hn, c, _, -, H⟩ := H
        have l1 := name_len hn
        split at H
        · cases H
        · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.exists] at H
          obtain ⟨t', hr, k, f, r3, hf, H⟩ := H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          have l2 := (fldEq_len hf).1
          have F := fc_small Q hr l1.2
          have G := fc_drop p t'.flds k
          refine push_len ok (by trivial) (by omega) ?_
          have e : afl ss c = t'.flds := by simp [afl, hr]
          have ho := opn_len f.ty (wrap ss s.l f.ty)
          rw [List.length_append, List.length_append, keep_len, List.drop_zero, Nat.sub_zero]
          simp only [phiK, e, List.length_singleton]; omega
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
        exact push_len ok (by trivial) (by simp; omega) (by have := @opn_len; simp only [List.length_append, List.length_singleton, List.length_cons, phiK]; grind)
    · cases H
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · exact atom_step ok H (by omega) (by omega)
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · simp only [List.length_cons] at tl
      exact atom_step ok H (by omega) (by simp; omega)
    · cases H
  replace H := ite_some H
  rcases H with ⟨-, H⟩ | ⟨-, H⟩
  · split at H
    · rename_i c n hl
      have l := local_len hl
      exact atom_step ok H (by omega) (by have := valW_len Q c l.1; omega)
    · split at H
      · rename_i c i _
        have a1 := conA_len Q c i; have a2 := conZ_len Q c i
        split at H
        · exact fin_step ok H (by omega) (by rw [List.length_append]; omega)
        split at H
        · cases H
        · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          exact push_len ok (by trivial) (by omega) (by simp only [phiK, show ¬ i + 2 < 2 by omega, ite_false, Nat.add_sub_cancel]; omega)
      split at H
      · split at H
        · cases H
        · simp only [Option.bind_eq_some_iff] at H
          obtain ⟨d, -, H⟩ := H
          split at H
          · exact atom_step ok H (by omega) (by omega)
          · split at H
            · cases H
            · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
              exact push_len ok (by trivial) (by omega) (by simp [phiK]; omega)
      · split at H
        · cases H
        · obtain ⟨_, -, H⟩ := Option.bind_eq_some_iff.1 H
          split at H
          · cases H
          obtain ⟨_, -, H⟩ := Option.map_eq_some_iff.1 H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          exact push_len ok (by trivial) (by omega) (by simp [phiK]; omega)
      · cases H
  · split at H
    · simp only [Option.bind_eq_some_iff] at H
      obtain ⟨n, -, H⟩ := H
      split at H
      · exact atom_step ok H (by omega) (by omega)
      · split at H
        · cases H
        · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
          exact push_len ok (by trivial) (by omega) (by simp [phiK]; omega)
    · cases H

theorem close_len : ∀ (st : List Fr) {s s' : St}, s.stk = st → close st s = some s' → phi ss s'.stk ≤ phi ss s.stk ∧ (okS s.stk → okS s'.stk)
  | [], s, s', _, H => by injection H with H; subst H; exact ⟨Nat.le_refl _, fun h => h⟩
  | ⟨k, e, n, l⟩ :: r, s, s', hs, H => by
    cases k
    case els t =>
      simp only [close] at H
      split at H
      · obtain ⟨g1, g2⟩ := close_len r (s := { back s ⟨.els t, e, n, l⟩ r with c := t }) rfl H
        rw [hs, phi_cons]
        exact ⟨by simp only [back, phiK] at g1 ⊢; omega, fun h => g2 fun f hf => h f (by simp only [back] at hf; simp [hf])⟩
      · cases H
    all_goals (injection H with H; subst H; exact ⟨Nat.le_refl _, fun h => h⟩)

theorem oper_len (Q : Small ss) {s : St} (ok : okS s.stk) {k : UInt64} {r0 w r : W} {s' : St} (H : oper ss s k r0 = some (w, s', r)) : StepLen ss s s' (r0.length + 1) w r := by
  unfold oper at H
  split at H
  · split at H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
      exact ⟨by omega, by simp; omega, ok⟩
    · cases H
  simp only [Option.bind_eq_some_iff] at H
  obtain ⟨s1, h1, H⟩ := H
  obtain ⟨c1, c2⟩ := close_len (ss := ss) _ rfl h1
  have ok1 := c2 ok
  suffices StepLen ss s1 s' (r0.length + 1) w r from ⟨this.1, by have := this.2.1; omega, this.2.2⟩
  clear c1 c2 h1 ok
  obtain ⟨env, stk, e, c, l⟩ := s1
  rcases stk with _ | ⟨⟨k', e2, n, l2⟩, st⟩
  · cases H
  have ps := phi_cons (ss := ss) ⟨k', e2, n, l2⟩ st
  have okf : okK k' := ok1 ⟨k', e2, n, l2⟩ (by simp)
  have okb : okS st := fun f hf => ok1 f (by simp [hf])
  -- the three ways a step goes on in the part around
  have B : ∀ {w r : W} {s' : St}, s'.stk = st → r.length ≤ r0.length → w.length ≤ phiK ss k' + 8 → StepLen ss ⟨env, ⟨k', e2, n, l2⟩ :: st, e, c, l⟩ s' (r0.length + 1) w r := by
    intro w r s' h1 h2 h3
    exact ⟨by omega, by rw [h1, ps]; simp only; omega, by rw [h1]; exact okb⟩
  have U : ∀ {w r : W} {K' : K} {e' : Nat} {l' : Nat} {s0 : St}, s0.stk = st → okK K' → r.length ≤ r0.length → w.length + phiK ss K' ≤ phiK ss k' + 34359738368 * (r0.length + 1 - r.length) →
      StepLen ss ⟨env, ⟨k', e2, n, l2⟩ :: st, e, c, l⟩ (push s0 K' e' l') (r0.length + 1) w r := by
    intro w r K' e' l' s0 h0 h1 h2 h3
    refine ⟨by omega, by simp only [push, phi_cons, h0]; omega, fun f hf => ?_⟩
    simp only [push, List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact h1
    · rw [h0] at hf; exact okb f hf
  have V : ∀ {w1 r1 w r : W} {c' : Nat} {s0 s' : St}, s0.stk = st → ((done ss s0 c').map fun (w', s2) => (w1 ++ w', s2, r1)) = some (w, s', r) → r1.length ≤ r0.length → w1.length ≤ phiK ss k' + 8 →
      StepLen ss ⟨env, ⟨k', e2, n, l2⟩ :: st, e, c, l⟩ s' (r0.length + 1) w r := by
    intro w1 r1 w r c' s0 s' h0 h h1 h2
    obtain ⟨g1, g3, rfl⟩ := fin_len (ss := ss) h
    rw [h0] at g1 g3
    exact ⟨by omega, by simp only [ps]; omega, g3 okb⟩
  have S0 : ∀ {e' c' : Nat} {env' : List (W × Nat)} {w : W}, w.length ≤ 10 → StepLen ss ⟨env, ⟨k', e2, n, l2⟩ :: st, e, c, l⟩ ⟨env', ⟨k', e2, n, l2⟩ :: st, e', c', l⟩ (r0.length + 1) w r0 := fun h => ⟨by omega, by simp only; omega, ok1⟩
  have R7 : ∀ {r1 : W}, r0 = 7 :: r1 → r1.length ≤ r0.length := fun h => by rw [h]; simp
  cases k' <;> simp only at H
  case letv x mm =>
    split at H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
      have := splitW_len Q c okf
      exact B rfl (Nat.le_refl _) (by simp only [phiK, List.length_append, List.length_singleton]; split <;> simp <;> omega)
    · cases H
  case arm c1 seen ty =>
    split at H
    · cases H
    split at H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
      exact U rfl trivial (by simp) (by simp [phiK]; omega)
    · simp only [Option.map_eq_some_iff, Prod.exists] at H
      obtain ⟨l', r1, h1, H⟩ := H
      have al := arm_len _ h1
      split at H
      · injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact U rfl trivial (by omega) (by simp [phiK]; omega)
      · injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
        have := armW_len Q c1 (new seen l')
        simp only [new, List.length_reverse, List.length_take] at this
        exact U rfl trivial (by omega) (by simp only [new, phiK, List.length_append, List.length_singleton] at this ⊢; omega)
  case letp x y =>
    split at H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
      exact B rfl (Nat.le_refl _) (by simp)
    · cases H
  case cond =>
    split at H
    · split at H
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact S0 (by simp)
      · cases H
    split at H
    · split at H
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact S0 (by simp)
      · cases H
    · split at H
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact U rfl trivial (Nat.le_refl _) (by simp [phiK])
      · cases H
  case thn =>
    split at H
    · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact U rfl trivial (Nat.le_refl _) (by simp [phiK])
    · cases H
  case par =>
    split at H
    · exact V rfl H (Nat.le_refl _) (by have h1 := @opn_len; have h2 := @shut_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
    · split at H
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact S0 (by simp)
      · cases H
  case anon c1 i =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · split at H
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact U rfl trivial (Nat.le_refl _) (by have h1 := @opn_len; have h2 := @shut_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
      · cases H
    · split at H
      · split at H
        · exact V rfl H (by simp) (by have h1 := @opn_len; have h2 := @shut_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
        · cases H
      · cases H
  case recd c1 i =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, -, H⟩ := H
    split at H
    · split at H
      · simp only [Option.bind_eq_some_iff, Prod.exists] at H
        obtain ⟨_, _, _, hf, H⟩ := H
        have lf := (fldEq_len hf).1
        split at H
        · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3; exact U rfl trivial (by omega) (by have h1 := @opn_len; have h2 := @shut_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
        · cases H
      · cases H
    · split at H
      · split at H
        · exact V rfl H (by simp) (by have h1 := @opn_len; have h2 := @shut_len; simp only [List.length_append, List.length_singleton, phiK]; grind)
        · cases H
      · cases H
  case wth c1 i p =>
    simp only [Option.bind_eq_some_iff] at H
    obtain ⟨t, hr, H⟩ := H
    have e : afl ss c1 = t.flds := by simp [afl, hr]
    split at H
    · simp only [Option.bind_eq_some_iff, Prod.exists] at H
      obtain ⟨j, _, _, hf, H⟩ := H
      have lf := (fldEq_len hf).1
      split at H
      · injection H with H; injection H with H1 H; injection H with H2 H3; subst H1 H2 H3
        have G := fc_drop p (t.flds.drop (i + 1)) (j - (i + 1))
        rw [List.drop_drop, show i + 1 + (j - (i + 1) + 1) = j + 1 by omega] at G
        exact U rfl trivial (by omega) (by have h1 := @opn_len; have h2 := @shut_len; simp only [List.length_append, keep_len, phiK, e, List.length_singleton]; grind)
      · cases H
    · split at H
      · split at H
        · exact V rfl H (by simp) (by have h2 := @shut_len; simp only [List.length_append, tail_len, phiK, e, List.length_singleton]; grind)
        · cases H
      · cases H
  all_goals cases H

theorem expr_len (Q : Small ss) : ∀ (f : Nat) {s : St} {ts w r : W}, okS s.stk → expr ss ds f s ts = some (w, r) → r.length ≤ ts.length ∧ w.length ≤ phi ss s.stk + 34359738368 * (ts.length - r.length)
  | 0, _, _, _, _, _, h => by cases h
  | f + 1, s, ts, w, r, ok, h => by
    have go : ∀ {w1 : W} {s1 : St} {r1 : W} {n : Nat}, n = ts.length → StepLen ss s s1 n w1 r1 → ((expr ss ds f s1 r1).map fun (o, r') => (w1 ++ o, r')) = some (w, r) →
        r.length ≤ ts.length ∧ w.length ≤ phi ss s.stk + 34359738368 * (ts.length - r.length) := by
      intro w1 s1 r1 n hn hs h
      subst hn
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨o, r', h1, rfl, rfl⟩ := h
      obtain ⟨g1, g2, g3⟩ := hs
      obtain ⟨i1, i2⟩ := expr_len Q f g3 h1
      exact ⟨by omega, by rw [List.length_append]; omega⟩
    unfold expr at h
    split at h
    · simp only [Option.bind_eq_some_iff, Prod.exists] at h
      obtain ⟨w1, s1, r1, h1, h⟩ := h
      exact go rfl (opnd_len Q ok h1) h
    · split at h
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨s1, -, h⟩ := h
        split at h
        · injection h with h; injection h with h1 h2; subst h1 h2; exact ⟨Nat.le_refl _, by simp⟩
        · cases h
      · split at h
        · simp only [Option.bind_eq_some_iff, Prod.exists] at h
          obtain ⟨w1, s1, r1, h1, h⟩ := h
          exact go (by simp) (oper_len Q ok h1) h
        · cases h

/-! ### declarations -/
def nsum (bs : List (W × Nat)) : Nat := (bs.map fun b => b.1.length).sum
def okB (bs : List (W × Nat)) : Prop := ∀ b ∈ bs, 1 ≤ b.1.length
theorem splits_len (Q : Small ss) : ∀ {bs : List (W × Nat)}, okB bs → ((bs.map fun b => splitW ss b.2 b.1).flatten).length ≤ 16777216 * nsum bs
  | [], _ => by simp
  | b :: bs, h => by
    have h1 := splitW_len Q b.2 (h b (by simp))
    have h2 := splits_len Q (bs := bs) fun b hb => h b (by simp [hb])
    simp only [List.map_cons, List.flatten_cons, List.length_append, nsum, List.sum_cons, Nat.mul_add] at h2 ⊢; omega
theorem body_len (Q : Small ss) {bs : List (W × Nat)} (hb : okB bs) {res : Nat} {ts w r : W} (h : body ss ds bs res ts = some (w, r)) :
    r.length ≤ ts.length ∧ w.length ≤ 16777216 * nsum bs + 34359738368 * (ts.length - r.length) := by
  unfold body at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨o, r', h1, rfl, rfl⟩ := h
    obtain ⟨g1, g2⟩ := expr_len Q _ (by intro f hf; simp at hf; subst hf; trivial) h1
    have := splits_len Q hb
    simp [phi, phiK] at g2
    exact ⟨g1, by rw [List.length_append]; omega⟩
  · cases h
theorem plain_len : ∀ (ts : W) (d : Nat), (plainTy d ts).1.length + (plainTy d ts).2.length = ts.length
  | [], d => by cases d <;> rfl
  | k :: r, d => by
    simp only [plainTy]
    split
    · simp
    · split
      · have := plain_len r (if k = 6 then d + 1 else if k = 7 then d - 1 else d)
        simp only [List.length_cons]; omega
      · simp
theorem ty_len (Q : Small ss) {ts w r : W} {c : Nat} (h : ty ss ts = some (c, w, r)) : r.length < ts.length ∧ w.length ≤ 16777216 * (ts.length - r.length) := by
  unfold ty at h
  split at h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨c', r', hn, rfl, rfl, rfl⟩ := h
    have l := named_len hn
    exact ⟨by omega, by have := Q.ty c'; omega⟩
  · have l := plain_len ts 0
    simp only at h
    split at h
    · cases h
    · rename_i h0
      injection h with h; injection h with _ h; injection h with h1 h2; subst h1 h2
      have := List.length_pos_iff.2 h0
      exact ⟨by omega, by omega⟩
theorem names_len : ∀ (f : Nat) (ts : W), ((names f ts).1.map (·.length)).sum + (names f ts).2.length = ts.length ∧ ∀ n ∈ (names f ts).1, 1 ≤ n.length
  | 0, ts => by simp [names]
  | f + 1, ts => by
    simp only [names]
    split
    · rename_i n r h
      have l := name_len h; have ih := names_len f r
      refine ⟨by simp only [List.map_cons, List.sum_cons]; omega, fun x hx => ?_⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact l.2
      · exact ih.2 x hx
    · simp
theorem nsum_app (a b : List (W × Nat)) : nsum (a ++ b) = nsum a + nsum b := by simp [nsum]
theorem binders_len (Q : Small ss) : ∀ (f : Nat) {ts w r : W} {bs : List (W × Nat)}, binders ss f ts = some (bs, w, r) → r.length ≤ ts.length ∧ okB bs ∧ w.length + 16777216 * nsum bs ≤ 34359738368 * (ts.length - r.length)
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, bs, h => by
    unfold binders at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      have nl := names_len (f + 1) ts'
      simp only at h
      generalize names (f + 1) ts' = p at *
      obtain ⟨ns, r0⟩ := p
      simp only at h nl
      split at h
      · rename_i r1
        simp only [Option.bind_eq_some_iff, Prod.exists] at h
        obtain ⟨c, w1, r2, h1, h⟩ := h
        have tl := ty_len Q h1
        split at h
        · rename_i r3
          simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
          obtain ⟨bs', w', r4, h2, rfl, rfl, rfl⟩ := h
          obtain ⟨g1, g2, g3⟩ := binders_len Q f h2
          simp only [List.length_cons] at nl tl ⊢
          have e1 : nsum (ns.map (·, c)) = (ns.map (·.length)).sum := by simp [nsum, Function.comp_def]
          have e2 : ns.flatten.length = (ns.map (·.length)).sum := by simp [List.length_flatten]
          refine ⟨by omega, fun b hb => ?_, ?_⟩
          · simp only [List.mem_append, List.mem_map] at hb
            rcases hb with ⟨n, hn, rfl⟩ | hb
            · exact nl.2 n hn
            · exact g2 b hb
          · rw [nsum_app, e1]; simp only [List.length_append, List.length_singleton, e2]; omega
        · cases h
      · cases h
    · injection h with h; injection h with h1 h; injection h with h2 h3; subst h1 h2 h3
      exact ⟨Nat.le_refl _, by simp [okB], by simp [nsum]⟩
theorem arrows_len (Q : Small ss) : ∀ (f : Nat) {ts w r : W} {cs : List Nat}, arrows ss f ts = some (cs, w, r) → r.length ≤ ts.length ∧ w.length ≤ 34359738368 * (ts.length - r.length)
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, cs, h => by
    simp only [arrows, Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨c, w1, r1, h1, h⟩ := h
    have tl := ty_len Q h1
    split at h
    · rename_i r2
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨cs', w', r3, h2, rfl, rfl, rfl⟩ := h
      obtain ⟨g1, g2⟩ := arrows_len Q f h2
      simp only [List.length_cons] at tl
      exact ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega⟩
    · injection h with h; injection h with h1 h; injection h with h2 h3; subst h1 h2 h3
      exact ⟨by omega, by omega⟩
theorem pats_len : ∀ (f : Nat) {ts w r : W} {ns : List W}, pats f ts = some (ns, w, r) → w.length + r.length = ts.length ∧ (∀ n ∈ ns, 1 ≤ n.length) ∧ (ns.map (·.length)).sum ≤ w.length
  | 0, _, _, _, _, h => by cases h
  | f + 1, ts, w, r, ns, h => by
    unfold pats at h
    split at h
    · cases h
    · rename_i f' ts' e; injection e with e; subst e
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨n, r1, h1, l, w', r2, h2, rfl, rfl, rfl⟩ := h
      have nl := name_len h1
      obtain ⟨g1, g2, g3⟩ := pats_len f h2
      refine ⟨by simp only [List.length_append, List.length_nil, List.length_cons]; omega, fun x hx => ?_, by simp only [List.map_cons, List.sum_cons, List.length_append]; omega⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact nl.2
      · exact g2 x hx
    · injection h with h; injection h with h1 h; injection h with h2 h3; subst h1 h2 h3; exact ⟨by simp; omega, by simp, by simp⟩
    · cases h
theorem zip_len : ∀ (ns : List W) (cs : List Nat), (∀ n ∈ ns, 1 ≤ n.length) → nsum (ns.zip cs) ≤ (ns.map (·.length)).sum ∧ okB (ns.zip cs)
  | [], _, _ => by simp [nsum, okB]
  | _ :: _, [], _ => by simp [nsum, okB]
  | n :: ns, c :: cs, h => by
    have ih := zip_len ns cs fun n hn => h n (by simp [hn])
    refine ⟨by have := ih.1; simp only [List.zip_cons_cons, nsum, List.map_cons, List.sum_cons] at this ⊢; omega, fun b hb => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact h n (by simp)
    · exact ih.2 b hb
theorem pre_len : ∀ (f : Nat) {ts w r : W} {ns : List W}, pre f ts = (ns, w, r) → r.length ≤ ts.length ∧ w.length + r.length ≤ ts.length ∧ (∀ n ∈ ns, 1 ≤ n.length) ∧ (ns.map (·.length)).sum + r.length ≤ ts.length
  | 0, ts, w, r, ns, h => by simp only [pre] at h; cases h; simp
  | f + 1, ts, w, r, ns, h => by
    simp only [pre] at h
    split at h
    · rename_i n r1 hn
      have nl := name_len hn
      simp only [List.length_cons] at nl
      cases hp : pre f r1 with
      | mk ns1 q =>
      obtain ⟨w1, r2⟩ := q
      obtain ⟨g1, g2, g3, g4⟩ := pre_len f hp
      rw [hp] at h; cases h; dsimp only
      refine ⟨by omega, by simp; omega, fun x hx => ?_, by simp; omega⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact g3 x hx
    · cases h; simp
theorem clause_len (Q : Small ss) {step : Bool} {cs : List Nat} {res : Nat} {ts w r : W} (h : clause ss ds step cs res ts = some (w, r)) :
    r.length ≤ ts.length ∧ w.length ≤ 34359738368 * (ts.length - r.length) := by
  unfold clause at h
  split at h
  · rename_i r0
    cases hp : pre (r0.length + 1) r0 with
    | mk n0 q =>
    obtain ⟨w0, rr⟩ := q
    rw [hp] at h
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨a, r1, h1, wa, nb, r2, h2, ns, w', r3, h3, h⟩ := h
    obtain ⟨y1, y2, y3, y4⟩ := pre_len _ hp
    have ta := splitTok_app h1; have la := splitTok_len h1
    have tl : rr.length = a.length + r1.length := by rw [ta, List.length_append]
    have X : r2.length ≤ r1.length ∧ wa.length ≤ a.length + 10 ∧ nsum nb ≤ a.length ∧ okB nb := by
      split at h2
      · split at h2
        · injection h2 with h2; injection h2 with g1 h2; injection h2 with g2 g3; subst g1 g2 g3
          exact ⟨by simp, by simp; omega, by simp [nsum], fun b hb => by simp at hb; subst hb; exact la⟩
        · cases h2
      · split at h2
        · injection h2 with h2; injection h2 with g1 h2; injection h2 with g2 g3; subst g1 g2 g3
          exact ⟨Nat.le_refl _, by omega, by simp [nsum], by simp [okB]⟩
        · cases h2
    obtain ⟨x1, x2, x3, x4⟩ := X
    obtain ⟨p1, p2, p3⟩ := pats_len _ h3
    obtain ⟨z1, z2⟩ := zip_len (n0 ++ ns) (cs.eraseIdx n0.length) (fun x hx => (List.mem_append.1 hx).elim (y3 x) (p2 x))
    rw [List.map_append, List.sum_append] at z1
    split at h
    · cases h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨o, r4, h4, rfl, rfl⟩ := h
      obtain ⟨b1, b2⟩ := body_len Q (fun b hb => by simp only [List.mem_append] at hb; rcases hb with hb | hb; exact z2 b hb; exact x4 b hb) h4
      rw [nsum_app] at b2
      simp only [List.length_cons]
      exact ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega⟩
  · cases h
theorem headDef_len (Q : Small ss) {ts w r : W} {bs : List (W × Nat)} {c : Nat} (h : headDef ss ds ts = some (bs, c, w, r)) : r.length ≤ ts.length ∧ w.length ≤ 34359738368 * (ts.length - r.length) := by
  simp only [headDef, Option.bind_eq_some_iff, Prod.exists] at h
  obtain ⟨bs', w1, r1, h1, h⟩ := h
  obtain ⟨g1, g2, g3⟩ := binders_len Q _ h1
  split at h
  · rename_i r2
    simp only [Option.bind_eq_some_iff, Prod.exists] at h
    obtain ⟨c', w2, r3, h2, h⟩ := h
    have tl := ty_len Q h2
    split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨o, r5, h3, rfl, rfl, rfl, rfl⟩ := h
      have bl := body_len Q g2 h3
      simp only [List.length_cons] at tl g1 g3
      exact ⟨by omega, by simp only [List.length_append, List.length_singleton]; omega⟩
    · cases h
  · cases h
theorem headFuel_len (Q : Small ss) {n ts w r : W} {ps : List Nat} {c : Nat} (h : headFuel ss ds n ts = some (ps, c, w, r)) : r.length ≤ ts.length ∧ w.length ≤ 34359738368 * (ts.length - r.length) := by
  simp only [headFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨cs, w1, r2, h1, z, r3, h2, s, r4, h3, rfl, rfl, rfl, rfl⟩ := h
  have a1 := arrows_len Q _ h1; have a2 := clause_len Q h2; have a3 := clause_len Q h3
  exact ⟨by omega, by simp only [List.length_append]; omega⟩
theorem tdef_len (Q : Small ss) (c : Nat) (r : W) : (tdef ss c r).length ≤ 67108864 := by
  have a := tid_len Q c; have b := Q.ty c
  unfold tdef; split
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp
theorem defT_len {s : S} (Q : Small (ss ++ [s])) (Q' : Small (addT ss s)) (r : W) : (defT ss s r).length ≤ 134217728 := by
  have a := tdef_len Q (ss.length + 5) r; have b := tdef_len Q' (ss.length + 5 + 1) r
  unfold defT; simp only [List.length_append]; split <;> split <;> simp <;> omega
end TypSound
