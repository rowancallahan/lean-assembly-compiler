/- Nano/Parser/NumSound: the code of the number rule is sound: `C.k10` (Nano/Parser/NumC.lean) accepts a body only if `NumSpec.ty` does.
One invariant: running the machine on a node is computing `ty` and handing the type to the top task (`ty_ok`). -/
import Nano.Parser.NumOpen
set_option linter.unusedSectionVars false
namespace NumP
open C ParSpec OwnP NumSpec
open Templates (NB NBL)

/-- a type as a word -/
def cd : T → UInt64 | .num => 0 | .ar => 1 | .u => 3 | .um => 4

theorem cd_lt (t : T) : ¬ 4 < cd t := by cases t <;> decide

abbrev St := Buf × (UInt64 × (UInt64 × (UInt64 × (UInt64 × UInt64))))
abbrev Rs := UInt64 × (UInt64 × Buf)
/-- the machine from a state -/
def go (n : Nat) (x : Buf) (s : St) : Rs :=
  k10 n x s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

theorem go_zero (x : Buf) (s : St) : (go 0 x s).1 = 0 := rfl

theorem go_succ (n : Nat) (x : Buf) (t : Buf) (tt : UInt64) (c m v w : UInt64) :
    go (n + 1) x (t, (tt, (c, (m, (v, w))))) =
    if bsize t < 1099511627776 then
      (if m == 1 then
        (if 4 < v then (0, (c, t))
         else if tt == 0 then (1, (c, t))
         else go n x (k9 t (tt - 1) (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) c v w))
       else go n x (k8 x t tt c v w))
    else (0, (c, t)) := rfl

/-- an accepted run does not start with a rejected type -/
theorem go_5 {n : Nat} {x t : Buf} {tt c w : UInt64} : (go n x (t, (tt, (c, (1, (5, w)))))).1 ≠ 1 := by
  cases n with
  | zero => rw [go_zero]; decide
  | succ n =>
    rw [go_succ]
    have h0 : ¬ (0 : UInt64) = 1 := by decide
    split
    · rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), ite_eq_left (show (4 : UInt64) < 5 by decide)]; exact h0
    · exact h0

/-- one step at a node -/
theorem go_visit {n : Nat} {x t : Buf} {tt c v w : UInt64} (h : (go n x (t, (tt, (c, (0, (v, w)))))).1 = 1)
    (ht : t.length < 2 ^ 62) :
    ∃ m, n = m + 1 ∧ t.length < 2 ^ 40 ∧
      go n x (t, (tt, (c, (0, (v, w))))) = go m x (k8 x t tt c v w) := by
  cases n with
  | zero => rw [go_zero] at h; exact absurd h (by decide)
  | succ n =>
    refine ⟨n, rfl, ?_⟩
    rw [go_succ] at h ⊢
    by_cases h1 : bsize t < 1099511627776
    case neg => rw [ite_eq_right h1] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h1]
    rw [bsize_u, show (1099511627776 : UInt64) = u (2 ^ 40) from rfl, u_lt' (by omega) (by omega)] at h1
    rw [ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)]
    exact ⟨h1, rfl⟩

/-- one step with a type for the top task -/
theorem go_ret {n : Nat} {x t : Buf} {c w k a e : UInt64} {v : T} {ts : List T3}
    (h : (go n x (t, (u (ts ++ [(k, a, e)]).length, (c, (1, (cd v, w)))))).1 = 1)
    (hts : encT (ts ++ [(k, a, e)]) <+: t) (ht : t.length < 2 ^ 62) :
    ∃ m, n = m + 1 ∧ t.length < 2 ^ 40 ∧
      go n x (t, (u (ts ++ [(k, a, e)]).length, (c, (1, (cd v, w))))) = go m x (k9 t (u ts.length) k a e c (cd v) w) := by
  have hl := hts.length_le
  simp only [encT_len, List.length_append, List.length_singleton] at hl
  cases n with
  | zero => rw [go_zero] at h; exact absurd h (by decide)
  | succ n =>
    refine ⟨n, rfl, ?_⟩
    rw [go_succ] at h ⊢
    by_cases h1 : bsize t < 1099511627776
    case neg => rw [ite_eq_right h1] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h1]
    rw [bsize_u, show (1099511627776 : UInt64) = u (2 ^ 40) from rfl, u_lt' (by omega) (by omega)] at h1
    refine ⟨h1, ?_⟩
    obtain ⟨r1, r2, r3⟩ := top_rd hts ht
    have e0 : (u (ts ++ [(k, a, e)]).length == 0) = false := by
      rw [u0, u_beq (by simp; omega) (by omega)]; simp
    have e1 : u (ts ++ [(k, a, e)]).length - 1 = u ts.length := by
      rw [u1, u_sub (by simp) (by simp; omega)]; simp
    rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), ite_eq_right (cd_lt v), ite_eq_right (kne e0), e1]
    simp only [List.length_append, List.length_singleton] at r1 r2 r3 ⊢
    rw [r1, r2, r3]

/-! ## the small functions -/
theorem k2_ok (x t : T) : k2 (cd x) (cd t) = cd (fit x t) := by cases x <;> cases t <;> rfl
theorem k3_ok (e : Bool) (p q : T) : k3 (if e then 1 else 0) (cd p) (cd q) = match join e p q with | some r => cd r | none => 5 := by
  cases e <;> cases p <;> cases q <;> rfl

/-! ## the invariant -/
/-- the task stack `ts` as the machine holds it -/
structure Inv (ts : List T3) (t : Buf) : Prop where
  ts : encT ts <+: t
  tl : t.length < 2 ^ 62

theorem Inv.push {ts t} (h : Inv ts t) (ht : t.length < 2 ^ 60) (k a e : UInt64) :
    Inv (ts ++ [(k, a, e)]) (u27 t (u ts.length) k a e) ∧ (u27 t (u ts.length) k a e).length ≤ t.length + 3 := by
  have hl := h.ts.length_le
  rw [encT_len] at hl
  obtain ⟨h1, h2⟩ := u27_ok h.ts (by omega) (by omega) k a e
  exact ⟨⟨h1, by omega⟩, by omega⟩

theorem Inv.pop {ts r t} (h : Inv (ts ++ [r]) t) : Inv ts t :=
  ⟨List.IsPrefix.trans (by simp [encT]) h.ts, h.tl⟩

theorem len1 (ts : List T3) (r : T3) : u ts.length + 1 = u (ts ++ [r]).length := by rw [u1, u_add]; simp

/-- where the last event stands after nodes from `i` to `j` (`e`: they hold one; `w`: before them) -/
def W (e : Bool) (i j w w' : Nat) : Prop := (e = true ∧ i ≤ w' ∧ w' < j) ∨ (e = false ∧ w' = w)

theorem W.nil (i w : Nat) : W false i i w w := Or.inr ⟨rfl, rfl⟩
theorem W.app {e f : Bool} {i i' j j' k w w1 w2 : Nat} (h1 : W e i' j w w1) (h2 : W f j' k w1 w2) (a : i ≤ i') (b : i ≤ j') (c : j ≤ k) :
    W (e || f) i k w w2 := by
  rcases h1 with ⟨rfl, h, h'⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, g, g'⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · exact Or.inl ⟨rfl, by omega, by omega⟩
  · exact Or.inr ⟨rfl, rfl⟩
/-- the node itself is an event -/
theorem W.top {e : Bool} {i i' j w1 : Nat} (h : W e i' j i w1) (a : i ≤ i') (b : i < j) (w : Nat) : W true i j w w1 := by
  rcases h with ⟨_, h, h'⟩ | ⟨_, rfl⟩ <;> exact Or.inl ⟨rfl, by omega, by omega⟩
/-- the machine's test for an event -/
theorem W.test {e : Bool} {i j w w' : Nat} (h : W e i j w w') (hw : w < i) (hj : j < 2 ^ 62) (hi : i ≤ j) :
    (if u i < u w' + 1 then (1 : UInt64) else 0) = if e then 1 else 0 := by
  have e1 : ∀ q, u q + 1 = u (q + 1) := fun q => by rw [u1, u_add]
  rw [e1]
  rcases h with ⟨rfl, h, h'⟩ | ⟨rfl, rfl⟩
  · rw [ite_eq_left ((u_lt (by omega) (by omega)).2 (by omega))]; rfl
  · rw [ite_eq_right (fun h => by have := (u_lt (by omega) (by omega)).1 h; omega)]; rfl

/-- the states of the proof: the node at `c` is next, asked for `X`; or the last node had the type `r` -/
abbrev vs (ts : List T3) (t : Buf) (c w : Nat) (X : T) : St := (t, (u ts.length, (u c, (0, (cd X, u w)))))
abbrev rs (ts : List T3) (t : Buf) (c w : Nat) (r : T) : St := (t, (u ts.length, (u c, (1, (cd r, u w)))))

/-- what an accepted run over nodes from `i` to `j` has done: the type `r` for the task stack `ts` -/
def Post (n : Nat) (x : Buf) (ts : List T3) (s : St) (e : Bool) (i j w : Nat) (r : T) : Prop :=
  ∃ m t' w', Inv ts t' ∧ W e i j w w' ∧ go n x s = go m x (rs ts t' j w' r)

/-- the run goes on with the type `o`, or is rejected -/
theorem go_opt {n : Nat} {x t : Buf} {tt c w : UInt64} {o : Option T}
    (h : (go n x (t, (tt, (c, (1, (match o with | some r => cd r | none => 5, w)))))).1 = 1) : ∃ r, o = some r := by
  cases o with
  | none => exact absurd h go_5
  | some r => exact ⟨r, rfl⟩

section steps
variable {n : Nat} {x t : Buf} {ts : List T3} {c w : Nat}

/-- the top task `FIT a` -/
theorem fit_step {a r : T} (I : Inv (ts ++ [(0, cd a, 0)]) t)
    (h : (go n x (rs (ts ++ [(0, cd a, 0)]) t c w r)).1 = 1) :
    ∃ m, Inv ts t ∧
      go n x (rs (ts ++ [(0, cd a, 0)]) t c w r) = go m x (rs ts t c w (fit a r)) := by
  obtain ⟨m, rfl, _, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 0 (cd a) 0 (u c) (cd r) (u w) =
      (t, (u ts.length, (u c, (1, (cd (fit a r), u w))))) := by
    rw [← k2_ok]; rfl
  exact ⟨m, I.pop, by rw [e9]⟩

/-- the top task `OP1 a`: the right operand is next -/
theorem op1_step {a : UInt64} {r : T} (I : Inv (ts ++ [(1, a, 0)]) t)
    (h : (go n x (rs (ts ++ [(1, a, 0)]) t c w r)).1 = 1) :
    ∃ m t', Inv (ts ++ [(a, cd r, u c)]) t' ∧
      go n x (rs (ts ++ [(1, a, 0)]) t c w r) =
      go m x (vs (ts ++ [(a, cd r, u c)]) t' c w .num) := by
  obtain ⟨m, rfl, ht, e⟩ := go_ret h I.ts I.tl
  refine ⟨m, _, (I.pop.push (by omega) a (cd r) (u c)).1, ?_⟩
  rw [e, vs, ← len1]; rfl

/-- the tasks after the right operand: operator, comparison, shift -/
theorem op2_step {i : Nat} {f : Bool} {p q : T} (I : Inv (ts ++ [(2, cd p, u i)]) t)
    (hw : (if u i < u w + 1 then (1 : UInt64) else 0) = if f then 1 else 0)
    (h : (go n x (rs (ts ++ [(2, cd p, u i)]) t c w q)).1 = 1) :
    ∃ m r, (join f p q).map opT = some r ∧ Inv ts t ∧
      go n x (rs (ts ++ [(2, cd p, u i)]) t c w q) = go m x (rs ts t c w r) := by
  obtain ⟨m, rfl, _, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 2 (cd p) (u i) (u c) (cd q) (u w) =
      (t, (u ts.length, (u c, (1, (match (join f p q).map opT with | some r => cd r | none => 5, u w))))) := by
    show k5 _ _ _ (let j := k3 (if u i < u w + 1 then 1 else 0) (cd p) (cd q); if j == 0 then 1 else j) _ = _
    rw [hw, k3_ok]; cases f <;> cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  exact ⟨m, r', rfl, I.pop, rfl⟩

theorem cmp_step {i : Nat} {f : Bool} {p q : T} (I : Inv (ts ++ [(3, cd p, u i)]) t)
    (hw : (if u i < u w + 1 then (1 : UInt64) else 0) = if f then 1 else 0)
    (h : (go n x (rs (ts ++ [(3, cd p, u i)]) t c w q)).1 = 1) :
    ∃ m r, join f p q ∉ [none, some .ar] ∧ Inv ts t ∧
      go n x (rs (ts ++ [(3, cd p, u i)]) t c w q) = go m x (rs ts t c w r) := by
  obtain ⟨m, rfl, _, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 3 (cd p) (u i) (u c) (cd q) (u w) =
      (t, (u ts.length, (u c, (1, (match (if join f p q = some .ar then none else join f p q) with | some r => cd r | none => 5, u w))))) := by
    show k5 _ _ _ (if k3 (if u i < u w + 1 then 1 else 0) (cd p) (cd q) == 1 then 5 else k3 (if u i < u w + 1 then 1 else 0) (cd p) (cd q)) _ = _
    rw [hw, k3_ok]; cases f <;> cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  refine ⟨m, r', ?_, I.pop, rfl⟩
  cases hj : join f p q with
  | none => rw [hj] at hr; simp at hr
  | some z => cases z <;> first | decide | (rw [hj] at hr; simp at hr)

theorem sh_step {i : Nat} {p q : T} (I : Inv (ts ++ [(4, cd p, u i)]) t)
    (h : (go n x (rs (ts ++ [(4, cd p, u i)]) t c w q)).1 = 1) :
    ∃ m, (p = .u ∨ p = .um) ∧ Inv ts t ∧
      go n x (rs (ts ++ [(4, cd p, u i)]) t c w q) = go m x (rs ts t c w .u) := by
  obtain ⟨m, rfl, _, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 4 (cd p) (u i) (u c) (cd q) (u w) =
      (t, (u ts.length, (u c, (1, (match (if p = .u ∨ p = .um then some T.u else none) with | some r => cd r | none => 5, u w))))) := by
    show k5 _ _ _ (if cd p < 3 then 5 else 3) _ = _
    cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  by_cases hp : p = .u ∨ p = .um
  · exact ⟨m, hp, I.pop, by rw [ite_eq_left hp]⟩
  · rw [ite_eq_right hp] at hr; exact absurd hr (by simp)

/-- after the comparison the then-branch is next -/
theorem if1_step {X r : T} (I : Inv (ts ++ [(6, cd X, 0)]) t)
    (h : (go n x (rs (ts ++ [(6, cd X, 0)]) t c w r)).1 = 1) :
    ∃ m t', Inv (ts ++ [(7, cd X, 0)]) t' ∧
      go n x (rs (ts ++ [(6, cd X, 0)]) t c w r) =
      go m x (vs (ts ++ [(7, cd X, 0)]) t' c w X) := by
  obtain ⟨m, rfl, ht, e⟩ := go_ret h I.ts I.tl
  refine ⟨m, _, (I.pop.push (by omega) 7 (cd X) 0).1, ?_⟩
  rw [e, vs, ← len1]; rfl

/-- after the then-branch the else-branch is next: with its type to be compared, or both asked for the same type -/
theorem if2_step {X r : T} (I : Inv (ts ++ [(7, cd X, 0)]) t)
    (h : (go n x (rs (ts ++ [(7, cd X, 0)]) t c w r)).1 = 1) :
    ∃ m t', Inv (if X = .num then ts ++ [(8, cd r, u c)] else ts) t' ∧
      go n x (rs (ts ++ [(7, cd X, 0)]) t c w r) =
      go m x (vs (if X = .num then ts ++ [(8, cd r, u c)] else ts) t' c w X) := by
  obtain ⟨m, rfl, ht, e⟩ := go_ret h I.ts I.tl
  by_cases hX : X = .num
  · subst hX
    refine ⟨m, _, (I.pop.push (by omega) 8 (cd r) (u c)).1, ?_⟩
    rw [e, ite_eq_left rfl, vs, ← len1]; rfl
  · refine ⟨m, t, by rw [ite_eq_right hX]; exact I.pop, ?_⟩
    rw [e, ite_eq_right hX]; cases X <;> first | rfl | exact absurd rfl hX

theorem if3_step {i : Nat} {f : Bool} {p q : T} (I : Inv (ts ++ [(8, cd p, u i)]) t)
    (hw : (if u i < u w + 1 then (1 : UInt64) else 0) = if f then 1 else 0)
    (h : (go n x (rs (ts ++ [(8, cd p, u i)]) t c w q)).1 = 1) :
    ∃ m r, branch f p q = some r ∧ Inv ts t ∧
      go n x (rs (ts ++ [(8, cd p, u i)]) t c w q) = go m x (rs ts t c w r) := by
  obtain ⟨m, rfl, _, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 8 (cd p) (u i) (u c) (cd q) (u w) =
      (t, (u ts.length, (u c, (1, (match branch f p q with | some r => cd r | none => 5, u w))))) := by
    show k5 _ _ _ (let j := k3 (if cd p < 2 then (if u i < u w + 1 then 1 else 0) else 0) (cd p) (cd q); if j == 4 then 3 else j) _ = _
    rw [hw]; cases f <;> cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  exact ⟨m, r', rfl, I.pop, rfl⟩

/-- after a `let`'s value its body is next -/
theorem let_step {X p : T} (I : Inv (ts ++ [(9, cd X, 0)]) t)
    (h : (go n x (rs (ts ++ [(9, cd X, 0)]) t c w p)).1 = 1) :
    ∃ m, p ≠ .ar ∧ Inv ts t ∧ go n x (rs (ts ++ [(9, cd X, 0)]) t c w p) = go m x (vs ts t c w X) := by
  obtain ⟨m, rfl, _, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  cases p with
  | ar => exact absurd h go_5
  | _ => exact ⟨m, by decide, I.pop, rfl⟩

/-- after a field or argument: the next one, or the end -/
theorem seq_step {k : Nat} (hk : k < 2 ^ 62) {X r : T} (I : Inv (ts ++ [(10, u k, cd X)]) t)
    (h : (go n x (rs (ts ++ [(10, u k, cd X)]) t c w r)).1 = 1) :
    (r = .u ∨ r = .um) ∧ ∃ m t', match k with
      | 0 => Inv ts t' ∧ go n x (rs (ts ++ [(10, u k, cd X)]) t c w r) = go m x (rs ts t' c w .u)
      | k' + 1 => Inv (ts ++ [(10, u k', cd X)]) t' ∧ go n x (rs (ts ++ [(10, u k, cd X)]) t c w r) =
          go m x (vs (ts ++ [(10, u k', cd X)]) t' c w X) := by
  obtain ⟨m, rfl, ht, e⟩ := go_ret h I.ts I.tl
  rw [e] at h ⊢
  have hr : r = .u ∨ r = .um := by
    cases r with
    | u => exact Or.inl rfl
    | um => exact Or.inr rfl
    | _ => exact absurd h go_5
  have e9 : k9 t (u ts.length) 10 (u k) (cd X) (u c) (cd r) (u w) =
      if u k == 0 then k5 t (u ts.length) (u c) 3 (u w)
      else k4 t (u ts.length) 10 (u k - 1) (cd X) (u c) (cd X) (u w) := by
    rcases hr with rfl | rfl <;> rfl
  refine ⟨hr, m, ?_⟩
  rw [e9]
  cases k with
  | zero => exact ⟨t, I.pop, by rw [ite_eq_left (show (u 0 == 0) = true from rfl)]; rfl⟩
  | succ k =>
    refine ⟨_, (I.pop.push (by omega) 10 (u k) (cd X)).1, ?_⟩
    have e0 : (u (k + 1) == 0) = false := by rw [u0, u_beq (by omega) (by omega)]; simp
    rw [ite_eq_right (kne e0), show u (k + 1) - 1 = u k by rw [u1, u_sub (by omega) (by omega)]; rfl, vs, ← len1]; rfl
end steps

/-! ## the walk -/
section walk
variable {x : Buf} {np : Nat}

theorem Inv.push4 {t ts} (I : Inv ts t) (ht : t.length < 2 ^ 60) (k a e : UInt64) (c w : Nat) (X : T) :
    ∃ t', Inv (ts ++ [(k, a, e)]) t' ∧
      C.k4 t (u ts.length) k a e (u c) (cd X) (u w) = vs (ts ++ [(k, a, e)]) t' c w X := by
  refine ⟨_, (I.push ht k a e).1, ?_⟩
  rw [vs, ← len1]; rfl

/-- one step at the node `e` -/
theorem node_step {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X : T} (I : Inv ts t)
    (h : (go n x (vs ts t i w X)).1 = 1) :
    ∃ m, t.length < 2 ^ 40 ∧ 3 * ts.length ≤ t.length ∧
      go n x (vs ts t i w X) = go m x (k8 x t (u ts.length) (u i) (cd X) (u w)) := by
  obtain ⟨m, rfl, ht, e⟩ := go_visit h I.tl
  have := I.ts.length_le
  rw [encT_len] at this
  exact ⟨m, ht, this, e⟩

theorem ge_of {n m x} {s s' : St} (h : (go n x s).1 = 1) (e : go n x s = go m x s') : (go m x s').1 = 1 := e ▸ h

/-- fields or arguments: the task `SEQ` is on the stack -/
theorem k6_ok {t : Buf} {ts : List T3} {c w k : Nat} {Y : T} (I : Inv ts t) (ht : t.length < 2 ^ 40) :
    ∃ t', Inv (ts ++ [(10, u k, cd Y)]) t' ∧ k6 t (u ts.length) (u c) (u w) (u k) (cd Y) = rs (ts ++ [(10, u k, cd Y)]) t' c w .u := by
  refine ⟨_, (I.push (by omega) 10 (u k) (cd Y)).1, ?_⟩
  rw [rs, ← len1]; rfl

/-- the statement of `ty_ok` for one node -/
abbrev TyOk (x : Buf) (np : Nat) (e : Nd) : Prop := ∀ {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X : T} {r : Buf}, Inv ts t →
  x.drop i = e.ser ++ r → NB np e → w < i → (go n x (vs ts t i w X)).1 = 1 →
  ∃ T, ty X e = some T ∧ Post n x ts (vs ts t i w X) (ev e) i (i + e.ser.length) w T

/-- two operands that are no shift's: from the push of their task on -/
theorem two_ok {a b : Nd} (A : TyOk x np a) (B : TyOk x np b) {m : Nat} {t : Buf} {ts : List T3} {i j w : Nat} {X : T} {r : Buf} (I : Inv ts t)
    (ht : t.length < 2 ^ 40) (hxl : x.length < 2 ^ 23) (hxa : x.drop j = a.ser ++ (b.ser ++ r)) (hij : i ≤ j) (hna : NB np a) (hnb : NB np b) (hw : w < j)
    (h1 : (go m x (k4 (u27 t (u ts.length) 0 (cd X) 0) (u ts.length + 1) 1 2 0 (u j) (cd .num) (u w))).1 = 1) :
    ∃ p q r4, ty .num a = some p ∧ ty .num b = some q ∧ (NumSpec.join (ev b) p q).map opT = some r4 ∧
      Post m x ts (k4 (u27 t (u ts.length) 0 (cd X) 0) (u ts.length + 1) 1 2 0 (u j) (cd .num) (u w)) (ev a || ev b) i (j + a.ser.length + b.ser.length) w (fit X r4) := by
  have hxb := drop_shift hxa
  have la := ser_pos a; have lb := ser_pos b
  have hcl := drop_len hxb lb
  obtain ⟨I1, l1⟩ := I.push (by omega) 0 (cd X) 0
  obtain ⟨t0, I2, e4⟩ := I1.push4 (by omega) 1 2 0 j w .num
  have e0 : u ts.length + 1 = u (ts ++ [((0 : UInt64), cd X, (0 : UInt64))]).length := len1 ..
  rw [e0, e4] at h1 ⊢
  obtain ⟨p, hp, m1, t1, w1, J1, W1, f1⟩ := A I2 hxa hna hw h1
  have h2 := ge_of h1 f1
  obtain ⟨m2, t2, J2, f2⟩ := op1_step J1 h2
  have h3 := ge_of h2 f2
  have hw1 : w1 < j + a.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  obtain ⟨q, hq, m3, t3, w2, J3, W2, f3⟩ := B J2 hxb hnb hw1 h3
  have h4 := ge_of h3 f3
  obtain ⟨m4, r4, hr4, J4, f4⟩ := op2_step J3 (W2.test hw1 (by omega) (by omega)) h4
  have h5 := ge_of h4 f4
  obtain ⟨m5, J5, f5⟩ := fit_step J4 h5
  exact ⟨p, q, r4, hp, hq, hr4, m5, t3, w2, J5, W1.app W2 (i := i) hij (by omega) (by omega), by rw [f1, f2, f3, f4, f5]⟩

theorem u36_tag {i : UInt64} (h : (bget x i == 6) = false) : u36 x i = 0 := by unfold u36; rw [h]; rfl

variable (hx0 : x.length < 2 ^ 23)
include hx0

/-- the statement of `tys_ok` for one list -/
abbrev TysOk (x : Buf) (np : Nat) (cs : List Nd) : Prop := ∀ {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X r0 : T} {r : Buf},
  Inv (ts ++ [(10, u cs.length, cd X)]) t → x.drop i = serL cs ++ r → NBL np cs → w < i →
  (go n x (rs (ts ++ [(10, u cs.length, cd X)]) t i w r0)).1 = 1 →
  (r0 = .u ∨ r0 = .um) ∧ tys X cs = true ∧ Post n x ts (rs (ts ++ [(10, u cs.length, cd X)]) t i w r0) (evs cs) i (i + (serL cs).length) w .u

/-- a tuple -/
theorem pair_ok {cs : List Nd} (H : TysOk x np cs) {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X : T} {r : Buf} (I : Inv ts t)
    (hx : x.drop i = (Nd.pair cs).ser ++ r) (hnb : NB np (.pair cs)) (hw : w < i) (h : (go n x (vs ts t i w X)).1 = 1)
    (hg : u36 x (u i) = 0)
    (hty : tys (one X cs) cs = true → ty X (.pair cs) = some .u) :
    ∃ T, ty X (.pair cs) = some T ∧ Post n x ts (vs ts t i w X) (ev (.pair cs)) i (i + (Nd.pair cs).ser.length) w T := by
  obtain ⟨m, ht, hts, e⟩ := node_step I h
  have h1 := ge_of h e
  have hcl := drop_len hx (ser_pos _)
  have r1 : bget x (u i + 1) = u cs.length := by
    have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
  have hln : (Nd.pair cs).ser.length = 2 + (serL cs).length := by simp [Nd.ser]; omega
  have hxa : x.drop (i + 2) = serL cs ++ r := drop_shift (l1 := [6, u cs.length]) (by rw [hx]; simp [Nd.ser, toU])
  have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) =
      k6 t (u ts.length) (u (i + 2)) (u w) (u cs.length) (cd (one X cs)) := by
    have h1c : (u cs.length = 1) ↔ cs.length = 1 := by
      have := len_le_serL cs
      constructor
      · intro e; have := congrArg UInt64.toNat e; simp [u] at this; omega
      · intro e; rw [e]; rfl
    have ec : (if u cs.length == 1 then (if bget x (u i + 2) == 1 then (3 : UInt64) else 0) else cd X) = cd (one X cs) := by
      match cs, hxa, h1c with
      | [], _, h1c => rw [ite_eq_right (by simpa using fun e => absurd (h1c.1 e) (by simp))]; rfl
      | [c], hxa, _ =>
        have ht := tag_rd (e := c) (r := r) (by simpa [serL] using hxa) (by simp [serL] at hcl hln; omega)
        rw [u2, u_add, ht]; cases c <;> simp [one, cd, hdr, show u 1 = 1 from rfl]
      | c :: _ :: _, _, h1c => rw [ite_eq_right (by simpa using fun e => absurd (h1c.1 e) (by simp))]; cases c <;> rfl
    have g35 : u35 x (u i) = 0 := by unfold u35; rw [tag_rd hx (by omega)]; rfl
    unfold k8; dsimp only; rw [hg, tag_rd hx (by omega), g35, r1, ec]; simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
  rw [e8] at h1 e
  obtain ⟨t1, J1, e6⟩ := k6_ok I ht
  rw [e6] at h1 e
  obtain ⟨_, hN, m2, t2, w2, J2, W2, f2⟩ := H J1 hxa hnb.2 (by omega) h1
  refine ⟨.u, hty hN, m2, t2, w2, J2, ?_, by rw [hln, ← Nat.add_assoc]; exact e.trans f2⟩
  rw [hln, ← Nat.add_assoc]
  simpa only [ev, Bool.false_or] using (W.nil i w).app W2 (i := i) (Nat.le_refl i) (by omega) (by omega)

/-- a primitive's arguments -/
theorem prim_ok {p : Nat} {as : List Nd} (hp : p < 11) (H : TysOk x np as) {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X : T} {r : Buf} (I : Inv ts t)
    (hx : x.drop i = (Nd.prim p as).ser ++ r) (hnb : NB np (.prim p as)) (hw : w < i) (h : (go n x (vs ts t i w X)).1 = 1)
    (hty : tys .u as = true → ty X (.prim p as) = some .u) :
    ∃ T, ty X (.prim p as) = some T ∧ Post n x ts (vs ts t i w X) (ev (.prim p as)) i (i + (Nd.prim p as).ser.length) w T := by
  obtain ⟨m, ht, hts, e⟩ := node_step I h
  have h1 := ge_of h e
  have hcl := drop_len hx (ser_pos _)
  have r1 : bget x (u i + 1) = u p := by
    have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
  have hln : (Nd.prim p as).ser.length = 2 + (serL as).length := by simp [Nd.ser]; omega
  have hxa : x.drop (i + 2) = serL as ++ r := drop_shift (l1 := [9, u p]) (by rw [hx]; simp [Nd.ser, toU])
  have hnb0 := hnb
  obtain ⟨hp32, har, hnl⟩ := hnb
  have hg : g33 (u p) = u as.length := by
    rw [har]; exact (UInt64.ofNat_toNat (x := g33 p.toUInt64)).symm
  have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) = k6 t (u ts.length) (u (i + 2)) (u w) (u as.length) (cd .u) := by
    have g35 : u35 x (u i) = 0 := by rw [u35_ok hx (by omega) hnb0]; simp only [decide_eq_true_eq]; exact ite_eq_right (by omega)
    have g36 : u36 x (u i) = 0 := u36_tag (by rw [tag_rd hx (by omega)]; rfl)
    unfold k8; rw [tag_rd hx (by omega), g35, g36, r1, hg]; simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
  rw [e8] at h1 e
  obtain ⟨t1, J1, e6⟩ := k6_ok (Y := .u) I ht
  rw [e6] at h1 e
  obtain ⟨_, hN, m2, t2, w2, J2, W2, f2⟩ := H J1 hxa hnl (by omega) h1
  refine ⟨.u, hty hN, m2, t2, w2, J2, ?_, by rw [hln, ← Nat.add_assoc]; exact e.trans f2⟩
  rw [hln, ← Nat.add_assoc]
  simpa only [ev, Bool.false_or] using (W.nil i w).app W2 (i := i) (Nat.le_refl i) (by omega) (by omega)

/-- a pair with one field that is no operator -/
theorem u36_other {c : Nd} {i : Nat} {r : Buf} (hx : x.drop i = (Nd.pair [c]).ser ++ r) (hc : ((hdr c).getD 0 0 == 3) = false) : u36 x (u i) = 0 := by
  have hcl := drop_len hx (ser_pos _)
  have hln : (Nd.pair [c]).ser.length = 2 + c.ser.length := by simp [Nd.ser, serL]; omega
  have hx2 : x.drop (i + 2) = c.ser ++ r := drop_shift (l1 := [6, 1]) (by rw [hx]; simp [Nd.ser, serL, toU]; rfl)
  have r2 : bget x (u i + 2) = (hdr c).getD 0 0 := by rw [u2, u_add]; exact tag_rd hx2 (by omega)
  unfold u36; rw [r2, hc]; simp

/-- a pair with one field that is an operator: is it one between Nats? -/
theorem one_bin {op : Nat} {a b : Nd} {i : Nat} {r : Buf} (hx : x.drop i = (Nd.pair [.bin op a b]).ser ++ r) (hnb : NB np (.pair [.bin op a b])) :
    u36 x (u i) = if 8 < op then 1 else 0 := by
  have hcl := drop_len hx (ser_pos _)
  have r1 : bget x (u i + 1) = 1 := tag1_rd hx (by omega) (by simp [hdr])
  have hx2 : x.drop (i + 2) = (Nd.bin op a b).ser ++ r := drop_shift (l1 := [6, 1]) (by rw [hx]; simp [Nd.ser, serL, toU]; rfl)
  have hop := hnb.2.1.1
  have r2 : bget x (u i + 2) = 3 := by rw [u2, u_add]; have := tag_rd hx2 (by omega); simpa [hdr] using this
  have r3 : bget x (u i + 3) = u op := by
    have := tag1_rd hx2 (by omega) (by simp [hdr]); rw [u1, u_add] at this; rw [u3, u_add]; simpa [hdr] using this
  unfold u36; rw [tag_rd hx (by omega), r1, r2, r3, show (8 : UInt64) = u 8 from rfl]
  simp only [u_lt' (show 8 < 2 ^ 64 by omega) (show op < 2 ^ 64 by omega)]; rfl

mutual
/-- **an accepted run over a node computes `ty`** -/
theorem ty_ok : ∀ (e : Nd) {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X : T} {r : Buf}, Inv ts t →
    x.drop i = e.ser ++ r → NB np e → w < i → (go n x (vs ts t i w X)).1 = 1 →
    ∃ T, ty X e = some T ∧ Post n x ts (vs ts t i w X) (ev e) i (i + e.ser.length) w T
  | .const v, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    refine ⟨fit X .num, by simp only [ty], m, t, w, I, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [e, rs, ← k2_ok]; unfold k8; rw [tag_rd hx (by omega)]; simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
  | .loc s w', n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    refine ⟨fit X .u, by simp only [ty], m, t, w, I, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [e, rs, ← k2_ok]; unfold k8; rw [tag_rd hx (by omega)]; simp only [hdr, List.getD_cons_zero, u3, u_add]; rfl
  | .bin op a b, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.bin op a b).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser]; omega
    have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ r) :=
      drop_shift (l1 := [3, u op]) (by rw [hx]; simp [Nd.ser, toU])
    have hxb : x.drop (i + 2 + a.ser.length) = b.ser ++ r := drop_shift hxa
    obtain ⟨hop, hna, hnb'⟩ := hnb
    have la := ser_pos a; have lb := ser_pos b
    let k : UInt64 := if NumSpec.isShift op then 4 else 2
    let w0 : Nat := if NumSpec.isShift op then i else w
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) =
        k4 (u27 t (u ts.length) 0 (cd X) 0) (u (ts ++ [(0, cd X, 0)]).length) 1 k 0 (u (i + 2)) (cd .num) (u w0) := by
      unfold k8
      rw [tag_rd hx (by omega), u34_ok hx (by omega) (np := np) ⟨hop, hna, hnb'⟩, len1]
      simp only [hdr, List.getD_cons_zero, shN, u2, u_add, k, w0]
      cases NumSpec.isShift op <;> rfl
    obtain ⟨I1, l1⟩ := I.push (by omega) 0 (cd X) 0
    obtain ⟨t0, I2, e4⟩ := I1.push4 (by omega) 1 k 0 (i + 2) w0 .num
    rw [e8, e4] at h1 e
    have hw0 : w0 ≤ i ∧ w0 < i + 2 := by simp only [w0]; split <;> omega
    obtain ⟨p, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok a I2 hxa hna hw0.2 h1
    have h2 := ge_of h1 f1
    obtain ⟨m2, t2, J2, f2⟩ := op1_step J1 h2
    have h3 := ge_of h2 f2
    have hw1 : w1 < i + 2 + a.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, hq, m3, t3, w2, J3, W2, f3⟩ := ty_ok b J2 hxb hnb' hw1 h3
    have h4 := ge_of h3 f3
    have hT := W2.test hw1 (by omega) (by omega)
    have hWW := W1.app W2 (i := i) (by omega) (by omega) (by omega)
    have hj : i + 2 + a.ser.length + b.ser.length = i + (Nd.bin op a b).ser.length := by omega
    by_cases hs : NumSpec.isShift op = true
    · have hk : k = 4 := by simp only [k, hs, ite_true]
      have hw0' : w0 = i := by simp only [w0, hs, ite_true]
      simp only [hk] at J3 h4 f3 f2
      obtain ⟨m4, hpq, J4, f4⟩ := sh_step J3 h4
      have h5 := ge_of h4 f4
      obtain ⟨m5, J5, f5⟩ := fit_step J4 h5
      refine ⟨fit X .u, ?_, m5, t3, w2, J5, ?_, ?_⟩
      · simp only [ty, hp, hq, hs, Option.bind_eq_bind, Option.bind_some, ite_true, ite_eq_left hpq]
      · rw [hw0', hj] at hWW
        simpa only [ev, hs, Bool.true_or] using hWW.top (Nat.le_refl i) (by omega) w
      · simp only [hk] at h1 e f1
        rw [e, f1, f2, f3, f4, f5, hj]
    · have hk : k = 2 := by simp only [k, hs]; rfl
      have hw0' : w0 = w := by simp only [w0, hs]; rfl
      simp only [hk] at J3 h4 f3 f2
      obtain ⟨m4, r4, hr4, J4, f4⟩ := op2_step J3 hT h4
      have h5 := ge_of h4 f4
      obtain ⟨m5, J5, f5⟩ := fit_step J4 h5
      refine ⟨fit X r4, ?_, m5, t3, w2, J5, ?_, ?_⟩
      · simp only [ty, hp, hq, hs, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, hr4]
      · rw [hw0', hj] at hWW
        simpa only [ev, hs, Bool.false_or] using hWW
      · simp only [hk] at h1 e f1
        rw [e, f1, f2, f3, f4, f5, hj]
  | .ite cmp a b tt el, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.ite cmp a b tt el).ser.length = 2 + a.ser.length + b.ser.length + tt.ser.length + el.ser.length := by simp [Nd.ser]; omega
    have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ (tt.ser ++ (el.ser ++ r))) :=
      drop_shift (l1 := [4, u cmp]) (by rw [hx]; simp [Nd.ser, toU])
    have hxb := drop_shift hxa
    have hxt := drop_shift hxb
    have hxe := drop_shift hxt
    obtain ⟨_, hna, hnb', hnt, hne⟩ := hnb
    have la := ser_pos a; have lb := ser_pos b; have lt := ser_pos tt; have le := ser_pos el
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) =
        k4 (u27 t (u ts.length) 6 (cd X) 0) (u (ts ++ [(6, cd X, 0)]).length) 1 3 0 (u (i + 2)) (cd .num) (u w) := by
      unfold k8
      rw [tag_rd hx (by omega), len1]
      simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
    obtain ⟨I1, l1⟩ := I.push (by omega) 6 (cd X) 0
    obtain ⟨t0, I2, e4⟩ := I1.push4 (by omega) 1 3 0 (i + 2) w .num
    rw [e8, e4] at h1 e
    obtain ⟨p, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok a I2 hxa hna (by omega) h1
    have h2 := ge_of h1 f1
    obtain ⟨m2, t2, J2, f2⟩ := op1_step J1 h2
    have h3 := ge_of h2 f2
    have hw1 : w1 < i + 2 + a.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, hq, m3, t3, w2, J3, W2, f3⟩ := ty_ok b J2 hxb hnb' hw1 h3
    have h4 := ge_of h3 f3
    obtain ⟨m4, r4, hj, J4, f4⟩ := cmp_step J3 (W2.test hw1 (by omega) (by omega)) h4
    have h5 := ge_of h4 f4
    obtain ⟨m5, t5, J5, f5⟩ := if1_step J4 h5
    have h6 := ge_of h5 f5
    have hw2 : w2 < i + 2 + a.ser.length + b.ser.length := by rcases W2 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨p', hp', m6, t6, w3, J6, W3, f6⟩ := ty_ok tt J5 hxt hnt hw2 h6
    have h7 := ge_of h6 f6
    obtain ⟨m7, t7, J7, f7⟩ := if2_step J6 h7
    have h8 := ge_of h7 f7
    have hw3 : w3 < i + 2 + a.ser.length + b.ser.length + tt.ser.length := by rcases W3 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q', hq', m8, t8, w4, J8, W4, f8⟩ := ty_ok el J7 hxe hne hw3 h8
    have h9 := ge_of h8 f8
    have hje : i + 2 + a.ser.length + b.ser.length + tt.ser.length + el.ser.length = i + (Nd.ite cmp a b tt el).ser.length := by omega
    have hWW := ((W1.app W2 (i := i) (by omega) (by omega) (by omega)).app W3 (i := i) (by omega) (by omega) (by omega)).app W4 (i := i)
      (by omega) (by omega) (by omega)
    have hf := e.trans (f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans f8)))))))
    by_cases hX : X = .num
    · rw [ite_eq_left hX] at J8 h9 hf
      obtain ⟨m9, r', hr, J9, f9⟩ := if3_step J8 (W4.test hw3 (by omega) (by omega)) h9
      refine ⟨r', ?_, m9, t8, w4, J9, by rw [← hje]; exact hWW, by rw [← hje]; exact hf.trans f9⟩
      simp only [ty, hp, hq, hp', hq', Option.bind_eq_bind, Option.bind_some, ite_eq_right hj, ite_eq_left hX, hr]
    · rw [ite_eq_right hX] at J8 h9 hf
      refine ⟨q', ?_, m8, t8, w4, J8, by rw [← hje]; exact hWW, by rw [← hje]; exact hf⟩
      simp only [ty, hp, hq, hp', hq', Option.bind_eq_bind, Option.bind_some, ite_eq_right hj, ite_eq_right hX]
  | .letE s w' v b, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    obtain ⟨hxv, hln⟩ := let_pos hx
    have hxb := drop_shift hxv
    obtain ⟨hs, _, hnv, hnb'⟩ := hnb
    have lv := ser_pos v; have lb := ser_pos b
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) =
        if X = .num then k5 t (u ts.length) (u i) 5 (u w)
        else k4 t (u ts.length) 9 (cd X) 0 (u (i + 3)) (cd .num) (u i) := by
      unfold k8
      rw [tag_rd hx (by omega)]
      simp only [hdr, List.getD_cons_zero, u3, u_add]; cases X <;> rfl
    by_cases hX : X = .num
    · rw [e8, ite_eq_left hX] at h1; exact absurd h1 go_5
    obtain ⟨t0, I2, e4⟩ := I.push4 (by omega) 9 (cd X) 0 (i + 3) i .num
    rw [e8, ite_eq_right hX, e4] at h1 e
    obtain ⟨p, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok v I2 hxv hnv (by omega) h1
    have h2 := ge_of h1 f1
    obtain ⟨m2, hpa, J2, f2⟩ := let_step J1 h2
    have h3 := ge_of h2 f2
    have hw1 : w1 < i + 3 + v.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, hq, m3, t3, w2, J3, W2, f3⟩ := ty_ok b J2 hxb hnb' hw1 h3
    have hj : i + 3 + v.ser.length + b.ser.length = i + (Nd.letE s w' v b).ser.length := by omega
    have hWW := W1.app W2 (i := i) (by omega) (by omega) (by omega)
    refine ⟨q, ?_, m3, t3, w2, J3, ?_, by rw [← hj]; exact e.trans (f1.trans (f2.trans f3))⟩
    · simp only [ty, hp, Option.bind_eq_bind, Option.bind_some, hX, hpa, or_false, ite_false, hq]
    · rw [← hj]; exact hWW.top (Nat.le_refl i) (by omega) w
  | .pair [], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (by
      have hcl := drop_len hx (ser_pos _)
      have r1 : bget x (u i + 1) = u 0 := by have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
      unfold u36; rw [r1]; split <;> rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.bin op a b], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    by_cases ho : 8 < op
    case neg => exact pair_ok hx0 (tys_ok _) I hx hnb hw h (by rw [one_bin hx0 hx hnb, ite_eq_right ho]) (fun g => by simp only [ty, show op < 9 by omega, ite_true]; exact ite_eq_left g)
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.pair [.bin op a b]).ser.length = 4 + a.ser.length + b.ser.length := by simp [Nd.ser, serL]; omega
    have hxa : x.drop (i + 4) = a.ser ++ (b.ser ++ r) := drop_shift (l1 := [6, 1, 3, u op]) (by rw [hx]; simp [Nd.ser, serL, toU]; rfl)
    obtain ⟨hop, hna, hnb'⟩ := hnb.2.1
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) = k4 (u27 t (u ts.length) 0 (cd X) 0) (u ts.length + 1) 1 2 0 (u (i + 4)) (cd .num) (u w) := by
      have g35 : u35 x (u i) = 0 := by unfold u35; rw [tag_rd hx (by omega)]; rfl
      unfold k8; dsimp only
      rw [one_bin hx0 hx hnb, ite_eq_left ho, tag_rd hx (by omega), g35]
      simp only [hdr, List.getD_cons_zero, show (4 : UInt64) = u 4 from rfl, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨p, q, r4, hp, hq, hr4, m', t', w', J, W', f⟩ := two_ok (ty_ok a) (ty_ok b) (i := i) I ht hx0 hxa (by omega) hna hnb' (by omega) h1
    have hj : i + 4 + a.ser.length + b.ser.length = i + (Nd.pair [.bin op a b]).ser.length := by omega
    refine ⟨fit X r4, ?_, m', t', w', J, ?_, by rw [e, f, hj]⟩
    · simp only [ty, show ¬ op < 9 by omega, ite_false, hp, hq, hr4, Option.bind_eq_bind, Option.bind_some]
    · have hs : NumSpec.isShift op = false := by simp [NumSpec.isShift]; omega
      rw [hj] at W'
      simpa only [ev, evs, hs, Bool.false_or, Bool.or_false] using W'
  | .pair [.const v], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.loc s w'], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.ite c a b t' e], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.letE s w' v b], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.pair cs], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.call f as], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.prim p as], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.loop z s], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair [.cont e], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (u36_other hx0 hx rfl) (fun g => by simp only [ty, g, ite_true])
  | .pair (c :: d :: cs), n, t, ts, i, w, X, r, I, hx, hnb, hw, h => pair_ok hx0 (tys_ok _) I hx hnb hw h (by
      have hcl := drop_len hx (ser_pos _)
      have r1 : bget x (u i + 1) = u (cs.length + 2) := by have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
      have q1 : cs.length + 2 ≤ (serL (c :: d :: cs)).length := len_le_serL (c :: d :: cs)
      have q2 : (Nd.pair (c :: d :: cs)).ser.length = 2 + (serL (c :: d :: cs)).length := by simp [Nd.ser]; omega
      have ne : (u (cs.length + 2) == 1) = false := by
        rw [beq_eq_false_iff_ne]; intro g; have q3 : (u (cs.length + 2)).toNat = 1 := by rw [g]; rfl
        rw [u_toNat (by omega)] at q3; omega
      unfold u36; rw [r1, ne]; (repeat' split) <;> first | rfl | contradiction) (fun g => by simp only [ty, g, ite_true])
  | .call id as, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    obtain ⟨hid, hal, hnl⟩ := hnb
    have r1 : bget x (u i + 1) = u id := by
      have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
    have r2 : bget x (u i + 2) = u as.length := by
      have := rdh hx (by omega) (k := 2) (by simp [hdr]); rw [u2, u_add]; simpa [hdr] using this
    have hln : (Nd.call id as).ser.length = 3 + (serL as).length := by simp [Nd.ser]; omega
    have hxa : x.drop (i + 3) = serL as ++ r := drop_shift (l1 := [8, u id, u as.length]) (by rw [hx]; simp [Nd.ser, toU])
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) = k6 t (u ts.length) (u (i + 3)) (u w) (u as.length) (cd .u) := by
      have g35 : u35 x (u i) = 0 := by unfold u35; rw [tag_rd hx (by omega)]; rfl
      have g36 : u36 x (u i) = 0 := u36_tag (by rw [tag_rd hx (by omega)]; rfl)
      unfold k8; rw [tag_rd hx (by omega), g35, g36, r2]
      simp only [hdr, List.getD_cons_zero, u3, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨t1, J1, e6⟩ := k6_ok (Y := .u) I ht
    rw [e6] at h1 e
    obtain ⟨_, hN, m2, t2, w2, J2, W2, f2⟩ := tys_ok as J1 hxa hnl (by omega) h1
    refine ⟨.u, by simp only [ty, hN, ite_true], m2, t2, w2, J2, ?_, by rw [hln, ← Nat.add_assoc]; exact e.trans f2⟩
    rw [hln, ← Nat.add_assoc]
    simpa only [ev, Bool.false_or] using (W.nil i w).app W2 (i := i) (Nat.le_refl i) (by omega) (by omega)
  | .prim p [], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    have hp : p < 11 := by false_or_by_contra; obtain ⟨a', b', g⟩ := nat_two hnb (by omega); cases g
    exact prim_ok hx0 hp (tys_ok _) I hx hnb hw h (fun g => by simp only [ty, g, ite_true])
  | .prim p [a], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    have hp : p < 11 := by false_or_by_contra; obtain ⟨a', b', g⟩ := nat_two hnb (by omega); cases g
    exact prim_ok hx0 hp (tys_ok _) I hx hnb hw h (fun g => by simp only [ty, g, ite_true])
  | .prim p (a :: b :: c :: as), n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    have hp : p < 11 := by false_or_by_contra; obtain ⟨a', b', g⟩ := nat_two hnb (by omega); cases g
    exact prim_ok hx0 hp (tys_ok _) I hx hnb hw h (fun g => by simp only [ty, g, ite_true])
  | .prim p [a, b], n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    by_cases hp : p < 11
    · exact prim_ok hx0 hp (tys_ok _) I hx hnb hw h (fun g => by simp only [ty, hp, g, ite_true])
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.prim p [a, b]).ser.length = 2 + a.ser.length + b.ser.length := by simp [Nd.ser, serL]; omega
    have hxa : x.drop (i + 2) = a.ser ++ (b.ser ++ r) := drop_shift (l1 := [9, u p]) (by rw [hx]; simp [Nd.ser, serL, toU])
    have g35 : u35 x (u i) = 1 := by rw [u35_ok hx (by omega) hnb]; simp only [decide_eq_true_eq]; exact ite_eq_left (by omega)
    obtain ⟨-, -, hna, hnb', -⟩ := hnb
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) = k4 (u27 t (u ts.length) 0 (cd X) 0) (u ts.length + 1) 1 2 0 (u (i + 2)) (cd .num) (u w) := by
      unfold k8
      rw [tag_rd hx (by omega), g35]
      simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨p', q, r4, hp', hq, hr4, m', t', w', J, W', f⟩ := two_ok (ty_ok a) (ty_ok b) (i := i) I ht hx0 hxa (by omega) hna hnb' (by omega) h1
    have hj : i + 2 + a.ser.length + b.ser.length = i + (Nd.prim p [a, b]).ser.length := by omega
    refine ⟨fit X r4, ?_, m', t', w', J, ?_, by rw [e, f, hj]⟩
    · simp only [ty, hp, ite_false, hp', hq, hr4, Option.bind_eq_bind, Option.bind_some]
    · rw [hj] at W'
      simpa only [ev, evs, Bool.or_false] using W'
  | .loop z s, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.loop z s).ser.length = 1 + z.ser.length + s.ser.length := by simp [Nd.ser]; omega
    have hxz : x.drop (i + 1) = z.ser ++ (s.ser ++ r) := drop_shift (l1 := [10]) (by rw [hx]; simp [Nd.ser])
    have hxs := drop_shift hxz
    have lz := ser_pos z; have ls := ser_pos s
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) =
        k6 t (u ts.length) (u (i + 1)) (u w) (u 2) (cd .u) := by
      have g35 : u35 x (u i) = 0 := by unfold u35; rw [tag_rd hx (by omega)]; rfl
      have g36 : u36 x (u i) = 0 := u36_tag (by rw [tag_rd hx (by omega)]; rfl)
      unfold k8; rw [tag_rd hx (by omega), g35, g36]; simp only [hdr, List.getD_cons_zero, u1, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨t1, J1, e6⟩ := k6_ok I ht
    rw [e6] at h1 e
    obtain ⟨_, m1, t2, J2, f1⟩ := seq_step (k := 2) (by omega) J1 h1
    have h2 := ge_of h1 f1
    obtain ⟨p, hp, m2, t3, w1, J3, W1, f2⟩ := ty_ok z J2 hxz hnb.1 (by omega) h2
    have h3 := ge_of h2 f2
    obtain ⟨_, m3, t4, J4, f3⟩ := seq_step (k := 1) (by omega) J3 h3
    have h4 := ge_of h3 f3
    have hw1 : w1 < i + 1 + z.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, hq, m4, t5, w2, J5, W2, f4⟩ := ty_ok s J4 hxs hnb.2 hw1 h4
    have h5 := ge_of h4 f4
    obtain ⟨_, m5, t6, J6, f5⟩ := seq_step (k := 0) (by omega) J5 h5
    have hj : i + 1 + z.ser.length + s.ser.length = i + (Nd.loop z s).ser.length := by omega
    refine ⟨.u, by simp only [ty, hp, hq, Option.bind_some, Option.map_some], m5, t6, w2, J6, ?_,
      by rw [← hj]; exact e.trans (f1.trans (f2.trans (f3.trans (f4.trans f5))))⟩
    rw [← hj]; exact W1.app W2 (i := i) (by omega) (by omega) (by omega)
  | .cont e0, n, t, ts, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.cont e0).ser.length = 1 + e0.ser.length := by simp [Nd.ser]; omega
    have hxz : x.drop (i + 1) = e0.ser ++ r := drop_shift (l1 := [11]) (by rw [hx]; simp [Nd.ser])
    have lz := ser_pos e0
    have e8 : k8 x t (u ts.length) (u i) (cd X) (u w) =
        k6 t (u ts.length) (u (i + 1)) (u w) (u 1) (cd .u) := by
      have g35 : u35 x (u i) = 0 := by unfold u35; rw [tag_rd hx (by omega)]; rfl
      have g36 : u36 x (u i) = 0 := u36_tag (by rw [tag_rd hx (by omega)]; rfl)
      unfold k8; rw [tag_rd hx (by omega), g35, g36]; simp only [hdr, List.getD_cons_zero, u1, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨t1, J1, e6⟩ := k6_ok I ht
    rw [e6] at h1 e
    obtain ⟨_, m1, t2, J2, f1⟩ := seq_step (k := 1) (by omega) J1 h1
    have h2 := ge_of h1 f1
    obtain ⟨p, hp, m2, t3, w1, J3, W1, f2⟩ := ty_ok e0 J2 hxz hnb.2 (by omega) h2
    have h3 := ge_of h2 f2
    obtain ⟨_, m3, t4, J4, f3⟩ := seq_step (k := 0) (by omega) J3 h3
    refine ⟨.u, by simp only [ty, hp, Option.map_some], m3, t4, w1, J4, ?_,
      by rw [hln, ← Nat.add_assoc]; exact e.trans (f1.trans (f2.trans f3))⟩
    rw [hln, ← Nat.add_assoc]
    simpa only [ev, Bool.false_or] using (W.nil i w).app W1 (i := i) (Nat.le_refl i) (by omega) (by omega)
/-- the same for fields or arguments -/
theorem tys_ok : ∀ (cs : List Nd) {n : Nat} {t : Buf} {ts : List T3} {i w : Nat} {X r0 : T} {r : Buf},
    Inv (ts ++ [(10, u cs.length, cd X)]) t → x.drop i = serL cs ++ r → NBL np cs → w < i →
    (go n x (rs (ts ++ [(10, u cs.length, cd X)]) t i w r0)).1 = 1 →
    (r0 = .u ∨ r0 = .um) ∧ tys X cs = true ∧
      Post n x ts (rs (ts ++ [(10, u cs.length, cd X)]) t i w r0) (evs cs) i (i + (serL cs).length) w .u
  | [], n, t, ts, i, w, X, r0, r, I, hx, hnb, hw, h => by
    obtain ⟨hr, m, t', J, e⟩ := seq_step (k := 0) (by omega) I h
    exact ⟨hr, rfl, m, t', w, J, Or.inr ⟨rfl, rfl⟩, e⟩
  | c :: cs, n, t, ts, i, w, X, r0, r, I, hx, hnb, hw, h => by
    have hsl : (serL (c :: cs)).length = c.ser.length + (serL cs).length := by simp [serL]
    have lc := ser_pos c
    have hcl := drop_len hx (by omega)
    have hx1 : x.drop i = c.ser ++ (serL cs ++ r) := by rw [hx]; simp [serL]
    have := len_le_serL cs
    obtain ⟨hr, m, t', J, e⟩ := seq_step (k := cs.length + 1) (by omega) I h
    have h1 := ge_of h e
    obtain ⟨p, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok c J hx1 hnb.1 hw h1
    have h2 := ge_of h1 f1
    have hw1 : w1 < i + c.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨hp', hN2, m2, t2, w2, J2, W2, f2⟩ := tys_ok cs J1 (drop_shift hx1) hnb.2 hw1 h2
    refine ⟨hr, ?_, m2, t2, w2, J2, ?_, ?_⟩
    · rcases hp' with rfl | rfl <;> simp only [tys, hp, hN2]
    · have := W1.app W2 (i := i) (by omega) (by omega) (by omega)
      rw [hsl, ← Nat.add_assoc]; simpa only [evs] using this
    · rw [hsl, ← Nat.add_assoc]; exact e.trans (f1.trans f2)
end
end walk

/-! ## the defs -/
theorem ser_def_len (df : DefA) : df.ser.length = df.body.ser.length + 7 := by simp [DefA.ser]

theorem drop_defs {x : Buf} {i : Nat} {df : DefA} {q : List DefA} (hx : x.drop i = (df :: q).flatMap DefA.ser) :
    x.drop i = df.ser ++ q.flatMap DefA.ser ∧ x.drop (i + df.ser.length) = q.flatMap DefA.ser := by
  have h1 : x.drop i = df.ser ++ q.flatMap DefA.ser := by rw [hx]; simp
  exact ⟨h1, by rw [← List.drop_drop, h1]; simp⟩

/-- what the code reads of the def at `i` -/
theorem def_rd {x : Buf} {i : Nat} {df : DefA} {R : Buf} (hx1 : x.drop i = df.ser ++ R) (hxl : x.length < 2 ^ 23) :
    i + df.ser.length ≤ x.length ∧ u i < bsize x ∧ bget x (u i) = 20 ∧ bget x (u i + 4) = u df.kind ∧
    x.drop (i + 6) = df.body.ser ++ ([21] ++ R) ∧ bget x (u (i + 6 + df.body.ser.length)) = 21 ∧
    u i + 6 = u (i + 6) ∧ u (i + 6 + df.body.ser.length) + 1 = u (i + df.ser.length) := by
  have hcl := drop_len hx1 (by simp [DefA.ser])
  have hl := ser_def_len df
  have hx6 : x.drop (i + 6) = df.body.ser ++ ([21] ++ R) := by
    have h0 : x.drop i = [20, u df.id, u df.npw, u df.nslots, u df.kind, u df.nres] ++ (df.body.ser ++ ([21] ++ R)) := by
      rw [hx1]; simp [DefA.ser, toU]
    simpa using drop_shift h0
  refine ⟨hcl, ?_, ?_, ?_, hx6, ?_, by rw [show (6 : UInt64) = u 6 from rfl, u_add], ?_⟩
  · rw [bsize_u, u_lt' (by omega) (by omega)]; omega
  · rw [show u i = u (i + 0) from rfl, rd hx1 (k := 0) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser]
  · rw [show (4 : UInt64) = u 4 from rfl, u_add, rd hx1 (k := 4) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser, toU]
  · rw [show i + 6 + df.body.ser.length = i + 6 + df.body.ser.length + 0 from rfl, rd (drop_shift hx6) (k := 0) (by simp) (by omega)]; rfl
  · rw [u1, u_add]; congr 1; omega

theorem end_of {x : Buf} {i : Nat} (hxl : x.length < 2 ^ 23) (hi : i ≤ x.length) (hx : x.drop i = [].flatMap DefA.ser) : ¬ u i < bsize x := by
  have := congrArg List.length hx; simp at this
  rw [bsize_u, u_lt' (by omega) (by omega)]; omega

/-- the end of the walk -/
theorem go_end {n : Nat} {x t : Buf} {c w : Nat} {r : T} (h : (go n x (rs [] t c w r)).1 = 1) :
    go n x (rs [] t c w r) = (1, (u c, t)) := by
  cases n with
  | zero => rw [go_zero] at h; exact absurd h (by decide)
  | succ n =>
    rw [go_succ] at h ⊢
    by_cases h1 : bsize t < 1099511627776
    case neg => rw [ite_eq_right h1] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h1, ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), ite_eq_right (cd_lt r),
      ite_eq_left (show (u ([] : List T3).length == 0) = true from rfl)]

/-- `k12`: every def passes -/
theorem k12_ok {x : Buf} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (q : List DefA) (i : Nat) (t : Buf),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → 0 < i → t.length < 2 ^ 62 →
    k12 n x t (u i) = 1 → ∀ df ∈ q, numOkD df = true
  | 0, _, _, _, _, _, _, _, h => absurd h (show (0 : UInt64) ≠ 1 by decide)
  | n + 1, [], _, _, _, _, _, _, _ => by simp
  | n + 1, df :: q, i, t, hx, hdb, hi, ht, h => by
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    obtain ⟨hcl, hlt, -, r4, hx6, r21, e6, e1⟩ := def_rd hx1 hxl
    obtain ⟨-, -, -, hk, -, hnb⟩ := hdb df (by simp)
    have hl := ser_def_len df
    rw [k12, ite_eq_left hlt] at h
    rw [e6] at h
    have hI : Inv [] t := ⟨by simp [encT], ht⟩
    have hg : k10 1073741824 x t 0 (u (i + 6)) 0 3 0 = go 1073741824 x (vs [] t (i + 6) 0 .u) := rfl
    rw [hg] at h
    by_cases hok : (go 1073741824 x (vs [] t (i + 6) 0 .u)).1 = 1
    rotate_left
    · exfalso; revert h hok
      generalize go 1073741824 x (vs [] t (i + 6) 0 .u) = R
      obtain ⟨ok, e, t1⟩ := R
      intro h hok; iota_only at h
      rw [ite_eq_right (by simpa using hok)] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    obtain ⟨T, hty, m, t', w', J, -, hf⟩ := ty_ok hxl df.body hI hx6 hnb (by omega) hok
    have he := go_end (ge_of hok hf)
    rw [hf, he] at h
    iota_only at h
    rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), r21, ite_eq_left (show ((21 : UInt64) == 21) = true from rfl)] at h
    by_cases h96 : (u96 16777216 x (u (i + 6)) 1 == 1) = true
    rotate_left
    · rw [ite_eq_right h96] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h96, e1] at h
    have hnil : NumSpec.nilOk (2 ^ 24) df.body = true := u96_body (np := df.npw) hxl hx6 hnb (by omega) (by omega) (by simpa using h96)
    have ih := k12_ok hxl n q _ t' hx2 (fun d hd => hdb d (by simp [hd])) (by omega) J.tl h
    intro df' hdf'
    simp only [List.mem_cons] at hdf'
    rcases hdf' with rfl | hdf'
    · unfold numOkD; rw [hnil, hty]; rfl
    · exact ih df' hdf'

theorem len_le_ser : ∀ p : List DefA, p.length ≤ (p.flatMap DefA.ser).length
  | [] => by simp
  | df :: p => by have := len_le_ser p; simp [DefA.ser] at this ⊢; omega

theorem u11_ok (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hlen : (serialize p).length < 2 ^ 64) :
    u11 (serialize p) = 1 → p.all numOkD = true ∧ (serialize p).length < 2 ^ 23 := by
  unfold u11
  rw [ite_eq_left (by show (bget (2 :: p.flatMap DefA.ser) 0 == 2) = true; rfl)]
  by_cases hs : bsize (serialize p) < 8388608
  rotate_left
  · rw [ite_eq_right hs]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  rw [ite_eq_left hs]
  have hxl : (serialize p).length < 2 ^ 23 := by
    rw [bsize_u, show (8388608 : UInt64) = u (2 ^ 23) from rfl, u_lt' hlen (by omega)] at hs; exact hs
  have hx1 : (serialize p).drop 1 = p.flatMap DefA.ser := by simp [serialize]
  intro h
  refine ⟨?_, hxl⟩
  rw [List.all_eq_true]
  exact k12_ok hxl 16777216 p 1 bnew hx1 hdb (by omega) (by simp [bnew]) h

/-- `u126`: every node of every def is `openN` -/
theorem u126_ok {x : Buf} {P : List DefA} (hA : ∀ j < 2 ^ 32, u128 16777216 x 1 (u j) = 0 → isAt P j = false) (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (q : List DefA) (i : Nat),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → u126 n x (u i) = 1 →
    (q.all fun d => (nodes (2 ^ 24) d.body).all (openN (2 ^ 24) P)) = true
  | 0, _, _, _, _, h => absurd h (show (0 : UInt64) ≠ 1 by decide)
  | n + 1, [], _, _, _, _ => rfl
  | n + 1, df :: q, i, hx, hdb, h => by
    have n01 : (0 : UInt64) ≠ 1 := by decide
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    obtain ⟨hcl, hlt, -, -, hx6, -, e6, e1⟩ := def_rd hx1 hxl
    obtain ⟨-, -, -, -, -, hnb⟩ := hdb df (by simp)
    have hl := ser_def_len df
    rw [u126, ite_eq_left hlt, e6] at h
    by_cases g : (u125 16777216 x (u (i + 6)) 1 == 1) = true
    case neg => rw [ite_eq_right g] at h; exact absurd h n01
    rw [ite_eq_left g] at h
    dsimp only at h
    have hb := u125_ok hA hxl (2 ^ 24) 16777216 [(df.body, 2 ^ 24)] _ (i + 6) (by simpa [serL] using hx6)
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnb, by simp only; omega⟩) (by omega)
      (by rw [show u [(df.body, 2 ^ 24)].length = 1 from rfl]; simpa using g)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
    rcases u15_ok (by omega) hx6 hnb with h15 | ⟨h15, _⟩
    · rw [h15, ite_eq_left (by decide)] at h; exact absurd h n01
    rw [h15] at h
    by_cases hq : (u (i + 6 + df.body.ser.length) == 0) = true
    · rw [ite_eq_left hq] at h; exact absurd h n01
    rw [ite_eq_right hq, e1] at h
    rw [List.all_cons, hb, u126_ok hA hxl n q _ hx2 (fun d hd => hdb d (by simp [hd])) h]; rfl

/-- `u128`: 0 only if the def is not such an identity function -/
theorem u128_ok {x : Buf} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (q : List DefA) (i j : Nat),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → j < 2 ^ 32 → u128 n x (u i) (u j) = 0 → isAt q j = false
  | 0, _, _, _, _, _, _, h => absurd h (show (1 : UInt64) ≠ 0 by decide)
  | n + 1, [], _, _, _, _, _, _ => rfl
  | n + 1, df :: q, i, j, hx, hdb, hj, h => by
    have n10 : (1 : UInt64) ≠ 0 := by decide
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    obtain ⟨hcl, hlt, -, ek, hx6, -, e6, e1⟩ := def_rd hx1 hxl
    obtain ⟨-, -, -, -, -, hnb⟩ := hdb df (by simp)
    have hl := ser_def_len df
    rw [u128, ite_eq_left hlt] at h
    cases j with
    | zero =>
      rw [ite_eq_left (by rfl)] at h
      have er : bget x (u i + 5) = u df.nres := by rw [show (5 : UInt64) = u 5 from rfl, u_add, rd hx1 (k := 5) (by simp [DefA.ser]) (by omega)]; simp [DefA.ser, toU]
      rw [ek, er] at h
      cases hid : df.kind == 2 && df.nres == 1 with
      | false => simp [isAt, hid]
      | true =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hid
        rw [hid.1, hid.2, ite_eq_left (by decide), ite_eq_left (by decide)] at h; exact absurd h n10
    | succ j =>
      rw [ite_eq_right (by rw [show (0 : UInt64) = u 0 from rfl, u_ne (by omega) (by omega) (by omega)]; decide), e6] at h
      dsimp only at h
      rcases u15_ok (by omega) hx6 hnb with h15 | ⟨h15, _⟩
      · rw [h15, ite_eq_left (by decide)] at h; exact absurd h n10
      rw [h15] at h
      by_cases hq : (u (i + 6 + df.body.ser.length) == 0) = true
      · rw [ite_eq_left hq] at h; exact absurd h n10
      rw [ite_eq_right hq, e1, show u (j + 1) - 1 = u j by rw [← u_add]; exact UInt64.add_sub_cancel _ _] at h
      have := u128_ok hxl n q _ j hx2 (fun d hd => hdb d (by simp [hd])) (by omega) h
      simpa [isAt] using this

/-- `u127`: no let with a written type has an open value -/
theorem u127_ok (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hxl : (serialize p).length < 2 ^ 23)
    (h : u127 (serialize p) = 1) : openP (2 ^ 24) p = true := by
  have hx : (serialize p).drop 1 = p.flatMap DefA.ser := by simp [serialize]
  exact u126_ok (fun j hj h => u128_ok hxl _ p 1 j hx hdb hj h) hxl 16777216 p 1 hx hdb h

/-- **the number rule's code is sound**: if `C.u10` accepts the serialized program, every def's plain numbers mean what Lean's mean
(`NumSpec.numOkP`), and `C.u10` returns its input unchanged -/
theorem u10_sound (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hlen : (serialize p).length < 2 ^ 64)
    (h : C.u10 (serialize p) ≠ []) : numOkP p = true ∧ C.u10 (serialize p) = serialize p := by
  have hk := u11_ok p hdb hlen
  unfold C.u10 at h ⊢
  by_cases h1 : (u11 (serialize p) == 1) = true
  · rw [ite_eq_left h1] at h ⊢
    obtain ⟨hty, hxl⟩ := hk (by simpa using h1)
    by_cases h2 : (u127 (serialize p) == 1) = true
    · rw [ite_eq_left h2]
      exact ⟨by unfold numOkP; rw [hty, u127_ok p hdb hxl (by simpa using h2)]; rfl, rfl⟩
    · rw [ite_eq_right h2] at h; exact absurd rfl h
  · rw [ite_eq_right h1] at h; exact absurd rfl h

end NumP
