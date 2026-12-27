/- Nano/Parser/NumSound: the code of the number rule is sound: `C.k10` (Nano/Parser/NumC.lean) accepts a body only if `NumSpec.ty` does.
One invariant: running the machine on a node is computing `ty` and handing the type to the top task (`ty_ok`). -/
import Nano.Parser.NumOpen
set_option linter.unusedSectionVars false
namespace NumP
open C ParSpec OwnP NumSpec
open Templates (NB NBL)

/-- a type as a word -/
def cd : T → UInt64 | .num => 0 | .ar => 1 | .nat => 2 | .u => 3 | .um => 4

theorem cd_lt (t : T) : ¬ 4 < cd t := by cases t <;> decide

abbrev St := Buf × (UInt64 × (Buf × (UInt64 × (UInt64 × (UInt64 × UInt64)))))
abbrev Rs := UInt64 × (UInt64 × (Buf × Buf))
/-- the machine from a state -/
def go (n : Nat) (x d : Buf) (lo : UInt64) (s : St) : Rs :=
  k10 n x d s.1 s.2.1 s.2.2.1 lo s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2

theorem go_zero (x d : Buf) (lo : UInt64) (s : St) : (go 0 x d lo s).1 = 0 := rfl

theorem go_succ (n : Nat) (x d : Buf) (lo : UInt64) (t : Buf) (tt : UInt64) (b : Buf) (c m v w : UInt64) :
    go (n + 1) x d lo (t, (tt, (b, (c, (m, (v, w)))))) =
    if bsize t < 1099511627776 then
      (if bsize b < 1099511627776 then
        (if m == 1 then
          (if 4 < v then (0, (c, (t, b)))
           else if tt == 0 then (1, (c, (t, b)))
           else go n x d lo (k9 t (tt - 1) (bget t (3 * tt - 3)) (bget t (3 * tt - 2)) (bget t (3 * tt - 1)) b c v w))
         else go n x d lo (k8 x d t tt b lo c v w))
       else (0, (c, (t, b))))
    else (0, (c, (t, b))) := rfl

/-- an accepted run does not start with a rejected type -/
theorem go_5 {n : Nat} {x d t b : Buf} {lo tt c w : UInt64} : (go n x d lo (t, (tt, (b, (c, (1, (5, w))))))).1 ≠ 1 := by
  cases n with
  | zero => rw [go_zero]; decide
  | succ n =>
    rw [go_succ]
    have h0 : ¬ (0 : UInt64) = 1 := by decide
    split
    · split
      · rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), ite_eq_left (show (4 : UInt64) < 5 by decide)]; exact h0
      · exact h0
    · exact h0

/-- one step at a node -/
theorem go_visit {n : Nat} {x d t b : Buf} {lo tt c v w : UInt64} (h : (go n x d lo (t, (tt, (b, (c, (0, (v, w))))))).1 = 1)
    (ht : t.length < 2 ^ 62) (hb : b.length < 2 ^ 62) :
    ∃ m, n = m + 1 ∧ t.length < 2 ^ 40 ∧ b.length < 2 ^ 40 ∧
      go n x d lo (t, (tt, (b, (c, (0, (v, w)))))) = go m x d lo (k8 x d t tt b lo c v w) := by
  cases n with
  | zero => rw [go_zero] at h; exact absurd h (by decide)
  | succ n =>
    refine ⟨n, rfl, ?_⟩
    rw [go_succ] at h ⊢
    by_cases h1 : bsize t < 1099511627776
    case neg => rw [ite_eq_right h1] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    by_cases h2 : bsize b < 1099511627776
    case neg => rw [ite_eq_left h1, ite_eq_right h2] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h1, ite_eq_left h2]
    rw [bsize_u, show (1099511627776 : UInt64) = u (2 ^ 40) from rfl, u_lt' (by omega) (by omega)] at h1 h2
    rw [ite_eq_right (show ¬ ((0 : UInt64) == 1) = true by decide)]
    exact ⟨h1, h2, rfl⟩

/-- one step with a type for the top task -/
theorem go_ret {n : Nat} {x d t b : Buf} {lo c w k a e : UInt64} {v : T} {ts : List T3}
    (h : (go n x d lo (t, (u (ts ++ [(k, a, e)]).length, (b, (c, (1, (cd v, w))))))).1 = 1)
    (hts : encT (ts ++ [(k, a, e)]) <+: t) (ht : t.length < 2 ^ 62) (hb : b.length < 2 ^ 62) :
    ∃ m, n = m + 1 ∧ t.length < 2 ^ 40 ∧ b.length < 2 ^ 40 ∧
      go n x d lo (t, (u (ts ++ [(k, a, e)]).length, (b, (c, (1, (cd v, w)))))) = go m x d lo (k9 t (u ts.length) k a e b c (cd v) w) := by
  have hl := hts.length_le
  simp only [encT_len, List.length_append, List.length_singleton] at hl
  cases n with
  | zero => rw [go_zero] at h; exact absurd h (by decide)
  | succ n =>
    refine ⟨n, rfl, ?_⟩
    rw [go_succ] at h ⊢
    by_cases h1 : bsize t < 1099511627776
    case neg => rw [ite_eq_right h1] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    by_cases h2 : bsize b < 1099511627776
    case neg => rw [ite_eq_left h1, ite_eq_right h2] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h1, ite_eq_left h2]
    rw [bsize_u, show (1099511627776 : UInt64) = u (2 ^ 40) from rfl, u_lt' (by omega) (by omega)] at h1 h2
    refine ⟨h1, h2, ?_⟩
    obtain ⟨r1, r2, r3⟩ := top_rd hts ht
    have e0 : (u (ts ++ [(k, a, e)]).length == 0) = false := by
      rw [u0, u_beq (by simp; omega) (by omega)]; simp
    have e1 : u (ts ++ [(k, a, e)]).length - 1 = u ts.length := by
      rw [u1, u_sub (by simp) (by simp; omega)]; simp
    rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), ite_eq_right (cd_lt v), ite_eq_right (kne e0), e1]
    simp only [List.length_append, List.length_singleton] at r1 r2 r3 ⊢
    rw [r1, r2, r3]

/-! ## the small functions -/
theorem k2_ok (x t : T) : k2 (cd x) (cd t) = match fit x t with | some r => cd r | none => 5 := by cases x <;> cases t <;> rfl
theorem k3_ok (e : Bool) (p q : T) : k3 (if e then 1 else 0) (cd p) (cd q) = match join e p q with | some r => cd r | none => 5 := by
  cases e <;> cases p <;> cases q <;> rfl

theorem k15_ok {b pre : Buf} {s : Nat} (hs : s < 2 ^ 32) : ∀ (n : Nat) (N : List Nat), pre ++ N.map u <+: b →
    b.length < 2 ^ 62 → (∀ q ∈ N, q < 2 ^ 32) →
    k15 n b (u pre.length) (u (pre.length + N.length)) (u s) = 2 ∨
      k15 n b (u pre.length) (u (pre.length + N.length)) (u s) = if s ∈ N then 1 else 0
  | 0, _, _, _, _ => Or.inl rfl
  | n + 1, N, h, hb, hN => by
    have hl := h.length_le
    simp only [List.length_append, List.length_map] at hl
    unfold k15
    rw [u_beq (by omega) (by omega)]
    rcases List.eq_nil_or_concat N with rfl | ⟨M, q, rfl⟩
    · right; simp
    · simp only [List.concat_eq_append, List.length_append, List.length_singleton] at hl h hN ⊢
      rw [ite_eq_right (by simp), u1, u_sub (by omega) (by omega), show pre.length + (M.length + 1) - 1 = pre.length + M.length by omega,
        bget_pre h (by simp) (by omega), show (pre ++ (M ++ [q]).map u).getD (pre.length + M.length) 0 = u q by
          rw [show pre.length + M.length = (pre ++ M.map u).length + 0 by simp,
            show pre ++ (M ++ [q]).map u = (pre ++ M.map u) ++ [u q] by simp, BufL.getD_app_right]; rfl,
        u_beq (by have := hN q (by simp); omega) (by omega)]
      by_cases hq : q = s
      · right; subst hq; simp
      · rw [ite_eq_right (by simpa using hq)]
        have := k15_ok (pre := pre) hs n M (List.IsPrefix.trans (by simp) h) hb (fun p hp => hN p (by simp [hp]))
        have e : (s ∈ M ++ [q]) = (s ∈ M) := by simp [Ne.symm hq]
        show _ ∨ _ = if s ∈ M ++ [q] then (1 : UInt64) else 0
        simp only [e]; exact this

/-! ## the invariant -/
/-- the task stack `ts` and the Nat slots `N` as the machine holds them (`pre`: the slots of earlier defs) -/
structure Inv (ts : List T3) (t : Buf) (pre : Buf) (N : List Nat) : Prop where
  ts : encT ts <+: t
  tl : t.length < 2 ^ 62
  bl : (pre ++ N.map u).length < 2 ^ 62
  sl : ∀ q ∈ N, q < 2 ^ 32

theorem Inv.push {ts t pre N} (h : Inv ts t pre N) (ht : t.length < 2 ^ 60) (k a e : UInt64) :
    Inv (ts ++ [(k, a, e)]) (u27 t (u ts.length) k a e) pre N ∧ (u27 t (u ts.length) k a e).length ≤ t.length + 3 := by
  have hl := h.ts.length_le
  rw [encT_len] at hl
  obtain ⟨h1, h2⟩ := u27_ok h.ts (by omega) (by omega) k a e
  exact ⟨⟨h1, by omega, h.bl, h.sl⟩, by omega⟩

theorem Inv.pop {ts r t pre N} (h : Inv (ts ++ [r]) t pre N) : Inv ts t pre N :=
  ⟨List.IsPrefix.trans (by simp [encT]) h.ts, h.tl, h.bl, h.sl⟩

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
abbrev vs (pre : Buf) (ts : List T3) (t : Buf) (N : List Nat) (c w : Nat) (X : T) : St := (t, (u ts.length, (pre ++ N.map u, (u c, (0, (cd X, u w))))))
abbrev rs (pre : Buf) (ts : List T3) (t : Buf) (N : List Nat) (c w : Nat) (r : T) : St := (t, (u ts.length, (pre ++ N.map u, (u c, (1, (cd r, u w))))))

/-- what an accepted run over nodes from `i` to `j` has done: the slots `N'`, the type `r` for the task stack `ts` -/
def Post (n : Nat) (x d pre : Buf) (ts : List T3) (s : St) (e : Bool) (i j w : Nat) (r : T) (N' : List Nat) : Prop :=
  ∃ m t' w', Inv ts t' pre N' ∧ W e i j w w' ∧ go n x d (u pre.length) s = go m x d (u pre.length) (rs pre ts t' N' j w' r)

/-- the run goes on with the type `o`, or is rejected -/
theorem go_opt {n : Nat} {x d t b : Buf} {lo tt c w : UInt64} {o : Option T}
    (h : (go n x d lo (t, (tt, (b, (c, (1, (match o with | some r => cd r | none => 5, w))))))).1 = 1) : ∃ r, o = some r := by
  cases o with
  | none => exact absurd h go_5
  | some r => exact ⟨r, rfl⟩

section steps
variable {n : Nat} {x d t pre : Buf} {ts : List T3} {N : List Nat} {c w : Nat}

/-- the top task `FIT a` -/
theorem fit_step {a r : T} (I : Inv (ts ++ [(0, cd a, 0)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(0, cd a, 0)]) t N c w r)).1 = 1) :
    ∃ m r', fit a r = some r' ∧ Inv ts t pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(0, cd a, 0)]) t N c w r) = go m x d (u pre.length) (rs pre ts t N c w r') := by
  obtain ⟨m, rfl, _, _, e⟩ := go_ret h I.ts I.tl I.bl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 0 (cd a) 0 (pre ++ N.map u) (u c) (cd r) (u w) =
      (t, (u ts.length, (pre ++ N.map u, (u c, (1, (match fit a r with | some r => cd r | none => 5, u w)))))) := by
    rw [← k2_ok]; rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  exact ⟨m, r', rfl, I.pop, rfl⟩

/-- the top task `OP1 a`: the right operand is next -/
theorem op1_step {a : UInt64} {r : T} (I : Inv (ts ++ [(1, a, 0)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(1, a, 0)]) t N c w r)).1 = 1) :
    ∃ m t', Inv (ts ++ [(a, cd r, u c)]) t' pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(1, a, 0)]) t N c w r) =
      go m x d (u pre.length) (vs pre (ts ++ [(a, cd r, u c)]) t' N c w .num) := by
  obtain ⟨m, rfl, ht, _, e⟩ := go_ret h I.ts I.tl I.bl
  refine ⟨m, _, (I.pop.push (by omega) a (cd r) (u c)).1, ?_⟩
  rw [e, vs, ← len1]; rfl

/-- the tasks after the right operand: operator, comparison, shift -/
theorem op2_step {i : Nat} {f : Bool} {p q : T} (I : Inv (ts ++ [(2, cd p, u i)]) t pre N)
    (hw : (if u i < u w + 1 then (1 : UInt64) else 0) = if f then 1 else 0)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(2, cd p, u i)]) t N c w q)).1 = 1) :
    ∃ m r, (join f p q).bind opT = some r ∧ Inv ts t pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(2, cd p, u i)]) t N c w q) = go m x d (u pre.length) (rs pre ts t N c w r) := by
  obtain ⟨m, rfl, _, _, e⟩ := go_ret h I.ts I.tl I.bl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 2 (cd p) (u i) (pre ++ N.map u) (u c) (cd q) (u w) =
      (t, (u ts.length, (pre ++ N.map u, (u c, (1, (match (join f p q).bind opT with | some r => cd r | none => 5, u w)))))) := by
    show k5 _ _ _ _ (let j := k3 (if u i < u w + 1 then 1 else 0) (cd p) (cd q); if j == 0 then 1 else if j == 2 then 5 else j) _ = _
    rw [hw, k3_ok]; cases f <;> cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  exact ⟨m, r', rfl, I.pop, rfl⟩

theorem cmp_step {i : Nat} {f : Bool} {p q : T} (I : Inv (ts ++ [(3, cd p, u i)]) t pre N)
    (hw : (if u i < u w + 1 then (1 : UInt64) else 0) = if f then 1 else 0)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(3, cd p, u i)]) t N c w q)).1 = 1) :
    ∃ m r, join f p q ∉ [none, some .ar] ∧ Inv ts t pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(3, cd p, u i)]) t N c w q) = go m x d (u pre.length) (rs pre ts t N c w r) := by
  obtain ⟨m, rfl, _, _, e⟩ := go_ret h I.ts I.tl I.bl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 3 (cd p) (u i) (pre ++ N.map u) (u c) (cd q) (u w) =
      (t, (u ts.length, (pre ++ N.map u, (u c, (1, (match (if join f p q = some .ar then none else join f p q) with | some r => cd r | none => 5, u w)))))) := by
    show k5 _ _ _ _ (if k3 (if u i < u w + 1 then 1 else 0) (cd p) (cd q) == 1 then 5 else k3 (if u i < u w + 1 then 1 else 0) (cd p) (cd q)) _ = _
    rw [hw, k3_ok]; cases f <;> cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  refine ⟨m, r', ?_, I.pop, rfl⟩
  cases hj : join f p q with
  | none => rw [hj] at hr; simp at hr
  | some z => cases z <;> first | decide | (rw [hj] at hr; simp at hr)

theorem sh_step {i : Nat} {p q : T} (I : Inv (ts ++ [(4, cd p, u i)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(4, cd p, u i)]) t N c w q)).1 = 1) :
    ∃ m, ((p = .u ∨ p = .um) ∧ q ≠ .nat) ∧ Inv ts t pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(4, cd p, u i)]) t N c w q) = go m x d (u pre.length) (rs pre ts t N c w .u) := by
  obtain ⟨m, rfl, _, _, e⟩ := go_ret h I.ts I.tl I.bl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 4 (cd p) (u i) (pre ++ N.map u) (u c) (cd q) (u w) =
      (t, (u ts.length, (pre ++ N.map u, (u c, (1, (match (if (p = .u ∨ p = .um) ∧ q ≠ .nat then some T.u else none) with | some r => cd r | none => 5, u w)))))) := by
    show k5 _ _ _ _ (if cd p < 3 then 5 else if cd q == 2 then 5 else 3) _ = _
    cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  by_cases hp : (p = .u ∨ p = .um) ∧ q ≠ .nat
  · exact ⟨m, hp, I.pop, by rw [ite_eq_left hp]⟩
  · rw [ite_eq_right hp] at hr; exact absurd hr (by simp)

/-- after the comparison the then-branch is next -/
theorem if1_step {X r : T} (I : Inv (ts ++ [(6, cd X, 0)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(6, cd X, 0)]) t N c w r)).1 = 1) :
    ∃ m t', Inv (ts ++ [(7, cd X, 0)]) t' pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(6, cd X, 0)]) t N c w r) =
      go m x d (u pre.length) (vs pre (ts ++ [(7, cd X, 0)]) t' N c w X) := by
  obtain ⟨m, rfl, ht, _, e⟩ := go_ret h I.ts I.tl I.bl
  refine ⟨m, _, (I.pop.push (by omega) 7 (cd X) 0).1, ?_⟩
  rw [e, vs, ← len1]; rfl

/-- after the then-branch the else-branch is next: with its type to be compared, or both asked for the same type -/
theorem if2_step {X r : T} (I : Inv (ts ++ [(7, cd X, 0)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(7, cd X, 0)]) t N c w r)).1 = 1) :
    ∃ m t', Inv (if X = .num then ts ++ [(8, cd r, u c)] else ts) t' pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(7, cd X, 0)]) t N c w r) =
      go m x d (u pre.length) (vs pre (if X = .num then ts ++ [(8, cd r, u c)] else ts) t' N c w X) := by
  obtain ⟨m, rfl, ht, _, e⟩ := go_ret h I.ts I.tl I.bl
  by_cases hX : X = .num
  · subst hX
    refine ⟨m, _, (I.pop.push (by omega) 8 (cd r) (u c)).1, ?_⟩
    rw [e, ite_eq_left rfl, vs, ← len1]; rfl
  · refine ⟨m, t, by rw [ite_eq_right hX]; exact I.pop, ?_⟩
    rw [e, ite_eq_right hX]; cases X <;> first | rfl | exact absurd rfl hX

theorem if3_step {i : Nat} {f : Bool} {p q : T} (I : Inv (ts ++ [(8, cd p, u i)]) t pre N)
    (hw : (if u i < u w + 1 then (1 : UInt64) else 0) = if f then 1 else 0)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(8, cd p, u i)]) t N c w q)).1 = 1) :
    ∃ m r, branch f p q = some r ∧ Inv ts t pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(8, cd p, u i)]) t N c w q) = go m x d (u pre.length) (rs pre ts t N c w r) := by
  obtain ⟨m, rfl, _, _, e⟩ := go_ret h I.ts I.tl I.bl
  rw [e] at h ⊢
  have e9 : k9 t (u ts.length) 8 (cd p) (u i) (pre ++ N.map u) (u c) (cd q) (u w) =
      (t, (u ts.length, (pre ++ N.map u, (u c, (1, (match branch f p q with | some r => cd r | none => 5, u w)))))) := by
    show k5 _ _ _ _ (let j := k3 (if cd p < 2 then (if u i < u w + 1 then 1 else 0) else 0) (cd p) (cd q); if j == 4 then 3 else j) _ = _
    rw [hw]; cases f <;> cases p <;> cases q <;> rfl
  rw [e9] at h ⊢
  obtain ⟨r', hr⟩ := go_opt h
  rw [hr] at h ⊢
  exact ⟨m, r', rfl, I.pop, rfl⟩

/-- after a `let`'s value its body is next; a plain number makes the slot a Nat -/
theorem let_step {s : Nat} {X p : T} (hs : s < 2 ^ 32) (I : Inv (ts ++ [(9, u s, cd X)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(9, u s, cd X)]) t N c w p)).1 = 1) :
    ∃ m, p ≠ .ar ∧ Inv ts t pre (if p = .num ∨ p = .nat then N ++ [s] else N) ∧
      go n x d (u pre.length) (rs pre (ts ++ [(9, u s, cd X)]) t N c w p) =
      go m x d (u pre.length) (vs pre ts t (if p = .num ∨ p = .nat then N ++ [s] else N) c w X) := by
  obtain ⟨m, rfl, _, hb, e⟩ := go_ret h I.ts I.tl I.bl
  have hN : Inv ts t pre (N ++ [s]) := by
    refine ⟨I.pop.ts, I.tl, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_singleton] at hb ⊢; omega
    · intro q hq; simp only [List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact I.sl q hq
      · exact hs
  have eb : pre ++ (N ++ [s]).map u = bpush (pre ++ N.map u) (u s) := by simp [bpush]
  rw [e] at h ⊢
  cases p with
  | num => exact ⟨m, by decide, by simpa using hN, by simp only [true_or, ite_true, vs, eb]; rfl⟩
  | nat => exact ⟨m, by decide, by simpa using hN, by simp only [or_true, ite_true, vs, eb]; rfl⟩
  | ar => exact absurd h go_5
  | u => exact ⟨m, by decide, by simpa using I.pop, by simp only [reduceCtorEq, or_false, ite_false]; rfl⟩
  | um => exact ⟨m, by decide, by simpa using I.pop, by simp only [reduceCtorEq, or_false, ite_false]; rfl⟩

/-- after a loop's counter -/
theorem cnt_step {r : T} (I : Inv (ts ++ [(11, 0, 0)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(11, 0, 0)]) t N c w r)).1 = 1) :
    ∃ m, Inv ts t pre N ∧
      go n x d (u pre.length) (rs pre (ts ++ [(11, 0, 0)]) t N c w r) = go m x d (u pre.length) (rs pre ts t N c w .u) := by
  obtain ⟨m, rfl, _, _, e⟩ := go_ret h I.ts I.tl I.bl
  exact ⟨m, I.pop, by rw [e]; rfl⟩

/-- after a field or argument: the next one, or the end -/
theorem seq_step {k : Nat} (hk : k < 2 ^ 62) {X r : T} (I : Inv (ts ++ [(10, u k, cd X)]) t pre N)
    (h : (go n x d (u pre.length) (rs pre (ts ++ [(10, u k, cd X)]) t N c w r)).1 = 1) :
    (r = .u ∨ r = .um) ∧ ∃ m t', match k with
      | 0 => Inv ts t' pre N ∧ go n x d (u pre.length) (rs pre (ts ++ [(10, u k, cd X)]) t N c w r) = go m x d (u pre.length) (rs pre ts t' N c w .u)
      | k' + 1 => Inv (ts ++ [(10, u k', cd X)]) t' pre N ∧ go n x d (u pre.length) (rs pre (ts ++ [(10, u k, cd X)]) t N c w r) =
          go m x d (u pre.length) (vs pre (ts ++ [(10, u k', cd X)]) t' N c w X) := by
  obtain ⟨m, rfl, ht, _, e⟩ := go_ret h I.ts I.tl I.bl
  rw [e] at h ⊢
  have hr : r = .u ∨ r = .um := by
    cases r with
    | u => exact Or.inl rfl
    | um => exact Or.inr rfl
    | _ => exact absurd h go_5
  have e9 : k9 t (u ts.length) 10 (u k) (cd X) (pre ++ N.map u) (u c) (cd r) (u w) =
      if u k == 0 then k5 t (u ts.length) (pre ++ N.map u) (u c) 3 (u w)
      else k4 t (u ts.length) 10 (u k - 1) (cd X) (pre ++ N.map u) (u c) (cd X) (u w) := by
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
variable {x d pre : Buf} {ks : List Nat} {np : Nat}

theorem Inv.k4 {t ts N} (I : Inv ts t pre N) (ht : t.length < 2 ^ 60) (k a e : UInt64) (c w : Nat) (X : T) :
    ∃ t', Inv (ts ++ [(k, a, e)]) t' pre N ∧
      C.k4 t (u ts.length) k a e (pre ++ N.map u) (u c) (cd X) (u w) = vs pre (ts ++ [(k, a, e)]) t' N c w X := by
  refine ⟨_, (I.push ht k a e).1, ?_⟩
  rw [vs, ← len1]; rfl

/-- one step at the node `e` -/
theorem node_step {n : Nat} {t : Buf} {ts : List T3} {N : List Nat} {i w : Nat} {X : T} (I : Inv ts t pre N)
    (h : (go n x d (u pre.length) (vs pre ts t N i w X)).1 = 1) :
    ∃ m, t.length < 2 ^ 40 ∧ 3 * ts.length ≤ t.length ∧ (pre ++ N.map u).length < 2 ^ 40 ∧
      go n x d (u pre.length) (vs pre ts t N i w X) = go m x d (u pre.length) (k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w)) := by
  obtain ⟨m, rfl, ht, hb, e⟩ := go_visit h I.tl I.bl
  have := I.ts.length_le
  rw [encT_len] at this
  exact ⟨m, ht, this, hb, e⟩

theorem ge_of {n m x d} {lo : UInt64} {s s' : St} (h : (go n x d lo s).1 = 1) (e : go n x d lo s = go m x d lo s') : (go m x d lo s').1 = 1 := e ▸ h

/-- fields or arguments: the task `SEQ` is on the stack -/
theorem k6_ok {n : Nat} {t : Buf} {ts : List T3} {N : List Nat} {c w k : Nat} {X Y : T} (I : Inv ts t pre N) (ht : t.length < 2 ^ 40)
    (h : (go n x d (u pre.length) (k6 t (u ts.length) (pre ++ N.map u) (u c) (u w) (u k) (cd X) (cd Y))).1 = 1) :
    X ≠ .nat ∧ ∃ t', Inv (ts ++ [(10, u k, cd Y)]) t' pre N ∧ k6 t (u ts.length) (pre ++ N.map u) (u c) (u w) (u k) (cd X) (cd Y) =
      rs pre (ts ++ [(10, u k, cd Y)]) t' N c w .u := by
  by_cases hX : X = .nat
  · subst hX; exact absurd h go_5
  · refine ⟨hX, _, (I.push (by omega) 10 (u k) (cd Y)).1, ?_⟩
    rw [rs, ← len1]; cases X <;> first | rfl | exact absurd rfl hX

variable (hx0 : x.length < 2 ^ 23) (K : ∀ i, i < 2 ^ 32 → (bget d (u i) == 1) = (ks.getD i 0 == 1))
include hx0 K

mutual
/-- **an accepted run over a node computes `ty`** -/
theorem ty_ok : ∀ (e : Nd) {n : Nat} {t : Buf} {ts : List T3} {N : List Nat} {i w : Nat} {X : T} {r : Buf}, Inv ts t pre N →
    x.drop i = e.ser ++ r → NB np e → w < i → (go n x d (u pre.length) (vs pre ts t N i w X)).1 = 1 →
    ∃ T N', ty ks N X e = some (T, N') ∧ Post n x d pre ts (vs pre ts t N i w X) (ev e) i (i + e.ser.length) w T N'
  | .const v, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        (t, (u ts.length, (pre ++ N.map u, (u (i + 2), (1, (match fit X .num with | some r => cd r | none => 5, u w)))))) := by
      rw [← k2_ok]; unfold k8; rw [tag_rd hx (by omega)]; simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
    rw [e8] at h1
    obtain ⟨r', hr⟩ := go_opt h1
    refine ⟨r', N, by simp only [ty, hr, Option.map_some], m, t, w, I, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [e, e8, hr]; rfl
  | .loc s w', n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have r1 : bget x (u i + 1) = u s := by
      have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
    have hs : s < 2 ^ 32 := hnb.1
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        (t, (u ts.length, (pre ++ N.map u, (u (i + 3), (1, (let r := k15 16777216 (pre ++ N.map u) (u pre.length) (u (pre.length + N.length)) (u s);
          if r == 0 then k2 (cd X) 3 else if r == 1 then k2 (cd X) 2 else 5, u w)))))) := by
      unfold k8; rw [tag_rd hx (by omega), r1, bsize_u]
      simp only [hdr, List.getD_cons_zero, u3, u_add, List.length_append, List.length_map]; rfl
    have ek : ∀ q, k15 16777216 (pre ++ N.map u) (u pre.length) (u (pre.length + N.length)) (u s) = q →
        (q = 2 ∨ q = if s ∈ N then 1 else 0) := fun q hq => hq ▸ k15_ok hs _ N (List.prefix_refl _) (by omega) I.sl
    rw [e8] at h1 e
    generalize k15 16777216 (pre ++ N.map u) (u pre.length) (u (pre.length + N.length)) (u s) = q at ek h1 e
    rcases ek q rfl with rfl | rfl
    · exact absurd h1 go_5
    · have e2 : (let r := (if s ∈ N then 1 else 0 : UInt64); if r == 0 then k2 (cd X) 3 else if r == 1 then k2 (cd X) 2 else 5) =
          match fit X (if s ∈ N then .nat else .u) with | some r => cd r | none => 5 := by
        rw [← k2_ok]; split <;> rfl
      rw [e2] at h1 e
      obtain ⟨r', hr⟩ := go_opt h1
      refine ⟨r', N, by simp only [ty, hr, Option.map_some], m, t, w, I, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rw [e, hr]; rfl
  | .bin op a b, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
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
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        k4 (u27 t (u ts.length) 0 (cd X) 0) (u (ts ++ [(0, cd X, 0)]).length) 1 k 0 (pre ++ N.map u) (u (i + 2)) (cd .num) (u w0) := by
      unfold k8
      rw [tag_rd hx (by omega), u34_ok hx (by omega) (np := np) ⟨hop, hna, hnb'⟩, len1]
      simp only [hdr, List.getD_cons_zero, shN, u2, u_add, k, w0]
      cases NumSpec.isShift op <;> rfl
    obtain ⟨I1, l1⟩ := I.push (by omega) 0 (cd X) 0
    obtain ⟨t0, I2, e4⟩ := I1.k4 (by omega) 1 k 0 (i + 2) w0 .num
    rw [e8, e4] at h1 e
    have hw0 : w0 ≤ i ∧ w0 < i + 2 := by simp only [w0]; split <;> omega
    obtain ⟨p, N1, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok a I2 hxa hna hw0.2 h1
    have h2 := ge_of h1 f1
    obtain ⟨m2, t2, J2, f2⟩ := op1_step J1 h2
    have h3 := ge_of h2 f2
    have hw1 : w1 < i + 2 + a.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, N2, hq, m3, t3, w2, J3, W2, f3⟩ := ty_ok b J2 hxb hnb' hw1 h3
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
      obtain ⟨m5, r', hr, J5, f5⟩ := fit_step J4 h5
      refine ⟨r', N2, ?_, m5, t3, w2, J5, ?_, ?_⟩
      · simp only [ty, hp, hq, hs, Option.bind_eq_bind, Option.bind_some, ite_true, ite_eq_left hpq, hr, Option.map_some]
      · rw [hw0', hj] at hWW
        simpa only [ev, hs, Bool.true_or] using hWW.top (Nat.le_refl i) (by omega) w
      · simp only [hk] at h1 e f1
        rw [e, f1, f2, f3, f4, f5, hj]
    · have hk : k = 2 := by simp only [k, hs]; rfl
      have hw0' : w0 = w := by simp only [w0, hs]; rfl
      simp only [hk] at J3 h4 f3 f2
      obtain ⟨m4, r4, hr4, J4, f4⟩ := op2_step J3 hT h4
      have h5 := ge_of h4 f4
      obtain ⟨m5, r', hr, J5, f5⟩ := fit_step J4 h5
      refine ⟨r', N2, ?_, m5, t3, w2, J5, ?_, ?_⟩
      · simp only [ty, hp, hq, hs, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, hr4, hr, Option.map_some]
      · rw [hw0', hj] at hWW
        simpa only [ev, hs, Bool.false_or] using hWW
      · simp only [hk] at h1 e f1
        rw [e, f1, f2, f3, f4, f5, hj]
  | .ite cmp a b tt el, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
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
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        k4 (u27 t (u ts.length) 6 (cd X) 0) (u (ts ++ [(6, cd X, 0)]).length) 1 3 0 (pre ++ N.map u) (u (i + 2)) (cd .num) (u w) := by
      unfold k8
      rw [tag_rd hx (by omega), len1]
      simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
    obtain ⟨I1, l1⟩ := I.push (by omega) 6 (cd X) 0
    obtain ⟨t0, I2, e4⟩ := I1.k4 (by omega) 1 3 0 (i + 2) w .num
    rw [e8, e4] at h1 e
    obtain ⟨p, N1, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok a I2 hxa hna (by omega) h1
    have h2 := ge_of h1 f1
    obtain ⟨m2, t2, J2, f2⟩ := op1_step J1 h2
    have h3 := ge_of h2 f2
    have hw1 : w1 < i + 2 + a.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, N2, hq, m3, t3, w2, J3, W2, f3⟩ := ty_ok b J2 hxb hnb' hw1 h3
    have h4 := ge_of h3 f3
    obtain ⟨m4, r4, hj, J4, f4⟩ := cmp_step J3 (W2.test hw1 (by omega) (by omega)) h4
    have h5 := ge_of h4 f4
    obtain ⟨m5, t5, J5, f5⟩ := if1_step J4 h5
    have h6 := ge_of h5 f5
    have hw2 : w2 < i + 2 + a.ser.length + b.ser.length := by rcases W2 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨p', N3, hp', m6, t6, w3, J6, W3, f6⟩ := ty_ok tt J5 hxt hnt hw2 h6
    have h7 := ge_of h6 f6
    obtain ⟨m7, t7, J7, f7⟩ := if2_step J6 h7
    have h8 := ge_of h7 f7
    have hw3 : w3 < i + 2 + a.ser.length + b.ser.length + tt.ser.length := by rcases W3 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q', N4, hq', m8, t8, w4, J8, W4, f8⟩ := ty_ok el J7 hxe hne hw3 h8
    have h9 := ge_of h8 f8
    have hje : i + 2 + a.ser.length + b.ser.length + tt.ser.length + el.ser.length = i + (Nd.ite cmp a b tt el).ser.length := by omega
    have hWW := ((W1.app W2 (i := i) (by omega) (by omega) (by omega)).app W3 (i := i) (by omega) (by omega) (by omega)).app W4 (i := i)
      (by omega) (by omega) (by omega)
    have hf := e.trans (f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans f8)))))))
    by_cases hX : X = .num
    · rw [ite_eq_left hX] at J8 h9 hf
      obtain ⟨m9, r', hr, J9, f9⟩ := if3_step J8 (W4.test hw3 (by omega) (by omega)) h9
      refine ⟨r', N4, ?_, m9, t8, w4, J9, by rw [← hje]; exact hWW, by rw [← hje]; exact hf.trans f9⟩
      simp only [ty, hp, hq, hp', hq', Option.bind_eq_bind, Option.bind_some, ite_eq_right hj, ite_eq_left hX, hr, Option.map_some]
    · rw [ite_eq_right hX] at J8 h9 hf
      refine ⟨q', N4, ?_, m8, t8, w4, J8, by rw [← hje]; exact hWW, by rw [← hje]; exact hf⟩
      simp only [ty, hp, hq, hp', hq', Option.bind_eq_bind, Option.bind_some, ite_eq_right hj, ite_eq_right hX]
  | .letE s w' v b, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have r1 : bget x (u i + 1) = u s := by
      have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
    obtain ⟨hxv, hln⟩ := let_pos hx
    have hxb := drop_shift hxv
    obtain ⟨hs, _, hnv, hnb'⟩ := hnb
    have lv := ser_pos v; have lb := ser_pos b
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        if X = .num then k5 t (u ts.length) (pre ++ N.map u) (u i) 5 (u w)
        else k4 t (u ts.length) 9 (u s) (cd X) (pre ++ N.map u) (u (i + 3)) (cd .num) (u i) := by
      unfold k8
      rw [tag_rd hx (by omega), r1]
      simp only [hdr, List.getD_cons_zero, u3, u_add]; cases X <;> rfl
    by_cases hX : X = .num
    · rw [e8, ite_eq_left hX] at h1; exact absurd h1 go_5
    obtain ⟨t0, I2, e4⟩ := I.k4 (by omega) 9 (u s) (cd X) (i + 3) i .num
    rw [e8, ite_eq_right hX, e4] at h1 e
    obtain ⟨p, N1, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok v I2 hxv hnv (by omega) h1
    have h2 := ge_of h1 f1
    obtain ⟨m2, hpa, J2, f2⟩ := let_step hs J1 h2
    have h3 := ge_of h2 f2
    have hw1 : w1 < i + 3 + v.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, N2, hq, m3, t3, w2, J3, W2, f3⟩ := ty_ok b J2 hxb hnb' hw1 h3
    have hj : i + 3 + v.ser.length + b.ser.length = i + (Nd.letE s w' v b).ser.length := by omega
    have hWW := W1.app W2 (i := i) (by omega) (by omega) (by omega)
    refine ⟨q, N2, ?_, m3, t3, w2, J3, ?_, by rw [← hj]; exact e.trans (f1.trans (f2.trans f3))⟩
    · simp only [ty, hp, Option.bind_eq_bind, Option.bind_some, hX, hpa, or_false, ite_false, hq]
    · rw [← hj]; exact hWW.top (Nat.le_refl i) (by omega) w
  | .pair cs, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have r1 : bget x (u i + 1) = u cs.length := by
      have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
    have hln : (Nd.pair cs).ser.length = 2 + (serL cs).length := by simp [Nd.ser]; omega
    have hxa : x.drop (i + 2) = serL cs ++ r := drop_shift (l1 := [6, u cs.length]) (by rw [hx]; simp [Nd.ser, toU])
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        k6 t (u ts.length) (pre ++ N.map u) (u (i + 2)) (u w) (u cs.length) (cd X) (cd X) := by
      unfold k8; rw [tag_rd hx (by omega), r1]; simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨hX, t1, J1, e6⟩ := k6_ok I ht h1
    rw [e6] at h1 e
    obtain ⟨_, N', hN, m2, t2, w2, J2, W2, f2⟩ := tys_ok cs J1 hxa hnb.2 (by omega) h1
    refine ⟨.u, N', by simp only [ty, ite_eq_right hX, hN, Option.map_some], m2, t2, w2, J2, ?_, by rw [hln, ← Nat.add_assoc]; exact e.trans f2⟩
    rw [hln, ← Nat.add_assoc]
    simpa only [ev, Bool.false_or] using (W.nil i w).app W2 (i := i) (Nat.le_refl i) (by omega) (by omega)
  | .call id as, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    obtain ⟨hid, hal, hnl⟩ := hnb
    have r1 : bget x (u i + 1) = u id := by
      have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
    have r2 : bget x (u i + 2) = u as.length := by
      have := rdh hx (by omega) (k := 2) (by simp [hdr]); rw [u2, u_add]; simpa [hdr] using this
    have hln : (Nd.call id as).ser.length = 3 + (serL as).length := by simp [Nd.ser]; omega
    have hxa : x.drop (i + 3) = serL as ++ r := drop_shift (l1 := [8, u id, u as.length]) (by rw [hx]; simp [Nd.ser, toU])
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        if ks.getD id 0 == 1 then
          (if X = .nat then k5 t (u ts.length) (pre ++ N.map u) (u i) 5 (u w)
           else if u as.length == 0 then k5 t (u ts.length) (pre ++ N.map u) (u i) 5 (u w)
           else k4 (u27 t (u ts.length) 10 (u as.length - 1) (cd .u)) (u ts.length + 1) 11 0 0 (pre ++ N.map u) (u (i + 3)) (cd .nat) (u w))
        else k6 t (u ts.length) (pre ++ N.map u) (u (i + 3)) (u w) (u as.length) (cd X) (cd .u) := by
      unfold k8 k7; rw [tag_rd hx (by omega), r1, r2, K id hid]
      simp only [hdr, List.getD_cons_zero, u3, u_add]; cases X <;> rfl
    rw [e8] at h1 e
    by_cases hk : (ks.getD id 0 == 1) = true
    · rw [ite_eq_left hk] at h1 e
      by_cases hX : X = .nat
      · rw [ite_eq_left hX] at h1; exact absurd h1 go_5
      rw [ite_eq_right hX] at h1 e
      cases as with
      | nil => exact absurd h1 go_5
      | cons c cs =>
        have e0 : (u (c :: cs).length == 0) = false := by
          rw [u0, u_beq (by omega) (by omega)]; simp
        have hl1 : u (c :: cs).length - 1 = u cs.length := by
          rw [u1, u_sub (by simp) (by omega)]; rfl
        rw [ite_eq_right (kne e0), hl1, len1 ts (10, u cs.length, cd .u)] at h1 e
        obtain ⟨I1, l1⟩ := I.push (by omega) 10 (u cs.length) (cd .u)
        obtain ⟨t0, I2, e4⟩ := I1.k4 (by omega) 11 0 0 (i + 3) w .nat
        rw [e4] at h1 e
        have hsl : (serL (c :: cs)).length = c.ser.length + (serL cs).length := by simp [serL]
        have lc := ser_pos c
        have hx1 : x.drop (i + 3) = c.ser ++ (serL cs ++ r) := by rw [hxa]; simp [serL]
        obtain ⟨p, N1, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok c I2 hx1 hnl.1 (by omega) h1
        have h2 := ge_of h1 f1
        obtain ⟨m2, J2, f2⟩ := cnt_step J1 h2
        have h3 := ge_of h2 f2
        have hw1 : w1 < i + 3 + c.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
        obtain ⟨_, N2, hN2, m3, t3, w3, J3, W3, f3⟩ := tys_ok cs J2 (drop_shift hx1) hnl.2 hw1 h3
        have hj : i + 3 + c.ser.length + (serL cs).length = i + (Nd.call id (c :: cs)).ser.length := by omega
        refine ⟨.u, N2, ?_, m3, t3, w3, J3, ?_, by rw [← hj]; exact e.trans (f1.trans (f2.trans f3))⟩
        · simp only [ty, ite_eq_right hX, hk, tys, hp, Option.bind_eq_bind, Option.bind_some, ite_true, true_or, hN2, Option.map_some]
        · rw [← hj]; simpa only [ev, evs] using W1.app W3 (i := i) (by omega) (by omega) (by omega)
    · rw [ite_eq_right hk] at h1 e
      obtain ⟨hX, t1, J1, e6⟩ := k6_ok (Y := .u) I ht h1
      rw [e6] at h1 e
      obtain ⟨_, N', hN, m2, t2, w2, J2, W2, f2⟩ := tys_ok as J1 hxa hnl (by omega) h1
      have hk' : (ks.getD id 0 == 1) = false := by simpa using hk
      refine ⟨.u, N', by simp only [ty, ite_eq_right hX, hk', hN, Option.map_some], m2, t2, w2, J2, ?_,
        by rw [hln, ← Nat.add_assoc]; exact e.trans f2⟩
      rw [hln, ← Nat.add_assoc]
      simpa only [ev, Bool.false_or] using (W.nil i w).app W2 (i := i) (Nat.le_refl i) (by omega) (by omega)
  | .prim p as, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have r1 : bget x (u i + 1) = u p := by
      have := tag1_rd hx (by omega) (by simp [hdr]); simpa [hdr] using this
    have hln : (Nd.prim p as).ser.length = 2 + (serL as).length := by simp [Nd.ser]; omega
    have hxa : x.drop (i + 2) = serL as ++ r := drop_shift (l1 := [9, u p]) (by rw [hx]; simp [Nd.ser, toU])
    obtain ⟨hp32, har, hnl⟩ := hnb
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        if u p == 1 then k5 t (u ts.length) (pre ++ N.map u) (u (i + 2)) (k2 (cd X) 2) (u w)
        else k6 t (u ts.length) (pre ++ N.map u) (u (i + 2)) (u w) (g33 (u p)) (cd X) 3 := by
      unfold k8; rw [tag_rd hx (by omega), r1]; simp only [hdr, List.getD_cons_zero, u2, u_add]; rfl
    rw [e8] at h1 e
    have hp1 : (u p == 1) = decide (p = 1) := by rw [u1, u_beq (by omega) (by omega)]
    by_cases hp : p = 1
    · have : (u p == 1) = true := by rw [hp1]; simpa using hp
      rw [ite_eq_left this] at h1 e
      have has : as = [] := by
        subst hp; have : (g33 (Nat.toUInt64 1)).toNat = 0 := by decide
        rw [this] at har; exact List.eq_nil_of_length_eq_zero har
      subst has
      rw [show k2 (cd X) 2 = match fit X .nat with | some r => cd r | none => 5 from k2_ok X .nat] at h1 e
      obtain ⟨r', hr⟩ := go_opt h1
      refine ⟨r', N, by simp only [ty, ite_eq_left hp, hr, Option.bind_some, tys, Option.map_some], m, t, w, I, Or.inr ⟨rfl, rfl⟩, ?_⟩
      rw [e, hr]; rfl
    · have : (u p == 1) = false := by rw [hp1]; simpa using hp
      rw [ite_eq_right (kne this)] at h1 e
      have hg : g33 (u p) = u as.length := by
        rw [har]; exact (UInt64.ofNat_toNat (x := g33 p.toUInt64)).symm
      rw [hg] at h1 e
      obtain ⟨hX, t1, J1, e6⟩ := k6_ok (Y := .u) I ht h1
      rw [show (3 : UInt64) = cd .u from rfl, e6] at h1 e
      obtain ⟨_, N', hN, m2, t2, w2, J2, W2, f2⟩ := tys_ok as J1 hxa hnl (by omega) h1
      have hf : fit X .u = some .u := by cases X <;> first | rfl | exact absurd rfl hX
      refine ⟨.u, N', by simp only [ty, ite_eq_right hp, hf, Option.bind_some, hN, Option.map_some], m2, t2, w2, J2, ?_,
        by rw [hln, ← Nat.add_assoc]; exact e.trans f2⟩
      rw [hln, ← Nat.add_assoc]
      simpa only [ev, Bool.false_or] using (W.nil i w).app W2 (i := i) (Nat.le_refl i) (by omega) (by omega)
  | .loop z s, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.loop z s).ser.length = 1 + z.ser.length + s.ser.length := by simp [Nd.ser]; omega
    have hxz : x.drop (i + 1) = z.ser ++ (s.ser ++ r) := drop_shift (l1 := [10]) (by rw [hx]; simp [Nd.ser])
    have hxs := drop_shift hxz
    have lz := ser_pos z; have ls := ser_pos s
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        k6 t (u ts.length) (pre ++ N.map u) (u (i + 1)) (u w) (u 2) (cd X) (cd .u) := by
      unfold k8; rw [tag_rd hx (by omega)]; simp only [hdr, List.getD_cons_zero, u1, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨hX, t1, J1, e6⟩ := k6_ok I ht h1
    rw [e6] at h1 e
    obtain ⟨_, m1, t2, J2, f1⟩ := seq_step (k := 2) (by omega) J1 h1
    have h2 := ge_of h1 f1
    obtain ⟨p, N1, hp, m2, t3, w1, J3, W1, f2⟩ := ty_ok z J2 hxz hnb.1 (by omega) h2
    have h3 := ge_of h2 f2
    obtain ⟨_, m3, t4, J4, f3⟩ := seq_step (k := 1) (by omega) J3 h3
    have h4 := ge_of h3 f3
    have hw1 : w1 < i + 1 + z.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨q, N2, hq, m4, t5, w2, J5, W2, f4⟩ := ty_ok s J4 hxs hnb.2 hw1 h4
    have h5 := ge_of h4 f4
    obtain ⟨_, m5, t6, J6, f5⟩ := seq_step (k := 0) (by omega) J5 h5
    have hj : i + 1 + z.ser.length + s.ser.length = i + (Nd.loop z s).ser.length := by omega
    refine ⟨.u, N2, by simp only [ty, ite_eq_right hX, hp, hq, Option.bind_some, Option.map_some], m5, t6, w2, J6, ?_,
      by rw [← hj]; exact e.trans (f1.trans (f2.trans (f3.trans (f4.trans f5))))⟩
    rw [← hj]; exact W1.app W2 (i := i) (by omega) (by omega) (by omega)
  | .cont e0, n, t, ts, N, i, w, X, r, I, hx, hnb, hw, h => by
    obtain ⟨m, ht, hts, hb, e⟩ := node_step I h
    have h1 := ge_of h e
    have hcl := drop_len hx (ser_pos _)
    have hln : (Nd.cont e0).ser.length = 1 + e0.ser.length := by simp [Nd.ser]; omega
    have hxz : x.drop (i + 1) = e0.ser ++ r := drop_shift (l1 := [11]) (by rw [hx]; simp [Nd.ser])
    have lz := ser_pos e0
    have e8 : k8 x d t (u ts.length) (pre ++ N.map u) (u pre.length) (u i) (cd X) (u w) =
        k6 t (u ts.length) (pre ++ N.map u) (u (i + 1)) (u w) (u 1) (cd X) (cd .u) := by
      unfold k8; rw [tag_rd hx (by omega)]; simp only [hdr, List.getD_cons_zero, u1, u_add]; rfl
    rw [e8] at h1 e
    obtain ⟨hX, t1, J1, e6⟩ := k6_ok I ht h1
    rw [e6] at h1 e
    obtain ⟨_, m1, t2, J2, f1⟩ := seq_step (k := 1) (by omega) J1 h1
    have h2 := ge_of h1 f1
    obtain ⟨p, N1, hp, m2, t3, w1, J3, W1, f2⟩ := ty_ok e0 J2 hxz hnb.2 (by omega) h2
    have h3 := ge_of h2 f2
    obtain ⟨_, m3, t4, J4, f3⟩ := seq_step (k := 0) (by omega) J3 h3
    refine ⟨.u, N1, by simp only [ty, ite_eq_right hX, hp, Option.map_some], m3, t4, w1, J4, ?_,
      by rw [hln, ← Nat.add_assoc]; exact e.trans (f1.trans (f2.trans f3))⟩
    rw [hln, ← Nat.add_assoc]
    simpa only [ev, Bool.false_or] using (W.nil i w).app W1 (i := i) (Nat.le_refl i) (by omega) (by omega)
/-- the same for fields or arguments -/
theorem tys_ok : ∀ (cs : List Nd) {n : Nat} {t : Buf} {ts : List T3} {N : List Nat} {i w : Nat} {X r0 : T} {r : Buf},
    Inv (ts ++ [(10, u cs.length, cd X)]) t pre N → x.drop i = serL cs ++ r → NBL np cs → w < i →
    (go n x d (u pre.length) (rs pre (ts ++ [(10, u cs.length, cd X)]) t N i w r0)).1 = 1 →
    (r0 = .u ∨ r0 = .um) ∧ ∃ N', tys ks N X false cs = some N' ∧
      Post n x d pre ts (rs pre (ts ++ [(10, u cs.length, cd X)]) t N i w r0) (evs cs) i (i + (serL cs).length) w .u N'
  | [], n, t, ts, N, i, w, X, r0, r, I, hx, hnb, hw, h => by
    obtain ⟨hr, m, t', J, e⟩ := seq_step (k := 0) (by omega) I h
    exact ⟨hr, N, rfl, m, t', w, J, Or.inr ⟨rfl, rfl⟩, e⟩
  | c :: cs, n, t, ts, N, i, w, X, r0, r, I, hx, hnb, hw, h => by
    have hsl : (serL (c :: cs)).length = c.ser.length + (serL cs).length := by simp [serL]
    have lc := ser_pos c
    have hcl := drop_len hx (by omega)
    have hx1 : x.drop i = c.ser ++ (serL cs ++ r) := by rw [hx]; simp [serL]
    have := len_le_serL cs
    obtain ⟨hr, m, t', J, e⟩ := seq_step (k := cs.length + 1) (by omega) I h
    have h1 := ge_of h e
    obtain ⟨p, N1, hp, m1, t1, w1, J1, W1, f1⟩ := ty_ok c J hx1 hnb.1 hw h1
    have h2 := ge_of h1 f1
    have hw1 : w1 < i + c.ser.length := by rcases W1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
    obtain ⟨hp', N2, hN2, m2, t2, w2, J2, W2, f2⟩ := tys_ok cs J1 (drop_shift hx1) hnb.2 hw1 h2
    refine ⟨hr, N2, ?_, m2, t2, w2, J2, ?_, ?_⟩
    · simp only [tys, hp, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false, false_or, ite_eq_left hp', hN2]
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

/-- `k11`: the kinds -/
theorem k11_ok {x : Buf} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (q : List DefA) (D : Buf) (i : Nat),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → 0 < i → i ≤ x.length →
    (k11 n x D (u i)).2 = 1 → (k11 n x D (u i)).1 = D ++ q.map fun df => u df.kind
  | 0, _, _, _, _, _, _, _, h => absurd h (show (0 : UInt64) ≠ 1 by decide)
  | n + 1, [], D, i, hx, _, _, hil, _ => by rw [k11, ite_eq_right (end_of hxl hil hx)]; simp
  | n + 1, df :: q, D, i, hx, hdb, hi, hil, h => by
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    obtain ⟨hcl, hlt, r0, r4, hx6, r21, e6, e1⟩ := def_rd hx1 hxl
    have hnb := (hdb df (by simp)).2.2.2.2.2
    have hl := ser_def_len df
    rw [k11] at h ⊢
    zeta_at at h ⊢
    rw [ite_eq_left hlt, r0, ite_eq_left (show ((20 : UInt64) == 20) = true from rfl), e6] at h ⊢
    rcases u15_ok (by omega) hx6 hnb with h15 | ⟨h15, -⟩
    · rw [h15, ite_eq_left (show ((0 : UInt64) == 0) = true from rfl)] at h
      exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    have hne : (u (i + 6 + df.body.ser.length) == 0) = false := by
      rw [u0, u_beq (by omega) (by omega)]; exact decide_eq_false (by omega)
    rw [h15, ite_eq_right (kne hne), r21, ite_eq_left (show ((21 : UInt64) == 21) = true from rfl), r4, e1] at h ⊢
    rw [k11_ok hxl n q _ _ hx2 (fun d hd => hdb d (by simp [hd])) (by omega) hcl h]
    simp [bpush]

/-- the end of the walk -/
theorem go_end {n : Nat} {x d t pre : Buf} {N : List Nat} {c w : Nat} {r : T} (I : Inv [] t pre N)
    (h : (go n x d (u pre.length) (rs pre [] t N c w r)).1 = 1) :
    (pre ++ N.map u).length < 2 ^ 40 ∧ go n x d (u pre.length) (rs pre [] t N c w r) = (1, (u c, (t, pre ++ N.map u))) := by
  cases n with
  | zero => rw [go_zero] at h; exact absurd h (by decide)
  | succ n =>
    have ht := I.tl; have hb := I.bl
    rw [go_succ] at h ⊢
    by_cases h1 : bsize t < 1099511627776
    case neg => rw [ite_eq_right h1] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    by_cases h2 : bsize (pre ++ N.map u) < 1099511627776
    case neg => rw [ite_eq_left h1, ite_eq_right h2] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), ite_eq_right (cd_lt r),
      ite_eq_left (show (u ([] : List T3).length == 0) = true from rfl)]
    rw [bsize_u, show (1099511627776 : UInt64) = u (2 ^ 40) from rfl, u_lt' (by omega) (by omega)] at h2
    exact ⟨h2, rfl⟩

/-- `k12`: every def passes -/
theorem k12_ok {x d : Buf} {ks : List Nat} (hxl : x.length < 2 ^ 23)
    (K : ∀ i, i < 2 ^ 32 → (bget d (u i) == 1) = (ks.getD i 0 == 1)) : ∀ (n : Nat) (q : List DefA) (i : Nat) (t b : Buf),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → 0 < i → t.length < 2 ^ 62 → b.length < 2 ^ 41 →
    (k12 n x d t b (u i)).1 = 1 → ∀ df ∈ q, (natsD ks df).isSome = true
  | 0, _, _, _, _, _, _, _, _, _, h => absurd h (show (0 : UInt64) ≠ 1 by decide)
  | n + 1, [], _, _, _, _, _, _, _, _, _ => by simp
  | n + 1, df :: q, i, t, b, hx, hdb, hi, ht, hb, h => by
    obtain ⟨hx1, hx2⟩ := drop_defs hx
    obtain ⟨hcl, hlt, -, r4, hx6, r21, e6, e1⟩ := def_rd hx1 hxl
    obtain ⟨-, -, -, hk, -, hnb⟩ := hdb df (by simp)
    have hl := ser_def_len df
    let N : List Nat := if df.kind = 1 then [0] else []
    have eb : (if bget x (u i + 4) == 1 then bpush b 0 else b) = b ++ N.map u := by
      rw [r4, u1, u_beq (by omega) (by omega)]
      by_cases h1 : df.kind = 1
      · simp only [N, h1, decide_true, ite_true]; rfl
      · simp only [N, h1, decide_false, Bool.false_eq_true, ite_false, List.map_nil, List.append_nil]
    rw [k12, ite_eq_left hlt] at h
    zeta_at at h
    rw [eb, e6] at h
    have hI : Inv [] t b N := by
      refine ⟨by simp [encT], ht, ?_, ?_⟩
      · have : N.length ≤ 1 := by simp only [N]; split <;> simp
        simp only [List.length_append, List.length_map]; omega
      · intro s hs; simp only [N] at hs; split at hs
        · simp only [List.mem_singleton] at hs; omega
        · simp at hs
    have hg : k10 1073741824 x d t 0 (b ++ N.map u) (bsize b) (u (i + 6)) 0 3 0 =
        go 1073741824 x d (u b.length) (vs b [] t N (i + 6) 0 .u) := rfl
    rw [hg] at h
    by_cases hok : (go 1073741824 x d (u b.length) (vs b [] t N (i + 6) 0 .u)).1 = 1
    rotate_left
    · exfalso; revert h hok
      generalize go 1073741824 x d (u b.length) (vs b [] t N (i + 6) 0 .u) = R
      obtain ⟨ok, e, t1, b1⟩ := R
      intro h hok; iota_only at h
      rw [ite_eq_right (by simpa using hok)] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    obtain ⟨T, N', hty, m, t', w', J, -, hf⟩ := ty_ok hxl K df.body hI hx6 hnb (by omega) hok
    obtain ⟨hb', he⟩ := go_end J (ge_of hok hf)
    rw [hf, he] at h
    iota_only at h
    rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl), r21, ite_eq_left (show ((21 : UInt64) == 21) = true from rfl)] at h
    by_cases h96 : (u96 16777216 x (u (i + 6)) 1 == 1) = true
    rotate_left
    · rw [ite_eq_right h96] at h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
    rw [ite_eq_left h96, e1] at h
    have hnil : NumSpec.nilOk (2 ^ 24) df.body = true := u96_body (np := df.npw) hxl hx6 hnb (by omega) (by omega) (by simpa using h96)
    have ih := k12_ok hxl K n q _ t' _ hx2 (fun d hd => hdb d (by simp [hd])) (by omega) J.tl
      (by simp only [bpush, List.length_append, List.length_singleton] at hb' ⊢; omega) h
    intro df' hdf'
    simp only [List.mem_cons] at hdf'
    rcases hdf' with rfl | hdf'
    · unfold natsD; rw [ite_eq_left hnil]; simp only [N] at hty; rw [hty]; rfl
    · exact ih df' hdf'

theorem len_le_ser : ∀ p : List DefA, p.length ≤ (p.flatMap DefA.ser).length
  | [] => by simp
  | df :: p => by have := len_le_ser p; simp [DefA.ser] at this ⊢; omega

theorem u11_ok (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hlen : (serialize p).length < 2 ^ 64) :
    (u11 (serialize p)).1 = 1 → p.all (numOkD (p.map (·.kind))) = true ∧ (serialize p).length < 2 ^ 23 := by
  unfold u11
  rw [ite_eq_left (by show (bget (2 :: p.flatMap DefA.ser) 0 == 2) = true; rfl)]
  by_cases hs : bsize (serialize p) < 8388608
  rotate_left
  · rw [ite_eq_right hs]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  rw [ite_eq_left hs]
  have hxl : (serialize p).length < 2 ^ 23 := by
    rw [bsize_u, show (8388608 : UInt64) = u (2 ^ 23) from rfl, u_lt' hlen (by omega)] at hs; exact hs
  have hx1 : (serialize p).drop 1 = p.flatMap DefA.ser := by simp [serialize]
  have hk := k11_ok hxl 16777216 p bnew 1 hx1 hdb (by omega) (by simp [serialize])
  rw [show u 1 = 1 from rfl] at hk
  generalize k11 16777216 (serialize p) bnew 1 = V at hk ⊢
  obtain ⟨d, ok⟩ := V
  iota_only
  by_cases hok : ok = 1
  rotate_left
  · rw [ite_eq_right (by simpa using hok)]; intro h; exact absurd h (show (0 : UInt64) ≠ 1 by decide)
  subst hok
  rw [ite_eq_left (show ((1 : UInt64) == 1) = true from rfl)]
  have hd := hk rfl; simp only [bnew, List.nil_append] at hd
  subst hd
  have K : ∀ i, i < 2 ^ 32 → (bget (p.map fun df => u df.kind) (u i) == 1) = ((p.map (·.kind)).getD i 0 == 1) := by
    intro i hi
    rw [bget_u _ (by omega)]
    by_cases h : i < p.length
    · have hdk := (hdb p[i] (List.getElem_mem h)).2.2.2.1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]
      rw [u1, u_beq (by omega) (by omega)]; rfl
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.map_none, Option.getD_none]
      rfl
  intro h
  refine ⟨?_, hxl⟩
  rw [List.all_eq_true]
  exact k12_ok hxl K 16777216 p 1 bnew bnew hx1 hdb (by omega) (by simp [bnew]) (by simp [bnew]) h

/-- `u126`: every node of every def is `openN` -/
theorem u126_ok {x : Buf} (hxl : x.length < 2 ^ 23) : ∀ (n : Nat) (q : List DefA) (i : Nat),
    x.drop i = q.flatMap DefA.ser → (∀ df ∈ q, Templates.DB df) → u126 n x (u i) = 1 →
    (q.all fun d => (nodes (2 ^ 24) d.body).all (openN (2 ^ 24))) = true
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
    have hb := u125_ok hxl (2 ^ 24) 16777216 [(df.body, 2 ^ 24)] _ (i + 6) (by simpa [serL] using hx6)
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨hnb, by simp only; omega⟩) (by omega)
      (by rw [show u [(df.body, 2 ^ 24)].length = 1 from rfl]; simpa using g)
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hb
    rcases u15_ok (by omega) hx6 hnb with h15 | ⟨h15, _⟩
    · rw [h15, ite_eq_left (by decide)] at h; exact absurd h n01
    rw [h15] at h
    by_cases hq : (u (i + 6 + df.body.ser.length) == 0) = true
    · rw [ite_eq_left hq] at h; exact absurd h n01
    rw [ite_eq_right hq, e1] at h
    rw [List.all_cons, hb, u126_ok hxl n q _ hx2 (fun d hd => hdb d (by simp [hd])) h]; rfl

/-- `u127`: no let with a written type has an open value -/
theorem u127_ok (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hxl : (serialize p).length < 2 ^ 23)
    (h : u127 (serialize p) = 1) : openP (2 ^ 24) p = true := by
  cases p with
  | nil => rfl
  | cons d q =>
    simp only [openP]
    by_cases hid : isId d.body = true
    case neg => simp [hid]
    have hx : (serialize (d :: q)).drop 1 = (d :: q).flatMap DefA.ser := by simp [serialize]
    have hx1 := drop_defs hx
    obtain ⟨-, -, -, -, hx6, -, -, -⟩ := def_rd hx1.1 hxl
    have hb : d.body = .loc 0 1 := by revert hid; unfold isId; split <;> simp_all
    rw [hb] at hx6
    have a7 : bget (serialize (d :: q)) 7 = 2 := by
      have := rdh hx6 (by omega) (k := 0) (by simp [hdr]); simp [hdr] at this; exact this
    have a8 : bget (serialize (d :: q)) 8 = 0 := by
      have := rdh hx6 (by omega) (k := 1) (by simp [hdr]); simp [hdr] at this; exact this
    have a9 : bget (serialize (d :: q)) 9 = 1 := by
      have := rdh hx6 (by omega) (k := 2) (by simp [hdr]); simp [hdr] at this; exact this
    unfold u127 at h
    rw [a7, a8, a9, ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide)] at h
    rw [u126_ok hxl 16777216 (d :: q) 1 hx hdb h, Bool.or_true]

/-- **the number rule's code is sound**: if `C.u10` accepts the serialized program, every def's plain numbers mean what Lean's mean
(`NumSpec.numOkP`), and `C.u10` returns its input unchanged -/
theorem u10_sound (p : List DefA) (hdb : ∀ d ∈ p, Templates.DB d) (hlen : (serialize p).length < 2 ^ 64)
    (h : C.u10 (serialize p) ≠ []) : numOkP p = true ∧ C.u10 (serialize p) = serialize p := by
  have hk := u11_ok p hdb hlen
  unfold C.u10 at h ⊢
  generalize u11 (serialize p) = V at h hk ⊢
  obtain ⟨ok, b⟩ := V
  iota_only at h ⊢
  by_cases h1 : (ok == 1) = true
  · rw [ite_eq_left h1] at h ⊢
    obtain ⟨hty, hxl⟩ := hk (by simpa using h1)
    by_cases h2 : (u127 (serialize p) == 1) = true
    · rw [ite_eq_left h2]
      exact ⟨by unfold numOkP; rw [hty, u127_ok p hdb hxl (by simpa using h2)]; rfl, rfl⟩
    · rw [ite_eq_right h2] at h; exact absurd rfl h
  · rw [ite_eq_right h1] at h; exact absurd rfl h

end NumP
