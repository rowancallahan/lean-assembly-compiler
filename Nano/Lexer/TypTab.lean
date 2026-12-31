/- Nano/Lexer/TypTab: a new structure or def in the tables (`t252`; `World`, `Glob`). -/
import Nano.Lexer.TypFlds
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### one more structure changes nothing for the others -/
theorem row_old {s : S} {c : Nat} (h : c < ss.length + 5) : row (ss ++ [s]) c = row ss c := by
  unfold row; split
  · rfl
  · rw [List.getElem?_append_left (by omega)]
theorem row_new {s : S} : row (ss ++ [s]) (ss.length + 5) = some s := by simp [row]
theorem TyR.more {c : Nat} {q p : UInt64} (h : TyR P c q) : TyR (P ++ [p]) c q :=
  h.imp id fun ⟨a, b⟩ => ⟨a, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 b).1]; exact b⟩
theorem TyR.old {c : Nat} {q : UInt64} (hl : P.length = ss.length) (h : TyR P c q) : c < ss.length + 5 := by
  rcases h with h | ⟨a, b⟩
  · have := h.lt; omega
  · have := (List.getElem?_eq_some_iff.1 b).1; omega
theorem Rows.mono {α} {R R' : α → UInt64 → UInt64 → Prop} {a b l} (h : ∀ f x p, R f x p → R' f x p) (H : Rows R u a b l) : Rows R' u a b l := by
  induction H with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons h1 (h _ _ _ h2) ih
theorem FldR.more (hl : P.length = ss.length) {s : S} {p : UInt64} {f : Fld} {x q : UInt64} (h : FldR t ss P f x q) : FldR t (ss ++ [s]) (P ++ [p]) f x q :=
  ⟨h.1, h.2.1, h.2.2.1.more, by rw [h.2.2.2]; unfold valW; rw [row_old (h.2.2.1.old hl)]⟩
theorem TyRow.more (hl : P.length = ss.length) {s : S} {p : UInt64} {c : Nat} {q : UInt64} (hc : c < ss.length + 5) (h : TyRow t ss P u c q) : TyRow t (ss ++ [s]) (P ++ [p]) u c q := by
  obtain ⟨a1, a2, a3, a, b, a0, b1, b2, b3, h1, h2, h3, h4⟩ := h
  refine ⟨a1, a2, a3, a, b, a0, b1, b2, b3, h1, h2, ?_, ?_⟩
  · have : flds (ss ++ [s]) c = flds ss c := by unfold flds; rw [row_old hc]
    rw [this]; exact h3.mono fun _ _ _ h => h.more hl
  · have e1 : tyW (ss ++ [s]) c = tyW ss c := by unfold tyW; rw [row_old hc]
    have e2 : valT (ss ++ [s]) c = valT ss c := by unfold valT; rw [row_old hc]
    have e3 : splT (ss ++ [s]) c = splT ss c := by unfold splT; rw [row_old hc]
    rw [e1, e2, e3]; exact h4

theorem codeOf_app {s : S} {n : W} : codeOf (ss ++ [s]) n = if s.name = n then some (ss.length + 5) else codeOf ss n := by
  simp only [codeOf, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.findIdx?_cons, List.length_append, List.length_singleton]
  by_cases h : s.name = n
  · simp [h]
  · simp only [h, beq_iff_eq, ite_false, Option.map_map]
    cases e : ss.reverse.findIdx? fun s => s.name == n with
    | none => rfl
    | some k =>
      have := (List.findIdx?_eq_some_iff_getElem.1 e).1; rw [List.length_reverse] at this
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq]; omega
theorem DefR.more {d : D} {q p : UInt64} (h : DefR P u d q) : DefR (P ++ [p]) u d q := by
  obtain ⟨h, x, p', a, b, h1, h2, h3⟩ := h
  exact ⟨h, x, p', a, b, h1, h2.more, h3.mono fun _ _ _ h => h.more⟩
theorem Glob.newS {s : S} {p h x r : UInt64} {g} (hl : P.length = ss.length) (G : Glob ss P ds u g) (hd : ds.find? (fun d => d.name == s.name) = none) (A : At u p.toNat [h, x, 2, r]) :
    Glob (ss ++ [s]) (P ++ [p]) ds u ((s.name, p) :: g) := by
  intro n
  have T : TyR (P ++ [p]) (ss.length + 5) p := .inr ⟨by omega, by simp [← hl]⟩
  by_cases e : n = s.name
  · subst e
    refine ⟨fun q hq => .inr ⟨ss.length + 5, by rw [codeOf_app]; simp, ?_, by omega, hd, ?_⟩, fun h => by simp at h⟩
    · simp at hq; subst hq; exact T
    · simp at hq; subst hq; exact ⟨h, x, r, A⟩
  · have E : codeOf (ss ++ [s]) n = codeOf ss n := by
      rw [codeOf_app]; simp [Ne.symm e]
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
theorem Kds.newS {n : W} {p h x : UInt64} {g} (K : Kds P u g) (A : At u p.toNat [h, x, 2]) : Kds (P ++ [p]) u ((n, p) :: g) := by
  refine ⟨fun m q hq => ?_, fun k q hk => ?_⟩
  · rcases List.mem_cons.1 hq with e | hq
    · injection e with _ e; subst e; exact .inl ⟨P.length, by simp⟩
    · exact (K.1 m q hq).imp (fun ⟨k, h⟩ => ⟨k, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h⟩) id
  · rcases Nat.lt_or_ge k P.length with h' | h'
    · rw [List.getElem?_append_left h'] at hk
      obtain ⟨m, a, b, h1, h2⟩ := K.2 k q hk; exact ⟨m, a, b, List.mem_cons_of_mem _ h1, h2⟩
    · rw [List.getElem?_append_right h'] at hk
      have : q = p := by
        rcases Nat.lt_or_ge 0 (k - P.length) with h | h
        · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
        · rw [show k - P.length = 0 by omega] at hk; simpa using hk.symm
      subst this; exact ⟨n, h, x, by simp, A⟩
theorem Kds.newD {n : W} {p h x y : UInt64} {g} (K : Kds P u g) (A : At u p.toNat [h, x, y]) (hy : y ≠ 2) : Kds P u ((n, p) :: g) := by
  refine ⟨fun m q hq => ?_, fun k q hk => ?_⟩
  · rcases List.mem_cons.1 hq with e | hq
    · injection e with _ e; subst e; exact .inr ⟨h, x, y, A, hy⟩
    · exact K.1 m q hq
  · obtain ⟨m, a, b, h1, h2⟩ := K.2 k q hk; exact ⟨m, a, b, List.mem_cons_of_mem _ h1, h2⟩
/-- a new row in front of the scope -/
theorem Scope.newG {ss' : List S} {P' : List UInt64} {ds' : List D} {h x p y z : UInt64} {n : W} (S0 : Scope t ss P ds u h []) (le : h.toNat + 4 ≤ p.toNat) (N : Nm t x n) (A : At u p.toNat [h, x, y, z])
    (G' : ∀ g, Glob ss P ds u g → Kds P u g → Glob ss' P' ds' u ((n, p) :: g) ∧ Kds P' u ((n, p) :: g)) : Scope t ss' P' ds' u p [] := by
  obtain ⟨l, g, C, L, G, K⟩ := S0
  cases L
  exact ⟨[], (n, p) :: g, .cons (by omega) le (At.left (b := [y, z]) A) N C, .nil, G' g G K⟩

theorem Rows.mem {α} {R : α → UInt64 → UInt64 → Prop} {a b : UInt64} {l : List α} (H : Rows R u a b l) : ∀ f ∈ l, ∃ x p, R f x p := by
  induction H with
  | nil => simp
  | cons _ h _ ih => intro f hf; rcases List.mem_cons.1 hf with rfl | hf; exact ⟨_, _, h⟩; exact ih f hf
/-! ### the row of a new type -/
/-- the last one, or an old one -/
theorem snoc_at {α : Type} {l : List α} {y z : α} {k : Nat} (hk : (l ++ [y])[k]? = some z) : (k < l.length ∧ l[k]? = some z) ∨ (k = l.length ∧ z = y) := by
  rcases Nat.lt_or_ge k l.length with h | h
  · rw [List.getElem?_append_left h] at hk; exact .inl ⟨h, hk⟩
  · rw [List.getElem?_append_right h] at hk
    rcases Nat.lt_or_ge 0 (k - l.length) with h' | h'
    · rw [List.getElem?_eq_none (by simp; omega)] at hk; cases hk
    · have e : k = l.length := by omega
      subst e; simp at hk; exact .inr ⟨rfl, hk.symm⟩
/-- the tables with the type `s`, whose row, field rows, templates and constructor rows are in `w` -/
theorem newT (Wd : World t ss P u) {h x p fa b p0 p1 p2 p3 c0 c1 : UInt64} (Sc : Scope t ss P ds u h []) {w : W} {s : S} (x0 : x ≠ 0) (N : Nm t x s.name) (hd : ds.find? (fun d => d.name == s.name) = none)
    (h47 : 60 ≤ u.length) (hp : u.length ≤ p.toNat) (A : At (u ++ w) p.toNat [h, x, 2, p, fa, b, p0, p1, p2, p3, c0, c1, knd s])
    (ha : 10 ≤ fa.toNat) (R : Rows (FldR t ss P) (u ++ w) fa b (if s.ctrs = [] then s.flds else s.flds.tail))
    (T0 : At (u ++ w) p0.toNat s.type) (T1 : At (u ++ w) p1.toNat s.val) (T2 : At (u ++ w) p2.toNat s.split)
    (e1 : p1.toNat = p0.toNat + s.type.length) (e2 : p2.toNat = p1.toNat + s.val.length) (e3 : p3.toNat = p2.toNat + s.split.length) (e4 : p3.toNat < 16777216)
    (hc0 : 10 ≤ c0.toNat) (C : Rows (CtrR t) (u ++ w) c0 c1 (cends fa.toNat s.ctrs s.ars)) (h62 : s.ctrs.length ≤ 244)
    (k1 : if s.flds = [] then s.ctrs ≠ [] ∧ p0 = 1 else 24 ≤ p0.toNat) (k2 : s.ctrs ≠ [] → s.flds.tail.length = s.ars.sum) (k3 : s.eq = true → s.flds = []) (k4 : s.opt = true → s.ctrs ≠ [] ∧ s.flds ≠ [])
    (op : s.opt = true → (P = [] ∧ h = 0) ∨ ∃ j, P.length = j + 1 ∧ P[j]? = some h) (fl : ss = [] → bget u 0 = if s.opt then 1 else 0)
    (th : ∀ w ∈ s.type, w ≠ 256) (tl : s.type.length ≤ s.val.length) (sum : (s.flds.map fun f => f.val.length + 1).sum ≤ s.val.length)
    (spl : ((if s.ctrs = [] then s.flds else s.flds.tail).map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length).sum ≤ s.split.length) :
    World t (ss ++ [s]) (P ++ [p]) (u ++ w) ∧ Scope t (ss ++ [s]) (P ++ [p]) ds (u ++ w) p [] := by
  have Wd' : World t ss P (u ++ w) := Wd.app w
  have hl := Wd.len
  have oldp : ∀ (k : Nat) (q : UInt64), P[k]? = some q → q.toNat + 10 ≤ u.length := fun k q h => by
    obtain ⟨-, _, _, _, _, _, _, _, _, _, hh, -⟩ := Wd.row k q h; have := at_len hh (by simp); simpa using this
  have b0 : bget (u ++ w) 0 = bget u 0 := by
    rw [BufL.bget_eq_getD, BufL.bget_eq_getD]; simp only [UInt64.toNat_zero, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
  have e0 : row (ss ++ [s]) (P.length + 5) = some s := by rw [hl]; exact row_new
  refine ⟨⟨Wd'.base, fun _ => ?_, by simp [hl], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [b0]
    by_cases h0 : ss = []
    · rw [fl h0]; subst h0; simp [isO, row]
    · rw [Wd.flag h0]; unfold isO; rw [row_old (by have := List.length_pos_iff.2 h0; omega)]
  · intro k q hk
    rcases snoc_at hk with ⟨h1, h2⟩ | ⟨rfl, rfl⟩
    · exact ⟨(Wd'.row k q h2).1, (Wd'.row k q h2).2.more hl (by omega)⟩
    · refine ⟨by omega, h, x, 2, fa, b, p0, p1, p2, p3, At.left (b := [c0, c1, knd s]) A, ha, ?_, ?_⟩
      · simp only [flds, e0]; exact R.mono fun _ _ _ h => h.more hl
      · simp only [tyW, valT, splT, e0]; exact ⟨T0, T1, T2, e1, e2, e3, e4⟩
  · intro j k q hj hk
    rcases snoc_at hj with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases snoc_at hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd.inj j k q a2 b2
    · have := oldp _ _ a2; rw [b2] at this; omega
    · have := oldp _ _ b2; rw [a2] at this; omega
    · omega
  · intro k q s' hq hk
    rcases snoc_at hq with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases snoc_at hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd'.en k q s' a2 b2
    · omega
    · omega
    · subst a2 b2
      refine ⟨fa, p0, c0, c1, ?_, ?_, At.right (a := [h, x, 2, q, fa, b, p0, p1, p2, p3]) A, hc0, C, h62, k1, k2, k3, k4⟩
      · exact At.left (b := [b, p0, p1, p2, p3, c0, c1, knd s']) (At.right (a := [h, x, 2, q]) A)
      · exact At.left (b := [p1, p2, p3, c0, c1, knd s']) (At.right (a := [h, x, 2, q, fa, b]) A)
  · intro k q s' hq hk
    rcases snoc_at hq with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases snoc_at hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact Wd'.nam k q s' a2 b2
    · omega
    · omega
    · subst a2 b2; exact ⟨h, x, At.left (b := [2, q, fa, b, p0, p1, p2, p3, c0, c1, knd s']) A, x0, N⟩
  · intro k q s' hq hk hs
    have up : ∀ {j : Nat} {r : UInt64}, P[j]? = some r → (P ++ [p])[j]? = some r := fun h => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h
    rcases snoc_at hq with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases snoc_at hk with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · obtain ⟨r, h1, h2⟩ := Wd'.op k q s' a2 b2 hs
      exact ⟨r, h1, h2.imp id fun ⟨j, h3, h4⟩ => ⟨j, h3, up h4⟩⟩
    · omega
    · omega
    · subst a2 b2
      refine ⟨h, At.left (b := [x, 2, q, fa, b, p0, p1, p2, p3, c0, c1, knd s']) A, ?_⟩
      rcases op hs with ⟨h1, h2⟩ | ⟨j, h1, h2⟩
      · left; subst h1; exact ⟨a1, h2⟩
      · right; exact ⟨j, by omega, up h2⟩
  · intro k s' hk
    rcases snoc_at hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.dot _ _ h
    · obtain ⟨m, r, e, -, po⟩ := N; rw [e] at po ⊢; simp only [List.tail_cons, po, List.length_singleton]
  · intro k s' hk
    rcases snoc_at hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.th _ _ h
    · exact th
  · intro k s' hk
    rcases snoc_at hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.tl _ _ h
    · exact tl
  · intro k s' hk
    rcases snoc_at hk with ⟨-, h⟩ | ⟨-, rfl⟩
    · exact Wd.sum _ _ h
    · exact sum
  · intro k s' hk
    have same : ∀ {l : List Fld}, (∀ f ∈ l, f.ty < ss.length + 5) → (l.map fun f => f.name.length + (splitW (ss ++ [s]) f.ty (dot f.name)).length) = l.map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length :=
      fun h => List.map_congr_left fun f hf => by unfold splitW; rw [row_old (h f hf)]
    rcases snoc_at hk with ⟨h0, h⟩ | ⟨rfl, rfl⟩
    · have e : flds (ss ++ [s]) (k + 5) = flds ss (k + 5) := by unfold flds; rw [row_old (by omega)]
      have hq : P[k]? = some P[k] := List.getElem?_eq_getElem (by omega)
      obtain ⟨-, _, _, _, _, _, _, _, _, _, -, -, R1, -⟩ := Wd.row k _ hq
      rw [e, same fun f hf => by obtain ⟨_, _, h⟩ := R1.mem f hf; exact h.2.2.1.old hl]; exact Wd.spl _ _ h
    · have e : flds (ss ++ [s']) (ss.length + 5) = if s'.ctrs = [] then s'.flds else s'.flds.tail := by unfold flds; rw [row_new]
      rw [e, same fun f hf => by obtain ⟨_, _, h⟩ := R.mem f hf; exact h.2.2.1.old hl]; exact spl
  · have le := Sc.le (by omega)
    have A4 : At (u ++ w) p.toNat [h, x, 2, p] := At.left (b := [fa, b, p0, p1, p2, p3, c0, c1, knd s]) A
    exact (Sc.app w).newG (y := 2) (z := p) (by omega) N A4 fun g G K => ⟨Glob.newS (s := s) hl G hd A4, K.newS (At.left (b := [p]) A4)⟩

/-! ### the row and the templates of a structure -/
theorem cost_ge (l : List Fld) : 2 * l.length ≤ cost l := by
  induction l with
  | nil => simp [cost]
  | cons f l ih => simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega
theorem cost2_le (l : List Fld) : cost2 l ≤ 2 * cost l + 134217728 * l.length := by
  induction l with
  | nil => rw [cost2]; exact Nat.zero_le _
  | cons f l ih => rw [cost2_cons]; simp only [cost, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

/-- rows copied to `q` -/
theorem Rows.move {α} {R : α → UInt64 → UInt64 → Prop} {z v : Buf} {a b : UInt64} {l : List α} (H : Rows R z a b l) (hz : z.length < 2 ^ 62) : ∀ {q : UInt64}, At v q.toNat (z.drop a.toNat) → v.length < 2 ^ 62 →
    Rows R v q (q + UInt64.ofNat (2 * l.length)) l := by
  induction H with
  | nil => intro q _ _; simpa using Rows.nil
  | @cons a b x p f l h1 h2 _ ih =>
    intro q A hv
    obtain ⟨X, Y, e, hX⟩ := h1
    have d : z.drop a.toNat = x :: p :: Y := by rw [e, ← hX]; simp
    have a2 : (a + 2).toNat = a.toNat + 2 := by
      have := congrArg List.length d; simp only [List.length_cons, List.length_drop] at this
      rw [toU (by simp; omega)]; rfl
    rw [d] at A
    have q2 : (q + 2).toNat = q.toNat + 2 := by have := A.lt; simp only [List.length_cons] at this; rw [toU (by simp; omega)]; rfl
    refine .cons (At.left (b := Y) A) h2 ?_
    have := ih (q := q + 2) (by rw [a2, q2, ← List.drop_drop, d]; exact At.right (a := [x, p]) A) hv
    have e3 : q + 2 + UInt64.ofNat (2 * l.length) = q + UInt64.ofNat (2 * (f :: l).length) := by
      rw [UInt64.add_assoc, List.length_cons, Nat.mul_add, Nat.add_comm, UInt64.ofNat_add]; rfl
    rwa [e3] at this
/-- the row of the type of the fields `fs` whose first one is the constructor's number if there are constructors `cs` -/
def mkT (ss : List S) (n : W) (fs : List (W × Nat)) (cs : List W) (ar : List Nat) (op : Bool) : S := { mkS ss n fs with ctrs := cs, ars := ar, opt := op }

/-! ### the templates of a structure -/
theorem sub_sum {a b : List Nat} (h : a.Sublist b) : a.sum ≤ b.sum := by
  induction h with
  | slnil => simp
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | cons_cons _ _ ih => simp only [List.sum_cons]; omega
/-- the splitting names every field -/
theorem splits_ge : ∀ (l : List Fld) (j : Nat) (cur : W), (l.map fun f => f.name.length).sum ≤ (splits j cur l).length
  | [], _, _ => by simp
  | [a], _, _ => by unfold splits; simp [dot]; omega
  | [a, b], _, _ => by unfold splits; simp [dot]; omega
  | a :: b :: c :: l, j, cur => by
    have := splits_ge (b :: c :: l) (j + 1) (rest j)
    unfold splits; simp only [List.map_cons, List.sum_cons, List.length_append, dot, List.length_cons, List.length_drop] at this ⊢; omega
theorem dot_ge (n : W) : 2 ≤ (dot n).length := by unfold dot; simp
/-- the words of a type are not more than those of a value of it -/
theorem tyW_val (Wd : World t ss P u) (c : Nat) (n : W) : (tyW ss c).length ≤ (valW ss c (dot n)).length := by
  have h := dot_ge n
  have g : ∀ T : W, T.length ≤ (sub (dot n) T).length := fun T => by
    induction T with
    | nil => simp
    | cons w T ih =>
      have e : sub (dot n) (w :: T) = (if w = H then (dot n).dropLast else [w]) ++ sub (dot n) T := by simp [sub]
      rw [e, List.length_append, List.length_cons]; split <;> simp only [List.length_dropLast, List.length_singleton] <;> omega
  unfold tyW valW; cases e : TypSpec.row ss c with
  | none => simp only; (repeat' split) <;> simp only [List.length_cons, List.length_nil] <;> omega
  | some s =>
    unfold TypSpec.row at e; split at e
    · cases e
    · exact Nat.le_trans (Wd.tl _ _ e) (g _)
theorem t252_ok (ht : Txt t) (Wd : World t ss P u) {h x a k : UInt64} {n : W} {fs : List (W × Nat)} {cs : List W} {ar : List Nat} {op : Bool} {z : Buf} (Sc : Scope t ss P ds u h []) (x0 : x ≠ 0) (N : Nm t x n)
    (hd : ds.find? (fun d => d.name == n) = none) (h47 : 60 ≤ u.length) (ha : 10 ≤ a.toNat) (R : Rows (FldR t ss P) u a (bsize u) (fs.map (mkF ss))) (hu : u.length < 33554432) (hf : fs ≠ [])
    (hco : cost (fs.map (mkF ss)) ≤ 2 * t.length) (hk : k = knd (mkT ss n fs cs ar op)) (hz : z.length ≤ 600) (C : if cs = [] then z = [] else 2 ≤ z.length ∧ Rows (CtrR t) z 2 (bsize z) (cends (a.toNat + 2) cs ar))
    (h62 : cs.length ≤ 244) (k2 : cs ≠ [] → fs.length = ar.sum + 1) (k4 : op = true → cs ≠ []) (hop : op = true → (P = [] ∧ h = 0) ∨ ∃ j, P.length = j + 1 ∧ P[j]? = some h) (fl : ss = [] → bget u 0 = if op then 1 else 0) :
    (t252 t h x a (bsize u) k z u).length < 2 ^ 62 ∧ u.length + 13 ≤ (t252 t h x a (bsize u) k z u).length ∧ (∃ w, t252 t h x a (bsize u) k z u = u ++ w) ∧ ((t252 t h x a (bsize u) k z u).length ≤ 16777216 →
      World t (ss ++ [mkT ss n fs cs ar op]) (P ++ [bsize (t252 t h x a (bsize u) k z u) - 13]) (t252 t h x a (bsize u) k z u) ∧
      Scope t (ss ++ [mkT ss n fs cs ar op]) (P ++ [bsize (t252 t h x a (bsize u) k z u) - 13]) ds (t252 t h x a (bsize u) k z u) (bsize (t252 t h x a (bsize u) k z u) - 13) []) := by
  have L := ht.1
  have LR := R.lt hu
  have su : (bsize u).toNat = u.length := size_nat (by omega)
  rw [su] at LR
  have c1 := cost_ge (fs.map (mkF ss))
  have c2 := cost2_le (fs.map (mkF ss))
  have fl0 : fs.map (mkF ss) ≠ [] := by simpa using hf
  generalize hfl0 : fs.map (mkF ss) = fl' at *
  -- the four parts
  obtain ⟨A1, A2⟩ := t247_ok ht 0 (.inl rfl) fl' 16777216 (u ++ [6]) a (bsize u) (by omega) (Wd.app _) (R.app _) (by omega) (by omega) (by omega) (by simp; omega)
  simp only [ite_true] at A1 A2
  generalize hT : sep (16 - 0) (fl'.map fun f => tyW ss f.ty) = T at A1 A2
  have E1 : (u ++ [6] ++ T) ++ [7] = u ++ ([6] ++ T ++ [7]) := by simp
  obtain ⟨B1, B2⟩ := t247_ok ht 1 (.inr rfl) fl' 16777216 (u ++ ([6] ++ T ++ [7]) ++ [6]) a (bsize u) (by omega) ((Wd.app _).app _) ((R.app _).app _) (by omega) (by omega) (by omega) (by simp; omega)
  simp only [show ¬ ((1 : UInt64) = 0) by decide, ite_false] at B1 B2
  generalize hV : sep (16 - 1) (fl'.map fun f => f.val) = V at B1 B2
  have E2 : (u ++ ([6] ++ T ++ [7]) ++ [6] ++ V) ++ [7] = u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) := by simp
  obtain ⟨C1, C2⟩ := t249_ok ht fl' 16777216 (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7])) a (bsize u) 0 fl0 (by omega) ((R.app _).app _) (by omega) (by omega) (by simp; omega) (by simp; omega)
  generalize hX : splits (0 : UInt64).toNat (curN (0 : UInt64).toNat) fl' = X at C1 C2
  obtain ⟨D1, D2⟩ := t250_ok ht fl' 16777216 (u ++ ([6] ++ T ++ [7]) ++ ([6] ++ V ++ [7]) ++ X) a (bsize u) (by omega) (((Wd.app _).app _).app _) (((R.app _).app _).app _) (by omega) (by omega) (by simp; omega)
  generalize hY : (fl'.map fun f => splitW ss f.ty (dot f.name)).flatten = Y at D1 D2
  generalize hw1 : [6] ++ T ++ [7] = w1 at *
  generalize hw2 : [6] ++ V ++ [7] = w2 at *
  have l1 : w1.length ≤ 16777217 * cost fl' + 2 := by rw [← hw1]; simp; omega
  have l2 : w2.length ≤ 16777217 * cost fl' + 2 := by rw [← hw2]; simp; omega
  generalize hzc : z.drop 2 = zc
  have lz : zc.length ≤ 600 := by rw [← hzc, List.length_drop]; omega
  have CP : ∀ o : W, t6 16777216 z 2 (bsize z) o = o ++ zc := fun o => by
    have sz : (bsize z).toNat = z.length := size_nat (by omega)
    rcases Nat.lt_or_ge z.length 2 with h2 | h2
    · have : ¬ (2 : UInt64) < bsize z := by rw [UInt64.lt_iff_toNat_lt, sz]; simp; omega
      rw [← hzc, List.drop_eq_nil_of_le (by omega), show (16777216 : Nat) = 16777215 + 1 from rfl]; simp [t6, this]
    · refine t6_any _ _ _ _ _ ⟨z.take 2, [], by rw [← hzc]; simp, by simp; omega⟩ ?_ (by omega) (by omega)
      rw [sz, ← hzc, List.length_drop]; simp; omega
  generalize hw : w1 ++ w2 ++ X ++ Y = w
  have lw : w.length = w1.length + w2.length + X.length + Y.length := by rw [← hw]; simp only [List.length_append]
  generalize hfa : (if k = 0 then a else a + 2) = fa
  have E' : t252 t h x a (bsize u) k z u = u ++ (w ++ (zc ++ [h, x, 2, bsize (u ++ (w ++ zc)), fa, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w), bsize (u ++ w), bsize (u ++ (w ++ zc)), k])) := by
    simp only [t252, show ∀ (b : Buf) (w : UInt64), t26 b w = b ++ [w] from fun _ _ => rfl, A1, E1, B1, E2, C1, D1, CP, t205_eq, beq_iff_eq, hfa]
    rw [← hw]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [E']
  generalize hrow : [h, x, 2, bsize (u ++ (w ++ zc)), fa, bsize u, bsize u, bsize (u ++ w1), bsize (u ++ (w1 ++ w2)), bsize (u ++ w), bsize (u ++ w), bsize (u ++ (w ++ zc)), k] = row0
  have lr : row0.length = 13 := by rw [← hrow]; rfl
  have len : (u ++ (w ++ (zc ++ row0))).length = u.length + w.length + zc.length + 13 := by simp only [List.length_append, lr]; omega
  have b62 : u.length + w.length + zc.length + 13 < 2 ^ 62 := by omega
  rw [len]
  refine ⟨b62, by omega, ⟨_, rfl⟩, fun small => ?_⟩
  have sz : ∀ v : Buf, v.length ≤ u.length + w.length + zc.length + 13 → (bsize v).toNat = v.length := fun v h => size_nat (by omega)
  have s0 := sz (u ++ (w ++ zc)) (by simp only [List.length_append]; omega)
  have hp : bsize (u ++ (w ++ (zc ++ row0))) - 13 = bsize (u ++ (w ++ zc)) := by
    apply UInt64.toNat_inj.1
    have e : (bsize (u ++ (w ++ (zc ++ row0)))).toNat = u.length + w.length + zc.length + 13 := by rw [sz _ (by omega), len]
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e]; simp), e, s0]; simp only [List.length_append]; simp; omega
  rw [hp]
  have sr := sz (u ++ w) (by simp only [List.length_append]; omega)
  have s1 := sz (u ++ w1) (by simp only [List.length_append]; omega)
  have s2 := sz (u ++ (w1 ++ w2)) (by simp only [List.length_append]; omega)
  simp only [List.length_append] at s0 sr s1 s2
  have parts : u ++ (w ++ (zc ++ row0)) = u ++ (w1 ++ (w2 ++ ((X ++ Y) ++ (zc ++ row0)))) := by rw [← hw]; simp only [List.append_assoc]
  have hfl : (mkT ss n fs cs ar op).flds = fl' := hfl0
  have Sm : (mkT ss n fs cs ar op).type = w1 ∧ (mkT ss n fs cs ar op).val = w2 ∧ (mkT ss n fs cs ar op).split = X ++ Y := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hw1, ← hT, ← hfl0]; simp [mkT, mkS, mkF, Function.comp_def]
    · rw [← hw2, ← hV, ← hfl0]; simp [mkT, mkS, mkF, Function.comp_def]
    · rw [← hX, ← hY, ← hfl0, List.map_map]; rfl
  obtain ⟨m1, m2, m3⟩ := Sm
  have k0 : k = 0 ↔ cs = [] := by rw [hk, knd0]; rfl
  have fa2 : fa.toNat = if cs = [] then a.toNat else a.toNat + 2 := by
    rw [← hfa]; simp only [k0]
    by_cases h : cs = []
    · simp [h]
    · have := List.length_pos_iff.2 fl0
      simp only [h, ite_false]; rw [toU (by simp; omega)]; rfl
  have lxy : w.length = w1.length + w2.length + (X ++ Y).length := by rw [lw, List.length_append]; omega
  refine newT (s := mkT ss n fs cs ar op) (fa := fa) (b := bsize u) (p0 := bsize u) (p1 := bsize (u ++ w1)) (p2 := bsize (u ++ (w1 ++ w2))) (p3 := bsize (u ++ w)) (c0 := bsize (u ++ w)) (c1 := bsize (u ++ (w ++ zc))) Wd Sc x0 N hd h47 (by omega) ?_ ?_ ?_ ?_ ?_ ?_
    (by rw [s1, su, m1]) (by rw [s1, s2, m2]; omega) (by rw [s2, sr, m3]; omega) (by omega) (by omega) ?_ h62 ?_ ?_ ?_ ?_ hop fl ?_ ?_ ?_ ?_
  · rw [← hk, hrow, s0]; exact ⟨u ++ (w ++ zc), [], by simp only [List.append_assoc, List.append_nil], by simp only [List.length_append]⟩
  · rw [fa2]; split <;> omega
  · rw [hfl]; have R' := R.app (w ++ (zc ++ row0))
    show Rows _ _ _ _ (if cs = [] then fl' else fl'.tail)
    by_cases h : cs = []
    · rw [ite_eq_left h, show fa = a by rw [← hfa, ite_eq_left (k0.2 h)]]; exact R'
    · rw [ite_eq_right h, show fa = a + 2 by rw [← hfa, ite_eq_right (fun e => h (k0.1 e))]]
      cases R' with
      | nil => exact absurd rfl fl0
      | cons _ _ h => exact h
  · rw [m1, su, parts]; exact ⟨u, w2 ++ ((X ++ Y) ++ (zc ++ row0)), by simp only [List.append_assoc], rfl⟩
  · rw [m2, s1, parts]; exact ⟨u ++ w1, (X ++ Y) ++ (zc ++ row0), by simp only [List.append_assoc], List.length_append⟩
  · rw [m3, s2, parts]; exact ⟨u ++ (w1 ++ w2), zc ++ row0, by simp only [List.append_assoc], by simp only [List.length_append]⟩
  · show Rows _ _ _ _ (cends fa.toNat cs ar)
    by_cases h : cs = []
    · rw [ite_eq_left h] at C
      have : zc = [] := by rw [← hzc, C]; rfl
      rw [h, this]; simp only [List.append_nil]; exact .nil
    · rw [ite_eq_right h] at C
      rw [fa2, ite_eq_right h]
      have M := C.2.move (by omega) (v := u ++ (w ++ (zc ++ row0))) (q := bsize (u ++ w)) (by rw [sr]; exact ⟨u ++ w, row0, by rw [← hzc]; simp only [List.append_assoc]; rfl, List.length_append⟩) (by omega)
      have LC := (C.2.lt (by omega)).1
      have : bsize (u ++ w) + UInt64.ofNat (2 * (cends (a.toNat + 2) cs ar).length) = bsize (u ++ (w ++ zc)) := by
        apply UInt64.toNat_inj.1
        have sz' : (bsize z).toNat = z.length := size_nat (by omega)
        have : zc.length = z.length - 2 := by rw [← hzc, List.length_drop]
        rw [sz'] at LC; simp only [UInt64.reduceToNat] at LC
        have e : (UInt64.ofNat (2 * (cends (a.toNat + 2) cs ar).length)).toNat = 2 * (cends (a.toNat + 2) cs ar).length := by simp; omega
        rw [toU (by omega), e, s0, sr]; omega
      rwa [this] at M
  · rw [hfl, ite_eq_right fl0, su]; omega
  · intro h; have := k2 h; rw [hfl, ← hfl0]; simp only [List.length_tail, List.length_map, this]; rfl
  · intro h; cases h
  · intro h; exact ⟨k4 h, by rw [hfl]; exact fl0⟩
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
  · rw [m1, m2, ← hw1, ← hw2, ← hT, ← hV]
    have M := fun f hf => (R.mem f hf).elim fun x h => h.elim fun p h => h.2.2.2
    have : ∀ l : List Fld, (∀ f ∈ l, f.val = valW ss f.ty (dot f.name)) → (sep (16 - 0) (l.map fun f => tyW ss f.ty)).length ≤ (sep (16 - 1) (l.map fun f => f.val)).length := by
      intro l; induction l with
      | nil => simp [sep]
      | cons y l ih =>
        intro h
        have hy := tyW_val Wd y.ty y.name; rw [← h y (by simp)] at hy
        cases l with
        | nil => simpa [sep] using hy
        | cons z l => have := ih fun f hf => h f (by simp [hf]); simp only [List.map_cons, sep, List.length_append, List.length_singleton] at this ⊢; omega
    have := this fl' M; simp only [List.length_append, List.length_singleton]; omega
  · rw [m2, hfl, ← hw2, ← hV]
    have sepl : ∀ (l : List Fld), l ≠ [] → (l.map fun f => f.val.length + 1).sum = (sep (16 - 1) (l.map fun f => f.val)).length + 1 := by
      intro l; induction l with
      | nil => intro h; exact absurd rfl h
      | cons y l ih =>
        intro _
        cases l with
        | nil => simp [sep]
        | cons z l => have := ih (by simp); simp only [List.map_cons, List.sum_cons, sep, List.length_append, List.length_singleton] at this ⊢; omega
    rw [sepl fl' fl0]; simp
  · have a1 := splits_ge (fs.map (mkF ss)) 0 [H, 0]
    have a2 : ((fs.map (mkF ss)).map fun f => (splitW ss f.ty (dot f.name)).length).sum = ((fs.map fun (x, c) => splitW ss c (dot x)).flatten).length := by
      rw [List.length_flatten, List.map_map, List.map_map]; rfl
    have a3 : (mkT ss n fs cs ar op).split.length = (splits 0 [H, 0] (fs.map (mkF ss))).length + ((fs.map fun (x, c) => splitW ss c (dot x)).flatten).length := List.length_append
    have a4 : (((fs.map (mkF ss))).map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length).sum = ((fs.map (mkF ss)).map fun f => f.name.length).sum + ((fs.map (mkF ss)).map fun f => (splitW ss f.ty (dot f.name)).length).sum := by
      generalize fs.map (mkF ss) = l; induction l with
      | nil => rfl
      | cons f l ih => simp only [List.map_cons, List.sum_cons, ih]; omega
    have a5 : ((if (mkT ss n fs cs ar op).ctrs = [] then (mkT ss n fs cs ar op).flds else (mkT ss n fs cs ar op).flds.tail).map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length).sum ≤
        ((fs.map (mkF ss)).map fun f => f.name.length + (splitW ss f.ty (dot f.name)).length).sum := by
      split
      · exact Nat.le_refl _
      · exact sub_sum ((List.tail_sublist _).map _)
    omega
end TypSound
