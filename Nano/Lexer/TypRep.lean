/- Nano/Lexer/TypRep: the types stage's buffer `u` (Typ.lean) represents the tables and the scope of its rules (TypSpec.lean).
`u` is only appended to, so every relation persists (`*.app`). -/
import Nano.Lexer.TypName
namespace TypSound
open C DsSpec TypSpec

/-! ### the words `ws` are at position `p` -/
def At (u : Buf) (p : Nat) (ws : W) : Prop := ∃ a b, u = a ++ ws ++ b ∧ a.length = p
theorem At.app {u : Buf} {p ws} (h : At u p ws) (w : W) : At (u ++ w) p ws := by
  obtain ⟨a, b, rfl, h⟩ := h; exact ⟨a, b ++ w, by simp, h⟩
theorem At.get {u : Buf} {p : Nat} {ws : W} (h : At u p ws) (k : Nat) (hk : k < ws.length) : u.getD (p + k) 0 = ws.getD k 0 := by
  obtain ⟨a, b, rfl, rfl⟩ := h
  simp [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right, List.getElem?_append_left, hk]
theorem At.lt {u : Buf} {p : Nat} {ws : W} (h : At u p ws) : p + ws.length ≤ u.length := by
  obtain ⟨a, b, rfl, rfl⟩ := h; simp
theorem At.rd {u : Buf} {r : UInt64} {ws : W} (h : At u r.toNat ws) (hu : u.length < 33554432) (k : UInt64) (hk : k.toNat < ws.length) :
    bget u (r + k) = ws.getD k.toNat 0 := by have := h.lt; rw [getU k (by omega)]; exact h.get _ hk
theorem At.rd0 {u : Buf} {r : UInt64} {ws : W} (h : At u r.toNat ws) (hk : 0 < ws.length) : bget u r = ws.getD 0 0 := by
  rw [BufL.bget_eq_getD]; exact h.get 0 hk
theorem at_end (u ws : W) : At (u ++ ws) u.length ws := ⟨u, [], by simp, rfl⟩
theorem At.left {u : Buf} {p a b} (h : At u p (a ++ b)) : At u p a := by
  obtain ⟨x, y, rfl, h⟩ := h; exact ⟨x, b ++ y, by simp, h⟩
theorem At.right {u : Buf} {p a b} (h : At u p (a ++ b)) : At u (p + a.length) b := by
  obtain ⟨x, y, rfl, rfl⟩ := h; exact ⟨x ++ a, y, by simp, by simp⟩

/-! ### names, types, fields -/
/-- the name `n` (with its 14) stands at `x` and has no dot -/
def Nm (t : Buf) (x : UInt64) (n : W) : Prop := ∃ m r, n = 14 :: m ∧ identTok (t.drop x.toNat) = some (m, r) ∧ pieces m = [n]
/-- the rows of the plain types -/
def PlR (c : Nat) (p : UInt64) : Prop := (c = 1 ∧ p = 10) ∨ (c = 2 ∧ p = 27) ∨ (c = 3 ∧ p = 37) ∨ (c = 4 ∧ p = 47) ∨ (c = 5 ∧ p = 60)
theorem PlR.lt {c p} (h : PlR c p) : c < 6 := by rcases h with h | h | h | h | h <;> omega
/-- the row `p` is the type `c`; `P`: the rows of the structures -/
def TyR (P : List UInt64) (c : Nat) (p : UInt64) : Prop := PlR c p ∨ (6 ≤ c ∧ P[c - 6]? = some p)
def ExR (P : List UInt64) (e : Nat) (p : UInt64) : Prop := (e = 0 ∧ p = 0) ∨ TyR P e p
/-- field rows from `a` to `b` -/
inductive Rows {α : Type} (R : α → UInt64 → UInt64 → Prop) (u : Buf) : UInt64 → UInt64 → List α → Prop
  | nil {a} : Rows R u a a []
  | cons {a b x p f l} : At u a.toNat [x, p] → R f x p → Rows R u (a + 2) b l → Rows R u a b (f :: l)
def FldR (t : Buf) (ss : List S) (P : List UInt64) (f : Fld) (x p : UInt64) : Prop :=
  x ≠ 0 ∧ Nm t x f.name ∧ TyR P f.ty p ∧ f.val = valW ss f.ty (dot f.name)
def ParR (P : List UInt64) (c : Nat) (_ p : UInt64) : Prop := TyR P c p

/-- fields (without the number of a sum's constructor) and templates of a type; the plain types have none and the variable itself -/
def flds (ss : List S) (c : Nat) : List Fld := match row ss c with | some s => if s.ctrs = [] then s.flds else s.flds.tail | none => []
def valT (ss : List S) (c : Nat) : W := match row ss c with | some s => s.val | none => [H, 0]
def splT (ss : List S) (c : Nat) : W := match row ss c with | some s => s.split | none => []
/-- the row `p` of the type `c`, with its fields and templates -/
def TyRow (t : Buf) (ss : List S) (P : List UInt64) (u : Buf) (c : Nat) (p : UInt64) : Prop := ∃ q x k a b a0 a1 a2 a3 : UInt64,
  At u p.toNat [q, x, k, p, a, b, a0, a1, a2, a3] ∧ 10 ≤ a.toNat ∧ Rows (FldR t ss P) u a b (flds ss c) ∧
  At u a0.toNat (tyW ss c) ∧ At u a1.toNat (valT ss c) ∧ At u a2.toNat (splT ss c) ∧
  a1.toNat = a0.toNat + (tyW ss c).length ∧ a2.toNat = a1.toNat + (valT ss c).length ∧ a3.toNat = a2.toNat + (splT ss c).length ∧ a3.toNat < 16777216
def CtrR (t : Buf) (n : W × Nat) (x q : UInt64) : Prop := x ≠ 0 ∧ Nm t x n.1 ∧ q.toNat = n.2
/-- the constructors `cs`, each with the end of its field rows; `b`: where those of the first one start; `ar`: how many fields each has -/
def cends : Nat → List W → List Nat → List (W × Nat)
  | _, [], _ => []
  | b, c :: cs, ar => (c, b + 2 * ar.headD 0) :: cends (b + 2 * ar.headD 0) cs ar.tail
/-- the kind of a type: 0 a structure, 1 a sum, 2 an `Option`, 3 an enum, 4 an enum with `==` -/
def knd (s : S) : UInt64 := if s.ctrs = [] then 0 else if s.flds = [] then (if s.eq then 4 else 3) else if s.opt then 2 else 1
/-- what the row `p` says about constructors.  The type template of an enum is the one of the plain types, at 1; that of another type does not stand before 24 -/
def EnR (t u : Buf) (p : UInt64) (s : S) : Prop := ∃ a a0 f e : UInt64,
  At u (p.toNat + 4) [a] ∧ At u (p.toNat + 6) [a0] ∧ At u (p.toNat + 10) [f, e, knd s] ∧ 10 ≤ f.toNat ∧ Rows (CtrR t) u f e (cends a.toNat s.ctrs s.ars) ∧ s.ctrs.length ≤ 62 ∧
  (if s.flds = [] then s.ctrs ≠ [] ∧ a0 = 1 else 24 ≤ a0.toNat) ∧ (s.ctrs ≠ [] → s.flds.tail.length = s.ars.sum) ∧ (s.eq = true → s.flds = []) ∧ (s.opt = true → s.ctrs ≠ [] ∧ s.flds ≠ [])
/-- the rows of the plain types and of the structures -/
structure World (t : Buf) (ss : List S) (P : List UInt64) (u : Buf) : Prop where
  base : At u 0 [bget u 0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0,
    0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27,
    0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35, 256, 0,
    0, 0, 9, 60, 10, 10, 70, 71, 73, 73, 38, 256, 0]
  /-- `u[0]`: the program has `Option` -/
  flag : ss ≠ [] → bget u 0 = if isO ss 6 then 1 else 0
  len : P.length = ss.length
  row : ∀ k p, P[k]? = some p → 60 < p.toNat ∧ TyRow t ss P u (k + 6) p
  inj : ∀ (j k : Nat) p, P[j]? = some p → P[k]? = some p → j = k
  en : ∀ (k : Nat) p s, P[k]? = some p → ss[k]? = some s → EnR t u p s
  nam : ∀ (k : Nat) p s, P[k]? = some p → ss[k]? = some s → ∃ q x, At u p.toNat [q, x] ∧ x ≠ 0 ∧ Nm t x s.name
  op : ∀ (k : Nat) p s, P[k]? = some p → ss[k]? = some s → s.opt = true → ∃ q, At u p.toNat [q] ∧ ((k = 0 ∧ q = 0) ∨ ∃ j, k = j + 1 ∧ P[j]? = some q)
  dot : ∀ (k : Nat) s, ss[k]? = some s → (pieces s.name.tail).length = 1
  th : ∀ (k : Nat) s, ss[k]? = some s → ∀ w ∈ s.type, w ≠ 256
  /-- the type's words are not longer than a value's -/
  tl : ∀ (k : Nat) s, ss[k]? = some s → s.type.length ≤ s.val.length
  sum : ∀ (k : Nat) s, ss[k]? = some s → (s.flds.map fun f => f.val.length + 1).sum ≤ s.val.length

/-! ### the scope: a list of names from the row `h` on -/
inductive Chain (t u : Buf) : UInt64 → List (W × UInt64) → Prop
  | nil : Chain t u 0 []
  | cons {h h' x n l} : 4 ≤ h.toNat → h'.toNat + 4 ≤ h.toNat → At u h.toNat [h', x] → Nm t x n → Chain t u h' l → Chain t u h ((n, h) :: l)
/-- the rows `l` are the locals `env` -/
inductive Locs (ss : List S) (P : List UInt64) (u : Buf) : List (W × Nat) → List (W × UInt64) → Prop
  | nil : Locs ss P u [] []
  | cons {n c r q x p env l} : At u r.toNat [q, x, 0, p] → TyR P c p → codeOf ss n = none → Locs ss P u env l → Locs ss P u ((n, c) :: env) ((n, r) :: l)
/-- the row `q` of the def `d` -/
def DefR (P : List UInt64) (u : Buf) (d : D) (q : UInt64) : Prop := ∃ h x p a b,
  At u q.toNat [h, x, 1, p, a, b] ∧ TyR P d.res p ∧ Rows (ParR P) u a b d.ps
/-- the names of the defs and structures -/
def Glob (ss : List S) (P : List UInt64) (ds : List D) (u : Buf) (g : List (W × UInt64)) : Prop := ∀ n,
  (∀ q, g.lookup n = some q → (∃ d, codeOf ss n = none ∧ ds.find? (fun d => d.name == n) = some d ∧ DefR P u d q) ∨
    ∃ c, codeOf ss n = some c ∧ TyR P c q ∧ 6 ≤ c ∧ ds.find? (fun d => d.name == n) = none ∧ ∃ h x p, At u q.toNat [h, x, 2, p]) ∧
  (g.lookup n = none → codeOf ss n = none ∧ ds.find? (fun d => d.name == n) = none)
/-- only the rows of types have the kind 2; all of them are in the scope -/
def Kds (P : List UInt64) (u : Buf) (g : List (W × UInt64)) : Prop :=
  (∀ n q, (n, q) ∈ g → (∃ k : Nat, P[k]? = some q) ∨ ∃ h x y, At u q.toNat [h, x, y] ∧ y ≠ 2) ∧ ∀ (k : Nat) q, P[k]? = some q → ∃ n h x, (n, q) ∈ g ∧ At u q.toNat [h, x, 2]
/-- the scope `env` in front of the defs and structures, from the row `h` on -/
def Scope (t : Buf) (ss : List S) (P : List UInt64) (ds : List D) (u : Buf) (h : UInt64) (env : List (W × Nat)) : Prop :=
  ∃ l g, Chain t u h (l ++ g) ∧ Locs ss P u env l ∧ Glob ss P ds u g ∧ Kds P u g

/-! ### everything persists when words are appended -/
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}
theorem Rows.app {α} {R : α → UInt64 → UInt64 → Prop} {a b l} (H : Rows R u a b l) (w : W) : Rows R (u ++ w) a b l := by
  induction H with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons (h1.app w) h2 ih
theorem TyRow.app {c p} (h : TyRow t ss P u c p) (w : W) : TyRow t ss P (u ++ w) c p := by
  obtain ⟨q, x, k, a, b, a0, a1, a2, a3, h1, ha, h2, h3, h4, h5, h6⟩ := h
  exact ⟨q, x, k, a, b, a0, a1, a2, a3, h1.app w, ha, h2.app w, h3.app w, h4.app w, h5.app w, h6⟩
theorem EnR.app {p : UInt64} {s : S} (h : EnR t u p s) (w : W) : EnR t (u ++ w) p s := by
  obtain ⟨a, a0, f, e, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨a, a0, f, e, h1.app w, h2.app w, h3.app w, h4, h5.app w, h6⟩
theorem World.app (H : World t ss P u) (w : W) : World t ss P (u ++ w) :=
  have e : bget (u ++ w) 0 = bget u 0 := by
    have := H.base.lt; simp only [List.length_cons] at this
    rw [BufL.bget_eq_getD, BufL.bget_eq_getD]; simp only [UInt64.toNat_zero, List.getD_eq_getElem?_getD]; rw [List.getElem?_append_left (by omega)]
  ⟨by rw [e]; exact H.base.app w, by rw [e]; exact H.flag, H.len, fun k p h => ⟨(H.row k p h).1, (H.row k p h).2.app w⟩, H.inj, fun k p s h1 h2 => (H.en k p s h1 h2).app w,
    fun k p s h1 h2 => (H.nam k p s h1 h2).imp fun _ h => h.imp fun _ h => ⟨h.1.app w, h.2⟩, fun k p s h1 h2 h3 => (H.op k p s h1 h2 h3).imp fun _ h => ⟨h.1.app w, h.2⟩, H.dot, H.th, H.tl, H.sum⟩
theorem Chain.app {h l} (H : Chain t u h l) (w : W) : Chain t (u ++ w) h l := by
  induction H with
  | nil => exact .nil
  | cons a b c d _ ih => exact .cons a b (c.app w) d ih
theorem Glob.app {g} (H : Glob ss P ds u g) (w : W) : Glob ss P ds (u ++ w) g := fun n =>
  ⟨fun q h => by
    rcases (H n).1 q h with ⟨d, h1, h2, h', x, p, a, b, h3, h4, h5⟩ | ⟨c, h1, h2, h3, h4, h', x, p, h5⟩
    · exact .inl ⟨d, h1, h2, h', x, p, a, b, h3.app w, h4, h5.app w⟩
    · exact .inr ⟨c, h1, h2, h3, h4, h', x, p, h5.app w⟩, (H n).2⟩
theorem Kds.app {g} (H : Kds P u g) (w : W) : Kds P (u ++ w) g := ⟨fun n q h => (H.1 n q h).imp id fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d.app w, e⟩, fun k q h => (H.2 k q h).imp fun _ h => h.imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.app w⟩⟩
theorem Scope.app {h env} (H : Scope t ss P ds u h env) (w : W) : Scope t ss P ds (u ++ w) h env := by
  obtain ⟨l, g, h1, h2, h3, h4⟩ := H
  refine ⟨l, g, h1.app w, ?_, h3.app w, h4.app w⟩
  clear h1
  induction h2 with
  | nil => exact .nil
  | cons a b c _ ih => exact .cons (a.app w) b c ih

/-! ### types -/
theorem TyR.pos {c p} (W : World t ss P u) (h : TyR P c p) : c ≠ 0 ∧ 10 ≤ p.toNat ∧ (p.toNat < 61 ↔ c < 6) := by
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨h1, h2⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · have := (W.row _ _ h2).1; omega
theorem TyR.eq_iff {c c' p p'} (W : World t ss P u) (h : TyR P c p) (h' : TyR P c' p') : p = p' ↔ c = c' := by
  have a := (h.pos W).2.2; have b := (h'.pos W).2.2
  rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h3, h4⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · have : c < 6 := by rcases h with h | h | h | h | h <;> omega
    exact ⟨fun e => by subst e; omega, fun e => by omega⟩
  · have : c' < 6 := by rcases h' with h | h | h | h | h <;> omega
    exact ⟨fun e => by subst e; omega, fun e => by omega⟩
  · constructor
    · rintro rfl; have := W.inj _ _ _ h2 h4; omega
    · rintro rfl; rw [h2] at h4; injection h4
/-- the row of `Nat` as a field's type -/
theorem TyR.n4 {c p} (W : World t ss P u) (h : TyR P c p) : p = 47 ↔ c = 4 := h.eq_iff W (.inl (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))
/-- the row of `UInt8` as a field's type -/
theorem TyR.n5 {c p} (W : World t ss P u) (h : TyR P c p) : p = 60 ↔ c = 5 := h.eq_iff W (.inl (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))
theorem ExR.n5 {c p} (W : World t ss P u) (h : ExR P c p) : p = 60 ↔ c = 5 := by
  rcases h with ⟨rfl, rfl⟩ | h
  · decide
  · exact h.n5 W
theorem ExR.n4 {c p} (W : World t ss P u) (h : ExR P c p) : p = 47 ↔ c = 4 := by
  rcases h with ⟨rfl, rfl⟩ | h
  · decide
  · exact h.n4 W
theorem norm_zero {c : Nat} : norm c = 0 ↔ c = 0 := by unfold norm; split <;> omega
theorem norm_eq {c : Nat} (h0 : c ≠ 0) : norm c = 1 ↔ c < 6 := by unfold norm; split <;> omega
theorem t276_no {a b : UInt64} (h : t276 a b ≠ 1) : t276 a b = 0 := by
  unfold t276 at h ⊢
  by_cases h1 : (a == b) = true
  · rw [ite_eq_left h1] at h; exact absurd rfl h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : a < 61
    · rw [ite_eq_left h2] at h ⊢
      by_cases h3 : b < 61
      · rw [ite_eq_left h3] at h; exact absurd rfl h
      · rw [ite_eq_right h3]
    · rw [ite_eq_right h2]
/-- `t276`: two types agree -/
theorem TyR.same {c c' p p'} (W : World t ss P u) (h : TyR P c p) (h' : TyR P c' p') : (t276 p p' = 1) = (norm c = norm c') := by
  have a := h.pos W; have b := h'.pos W; have e := h.eq_iff W h'
  have n : (norm c = norm c') ↔ (c = c' ∨ (c < 6 ∧ c' < 6)) := by unfold norm; split <;> split <;> omega
  rw [eq_iff_iff, n, ← e, ← a.2.2, ← b.2.2]
  simp only [t276, beq_iff_eq, UInt64.lt_iff_toNat_lt, show (61 : UInt64).toNat = 61 from rfl]
  by_cases h1 : p = p' <;> by_cases h2 : p.toNat < 61 <;> by_cases h3 : p'.toNat < 48 <;> simp [h1, h2, h3]
theorem TyR.trow {c p} (W : World t ss P u) (h : TyR P c p) : TyRow t ss P u c p := by
  rcases h with h | ⟨h1, h2⟩
  · have B := W.base
    generalize bget u 0 = g0 at B
    have e : ∀ (a b c : List UInt64), At u 0 (a ++ b ++ c) → At u a.length b := fun a b c h => by simpa using h.left.right
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨0, 0, 9, 10, 10, 1, 2, 4, 4, e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10] _ _ B, by decide, .nil, ?_, ?_, ?_, rfl, rfl, rfl, by decide⟩
      · exact e [g0] [3] _ B
      · exact e [g0, 3] [256, 0] _ B
      · exact e [g0, 3, 256, 0] [] _ B
    · refine ⟨0, 0, 9, 10, 10, 20, 21, 23, 23, e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0] _ _ B, by decide, .nil, ?_, ?_, ?_, rfl, rfl, rfl, by decide⟩
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4] [36] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36] [256, 0] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0] [] _ B
    · refine ⟨0, 0, 9, 10, 10, 23, 25, 27, 27, e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23] _ _ B, by decide, .nil, ?_, ?_, ?_, rfl, rfl, rfl, by decide⟩
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0] [37, 38] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38] [256, 0] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0] [] _ B
    · refine ⟨0, 0, 9, 10, 10, 57, 58, 60, 60, e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27] _ _ B, by decide, .nil, ?_, ?_, ?_, rfl, rfl, rfl, by decide⟩
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60] [35] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35] [256, 0] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35, 256, 0] [] _ B
    · refine ⟨0, 0, 9, 10, 10, 70, 71, 73, 73, e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35, 256, 0] _ _ B, by decide, .nil, ?_, ?_, ?_, rfl, rfl, rfl, by decide⟩
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35, 256, 0, 0, 0, 9, 60, 10, 10, 70, 71, 73, 73] [38] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35, 256, 0, 0, 0, 9, 60, 10, 10, 70, 71, 73, 73, 38] [256, 0] _ B
      · exact e [g0, 3, 256, 0, 0, 10, 0, 10, 0, 10, 0, 0, 9, 10, 10, 10, 1, 2, 4, 4, 36, 256, 0, 37, 38, 256, 0, 0, 0, 9, 27, 10, 10, 20, 21, 23, 23, 0, 0, 9, 37, 10, 10, 23, 25, 27, 27, 0, 0, 9, 47, 10, 10, 57, 58, 60, 60, 35, 256, 0, 0, 0, 9, 60, 10, 10, 70, 71, 73, 73, 38, 256, 0] [] _ B
  · have := (W.row _ _ h2).2; rwa [show c - 6 + 6 = c by omega] at this

/-! ### lookup -/
theorem Chain.len {h l} (H : Chain t u h l) : 4 * l.length ≤ h.toNat := by
  induction H with
  | nil => simp
  | cons a b _ _ _ ih => simp only [List.length_cons]; omega

/-- `t202`: the innermost row of the name whose first piece stands at `i` -/
theorem t202_ok (ht : t.length < 16777216) (hu : u.length < 33554432) {i : UInt64} {m r p : W} {ps : List W} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (hp : pieces m = p :: ps) :
    ∀ (n : Nat) (h : UInt64) (l : List (W × UInt64)), l.length < n → Chain t u h l →
      match l.lookup p with
      | none => t202 n t u i h = 0
      | some q => t202 n t u i h = q ∧ q ≠ 0 ∧ PathAt t (t200 16777216 t i (bget u (q + 1))) ps
  | 0, _, _, hn, _ => by omega
  | n + 1, h, _, hn, H' => by
    cases H' with
    | nil => simp [t202]
    | cons a b c d e =>
    rename_i h' x nm l
    have h0 : h ≠ 0 := by intro e; rw [e] at a; simp at a
    obtain ⟨mb, rb, rfl, N1, N2⟩ := d
    have T := t200_ok ht 16777216 i x m r mb rb (by omega) hi H N1 N2
    have r1 := c.rd hu 1 (by simp); have r0 := c.rd0 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at r1 r0
    simp only [t202, beq_iff_eq, h0, ite_false, r1, r0]
    by_cases hz : t200 16777216 t i x = 0
    · rw [ite_eq_left hz] at T
      have ne : (p == 14 :: mb) = false := by
        rw [beq_eq_false_iff_ne]; intro e; exact T ps (by rw [hp, e])
      simp only [List.lookup, ne, hz, ite_true]
      exact t202_ok ht hu hi H hp n h' l (by simp at hn; omega) e
    · rw [ite_eq_right hz] at T
      obtain ⟨ps', T1, T2⟩ := T
      rw [hp] at T1; injection T1 with T1 T3; subst T1 T3
      simp only [List.lookup, beq_self_eq_true, hz, ite_false, r1]
      exact ⟨trivial, h0, T2⟩

theorem lookup_app {α} (l g : List (W × α)) (n : W) : (l ++ g).lookup n = (l.lookup n).or (g.lookup n) := by
  induction l with
  | nil => simp
  | cons a l ih => obtain ⟨x, y⟩ := a; simp only [List.cons_append, List.lookup]; split <;> simp_all
theorem loc_lookup {env : List (W × Nat)} {l} (H : Locs ss P u env l) (n : W) :
    match env.lookup n with
    | none => l.lookup n = none
    | some c => codeOf ss n = none ∧ ∃ q h x p, l.lookup n = some q ∧ At u q.toNat [h, x, 0, p] ∧ TyR P c p := by
  induction H with
  | nil => simp
  | cons a b nc _ ih =>
    rename_i n' c r q x p _ _ _
    simp only [List.lookup]
    by_cases h : (n == n') = true
    · simp only [h]; rw [eq_of_beq h]; exact ⟨nc, r, q, x, p, rfl, a, b⟩
    · simp only [Bool.not_eq_true] at h; simp only [h]; exact ih

/-- **what a name means**: a local, a structure, a def, or nothing -/
theorem scope_ok (ht : t.length < 16777216) (hu : u.length < 33554432) {i h : UInt64} {m r p : W} {ps : List W} {env} (hi : 0 < i.toNat)
    (H : identTok (t.drop i.toNat) = some (m, r)) (hp : pieces m = p :: ps) (S : Scope t ss P ds u h env) (hh : h.toNat < 33554432) :
    match env.lookup p with
    | some c => codeOf ss p = none ∧ ∃ q x pt, t202 16777216 t u i h ≠ 0 ∧ At u (t202 16777216 t u i h).toNat [q, x, 0, pt] ∧ TyR P c pt ∧ PathAt t (t200 16777216 t i x) ps
    | none => match codeOf ss p with
      | some c => ∃ q x pt, t202 16777216 t u i h ≠ 0 ∧ At u (t202 16777216 t u i h).toNat [q, x, 2, pt] ∧ TyR P c (t202 16777216 t u i h) ∧ 6 ≤ c ∧
          PathAt t (t200 16777216 t i x) ps ∧ ds.find? (fun d => d.name == p) = none
      | none => match ds.find? (fun d => d.name == p) with
        | some d => t202 16777216 t u i h ≠ 0 ∧ DefR P u d (t202 16777216 t u i h)
        | none => t202 16777216 t u i h = 0 := by
  obtain ⟨l, g, h1, h2, h3, -⟩ := S
  have L := t202_ok ht hu hi H hp 16777216 h _ (by have := h1.len; omega) h1
  have E := loc_lookup h2 p
  rw [lookup_app] at L
  have rd1 : ∀ {q : UInt64} {a b c d}, At u q.toNat [a, b, c, d] → bget u (q + 1) = b := fun h => h.rd hu 1 (by simp)
  cases e : env.lookup p with
  | some c =>
    rw [e] at E; obtain ⟨E0, q, h, x, pt, E1, E2, E3⟩ := E
    rw [E1] at L; simp only [Option.some_or] at L
    obtain ⟨rfl, L2, L3⟩ := L; rw [rd1 E2] at L3
    exact ⟨E0, h, x, pt, L2, E2, E3, L3⟩
  | none =>
    rw [e] at E; simp only at E; rw [E] at L; simp only [Option.none_or] at L
    cases eg : g.lookup p with
    | none =>
      rw [eg] at L; have := (h3 p).2 eg; simp only [this.1, this.2]; exact L
    | some q =>
      rw [eg] at L; obtain ⟨rfl, L2, L3⟩ := L
      rcases (h3 p).1 _ eg with ⟨d, g1, g2, g3⟩ | ⟨c, g1, g2, g3, g4, h, x, pt, g5⟩
      · simp only [g1, g2]; exact ⟨L2, g3⟩
      · simp only [g1]; rw [rd1 g5] at L3; exact ⟨h, x, pt, L2, g5, g2, g3, L3, g4⟩
end TypSound
