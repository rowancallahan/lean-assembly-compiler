import Depfree.ExprArena

/-! DEPFREE M2: the meaning of an arena node as a con-leche `Expr` (`ExAt`), and the generic rebuild spec `rb`
that `x20` is proved against. Each con-leche operation is an instance of `rb` (`rb_i1`, `rb_lf`, `rb_i1l`, `rb_a1`,
`rb_ar`, `rb_il`), proved in pure Lean. -/

namespace Depfree
open ConLeche

/-! ## Encoding -/

/-- a name list (PropWhen payload): 22 nil, `[21, nameId, tail]` cons -/
inductive NlAt (nms : List Name) (a : Buf) : Nat → List Name → Prop
  | nil {k} : w a (3*k) = 22 → NlAt nms a k []
  | cons {k n ns} : w a (3*k) = 21 → nms[w a (3*k+1)]? = some n → w a (3*k+2) < k →
      NlAt nms a (w a (3*k+2)) ns → NlAt nms a k (n :: ns)

/-- a PropWhen datum: 20 `never`, else a name list `ns` meaning `ifAllZero ns` -/
def PwAt (nms : List Name) (a : Buf) (k : Nat) (pw : PropWhen) : Prop :=
  (w a (3*k) = 20 ∧ pw = .never) ∨ ∃ ns, NlAt nms a k ns ∧ pw = .ifAllZero ns

/-- a level list: 9 nil, `[10, level, tail]` cons -/
inductive LsAt (nms : List Name) (a : Buf) : Nat → List Level → Prop
  | nil {k} : w a (3*k) = 9 → LsAt nms a k []
  | cons {k u us} : w a (3*k) = 10 → w a (3*k+1) < k → LvAt nms a (w a (3*k+1)) u → w a (3*k+2) < k →
      LsAt nms a (w a (3*k+2)) us → LsAt nms a k (u :: us)

/-- `ExAt nms lits a k e`: node `k` of arena `a` encodes `e` (see `ExprArena.lean` for the layout) -/
inductive ExAt (nms : List Name) (lits : List Literal) (a : Buf) : Nat → Expr → Prop
  | bvar {k} : w a (3*k) = 5 → ExAt nms lits a k (.bvar (w a (3*k+1)))
  | fvar {k ty} : w a (3*k) = 6 → w a (3*k+2) < k → ExAt nms lits a (w a (3*k+2)) ty →
      ExAt nms lits a k (.fvar (w a (3*k+1)) ty)
  | sort {k u} : w a (3*k) = 7 → w a (3*k+1) < k → LvAt nms a (w a (3*k+1)) u → ExAt nms lits a k (.sort u)
  | const {k n us} : w a (3*k) = 8 → nms[w a (3*k+1)]? = some n → w a (3*k+2) < k →
      LsAt nms a (w a (3*k+2)) us → ExAt nms lits a k (.const n us)
  | app {k f x} : w a (3*k) = 11 → w a (3*k+1) < k → w a (3*k+2) < k →
      ExAt nms lits a (w a (3*k+1)) f → ExAt nms lits a (w a (3*k+2)) x → ExAt nms lits a k (.app f x)
  | lam {k ty b m} : w a (3*k) = 12 → w a (3*k+1) < k → w a (3*k+2) < k →
      w a (3 * w a (3*k+2)) = 15 → w a (3 * w a (3*k+2) + 1) < w a (3*k+2) →
      w a (3 * w a (3*k+2) + 2) < w a (3*k+2) →
      ExAt nms lits a (w a (3*k+1)) ty → ExAt nms lits a (w a (3 * w a (3*k+2) + 1)) b →
      PwAt nms a (w a (3 * w a (3*k+2) + 2)) m.pw → ExAt nms lits a k (.lam ty b m)
  | forallE {k ty b m} : w a (3*k) = 13 → w a (3*k+1) < k → w a (3*k+2) < k →
      w a (3 * w a (3*k+2)) = 15 → w a (3 * w a (3*k+2) + 1) < w a (3*k+2) →
      w a (3 * w a (3*k+2) + 2) < w a (3*k+2) →
      ExAt nms lits a (w a (3*k+1)) ty → ExAt nms lits a (w a (3 * w a (3*k+2) + 1)) b →
      PwAt nms a (w a (3 * w a (3*k+2) + 2)) m.pw → ExAt nms lits a k (.forallE ty b m)
  | letE {k ty v b} : w a (3*k) = 14 → w a (3*k+1) < k → w a (3*k+2) < k →
      w a (3 * w a (3*k+2)) = 16 → w a (3 * w a (3*k+2) + 1) < w a (3*k+2) →
      w a (3 * w a (3*k+2) + 2) < w a (3*k+2) →
      ExAt nms lits a (w a (3*k+1)) ty → ExAt nms lits a (w a (3 * w a (3*k+2) + 1)) v →
      ExAt nms lits a (w a (3 * w a (3*k+2) + 2)) b → ExAt nms lits a k (.letE ty v b)
  | lit {k l} : w a (3*k) = 17 → lits[w a (3*k+1)]? = some l → ExAt nms lits a k (.lit l)
  | proj {k s e} : w a (3*k) = 18 → w a (3*k+1) < k → w a (3*k+2) < k →
      w a (3 * w a (3*k+2)) = 19 → nms[w a (3 * w a (3*k+2) + 1)]? = some s →
      ExAt nms lits a (w a (3*k+1)) e → ExAt nms lits a k (.proj s (w a (3 * w a (3*k+2) + 2)) e)

/-- node `k` encodes `e` and lies entirely inside the arena -/
def ExIn (nms : List Name) (lits : List Literal) (a : Buf) (k : Nat) (e : Expr) : Prop :=
  ExAt nms lits a k e ∧ 3 * k + 3 ≤ a.length

def PwIn (nms : List Name) (a : Buf) (k : Nat) (pw : PropWhen) : Prop := PwAt nms a k pw ∧ 3 * k + 3 ≤ a.length

/-! ## Growth: appending words keeps every node's meaning -/

theorem NlAt.mono {nms : List Name} {a : Buf} (b : Buf) {k : Nat} {ns : List Name} (h : NlAt nms a k ns) :
    3 * k + 3 ≤ a.length → NlAt nms (a ++ b) k ns := by
  induction h with
  | nil h0 => intro hk; exact .nil (by rw [w_append (by omega)]; exact h0)
  | cons h0 h1 h2 _ ih =>
    intro hk
    exact .cons (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [w_append (by omega)]; exact h2) (by rw [w_append (by omega)]; exact ih (by omega))

theorem PwAt.mono {nms : List Name} {a : Buf} (b : Buf) {k : Nat} {pw : PropWhen} (h : PwAt nms a k pw)
    (hk : 3 * k + 3 ≤ a.length) : PwAt nms (a ++ b) k pw := by
  rcases h with ⟨h0, h1⟩ | ⟨ns, h0, h1⟩
  · exact .inl ⟨by rw [w_append (by omega)]; exact h0, h1⟩
  · exact .inr ⟨ns, h0.mono b hk, h1⟩

theorem LsAt.mono {nms : List Name} {a : Buf} (b : Buf) {k : Nat} {us : List Level} (h : LsAt nms a k us) :
    3 * k + 3 ≤ a.length → LsAt nms (a ++ b) k us := by
  induction h with
  | nil h0 => intro hk; exact .nil (by rw [w_append (by omega)]; exact h0)
  | cons h0 h1 hu h2 _ ih =>
    intro hk
    exact .cons (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [w_append (by omega)]; exact hu.mono b (by omega)) (by rw [w_append (by omega)]; exact h2)
      (by rw [w_append (by omega)]; exact ih (by omega))

theorem ExAt.mono {nms : List Name} {lits : List Literal} {a : Buf} (b : Buf) {k : Nat} {e : Expr}
    (h : ExAt nms lits a k e) : 3 * k + 3 ≤ a.length → ExAt nms lits (a ++ b) k e := by
  induction h with
  | bvar h0 => intro hk; rw [← w_append (b := b) (show 3 * _ + 1 < a.length by omega)]
               exact .bvar (by rw [w_append (by omega)]; exact h0)
  | fvar h0 h2 _ ih =>
    intro hk; rw [← w_append (b := b) (show 3 * _ + 1 < a.length by omega)]
    exact .fvar (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h2)
      (by rw [w_append (by omega)]; exact ih (by omega))
  | sort h0 h1 hu =>
    intro hk
    exact .sort (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [w_append (by omega)]; exact hu.mono b (by omega))
  | const h0 h1 h2 hl =>
    intro hk
    exact .const (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [w_append (by omega)]; exact h2) (by rw [w_append (by omega)]; exact hl.mono b (by omega))
  | app h0 h1 h2 _ _ ih1 ih2 =>
    intro hk
    exact .app (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [w_append (by omega)]; exact h2) (by rw [w_append (by omega)]; exact ih1 (by omega))
      (by rw [w_append (by omega)]; exact ih2 (by omega))
  | @lam k _ _ _ h0 h1 h2 h3 h4 h5 _ _ hp ih1 ih2 =>
    intro hk
    have q : ∀ i, i < 3 → w (a ++ b) (3 * w a (3 * k + 2) + i) = w a (3 * w a (3 * k + 2) + i) :=
      fun i hi => w_append (by omega)
    have e2 : w (a ++ b) (3 * k + 2) = w a (3 * k + 2) := w_append (by omega)
    refine .lam (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [e2]; exact h2) (by rw [e2]; simpa using (q 0 (by omega)).trans h3)
      (by rw [e2, q 1 (by omega)]; exact h4) (by rw [e2, q 2 (by omega)]; exact h5)
      (by rw [w_append (by omega)]; exact ih1 (by omega)) (by rw [e2, q 1 (by omega)]; exact ih2 (by omega))
      (by rw [e2, q 2 (by omega)]; exact hp.mono b (by omega))
  | @forallE k _ _ _ h0 h1 h2 h3 h4 h5 _ _ hp ih1 ih2 =>
    intro hk
    have q : ∀ i, i < 3 → w (a ++ b) (3 * w a (3 * k + 2) + i) = w a (3 * w a (3 * k + 2) + i) :=
      fun i hi => w_append (by omega)
    have e2 : w (a ++ b) (3 * k + 2) = w a (3 * k + 2) := w_append (by omega)
    refine .forallE (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [e2]; exact h2) (by rw [e2]; simpa using (q 0 (by omega)).trans h3)
      (by rw [e2, q 1 (by omega)]; exact h4) (by rw [e2, q 2 (by omega)]; exact h5)
      (by rw [w_append (by omega)]; exact ih1 (by omega)) (by rw [e2, q 1 (by omega)]; exact ih2 (by omega))
      (by rw [e2, q 2 (by omega)]; exact hp.mono b (by omega))
  | @letE k _ _ _ h0 h1 h2 h3 h4 h5 _ _ _ ih1 ih2 ih3 =>
    intro hk
    have q : ∀ i, i < 3 → w (a ++ b) (3 * w a (3 * k + 2) + i) = w a (3 * w a (3 * k + 2) + i) :=
      fun i hi => w_append (by omega)
    have e2 : w (a ++ b) (3 * k + 2) = w a (3 * k + 2) := w_append (by omega)
    refine .letE (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [e2]; exact h2) (by rw [e2]; simpa using (q 0 (by omega)).trans h3)
      (by rw [e2, q 1 (by omega)]; exact h4) (by rw [e2, q 2 (by omega)]; exact h5)
      (by rw [w_append (by omega)]; exact ih1 (by omega)) (by rw [e2, q 1 (by omega)]; exact ih2 (by omega))
      (by rw [e2, q 2 (by omega)]; exact ih3 (by omega))
  | lit h0 h1 =>
    intro hk
    exact .lit (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
  | @proj k _ _ h0 h1 h2 h3 h4 _ ih =>
    intro hk
    have q : ∀ i, i < 3 → w (a ++ b) (3 * w a (3 * k + 2) + i) = w a (3 * w a (3 * k + 2) + i) :=
      fun i hi => w_append (by omega)
    have e2 : w (a ++ b) (3 * k + 2) = w a (3 * k + 2) := w_append (by omega)
    rw [← q 2 (by omega), ← e2]
    refine .proj (by rw [w_append (by omega)]; exact h0) (by rw [w_append (by omega)]; exact h1)
      (by rw [e2]; exact h2) (by rw [e2]; simpa using (q 0 (by omega)).trans h3)
      (by rw [e2, q 1 (by omega)]; exact h4) (by rw [w_append (by omega)]; exact ih (by omega))

theorem ExIn.mono {nms : List Name} {lits : List Literal} {a : Buf} (b : Buf) {k : Nat} {e : Expr}
    (h : ExIn nms lits a k e) : ExIn nms lits (a ++ b) k e :=
  ⟨h.1.mono b h.2, by have := h.2; simp; omega⟩

theorem PwIn.mono {nms : List Name} {a : Buf} (b : Buf) {k : Nat} {pw : PropWhen} (h : PwIn nms a k pw) :
    PwIn nms (a ++ b) k pw :=
  ⟨h.1.mono b h.2, by have := h.2; simp; omega⟩

/-! ## The generic rebuild spec -/

/-- the operations of `x20` -/
inductive Op where
  | i1 (v : Expr)
  | lf (n : Nat)
  | i1l (v : Expr)
  | a1 (d : Nat)
  | ar (d k : Nat)
  | il (vs : List Expr)

/-- the `bvar` leaf -/
def bvL : Op → Nat → Nat → Expr
  | .i1 v, c, i => if i = c then v else if i > c then .bvar (i - 1) else .bvar i
  | .lf n, c, i => if i ≥ c then .bvar (i + n) else .bvar i
  | .i1l v, c, i => if i = c then Expr.liftLooseBVars c 0 v else if i > c then .bvar (i - 1) else .bvar i
  | .a1 _, _, i => .bvar i
  | .ar _ _, _, i => .bvar i
  | .il vs, c, j => if j < c then .bvar j
      else if h : j - c < vs.length then Expr.instantiateList vs[j - c] (vs.take (j - c)) c
      else .bvar (j - vs.length)

/-- the `fvar` leaf -/
def fvL : Op → Nat → Nat → Expr → Expr
  | .a1 d, c, i, ty => if i = d then .bvar c else .fvar i ty
  | .ar d k, c, i, ty => if d ≤ i ∧ i < d + k then .bvar (c + (d + k - 1 - i)) else .fvar i ty
  | _, _, i, ty => .fvar i ty

/-- binder constructor by kind (`true` = `lam`) -/
def mkB (l : Bool) (ty b : Expr) (m : BinderMeta) : Expr := if l then .lam ty b m else .forallE ty b m

/-- **the generic depth-indexed rebuild** -/
def rb (o : Op) : Nat → Expr → Expr
  | c, .bvar i => bvL o c i
  | c, .fvar i ty => fvL o c i ty
  | _, .sort u => .sort u
  | _, .const n us => .const n us
  | c, .app f a => .app (rb o c f) (rb o c a)
  | c, .lam ty b m => .lam (rb o c ty) (rb o (c + 1) b) m
  | c, .forallE ty b m => .forallE (rb o c ty) (rb o (c + 1) b) m
  | c, .letE ty v b => .letE (rb o c ty) (rb o c v) (rb o (c + 1) b)
  | _, .lit l => .lit l
  | c, .proj s i e => .proj s i (rb o c e)

theorem rb_i1 (v : Expr) : ∀ e d, rb (.i1 v) d e = e.instantiate1 v d := by
  intro e; induction e <;> intro d <;> simp_all [rb, bvL, fvL, Expr.instantiate1]

theorem rb_lf (n : Nat) : ∀ e c, rb (.lf n) c e = Expr.liftLooseBVars n c e := by
  intro e; induction e <;> intro c <;> simp_all [rb, bvL, fvL, Expr.liftLooseBVars]

theorem rb_i1l (v : Expr) : ∀ e d, rb (.i1l v) d e = e.instantiate1Lift v d := by
  intro e; induction e <;> intro d <;> simp_all [rb, bvL, fvL, Expr.instantiate1Lift]

theorem rb_a1 (d : Nat) : ∀ e k, rb (.a1 d) k e = e.abstract1 d k := by
  intro e; induction e <;> intro k <;> simp_all [rb, bvL, fvL, Expr.abstract1]

theorem rb_ar (d k : Nat) : ∀ e c, rb (.ar d k) c e = e.abstractRange d k c := by
  intro e; induction e <;> intro c <;> simp_all [rb, bvL, fvL, Expr.abstractRange]

theorem rb_il (vs : List Expr) : ∀ e d, rb (.il vs) d e = e.instantiateList vs d := by
  intro e; induction e <;> intro d
  case bvar j => rw [Expr.instantiateList]; simp only [rb, bvL]
  all_goals (rw [Expr.instantiateList]; simp_all [rb, fvL])

end Depfree
