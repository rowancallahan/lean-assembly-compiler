import Depfree.ExprIntern

/-! DEPFREE M3a step 4 proofs: `x33` refines the generic rebuild `rb` and keeps the interning invariant `AJ`.
Same semantic machine as `ExprArenaPf` (`SemX`, frames `FrX`, `OpAt`/`FrAt`/`StkX`); the arena invariant is `AJ`
instead of `AI`, every build goes through `mk_ok` and the `nbI_*` lemmas, and mode 2 (the second build of a binder
or `let`) is related by `Half`. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev Ar4 := Buf × Buf × UInt64 × UInt64
abbrev St33 := Ar4 × Buf × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def C33 (a : Ar4) (k : Buf) (z m o p q x c : UInt64) : Ar4 ⊕ St33 := .inr (a, k, z, m, o, p, q, x, c)

/-- one iteration of `x33` after the `U` check (verbatim) -/
def T33 (vb : Buf) (cp : UInt64) (s ht : Buf) (na v : UInt64) (k : Buf) (z m o p q x c : UInt64) : Ar4 ⊕ St33 :=
    if m == 0 then
      (let t := bget s (3 * x);
      if t == 5 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 0 then
            (if i == c then C33 (s, ht, na, p) k z 1 o p q x c
            else if c < i then
              C33 (m32 s ht na cp 5 (i - 1) 0) k z 1 o p q x c
            else C33 (s, ht, na, x) k z 1 o p q x c)
          else if o == 1 then
            (if i < c then C33 (s, ht, na, x) k z 1 o p q x c
            else C33 (m32 s ht na cp 5 (i + p) 0) k z 1 o p q x c)
          else if o == 2 then
            (if i == c then C33 (s, ht, na, v) k z 0 1 c 0 p 0
            else if c < i then
              C33 (m32 s ht na cp 5 (i - 1) 0) k z 1 o p q x c
            else C33 (s, ht, na, x) k z 1 o p q x c)
          else if o == 5 then
            (if i < c then C33 (s, ht, na, x) k z 1 o p q x c
            else if i - c < q then C33 (s, ht, na, v) k z 0 5 0 (i - c) (bget vb (i - c)) c
            else C33 (m32 s ht na cp 5 (i - q) 0) k z 1 o p q x c)
          else C33 (s, ht, na, x) k z 1 o p q x c)
        else .inl (s, ht, na, U))
      else if t == 6 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 3 then
            (if i == p then
              C33 (m32 s ht na cp 5 c 0) k z 1 o p q x c
            else C33 (s, ht, na, x) k z 1 o p q x c)
          else if o == 4 then
            (if i < p then C33 (s, ht, na, x) k z 1 o p q x c
            else if i < p + q then
              C33 (m32 s ht na cp 5 (c + (p + q - 1 - i)) 0) k z 1 o p q x c
            else C33 (s, ht, na, x) k z 1 o p q x c)
          else C33 (s, ht, na, x) k z 1 o p q x c)
        else .inl (s, ht, na, U))
      else if t == 11 then
        C33 (s, ht, na, v) (f20 k 0 o p q (bget s (3 * x + 2)) c 0 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c
      else if t == 12 then
        (let h := bget s (3 * x + 2);
        C33 (s, ht, na, v) (f20 k 2 o p q (bget s (3 * h + 1)) c 12 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c)
      else if t == 13 then
        (let h := bget s (3 * x + 2);
        C33 (s, ht, na, v) (f20 k 2 o p q (bget s (3 * h + 1)) c 13 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c)
      else if t == 14 then
        (let h := bget s (3 * x + 2);
        C33 (s, ht, na, v) (f20 k 4 o p q (bget s (3 * h + 1)) c (bget s (3 * h + 2)) 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c)
      else if t == 18 then
        C33 (s, ht, na, v) (f20 k 7 0 0 0 0 0 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c
      else C33 (s, ht, na, x) k z 1 o p q x c)
    else if m == 1 then
      (if z == 0 then .inl (s, ht, na, v)
      else
      (let h := bget k (z - 1);
      let r := bget k (z + 7);
      if h == 0 then
        C33 (s, ht, na, v) (f20 k 1 0 0 0 0 0 v 0 r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4))
      else if h == 1 then
        C33 (m32 s ht na cp 11 (bget k (z + 5)) v) k r 1 o p q x c
      else if h == 2 then
        (if bget k (z + 4) < 1099511627776 then
          C33 (s, ht, na, v) (f20 k 3 0 0 0 v 0 (bget k (z + 5)) (bget k (z + 6)) r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1)
        else .inl (s, ht, na, U))
      else if h == 3 then
        C33 (m32 s ht na cp 15 v (bget k (z + 6))) k z 2 o p q x c
      else if h == 4 then
        C33 (s, ht, na, v) (f20 k 5 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 5)) (bget k (z + 4)) v 0 r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4))
      else if h == 5 then
        (if bget k (z + 4) < 1099511627776 then
          C33 (s, ht, na, v) (f20 k 6 0 0 0 0 0 (bget k (z + 5)) v r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1)
        else .inl (s, ht, na, U))
      else if h == 6 then
        C33 (m32 s ht na cp 16 (bget k (z + 6)) v) k z 2 o p q x c
      else if h == 7 then
        C33 (m32 s ht na cp 18 v (bget k (z + 5))) k r 1 o p q x c
      else .inl (s, ht, na, U)))
    else
      (let h := bget k (z - 1);
      let r := bget k (z + 7);
      if h == 3 then C33 (m32 s ht na cp (bget k (z + 5)) (bget k (z + 3)) v) k r 1 o p q x c
      else if h == 6 then C33 (m32 s ht na cp 14 (bget k (z + 5)) v) k r 1 o p q x c
      else .inl (s, ht, na, U))

def S33 (vb : Buf) (cp : UInt64) (s ht : Buf) (na v : UInt64) (k : Buf) (z m o p q x c : UInt64) : Ar4 ⊕ St33 :=
  if v == 18446744073709551615 then .inl (s, ht, na, U) else T33 vb cp s ht na v k z m o p q x c

def G33 (n : Nat) (vb : Buf) (cp : UInt64) : Ar4 ⊕ St33 → Ar4 :=
  Sum.elim id (fun t => x33 n vb t.1 cp t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
    t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2)

theorem x33_succ (n : Nat) (vb s ht : Buf) (na v cp : UInt64) (k : Buf) (z m o p q x c : UInt64) :
    x33 (n + 1) vb (s, ht, na, v) cp k z m o p q x c = G33 n vb cp (S33 vb cp s ht na v k z m o p q x c) := by
  simp only [x33, S33, T33, C33]
  simp only [apply_ite (G33 n vb cp)]
  simp only [G33, Sum.elim_inl, Sum.elim_inr, id, U]

theorem x33_U (n : Nat) (vb s ht : Buf) (na cp : UInt64) (k : Buf) (z m o p q x c : UInt64) :
    (x33 n vb (s, ht, na, U) cp k z m o p q x c).2.2.2 = U := by
  cases n <;> simp [x33, U]

/-! ## Decoding interned nodes: `Ord` supplies the "children below the node" facts -/

section NbI
variable {nms : List Name} {lits : List Literal}

theorem nbI_bvar {s : Buf} {y : Nat} (h0 : w s (3 * y) = 5) (hy : 3 * y + 3 ≤ s.length) :
    ExIn nms lits s y (.bvar (w s (3 * y + 1))) := ⟨.bvar h0, hy⟩

theorem nbI_app {s : Buf} {N y f a : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 11) (h1 : w s (3 * y + 1) = f) (h2 : w s (3 * y + 2) = a) {F A : Expr}
    (hf : ExIn nms lits s f F) (ha : ExIn nms lits s a A) : ExIn nms lits s y (.app F A) := by
  have o := hO y hy
  have o1 := o.1 (by rw [h0]; unfold Pp1; omega)
  have o2 := o.2 (by rw [h0]; unfold Pp2; omega)
  subst h1 h2
  exact ⟨.app h0 o1 o2 hf.1 ha.1, by omega⟩

theorem nbI_proj {s : Buf} {N y e q : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 18) (h1 : w s (3 * y + 1) = e) (h2 : w s (3 * y + 2) = q) {E : Expr} {sn : Name} {i : Nat}
    (he : ExIn nms lits s e E) (hq : PrjQ nms s q sn i) : ExIn nms lits s y (.proj sn i E) := by
  have o := hO y hy
  have o1 := o.1 (by rw [h0]; unfold Pp1; omega)
  have o2 := o.2 (by rw [h0]; unfold Pp2; omega)
  obtain ⟨q0, q1, q2, q3⟩ := hq
  subst h1 h2 q3
  exact ⟨.proj h0 o1 o2 q1 q2 he.1, by omega⟩

theorem nbI_bin {s : Buf} {N y g ty b pw : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N) (l : Bool)
    (h0 : w s (3 * y) = if l then 12 else 13) (h1 : w s (3 * y + 1) = ty) (h2 : w s (3 * y + 2) = g)
    (g0 : w s (3 * g) = 15) (g1 : w s (3 * g + 1) = b) (g2 : w s (3 * g + 2) = pw)
    {T B : Expr} {P : PropWhen} (ht : ExIn nms lits s ty T) (hb : ExIn nms lits s b B) (hp : PwIn nms s pw P) :
    ExIn nms lits s y (mkB l T B ⟨P⟩) := by
  have o := hO y hy
  have o1 := o.1 (by rw [h0]; unfold Pp1; split <;> omega)
  have o2 := o.2 (by rw [h0]; unfold Pp2; split <;> omega)
  rw [h2] at o2
  have og := hO g (by omega)
  have og1 := og.1 (by rw [g0]; unfold Pp1; omega)
  have og2 := og.2 (by rw [g0]; unfold Pp2; omega)
  subst h1 h2 g1 g2
  cases l
  · simp only [mkB, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
    exact ⟨.forallE h0 o1 o2 g0 og1 og2 ht.1 hb.1 hp.1, by omega⟩
  · simp only [mkB, ↓reduceIte] at h0 ⊢
    exact ⟨.lam h0 o1 o2 g0 og1 og2 ht.1 hb.1 hp.1, by omega⟩

theorem nbI_let {s : Buf} {N y g ty v b : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 14) (h1 : w s (3 * y + 1) = ty) (h2 : w s (3 * y + 2) = g)
    (g0 : w s (3 * g) = 16) (g1 : w s (3 * g + 1) = v) (g2 : w s (3 * g + 2) = b)
    {T V B : Expr} (ht : ExIn nms lits s ty T) (hv : ExIn nms lits s v V) (hb : ExIn nms lits s b B) :
    ExIn nms lits s y (.letE T V B) := by
  have o := hO y hy
  have o1 := o.1 (by rw [h0]; unfold Pp1; omega)
  have o2 := o.2 (by rw [h0]; unfold Pp2; omega)
  rw [h2] at o2
  have og := hO g (by omega)
  have og1 := og.1 (by rw [g0]; unfold Pp1; omega)
  have og2 := og.2 (by rw [g0]; unfold Pp2; omega)
  subst h1 h2 g1 g2
  exact ⟨.letE h0 o1 o2 g0 og1 og2 ht.1 hv.1 hb.1, by omega⟩

end NbI

/-! ## Encoding of the machine state -/

/-- mode 2: node `y` is the helper of the binder / `let` that the top frame `fr` will build; `r` is the result -/
def Half (nms : List Name) (lits : List Literal) (s : Buf) (y : Nat) : FrX → Expr → Prop
  | .binB l ty m, r => ∃ B, r = mkB l ty B m ∧ 3 * y + 3 ≤ s.length ∧ w s (3 * y) = 15 ∧
      ExIn nms lits s (w s (3 * y + 1)) B ∧ PwIn nms s (w s (3 * y + 2)) m.pw
  | .letC ty v, r => ∃ B, r = .letE ty v B ∧ 3 * y + 3 ≤ s.length ∧ w s (3 * y) = 16 ∧
      ExIn nms lits s (w s (3 * y + 1)) v ∧ ExIn nms lits s (w s (3 * y + 2)) B
  | _, _ => False

section Enc
variable (nms : List Name) (lits : List Literal) (vb : Buf) (VS : List Expr) (cp : UInt64) (NN : Nat)

def RY : St33 → SemX → Prop
  | ((s, ht, na, _), k, z, m, o, p, q, x, c), .eval op cc e st => AJ cp NN s ht na ∧ VRelX nms lits vb VS s ∧
      m = 0 ∧ OpAt nms lits VS s o p q op ∧ ExIn nms lits s x.toNat e ∧ c.toNat = cc ∧ StkX nms lits VS s k z.toNat st
  | ((s, ht, na, v), k, z, m, _, _, _, _, _), .ret r st => AJ cp NN s ht na ∧ VRelX nms lits vb VS s ∧
      ((m = 1 ∧ ExIn nms lits s v.toNat r ∧ StkX nms lits VS s k z.toNat st) ∨
       (m = 2 ∧ ∃ fr, StkX nms lits VS s k z.toNat (fr :: st) ∧ Half nms lits s v.toNat fr r))

/-- what one step must achieve, from arena `s` and stack `k` -/
def Step33 (s k : Buf) (σ : SemX) : Ar4 ⊕ St33 → Prop
  | .inl (s', ht', na', y) => y ≠ U → ∃ t, s' = s ++ t ∧ AJ cp NN s' ht' na' ∧ ExIn nms lits s' y.toNat (AnsX σ)
  | .inr st => st.1.2.2.2 = U ∨ ∃ t σ', st.1.1 = s ++ t ∧ RY nms lits vb VS cp NN st σ' ∧ AnsX σ' = AnsX σ ∧
      st.2.1.length ≤ k.length + 9

end Enc

theorem Half.mono {nms : List Name} {lits : List Literal} {s : Buf} (t : Buf) {y : Nat} {fr : FrX} {r : Expr}
    (h : Half nms lits s y fr r) : Half nms lits (s ++ t) y fr r := by
  cases fr <;> simp only [Half] at h ⊢
  · obtain ⟨B, h1, h2, h3, h4, h5⟩ := h
    refine ⟨B, h1, by simp; omega, by rw [w_append (by omega)]; exact h3, ?_, ?_⟩
    · rw [w_append (by omega)]; exact h4.mono t
    · rw [w_append (by omega)]; exact h5.mono t
  · obtain ⟨B, h1, h2, h3, h4, h5⟩ := h
    refine ⟨B, h1, by simp; omega, by rw [w_append (by omega)]; exact h3, ?_, ?_⟩
    · rw [w_append (by omega)]; exact h4.mono t
    · rw [w_append (by omega)]; exact h5.mono t

/-! ## Transitions -/

section T
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr} {cp : UInt64} {NN : Nat}
variable {s ht k : Buf} {na v z : UInt64} {σ : SemX}

theorem AJ.len' {s ht : Buf} {na : UInt64} (h : AJ cp NN s ht na) : s.length < 2 ^ 42 := by
  have := h.len; omega

theorem YT_U {s' ht' : Buf} {na' : UInt64} : Step33 nms lits vb VS cp NN s k σ (.inl (s', ht', na', U)) :=
  fun h => absurd rfl h

theorem YT_fin {y : UInt64} {r : Expr} (hA : AJ cp NN s ht na) (hv : ExIn nms lits s y.toNat r) (hans : r = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (.inl (s, ht, na, y)) := fun _ => ⟨[], by simp, hA, hans ▸ hv⟩

/-- return a value, arena unchanged -/
theorem YT_ret0 {y : UInt64} {r : Expr} {st : List FrX} {o p q x c : UInt64}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hy : ExIn nms lits s y.toNat r)
    (hz : StkX nms lits VS s k z.toNat st) (hans : KX st r = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (C33 (s, ht, na, y) k z 1 o p q x c) :=
  .inr ⟨[], .ret r st, by simp, ⟨hA, hV, .inl ⟨rfl, hy, hz⟩⟩, hans, by simp⟩

/-- continue with a new task, same stack -/
theorem YT_ev {o p q x c y : UInt64} {op : Op} {cc : Nat} {e : Expr} {st : List FrX} (hA : AJ cp NN s ht na)
    (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op) (hx : ExIn nms lits s x.toNat e)
    (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) (hans : KX st (rb op cc e) = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (C33 (s, ht, na, y) k z 0 o p q x c) :=
  .inr ⟨[], .eval op cc e st, by simp, ⟨hA, hV, rfl, ho, hx, hc, hz⟩, hans, by simp⟩

/-- push a frame onto the stack whose top is `z'`, and continue with a task -/
theorem YT_push {z' o p q x c y h o1 p1 q1 n1 c1 u1 r1 : UInt64} {op : Op} {cc : Nat} {e : Expr} {fr : FrX}
    {st : List FrX} (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64)
    (ho : OpAt nms lits VS s o p q op) (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc)
    (hz : StkX nms lits VS s k z'.toNat st) (hf : FrAt nms lits VS s h o1 p1 q1 n1 c1 u1 r1 fr)
    (hans : KX (fr :: st) (rb op cc e) = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (C33 (s, ht, na, y) (f20 k h o1 p1 q1 n1 c1 u1 r1 z') (bsize k + 1) 0 o p q x c) :=
  .inr ⟨[], .eval op cc e (fr :: st), by simp, ⟨hA, hV, rfl, ho, hx, hc, hz.push hk hf⟩, hans, by simp [f20_eq]⟩

/-- one interning build, then return the new node -/
theorem YT_mk {T A B : UInt64} {r : Expr} {st : List FrX} {z' o p q x c : UInt64}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (ht0 : T ≠ 18446744073709551615)
    (hF : Fit T.toNat A.toNat B.toNat na.toNat) (hP : PadT T.toNat A.toNat B.toNat) (hS : SrtT s T.toNat A.toNat B.toNat)
    (hdec : ∀ (L : Buf) (N y : Nat), (s ++ L).length = 3 * N → Ord (s ++ L) N → y < N →
      w (s ++ L) (3 * y) = T.toNat → w (s ++ L) (3 * y + 1) = A.toNat → w (s ++ L) (3 * y + 2) = B.toNat →
      ExIn nms lits (s ++ L) y r)
    (hz : StkX nms lits VS s k z'.toNat st) (hans : KX st r = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (C33 (m32 s ht na cp T A B) k z' 1 o p q x c) := by
  generalize hr : m32 s ht na cp T A B = R
  by_cases hv : R.2.2.2 = U
  · exact .inl hv
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ := mk_ok hA ht0 hF hP hS hr hv
  obtain ⟨s', ht', na', y⟩ := R
  simp only at hA' hL hlt w0 w1 w2 hv
  subst hL
  refine .inr ⟨L, .ret r st, rfl, ⟨hA', hV.mono L, .inl ⟨rfl, ?_, hz.monoS L⟩⟩, hans, by simp [C33]⟩
  exact hdec L na'.toNat y.toNat hA'.len.1 hA'.od hlt w0 w1 w2

/-- the first build of a binder / `let` (its helper node), then mode 2 -/
theorem YT_half {T A B : UInt64} {r : Expr} {fr : FrX} {st : List FrX} {o p q x c : UInt64}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (ht0 : T ≠ 18446744073709551615)
    (hF : Fit T.toNat A.toNat B.toNat na.toNat) (hP : PadT T.toNat A.toNat B.toNat) (hS : SrtT s T.toNat A.toNat B.toNat)
    (hdec : ∀ (L : Buf) (N y : Nat), (s ++ L).length = 3 * N → y < N →
      w (s ++ L) (3 * y) = T.toNat → w (s ++ L) (3 * y + 1) = A.toNat → w (s ++ L) (3 * y + 2) = B.toNat →
      Half nms lits (s ++ L) y fr r)
    (hz : StkX nms lits VS s k z.toNat (fr :: st)) (hans : KX st r = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (C33 (m32 s ht na cp T A B) k z 2 o p q x c) := by
  generalize hr : m32 s ht na cp T A B = R
  by_cases hv : R.2.2.2 = U
  · exact .inl hv
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ := mk_ok hA ht0 hF hP hS hr hv
  obtain ⟨s', ht', na', y⟩ := R
  simp only at hA' hL hlt w0 w1 w2 hv
  subst hL
  exact .inr ⟨L, .ret r st, rfl, ⟨hA', hV.mono L, .inr ⟨rfl, fr, hz.monoS L,
    hdec L na'.toNat y.toNat hA'.len.1 hlt w0 w1 w2⟩⟩, hans, by simp [C33]⟩

end T

section T2
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr} {cp : UInt64} {NN : Nat}
variable {s ht k : Buf} {na v z : UInt64} {σ : SemX}

theorem YT_nbv {j : UInt64} {J : Nat} {st : List FrX} {o p q x c : UInt64}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hz : StkX nms lits VS s k z.toNat st) (hj : j.toNat = J)
    (hans : KX st (.bvar J) = AnsX σ) :
    Step33 nms lits vb VS cp NN s k σ (C33 (m32 s ht na cp 5 j 0) k z 1 o p q x c) :=
  YT_mk hA hV (by decide) (by simp [Fit, Pp1, Pp2]) (by simp [PadT]) (by simp [SrtT])
    (fun L N y hl hO hy w0 w1 w2 => by rw [← hj, ← w1]; exact nbI_bvar (by simpa using w0) (by omega)) hz hans

end T2

section Ev
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr} {cp : UInt64} {NN : Nat}

set_option maxHeartbeats 1000000 in
theorem evY_bvar {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc I : Nat} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.bvar I)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc (.bvar I) st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  have ri := rdX_bvar hx hs
  simp (config := {decide := true}) only [T33, tg, tagX, ↓reduceIte]
  generalize bget s (3 * x + 1) = i at ri ⊢
  cases hg : (g20 i c p q == 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact YT_U
  obtain ⟨bi, bc, bp, bq⟩ := g20_ok hg
  simp only [↓reduceIte]
  have hret : ∀ {r : Expr}, r = .bvar I → KX st r = AnsX (.eval op cc (.bvar I) st) → Step33 nms lits vb VS cp NN s k
      (.eval op cc (.bvar I) st) (C33 (s, ht, na, x) k z 1 o p q x c) := fun hr ha => YT_ret0 hA hV (hr ▸ hx) hz ha
  cases op with
  | i1 w0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, ueq, UInt64.lt_iff_toNat_lt, ri, hc, UInt64.reduceToNat]
    by_cases h1 : I = cc
    · simp only [h1, decide_true, ↓reduceIte]
      exact YT_ret0 hA hV hw hz (by simp [AnsX, rb, bvL])
    · by_cases h2 : cc < I
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact YT_nbv hA hV hz (tn_sub (by simp only [UInt64.reduceToNat]; try omega)) (by simp [AnsX, rb, bvL, h1, h2, ri])
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hret rfl (by simp [AnsX, rb, bvL, h1, h2])
  | lf n0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, ri, hc, UInt64.reduceToNat]
    by_cases h1 : I < cc
    · have h1' : ¬ I ≥ cc := by omega
      simp only [h1, ↓reduceIte]; exact hret rfl (by simp [AnsX, rb, bvL, h1'])
    · have h1' : I ≥ cc := by omega
      simp only [h1, ↓reduceIte]
      exact YT_nbv hA hV hz (tn_add (by omega)) (by simp [AnsX, rb, bvL, ri, hw, h1'])
  | i1l w0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, ueq, UInt64.lt_iff_toNat_lt, ri, hc, UInt64.reduceToNat]
    by_cases h1 : I = cc
    · simp only [h1, decide_true, ↓reduceIte]
      exact YT_ev (op := .lf cc) hA hV ⟨rfl, hc⟩ hw rfl hz (by simp [AnsX, rb, bvL, rb_lf])
    · by_cases h2 : cc < I
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact YT_nbv hA hV hz (tn_sub (by simp only [UInt64.reduceToNat]; try omega)) (by simp [AnsX, rb, bvL, h1, h2, ri])
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hret rfl (by simp [AnsX, rb, bvL, h1, h2])
  | a1 d0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte]
    exact hret rfl (by simp [AnsX, rb, bvL])
  | ar d0 k0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte]
    exact hret rfl (by simp [AnsX, rb, bvL])
  | il vs =>
    obtain ⟨rfl, hq, rfl⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, ri, hc, UInt64.reduceToNat]
    by_cases h1 : I < cc
    · simp only [h1, ↓reduceIte]; exact hret rfl (by simp [AnsX, rb, bvL, h1])
    · have hic : (i - c).toNat = I - cc := by rw [tn_sub (by omega), ri, hc]
      simp only [h1, ↓reduceIte, hic]
      by_cases h2 : I - cc < q.toNat
      · simp only [h2, ↓reduceIte]
        have hJ : I - cc < VS.length := by omega
        have hb : bget vb (i - c) = vb.getD (I - cc) 0 := by simp [bget, hic]
        rw [hb]
        refine YT_ev (op := .il (VS.take (I - cc))) hA hV ⟨rfl, ?_, by rw [hic]⟩ (hV.2 _ hJ) hc hz ?_
        · rw [hic]; omega
        · simp only [AnsX, rb, bvL, h1, ↓reduceIte, List.length_take, rb_il]
          rw [dite_eq_left (by omega)]
          simp [List.take_take, Nat.min_eq_left (show I - cc ≤ q.toNat by omega)]
      · simp only [h2, ↓reduceIte]
        refine YT_nbv hA hV hz (tn_sub (by omega)) ?_
        simp only [AnsX, rb, bvL, h1, ↓reduceIte, List.length_take]
        rw [dite_eq_right (by omega), ri, Nat.min_eq_left hq]

set_option maxHeartbeats 1000000 in
theorem evY_fvar {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc I : Nat} {ty : Expr} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.fvar I ty)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc (.fvar I ty) st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  have ri := rdX_fvar hx hs
  simp (config := {decide := true}) only [T33, tg, tagX, ↓reduceIte]
  generalize bget s (3 * x + 1) = i at ri ⊢
  cases hg : (g20 i c p q == 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact YT_U
  obtain ⟨bi, bc, bp, bq⟩ := g20_ok hg
  simp only [↓reduceIte]
  have hret : KX st (.fvar I ty) = AnsX (.eval op cc (.fvar I ty) st) → Step33 nms lits vb VS cp NN s k
      (.eval op cc (.fvar I ty) st) (C33 (s, ht, na, x) k z 1 o p q x c) := fun ha => YT_ret0 hA hV hx hz ha
  cases op
  case a1 d0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, ueq, UInt64.lt_iff_toNat_lt, ri, hw,
      UInt64.reduceToNat]
    by_cases h1 : I = d0
    · simp only [h1, decide_true, ↓reduceIte]
      exact YT_nbv hA hV hz hc (by simp [AnsX, rb, fvL])
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact hret (by simp [AnsX, rb, fvL, h1])
  case ar d0 k0 =>
    obtain ⟨rfl, hw, hk⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, ri, hw,
      UInt64.reduceToNat]
    by_cases h1 : I < d0
    · have h1' : ¬ (d0 ≤ I ∧ I < d0 + k0) := by omega
      simp only [h1, ↓reduceIte]; exact hret (by simp only [AnsX, rb, fvL, h1', ↓reduceIte])
    · have hpq : (p + q).toNat = d0 + k0 := by rw [tn_add (by omega), hw, hk]
      simp only [h1, ↓reduceIte, hpq]
      by_cases h2 : I < d0 + k0
      · simp only [h2, ↓reduceIte]
        have e1 : (p + q - 1).toNat = d0 + k0 - 1 := by rw [tn_sub (by simp; omega), hpq]; rfl
        have e2 : (p + q - 1 - i).toNat = d0 + k0 - 1 - I := by rw [tn_sub (by omega), e1, ri]
        have e3 : (c + (p + q - 1 - i)).toNat = cc + (d0 + k0 - 1 - I) := by
          rw [tn_add (by rw [e2]; omega), e2, hc]
        have h3 : d0 ≤ I ∧ I < d0 + k0 := by omega
        exact YT_nbv hA hV hz e3 (by simp only [AnsX, rb, fvL, h3, and_self, ↓reduceIte])
      · have h3 : ¬ (d0 ≤ I ∧ I < d0 + k0) := by omega
        simp only [h2, ↓reduceIte]; exact hret (by simp only [AnsX, rb, fvL, h3, ↓reduceIte])
  all_goals
    obtain ⟨rfl, _⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte]
    exact hret (by simp [AnsX, rb, fvL])

theorem evY_app {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc : Nat} {f a : Expr} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.app f a)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc (.app f a) st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  have rd := rdX_app hx hs
  simp (config := {decide := true}) only [T33, tg, tagX, ↓reduceIte]
  exact YT_push (fr := .appA op cc a) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2, hc⟩ (by simp [KX, AnsX, rb])

theorem evY_bin {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc : Nat} {l : Bool} {ty b : Expr}
    {m : BinderMeta} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (mkB l ty b m)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc (mkB l ty b m) st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  have rd := rdX_bin hx hs
  have hans : KX (.binA l op cc b m :: st) (rb op cc ty) = AnsX (.eval op cc (mkB l ty b m) st) := by
    cases l <;> simp [KX, AnsX, rb, mkB]
  cases l
  · simp only [mkB, Bool.false_eq_true, ↓reduceIte, tagX] at tg
    simp (config := {decide := true}) only [T33, tg, ↓reduceIte]
    exact YT_push (fr := .binA false op cc b m) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2.1, hc, rfl, rd.2.2⟩ hans
  · simp only [mkB, ↓reduceIte, tagX] at tg
    simp (config := {decide := true}) only [T33, tg, ↓reduceIte]
    exact YT_push (fr := .binA true op cc b m) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2.1, hc, rfl, rd.2.2⟩ hans

theorem evY_let {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc : Nat} {ty val b : Expr} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.letE ty val b)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc (.letE ty val b) st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  have rd := rdX_let hx hs
  simp (config := {decide := true}) only [T33, tg, tagX, ↓reduceIte]
  exact YT_push (fr := .letA op cc val b) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2.1, hc, rd.2.2⟩
    (by simp [KX, AnsX, rb])

theorem evY_proj {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc : Nat} {sn : Name} {i : Nat} {e : Expr}
    {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.proj sn i e)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc (.proj sn i e) st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  have rd := rdX_proj hx hs
  simp (config := {decide := true}) only [T33, tg, tagX, ↓reduceIte]
  exact YT_push (fr := .projA sn i) hA hV hk ho rd.1 hc hz ⟨rfl, rd.2⟩ (by simp [KX, AnsX, rb])

theorem evY_id {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc : Nat} {e : Expr} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc)
    (hz : StkX nms lits VS s k z.toNat st) (he : tagX e = 7 ∨ tagX e = 8 ∨ tagX e = 17) (hr : rb op cc e = e) :
    Step33 nms lits vb VS cp NN s k (.eval op cc e st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have tg := rdX_tag hx hs
  rcases he with he | he | he <;> rw [he] at tg <;>
    simp (config := {decide := true}) only [T33, tg, ↓reduceIte] <;>
    exact YT_ret0 hA hV hx hz (by simp [AnsX, hr])

theorem stepY_eval {s ht k : Buf} {na v z o p q x c : UInt64} {op : Op} {cc : Nat} {e : Expr} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.eval op cc e st) (T33 vb cp s ht na v k z 0 o p q x c) := by
  cases e with
  | bvar i => exact evY_bvar hA hV ho hx hc hz
  | fvar i ty => exact evY_fvar hA hV ho hx hc hz
  | sort u => exact evY_id hA hV hx hc hz (by simp [tagX]) rfl
  | const n us => exact evY_id hA hV hx hc hz (by simp [tagX]) rfl
  | app f a => exact evY_app hA hV hk ho hx hc hz
  | lam ty b m => exact evY_bin (l := true) hA hV hk ho hx hc hz
  | forallE ty b m => exact evY_bin (l := false) hA hV hk ho hx hc hz
  | letE ty val b => exact evY_let hA hV hk ho hx hc hz
  | lit l => exact evY_id hA hV hx hc hz (by simp [tagX]) rfl
  | proj sn i e => exact evY_proj hA hV hk ho hx hc hz

end Ev

section Ret
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr} {cp : UInt64} {NN : Nat}

theorem fit_lt {s : Buf} {N : Nat} (hl : s.length = 3 * N) {u : UInt64} {E : Expr} (h : ExIn nms lits s u.toNat E) :
    u.toNat < N := by have := h.2; omega

set_option maxHeartbeats 2000000 in
theorem stepY_ret {s ht k : Buf} {na v z o p q x c : UInt64} {rr : Expr} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64)
    (hv : ExIn nms lits s v.toNat rr) (hz : StkX nms lits VS s k z.toNat st) :
    Step33 nms lits vb VS cp NN s k (.ret rr st) (T33 vb cp s ht na v k z 1 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have hl := hA.len.1
  have hz00 := hz
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    simp (config := {decide := true}) only [T33, ↓reduceIte]
    exact YT_fin hA hv (by simp [AnsX, KX])
  | @cons zn z' fr st' h1 h8 hf hp hlt hst =>
    have hz0 : (z == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hzn; omega
    have rk : ∀ i : Nat, i ≤ 7 → bget k (z + UInt64.ofNat i) = k.getD (zn + i) 0 := fun i hi => by
      rw [bget_zi i (by omega) (by omega), hzn]
    have r0 : bget k z = k.getD zn 0 := by simpa using rk 0 (by omega)
    have r1 := rk 1 (by omega); have r2 := rk 2 (by omega); have r3 := rk 3 (by omega)
    have r4 := rk 4 (by omega); have r5 := rk 5 (by omega); have r6 := rk 6 (by omega); have r7 := rk 7 (by omega)
    simp only [UInt64.reduceOfNat] at r1 r2 r3 r4 r5 r6 r7
    have rm : bget k (z - 1) = k.getD (zn - 1) 0 := by rw [bget_zm1 (by omega), hzn]
    have rp : (k.getD (zn + 7) 0).toNat = z' := hp
    have hst' : StkX nms lits VS s k (k.getD (zn + 7) 0).toNat st' := by rw [rp]; exact hst
    simp (config := {decide := true}) only [T33, hz0, Bool.false_eq_true, ↓reduceIte, rm, r0, r1, r2, r3, r4,
      r5, r6, r7]
    generalize k.getD (zn - 1) 0 = H at hf ⊢
    generalize k.getD zn 0 = W1 at hf ⊢
    generalize k.getD (zn + 1) 0 = W2 at hf ⊢
    generalize k.getD (zn + 2) 0 = W3 at hf ⊢
    generalize k.getD (zn + 3) 0 = W4 at hf ⊢
    generalize k.getD (zn + 4) 0 = W5 at hf ⊢
    generalize k.getD (zn + 5) 0 = W6 at hf ⊢
    generalize k.getD (zn + 6) 0 = W7 at hf ⊢
    generalize k.getD (zn + 7) 0 = R at hst' ⊢
    cases fr with
    | appA op cc a =>
      obtain ⟨rfl, ho, ha, hc⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      exact YT_push (fr := .appB rr) hA hV hk ho ha hc hst' ⟨rfl, hv⟩ (by simp [KX, AnsX])
    | appB f =>
      obtain ⟨rfl, hf'⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      refine YT_mk (r := .app f rr) hA hV (by decide) ⟨fun _ => fit_lt hl hf', fun _ => fit_lt hl hv⟩ (by simp [PadT])
        (by simp [SrtT]) ?_ hst' (by simp [KX, AnsX])
      intro L N y hl' hO hy w0 w1 w2
      exact nbI_app hO hl' hy (by simpa using w0) w1 w2 (hf'.mono L) (hv.mono L)
    | binA l op cc b m =>
      obtain ⟨rfl, ho, hb, hc, hu, hpw⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : W5.toNat < 1099511627776
      · simp only [hn, ↓reduceIte]
        exact YT_push (fr := .binB l rr m) hA hV hk ho hb (cUp hc hn) hst' ⟨rfl, hv, hu, hpw⟩
          (by cases l <;> simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact YT_U
    | binB l ty m =>
      obtain ⟨rfl, hty, rfl, hpw⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      have hpl : W7.toNat < na.toNat := by have := hpw.2; omega
      refine YT_half (fr := .binB l ty m) (r := mkB l ty rr m) hA hV (by decide)
        ⟨fun _ => fit_lt hl hv, fun _ => hpl⟩ (by simp [PadT]) (by simp [SrtT]) ?_ hz00 (by simp [KX, AnsX])
      intro L N y hl' hy w0 w1 w2
      exact ⟨rr, rfl, by omega, by simpa using w0, by rw [w1]; exact hv.mono L, by rw [w2]; exact hpw.mono L⟩
    | letA op cc val b =>
      obtain ⟨rfl, ho, hval, hc, hb⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      exact YT_push (fr := .letB op cc b rr) hA hV hk ho hval hc hst' ⟨rfl, ho, hb, hc, hv⟩ (by simp [KX, AnsX])
    | letB op cc b ty =>
      obtain ⟨rfl, ho, hb, hc, hty⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : W5.toNat < 1099511627776
      · simp only [hn, ↓reduceIte]
        exact YT_push (fr := .letC ty rr) hA hV hk ho hb (cUp hc hn) hst' ⟨rfl, hty, hv⟩ (by simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact YT_U
    | letC ty val =>
      obtain ⟨rfl, hty, hval⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      refine YT_half (fr := .letC ty val) (r := .letE ty val rr) hA hV (by decide)
        ⟨fun _ => fit_lt hl hval, fun _ => fit_lt hl hv⟩ (by simp [PadT]) (by simp [SrtT]) ?_ hz00 (by simp [KX, AnsX])
      intro L N y hl' hy w0 w1 w2
      exact ⟨rr, rfl, by omega, by simpa using w0, by rw [w1]; exact hval.mono L, by rw [w2]; exact hv.mono L⟩
    | projA sn i =>
      obtain ⟨rfl, hq⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      have hql : W6.toNat < na.toNat := by have := hq.1; omega
      refine YT_mk (r := .proj sn i rr) hA hV (by decide) ⟨fun _ => fit_lt hl hv, fun _ => hql⟩ (by simp [PadT])
        (by simp [SrtT]) ?_ hst' (by simp [KX, AnsX])
      intro L N y hl' hO hy w0 w1 w2
      exact nbI_proj hO hl' hy (by simpa using w0) w1 w2 (hv.mono L) (hq.mono L)

end Ret

section Half2
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr} {cp : UInt64} {NN : Nat}

set_option maxHeartbeats 1000000 in
/-- mode 2: build the binder / `let` node from the helper just interned, and pop the frame -/
theorem stepY_half {s ht k : Buf} {na v z o p q x c : UInt64} {r : Expr} {fr : FrX} {st : List FrX}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64)
    (hz : StkX nms lits VS s k z.toNat (fr :: st)) (hh : Half nms lits s v.toNat fr r) :
    Step33 nms lits vb VS cp NN s k (.ret r st) (T33 vb cp s ht na v k z 2 o p q x c) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have hl := hA.len.1
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | @cons zn z' fr st' h1 h8 hf hp hlt hst =>
    have rk : ∀ i : Nat, i ≤ 7 → bget k (z + UInt64.ofNat i) = k.getD (zn + i) 0 := fun i hi => by
      rw [bget_zi i (by omega) (by omega), hzn]
    have r3 := rk 3 (by omega); have r5 := rk 5 (by omega); have r7 := rk 7 (by omega)
    simp only [UInt64.reduceOfNat] at r3 r5 r7
    have rm : bget k (z - 1) = k.getD (zn - 1) 0 := by rw [bget_zm1 (by omega), hzn]
    have rp : (k.getD (zn + 7) 0).toNat = z' := hp
    have hst' : StkX nms lits VS s k (k.getD (zn + 7) 0).toNat st := by rw [rp]; exact hst
    simp (config := {decide := true}) only [T33, Bool.false_eq_true, ↓reduceIte, rm, r3, r5, r7]
    generalize k.getD (zn - 1) 0 = H at hf ⊢
    generalize k.getD (zn + 3) 0 = W4 at hf ⊢
    generalize k.getD (zn + 5) 0 = W6 at hf ⊢
    generalize k.getD (zn + 6) 0 = W7 at hf ⊢
    generalize k.getD (zn + 7) 0 = R at hst' ⊢
    cases fr
    case binB l ty m =>
      obtain ⟨rfl, hty, rfl, hpw⟩ := hf
      obtain ⟨B, rfl, hy3, h0, hb, hp'⟩ := hh
      simp (config := {decide := true}) only [↓reduceIte]
      have hm : (⟨m.pw⟩ : BinderMeta) = m := by cases m; rfl
      refine YT_mk (r := mkB l ty B m) hA hV (by cases l <;> decide)
        ⟨fun _ => fit_lt hl hty, fun _ => by omega⟩ (by cases l <;> simp [PadT]) (by cases l <;> simp [SrtT]) ?_
        hst' (by simp [KX, AnsX])
      intro L N y hl' hO hy w0 w1 w2
      rw [← hm]
      exact nbI_bin hO hl' hy l (by cases l <;> simpa using w0) w1 w2 (by rw [w_append (by omega)]; exact h0)
        (w_append (by omega)) (w_append (by omega)) (hty.mono L) (hb.mono L) (hp'.mono L)
    case letC ty val =>
      obtain ⟨rfl, hty, hval⟩ := hf
      obtain ⟨B, rfl, hy3, h0, hv', hb⟩ := hh
      simp (config := {decide := true}) only [↓reduceIte]
      refine YT_mk (r := .letE ty val B) hA hV (by decide)
        ⟨fun _ => fit_lt hl hty, fun _ => by omega⟩ (by simp [PadT]) (by simp [SrtT]) ?_ hst' (by simp [KX, AnsX])
      intro L N y hl' hO hy w0 w1 w2
      exact nbI_let hO hl' hy (by simpa using w0) w1 w2 (by rw [w_append (by omega)]; exact h0)
        (w_append (by omega)) (w_append (by omega)) (hty.mono L) (hv'.mono L) (hb.mono L)
    all_goals exact hh.elim

end Half2

section Run
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr} {cp : UInt64} {NN : Nat}

theorem stepY {s ht k : Buf} {na v z m o p q x c : UInt64} {σ : SemX}
    (hR : RY nms lits vb VS cp NN ((s, ht, na, v), k, z, m, o, p, q, x, c) σ) (hk : k.length + 9 < 2 ^ 64) :
    Step33 nms lits vb VS cp NN s k σ (S33 vb cp s ht na v k z m o p q x c) := by
  unfold S33
  split
  · exact YT_U
  · cases σ with
    | eval op cc e st =>
      obtain ⟨hA, hV, rfl, ho, hx, hc, hz⟩ := hR
      exact stepY_eval hA hV hk ho hx hc hz
    | ret r st =>
      obtain ⟨hA, hV, ⟨rfl, hv, hz⟩ | ⟨rfl, fr, hz, hh⟩⟩ := hR
      · exact stepY_ret hA hV hk hv hz
      · exact stepY_half hA hV hk hz hh

theorem x33_run : ∀ (n : Nat) (s ht : Buf) (na v : UInt64) (k : Buf) (z m o p q x c : UInt64) (σ : SemX),
    RY nms lits vb VS cp NN ((s, ht, na, v), k, z, m, o, p, q, x, c) σ → k.length + 9 * n < 2 ^ 64 →
    ∀ R, x33 n vb (s, ht, na, v) cp k z m o p q x c = R → R.2.2.2 ≠ U →
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ ExIn nms lits R.1 R.2.2.2.toNat (AnsX σ) := by
  intro n
  induction n with
  | zero =>
    intro s ht na v k z m o p q x c σ _ _ R hr hU
    simp only [x33] at hr; subst hr; exact absurd rfl hU
  | succ n ih =>
    intro s ht na v k z m o p q x c σ hR hk R hr hU
    have hS := stepY (vb := vb) (m := m) (o := o) (p := p) (q := q) (x := x) (c := c) hR (by omega)
    rw [x33_succ] at hr
    revert hS hr
    cases S33 vb cp s ht na v k z m o p q x c with
    | inl res =>
      obtain ⟨s', ht', na', y⟩ := res
      intro hr hS
      simp only [G33, Sum.elim_inl, id] at hr; subst hr
      exact hS hU
    | inr st =>
      obtain ⟨⟨s', ht', na', v'⟩, k', z', m', o', p', q', x', c'⟩ := st
      intro hr hS
      simp only [G33, Sum.elim_inr] at hr
      rcases hS with hU' | ⟨t, σ', hs', hR', hA', hlen⟩
      · subst hU'; subst hr; exact absurd (x33_U _ _ _ _ _ _ _ _ _ _ _ _ _ _) hU
      · simp only at hs' hlen
        obtain ⟨t2, h1, h2, h3⟩ := ih s' ht' na' v' k' z' m' o' p' q' x' c' σ' hR' (by omega) R hr hU
        refine ⟨t ++ t2, ?_, h2, ?_⟩
        · rw [h1, hs', List.append_assoc]
        · rw [← hA']; exact h3

/-- **`x34` refines the generic rebuild and keeps `AJ`.** Started on node `x` encoding `e`, at depth `c`, with op
words encoding `op`, on an arena/table pair satisfying `AJ`: any answer other than `U` is a node of the grown arena
encoding `rb op cc e`, the arena only grows, and `AJ` holds for the result (so the arena stays hash-consed). -/
theorem x34_ok {s ht : Buf} {na o p q x c : UInt64} {op : Op} {cc : Nat} {e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc) (h : x34 vb s ht na cp o p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ ExIn nms lits R.1 R.2.2.2.toNat (rb op cc e) := by
  have := x33_run (nms := nms) (lits := lits) (VS := VS) 4294967296 s ht na 0 bnew 0 0 o p q x c (.eval op cc e [])
    ⟨hA, hV, rfl, ho, hx, hc, .nil⟩ (by simp [bnew]) R h hy
  simpa [AnsX, KX] using this

/-! Instances: each con-leche operation. -/

theorem x34_inst1 {s ht : Buf} {na p x c q : UInt64} {v e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hp : ExIn nms lits s p.toNat v)
    (hx : ExIn nms lits s x.toNat e) (h : x34 vb s ht na cp 0 p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ ExIn nms lits R.1 R.2.2.2.toNat (e.instantiate1 v c.toNat) := by
  rw [← rb_i1]; exact x34_ok (op := .i1 v) hA hV ⟨rfl, hp⟩ hx rfl h hy

theorem x34_lift {s ht : Buf} {na p x c q : UInt64} {e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e)
    (h : x34 vb s ht na cp 1 p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (Expr.liftLooseBVars p.toNat c.toNat e) := by
  rw [← rb_lf]; exact x34_ok (op := .lf p.toNat) hA hV ⟨rfl, rfl⟩ hx rfl h hy

theorem x34_inst1Lift {s ht : Buf} {na p x c q : UInt64} {v e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hp : ExIn nms lits s p.toNat v)
    (hx : ExIn nms lits s x.toNat e) (h : x34 vb s ht na cp 2 p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (e.instantiate1Lift v c.toNat) := by
  rw [← rb_i1l]; exact x34_ok (op := .i1l v) hA hV ⟨rfl, hp⟩ hx rfl h hy

theorem x34_abstract1 {s ht : Buf} {na p x c q : UInt64} {e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e)
    (h : x34 vb s ht na cp 3 p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ ExIn nms lits R.1 R.2.2.2.toNat (e.abstract1 p.toNat c.toNat) := by
  rw [← rb_a1]; exact x34_ok (op := .a1 p.toNat) hA hV ⟨rfl, rfl⟩ hx rfl h hy

theorem x34_abstractRange {s ht : Buf} {na p q x c : UInt64} {e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e)
    (h : x34 vb s ht na cp 4 p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (e.abstractRange p.toNat q.toNat c.toNat) := by
  rw [← rb_ar]; exact x34_ok (op := .ar p.toNat q.toNat) hA hV ⟨rfl, rfl, rfl⟩ hx rfl h hy

/-- `instantiateList` with the first `q` values of `vb` (`VS.take q`) -/
theorem x34_instList {s ht : Buf} {na p q x c : UInt64} {e : Expr} {R : Ar4}
    (hA : AJ cp NN s ht na) (hV : VRelX nms lits vb VS s) (hq : q.toNat ≤ VS.length) (hx : ExIn nms lits s x.toNat e)
    (h : x34 vb s ht na cp 5 p q x c = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧
      ExIn nms lits R.1 R.2.2.2.toNat (e.instantiateList (VS.take q.toNat) c.toNat) := by
  rw [← rb_il]; exact x34_ok (op := .il (VS.take q.toNat)) hA hV ⟨rfl, hq, rfl⟩ hx rfl h hy

end Run

end Depfree
