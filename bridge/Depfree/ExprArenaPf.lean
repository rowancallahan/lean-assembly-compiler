import Depfree.ExprEnc

/-! DEPFREE M2: `x20` refines the generic rebuild `rb` (partial refinement). The y8/y9/y12 pattern: a step
function `S20` (the loop body with each self-call replaced by `.inr state`), a semantic machine with
continuation frames `Fr`/`K` and the answer `AnsX`, one-step preservation per arm, induction on the fuel. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev St20 := Buf × UInt64 × Buf × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def C20 (s : Buf) (na : UInt64) (k : Buf) (z m o p q x c v : UInt64) : (Buf × UInt64 × UInt64) ⊕ St20 :=
  .inr (s, na, k, z, m, o, p, q, x, c, v)

/-- one iteration of `x20` (verbatim body) -/
def S20 (vb s : Buf) (na : UInt64) (k : Buf) (z m o p q x c v : UInt64) : (Buf × UInt64 × UInt64) ⊕ St20 :=
    if m == 0 then
      (let t := bget s (3 * x);
      if t == 5 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 0 then
            (if i == c then C20 s na k z 1 o p q x c p
            else if c < i then
              (if na < 1099511627776 then C20 (a20 s 5 (i - 1) 0) (na + 1) k z 1 o p q x c na
              else .inl (s, na, U))
            else C20 s na k z 1 o p q x c x)
          else if o == 1 then
            (if i < c then C20 s na k z 1 o p q x c x
            else if na < 1099511627776 then C20 (a20 s 5 (i + p) 0) (na + 1) k z 1 o p q x c na
            else .inl (s, na, U))
          else if o == 2 then
            (if i == c then C20 s na k z 0 1 c 0 p 0 v
            else if c < i then
              (if na < 1099511627776 then C20 (a20 s 5 (i - 1) 0) (na + 1) k z 1 o p q x c na
              else .inl (s, na, U))
            else C20 s na k z 1 o p q x c x)
          else if o == 5 then
            (if i < c then C20 s na k z 1 o p q x c x
            else if i - c < q then C20 s na k z 0 5 0 (i - c) (bget vb (i - c)) c v
            else if na < 1099511627776 then C20 (a20 s 5 (i - q) 0) (na + 1) k z 1 o p q x c na
            else .inl (s, na, U))
          else C20 s na k z 1 o p q x c x)
        else .inl (s, na, U))
      else if t == 6 then
        (let i := bget s (3 * x + 1);
        if g20 i c p q == 1 then
          (if o == 3 then
            (if i == p then
              (if na < 1099511627776 then C20 (a20 s 5 c 0) (na + 1) k z 1 o p q x c na
              else .inl (s, na, U))
            else C20 s na k z 1 o p q x c x)
          else if o == 4 then
            (if i < p then C20 s na k z 1 o p q x c x
            else if i < p + q then
              (if na < 1099511627776 then C20 (a20 s 5 (c + (p + q - 1 - i)) 0) (na + 1) k z 1 o p q x c na
              else .inl (s, na, U))
            else C20 s na k z 1 o p q x c x)
          else C20 s na k z 1 o p q x c x)
        else .inl (s, na, U))
      else if t == 11 then
        C20 s na (f20 k 0 o p q (bget s (3 * x + 2)) c 0 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c v
      else if t == 12 then
        (let h := bget s (3 * x + 2);
        C20 s na (f20 k 2 o p q (bget s (3 * h + 1)) c 12 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q
          (bget s (3 * x + 1)) c v)
      else if t == 13 then
        (let h := bget s (3 * x + 2);
        C20 s na (f20 k 2 o p q (bget s (3 * h + 1)) c 13 (bget s (3 * h + 2)) z) (bsize k + 1) 0 o p q
          (bget s (3 * x + 1)) c v)
      else if t == 14 then
        (let h := bget s (3 * x + 2);
        C20 s na (f20 k 4 o p q (bget s (3 * h + 1)) c (bget s (3 * h + 2)) 0 z) (bsize k + 1) 0 o p q
          (bget s (3 * x + 1)) c v)
      else if t == 18 then
        C20 s na (f20 k 7 0 0 0 0 0 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 o p q (bget s (3 * x + 1)) c v
      else C20 s na k z 1 o p q x c x)
    else if z == 0 then .inl (s, na, v)
    else
      (let h := bget k (z - 1);
      let r := bget k (z + 7);
      if h == 0 then
        C20 s na (f20 k 1 0 0 0 0 0 v 0 r) (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2))
          (bget k (z + 3)) (bget k (z + 4)) v
      else if h == 1 then
        (if na < 1099511627776 then C20 (a20 s 11 (bget k (z + 5)) v) (na + 1) k r 1 o p q x c na
        else .inl (s, na, U))
      else if h == 2 then
        (if bget k (z + 4) < 1099511627776 then
          C20 s na (f20 k 3 0 0 0 v 0 (bget k (z + 5)) (bget k (z + 6)) r) (bsize k + 1) 0 (bget k z)
            (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1) v
        else .inl (s, na, U))
      else if h == 3 then
        (if na < 1099511627776 then
          C20 (a20 (a20 s 15 v (bget k (z + 6))) (bget k (z + 5)) (bget k (z + 3)) na) (na + 2) k r 1 o p q x c
            (na + 1)
        else .inl (s, na, U))
      else if h == 4 then
        C20 s na (f20 k 5 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 5)) (bget k (z + 4)) v 0 r)
          (bsize k + 1) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4)) v
      else if h == 5 then
        (if bget k (z + 4) < 1099511627776 then
          C20 s na (f20 k 6 0 0 0 0 0 (bget k (z + 5)) v r) (bsize k + 1) 0 (bget k z)
            (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) (bget k (z + 4) + 1) v
        else .inl (s, na, U))
      else if h == 6 then
        (if na < 1099511627776 then
          C20 (a20 (a20 s 16 (bget k (z + 6)) v) 14 (bget k (z + 5)) na) (na + 2) k r 1 o p q x c (na + 1)
        else .inl (s, na, U))
      else if h == 7 then
        (if na < 1099511627776 then C20 (a20 s 18 v (bget k (z + 5))) (na + 1) k r 1 o p q x c na
        else .inl (s, na, U))
      else .inl (s, na, U))

def G20 (n : Nat) (vb : Buf) : (Buf × UInt64 × UInt64) ⊕ St20 → Buf × UInt64 × UInt64 :=
  Sum.elim id (fun t => x20 n vb t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1
    t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.2)

theorem x20_succ (n : Nat) (vb s : Buf) (na : UInt64) (k : Buf) (z m o p q x c v : UInt64) :
    x20 (n + 1) vb s na k z m o p q x c v = G20 n vb (S20 vb s na k z m o p q x c v) := by
  simp only [x20, S20, C20]
  simp only [apply_ite (G20 n vb)]
  simp only [G20, Sum.elim_inl, Sum.elim_inr, id, U]

/-! ## The semantic machine -/

inductive FrX where
  | appA (o : Op) (c : Nat) (a : Expr)
  | appB (f : Expr)
  | binA (l : Bool) (o : Op) (c : Nat) (b : Expr) (m : BinderMeta)
  | binB (l : Bool) (ty : Expr) (m : BinderMeta)
  | letA (o : Op) (c : Nat) (v b : Expr)
  | letB (o : Op) (c : Nat) (b ty : Expr)
  | letC (ty v : Expr)
  | projA (sn : Name) (i : Nat)

def KX : List FrX → Expr → Expr
  | [], r => r
  | .appA o c a :: st, r => KX st (.app r (rb o c a))
  | .appB f :: st, r => KX st (.app f r)
  | .binA l o c b m :: st, r => KX st (mkB l r (rb o (c + 1) b) m)
  | .binB l ty m :: st, r => KX st (mkB l ty r m)
  | .letA o c v b :: st, r => KX st (.letE r (rb o c v) (rb o (c + 1) b))
  | .letB o c b ty :: st, r => KX st (.letE ty r (rb o (c + 1) b))
  | .letC ty v :: st, r => KX st (.letE ty v r)
  | .projA sn i :: st, r => KX st (.proj sn i r)

inductive SemX where
  | eval (o : Op) (c : Nat) (e : Expr) (st : List FrX)
  | ret (r : Expr) (st : List FrX)

def AnsX : SemX → Expr
  | .eval o c e st => KX st (rb o c e)
  | .ret r st => KX st r

/-! ## Encoding of the machine state -/

section Enc
variable (nms : List Name) (lits : List Literal) (vb : Buf) (VS : List Expr)

def OpAt (s : Buf) (o p q : UInt64) : Op → Prop
  | .i1 v => o = 0 ∧ ExIn nms lits s p.toNat v
  | .lf n => o = 1 ∧ p.toNat = n
  | .i1l v => o = 2 ∧ ExIn nms lits s p.toNat v
  | .a1 d => o = 3 ∧ p.toNat = d
  | .ar d k => o = 4 ∧ p.toNat = d ∧ q.toNat = k
  | .il vs => o = 5 ∧ q.toNat ≤ VS.length ∧ vs = VS.take q.toNat

/-- the value buffer encodes `VS` -/
def VRelX (s : Buf) : Prop :=
  vb.length = VS.length ∧ ∀ (m : Nat) (h : m < VS.length), ExIn nms lits s (vb.getD m 0).toNat VS[m]

/-- a projection's helper node `[19, nameId, i]` -/
def PrjQ (s : Buf) (q : Nat) (sn : Name) (i : Nat) : Prop :=
  3 * q + 3 ≤ s.length ∧ w s (3 * q) = 19 ∧ nms[w s (3 * q + 1)]? = some sn ∧ w s (3 * q + 2) = i

/-- a frame's words `[h, o, p, q, n1, c, n2, n3]` encode `fr` -/
def FrAt (s : Buf) (h o p q n c u r : UInt64) : FrX → Prop
  | .appA op cc a => h = 0 ∧ OpAt nms lits VS s o p q op ∧ ExIn nms lits s n.toNat a ∧ c.toNat = cc
  | .appB f => h = 1 ∧ ExIn nms lits s u.toNat f
  | .binA l op cc b m => h = 2 ∧ OpAt nms lits VS s o p q op ∧ ExIn nms lits s n.toNat b ∧ c.toNat = cc ∧
      u = (if l then 12 else 13) ∧ PwIn nms s r.toNat m.pw
  | .binB l ty m => h = 3 ∧ ExIn nms lits s n.toNat ty ∧ u = (if l then 12 else 13) ∧ PwIn nms s r.toNat m.pw
  | .letA op cc v b => h = 4 ∧ OpAt nms lits VS s o p q op ∧ ExIn nms lits s n.toNat v ∧ c.toNat = cc ∧
      ExIn nms lits s u.toNat b
  | .letB op cc b ty => h = 5 ∧ OpAt nms lits VS s o p q op ∧ ExIn nms lits s n.toNat b ∧ c.toNat = cc ∧
      ExIn nms lits s u.toNat ty
  | .letC ty v => h = 6 ∧ ExIn nms lits s u.toNat ty ∧ ExIn nms lits s r.toNat v
  | .projA sn i => h = 7 ∧ PrjQ nms s u.toNat sn i

/-- the frame list at word `z - 1` of `k` -/
inductive StkX (s k : Buf) : Nat → List FrX → Prop
  | nil : StkX s k 0 []
  | cons {z z' : Nat} {fr : FrX} {st : List FrX} : 1 ≤ z → z + 8 ≤ k.length →
      FrAt nms lits VS s (k.getD (z - 1) 0) (k.getD z 0) (k.getD (z + 1) 0) (k.getD (z + 2) 0) (k.getD (z + 3) 0)
        (k.getD (z + 4) 0) (k.getD (z + 5) 0) (k.getD (z + 6) 0) fr →
      w k (z + 7) = z' → z' < z → StkX s k z' st → StkX s k z (fr :: st)

/-- arena invariants -/
def AI (s : Buf) (na : UInt64) : Prop := s.length = 3 * na.toNat ∧ na.toNat ≤ 1099511627777

def RX : St20 → SemX → Prop
  | (s, na, k, z, m, o, p, q, x, c, _), .eval op cc e st => AI s na ∧ VRelX nms lits vb VS s ∧ m = 0 ∧
      OpAt nms lits VS s o p q op ∧ ExIn nms lits s x.toNat e ∧ c.toNat = cc ∧ StkX nms lits VS s k z.toNat st
  | (s, na, k, z, m, _, _, _, _, _, v), .ret r st => AI s na ∧ VRelX nms lits vb VS s ∧ m = 1 ∧
      ExIn nms lits s v.toNat r ∧ StkX nms lits VS s k z.toNat st

/-- what one step must achieve, from arena `s` and stack `k` -/
def Step20 (s k : Buf) (σ : SemX) : (Buf × UInt64 × UInt64) ⊕ St20 → Prop
  | .inl (s', na', y) => y ≠ U → ∃ t, s' = s ++ t ∧ AI s' na' ∧ ExIn nms lits s' y.toNat (AnsX σ)
  | .inr st => ∃ t σ', st.1 = s ++ t ∧ RX nms lits vb VS st σ' ∧ AnsX σ' = AnsX σ ∧
      st.2.2.1.length ≤ k.length + 9

end Enc

/-! ## Growth -/

section Mono
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr}

theorem OpAt.mono {s : Buf} (t : Buf) {o p q : UInt64} {op : Op} (h : OpAt nms lits VS s o p q op) :
    OpAt nms lits VS (s ++ t) o p q op := by
  cases op <;> simp only [OpAt] at h ⊢
  · exact ⟨h.1, h.2.mono t⟩
  · exact h
  · exact ⟨h.1, h.2.mono t⟩
  all_goals exact h

theorem VRelX.mono {s : Buf} (t : Buf) (h : VRelX nms lits vb VS s) : VRelX nms lits vb VS (s ++ t) :=
  ⟨h.1, fun m hm => (h.2 m hm).mono t⟩

theorem PrjQ.mono {s : Buf} (t : Buf) {q : Nat} {sn : Name} {i : Nat} (h : PrjQ nms s q sn i) :
    PrjQ nms (s ++ t) q sn i := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  exact ⟨by simp; omega, by rw [w_append (by omega)]; exact h1, by rw [w_append (by omega)]; exact h2,
    by rw [w_append (by omega)]; exact h3⟩

theorem FrAt.mono {s : Buf} (t : Buf) {h o p q n c u r : UInt64} {fr : FrX}
    (H : FrAt nms lits VS s h o p q n c u r fr) : FrAt nms lits VS (s ++ t) h o p q n c u r fr := by
  cases fr <;> simp only [FrAt] at H ⊢
  · exact ⟨H.1, H.2.1.mono t, H.2.2.1.mono t, H.2.2.2⟩
  · exact ⟨H.1, H.2.mono t⟩
  · exact ⟨H.1, H.2.1.mono t, H.2.2.1.mono t, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.mono t⟩
  · exact ⟨H.1, H.2.1.mono t, H.2.2.1, H.2.2.2.mono t⟩
  · exact ⟨H.1, H.2.1.mono t, H.2.2.1.mono t, H.2.2.2.1, H.2.2.2.2.mono t⟩
  · exact ⟨H.1, H.2.1.mono t, H.2.2.1.mono t, H.2.2.2.1, H.2.2.2.2.mono t⟩
  · exact ⟨H.1, H.2.1.mono t, H.2.2.mono t⟩
  · exact ⟨H.1, H.2.mono t⟩

theorem StkX.monoS {s k : Buf} (t : Buf) {z : Nat} {st : List FrX} (h : StkX nms lits VS s k z st) :
    StkX nms lits VS (s ++ t) k z st := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 hf hp hlt _ ih => exact .cons h1 h2 (hf.mono t) hp hlt ih

theorem StkX.le {s k : Buf} {z : Nat} {st : List FrX} (h : StkX nms lits VS s k z st) : z ≤ k.length := by
  cases h <;> omega

theorem StkX.monoK {s k : Buf} (b : Buf) {z : Nat} {st : List FrX} (h : StkX nms lits VS s k z st) :
    StkX nms lits VS s (k ++ b) z st := by
  induction h with
  | nil => exact .nil
  | @cons z z' fr st h1 h2 hf hp hlt _ ih =>
    have g : ∀ i, i ≤ 8 → z - 1 + i < k.length := fun i hi => by omega
    have e : ∀ i, z - 1 + (i + 1) = z + i := fun i => by omega
    have g0 : (k ++ b).getD (z - 1) 0 = k.getD (z - 1) 0 := getD_append_lt (by omega)
    have gz : ∀ i, i ≤ 7 → (k ++ b).getD (z + i) 0 = k.getD (z + i) 0 := fun i hi => getD_append_lt (by omega)
    have g1 := gz 0 (by omega); have g2 := gz 1 (by omega); have g3 := gz 2 (by omega); have g4 := gz 3 (by omega)
    have g5 := gz 4 (by omega); have g6 := gz 5 (by omega); have g7 := gz 6 (by omega); have g8 := gz 7 (by omega)
    simp only [Nat.add_zero] at g1
    refine .cons h1 (by simp; omega) ?_ (by simp only [w]; rw [g8]; exact hp) hlt ih
    rw [g0, g1, g2, g3, g4, g5, g6, g7]; exact hf

theorem f20_eq (k : Buf) (h o p q n c u r z : UInt64) :
    f20 k h o p q n c u r z = k ++ [h, o, p, q, n, c, u, r, z] := by simp [f20, bpush]

theorem StkX.push {s k : Buf} {z : UInt64} {st : List FrX} (H : StkX nms lits VS s k z.toNat st)
    (hk : k.length + 9 < 2 ^ 64) {h o p q n c u r : UInt64} {fr : FrX} (hf : FrAt nms lits VS s h o p q n c u r fr) :
    StkX nms lits VS s (f20 k h o p q n c u r z) (bsize k + 1).toNat (fr :: st) := by
  have hz := H.le
  have e1 : (bsize k + 1).toNat = k.length + 1 := by
    simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
  rw [f20_eq, e1]
  have g : ∀ i, (k ++ [h, o, p, q, n, c, u, r, z]).getD (k.length + i) 0 = [h, o, p, q, n, c, u, r, z].getD i 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g0 : (k ++ [h, o, p, q, n, c, u, r, z]).getD k.length 0 = h := by simp
  have ga : ∀ i, k.length + 1 + i = k.length + (i + 1) := fun i => by omega
  refine .cons (by omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) ?_ ?_
    (by omega) (H.monoK _)
  · simp only [Nat.add_one_sub_one, g0, ga, g]
    simpa using hf
  · simp only [w, ga, g]; rfl

end Mono

/-! ## Reading expression nodes -/

section Rd
variable {nms : List Name} {lits : List Literal}

def tagX : Expr → UInt64
  | .bvar _ => 5 | .fvar _ _ => 6 | .sort _ => 7 | .const _ _ => 8 | .app _ _ => 11
  | .lam _ _ _ => 12 | .forallE _ _ _ => 13 | .letE _ _ _ => 14 | .lit _ => 17 | .proj _ _ _ => 18

theorem rdx {s : Buf} {x : UInt64} (h : 3 * x.toNat + 3 ≤ s.length) (hs : s.length < 2 ^ 64) :
    (bget s (3 * x)).toNat = w s (3 * x.toNat) ∧ (bget s (3 * x + 1)).toNat = w s (3 * x.toNat + 1) ∧
      (bget s (3 * x + 2)).toNat = w s (3 * x.toNat + 2) := by
  refine ⟨?_, rd_w 1 (by omega) h hs, rd_w 2 (by omega) h hs⟩
  simp [bget, w, mul3 (by omega : 3 * x.toNat + 3 ≤ 2 ^ 64)]

theorem toU {a : UInt64} {n : Nat} (h : a.toNat = n) (hn : n < 2 ^ 64) : a = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp; rw [h, UInt64.toNat_ofNat_of_lt' hn]

theorem rdX_tag {s : Buf} {x : UInt64} {e : Expr} (h : ExIn nms lits s x.toNat e) (hs : s.length < 2 ^ 64) :
    bget s (3 * x) = tagX e := by
  have r := (rdx h.2 hs).1
  cases h.1 <;> simp only [tagX] <;> exact toU (by rw [r]; assumption) (by decide)

/-- a helper node's words, through the parent's third word -/
theorem rdh {s : Buf} {x : UInt64} (h : 3 * x.toNat + 3 ≤ s.length) (hs : s.length < 2 ^ 64)
    (hlt : w s (3 * x.toNat + 2) < x.toNat) :
    (bget s (3 * bget s (3 * x + 2) + 1)).toNat = w s (3 * w s (3 * x.toNat + 2) + 1) ∧
      (bget s (3 * bget s (3 * x + 2) + 2)).toNat = w s (3 * w s (3 * x.toNat + 2) + 2) := by
  have r2 := (rdx h hs).2.2
  have hh : 3 * (bget s (3 * x + 2)).toNat + 3 ≤ s.length := by rw [r2]; omega
  have := rdx hh hs
  rw [r2] at this; exact this.2

theorem rdX_bvar {s : Buf} {x : UInt64} {i : Nat} (h : ExIn nms lits s x.toNat (.bvar i)) (hs : s.length < 2 ^ 64) :
    (bget s (3 * x + 1)).toNat = i := by
  rw [(rdx h.2 hs).2.1]; cases h.1; rfl

theorem rdX_fvar {s : Buf} {x : UInt64} {i : Nat} {ty : Expr} (h : ExIn nms lits s x.toNat (.fvar i ty))
    (hs : s.length < 2 ^ 64) : (bget s (3 * x + 1)).toNat = i := by
  rw [(rdx h.2 hs).2.1]; cases h.1; rfl

theorem rdX_app {s : Buf} {x : UInt64} {f a : Expr} (h : ExIn nms lits s x.toNat (.app f a)) (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat f ∧ ExIn nms lits s (bget s (3 * x + 2)).toNat a := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.1, (rdx h.2 hs).2.2]
  cases h.1 with
  | app _ h1 h2' d1 d2 => exact ⟨⟨d1, by omega⟩, ⟨d2, by omega⟩⟩

theorem rdX_bin {s : Buf} {x : UInt64} {l : Bool} {ty b : Expr} {m : BinderMeta}
    (h : ExIn nms lits s x.toNat (mkB l ty b m)) (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat ty ∧
      ExIn nms lits s (bget s (3 * bget s (3 * x + 2) + 1)).toNat b ∧
      PwIn nms s (bget s (3 * bget s (3 * x + 2) + 2)).toNat m.pw := by
  have h2 := h.2
  have r1 := (rdx h.2 hs).2.1
  cases l
  · simp only [mkB, Bool.false_eq_true, ↓reduceIte] at h
    cases h.1 with
    | forallE _ h1 h2' _ h4 h5 d1 d2 dp =>
      rw [r1, (rdh h.2 hs h2').1, (rdh h.2 hs h2').2]; exact ⟨⟨d1, by omega⟩, ⟨d2, by omega⟩, ⟨dp, by omega⟩⟩
  · simp only [mkB, ↓reduceIte] at h
    cases h.1 with
    | lam _ h1 h2' _ h4 h5 d1 d2 dp =>
      rw [r1, (rdh h.2 hs h2').1, (rdh h.2 hs h2').2]; exact ⟨⟨d1, by omega⟩, ⟨d2, by omega⟩, ⟨dp, by omega⟩⟩

theorem rdX_let {s : Buf} {x : UInt64} {ty v b : Expr} (h : ExIn nms lits s x.toNat (.letE ty v b))
    (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat ty ∧
      ExIn nms lits s (bget s (3 * bget s (3 * x + 2) + 1)).toNat v ∧
      ExIn nms lits s (bget s (3 * bget s (3 * x + 2) + 2)).toNat b := by
  have h2 := h.2
  have r1 := (rdx h.2 hs).2.1
  cases h.1 with
  | letE _ h1 h2' _ h4 h5 d1 d2 d3 =>
    rw [r1, (rdh h.2 hs h2').1, (rdh h.2 hs h2').2]; exact ⟨⟨d1, by omega⟩, ⟨d2, by omega⟩, ⟨d3, by omega⟩⟩

theorem rdX_proj {s : Buf} {x : UInt64} {sn : Name} {i : Nat} {e : Expr} (h : ExIn nms lits s x.toNat (.proj sn i e))
    (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat e ∧ PrjQ nms s (bget s (3 * x + 2)).toNat sn i := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.1, (rdx h.2 hs).2.2]
  cases h.1 with
  | proj _ h1 h2' h3 h4 d1 => exact ⟨⟨d1, by omega⟩, by omega, h3, h4, rfl⟩

end Rd

/-! ## Building new nodes -/

section Nb
variable {nms : List Name} {lits : List Literal}

theorem a20_eq (s : Buf) (t x y : UInt64) : a20 s t x y = s ++ [t, x, y] := by simp [a20, bpush]

theorem ExIn.lt {s : Buf} {N k : Nat} {e : Expr} (hs : s.length = 3 * N) (h : ExIn nms lits s k e) : k < N := by
  have := h.2; omega

theorem nb_bvar {s : Buf} {N : Nat} (hs : s.length = 3 * N) (j : UInt64) :
    ExIn nms lits (s ++ [5, j, 0]) N (.bvar j.toNat) := by
  have W := w_new hs 5 j 0
  refine ⟨?_, by simp; omega⟩
  rw [← W.2.1]; exact .bvar W.1

theorem nb_app {s : Buf} {N : Nat} (hs : s.length = 3 * N) {f a : UInt64} {F A : Expr}
    (hf : ExIn nms lits s f.toNat F) (ha : ExIn nms lits s a.toNat A) :
    ExIn nms lits (s ++ [11, f, a]) N (.app F A) := by
  have W := w_new hs 11 f a
  have := hf.lt hs; have := ha.lt hs
  refine ⟨.app W.1 (by rw [W.2.1]; omega) (by rw [W.2.2]; omega) ?_ ?_, by simp; omega⟩
  · rw [W.2.1]; exact (hf.mono _).1
  · rw [W.2.2]; exact (ha.mono _).1

theorem nb_proj {s : Buf} {N : Nat} (hs : s.length = 3 * N) {e q : UInt64} {E : Expr} {sn : Name} {i : Nat}
    (he : ExIn nms lits s e.toNat E) (hq : PrjQ nms s q.toNat sn i) :
    ExIn nms lits (s ++ [18, e, q]) N (.proj sn i E) := by
  have W := w_new hs 18 e q
  have := he.lt hs
  obtain ⟨q0, q1, q2, q3⟩ := hq
  have wq : ∀ j, j < 3 → w (s ++ [18, e, q]) (3 * q.toNat + j) = w s (3 * q.toNat + j) :=
    fun j hj => w_append (by omega)
  have := wq 2 (by omega); rw [q3] at this
  rw [← this, ← W.2.2]
  refine ⟨.proj W.1 (by rw [W.2.1]; omega) (by rw [W.2.2]; omega) ?_ ?_ ?_, by simp; omega⟩
  · rw [W.2.2]; simpa using (wq 0 (by omega)).trans q1
  · rw [W.2.2, wq 1 (by omega)]; exact q2
  · rw [W.2.1]; exact (he.mono _).1

theorem nb_bin {s : Buf} {na : UInt64} (hs : s.length = 3 * na.toNat) (hn : na.toNat + 1 < 2 ^ 64) (l : Bool)
    {ty b pw : UInt64} {T B : Expr} {P : PropWhen}
    (ht : ExIn nms lits s ty.toNat T) (hb : ExIn nms lits s b.toNat B) (hp : PwIn nms s pw.toNat P) :
    ExIn nms lits (s ++ [15, b, pw] ++ [if l then 12 else 13, ty, na]) (na.toNat + 1) (mkB l T B ⟨P⟩) := by
  have W1 := w_new hs 15 b pw
  have hs' : (s ++ [15, b, pw]).length = 3 * (na.toNat + 1) := by simp; omega
  have W := w_new hs' (if l then 12 else 13) ty na
  have := ht.lt hs; have := hb.lt hs; have := hp.2
  have q : ∀ j, j < 3 → w (s ++ [15, b, pw] ++ [if l then 12 else 13, ty, na]) (3 * na.toNat + j) =
      w (s ++ [15, b, pw]) (3 * na.toNat + j) := fun j hj => w_append (by simp; omega)
  have q0 := q 0 (by omega); have q1 := q 1 (by omega); have q2 := q 2 (by omega)
  simp only [Nat.add_zero] at q0
  rw [W1.1] at q0; rw [W1.2.1] at q1; rw [W1.2.2] at q2
  have m1 : ExAt nms lits (s ++ [15, b, pw] ++ [if l then 12 else 13, ty, na]) b.toNat B := by
    rw [List.append_assoc]; exact (hb.mono _).1
  have m0 : ExAt nms lits (s ++ [15, b, pw] ++ [if l then 12 else 13, ty, na]) ty.toNat T := by
    rw [List.append_assoc]; exact (ht.mono _).1
  have mp : PwAt nms (s ++ [15, b, pw] ++ [if l then 12 else 13, ty, na]) pw.toNat P := by
    rw [List.append_assoc]; exact (hp.mono _).1
  refine ⟨?_, by simp; omega⟩
  cases l
  · simp only [mkB, Bool.false_eq_true, ↓reduceIte] at W q0 q1 q2 m0 m1 mp ⊢
    refine .forallE W.1 (by rw [W.2.1]; omega) (by rw [W.2.2]; omega) ?_ ?_ ?_ (by rw [W.2.1]; exact m0) ?_ ?_
    · rw [W.2.2]; simpa using q0
    · rw [W.2.2, q1]; omega
    · rw [W.2.2, q2]; omega
    · rw [W.2.2, q1]; exact m1
    · rw [W.2.2, q2]; exact mp
  · simp only [mkB, ↓reduceIte] at W q0 q1 q2 m0 m1 mp ⊢
    refine .lam W.1 (by rw [W.2.1]; omega) (by rw [W.2.2]; omega) ?_ ?_ ?_ (by rw [W.2.1]; exact m0) ?_ ?_
    · rw [W.2.2]; simpa using q0
    · rw [W.2.2, q1]; omega
    · rw [W.2.2, q2]; omega
    · rw [W.2.2, q1]; exact m1
    · rw [W.2.2, q2]; exact mp

theorem nb_let {s : Buf} {na : UInt64} (hs : s.length = 3 * na.toNat) (hn : na.toNat + 1 < 2 ^ 64)
    {ty v b : UInt64} {T V B : Expr}
    (ht : ExIn nms lits s ty.toNat T) (hv : ExIn nms lits s v.toNat V) (hb : ExIn nms lits s b.toNat B) :
    ExIn nms lits (s ++ [16, v, b] ++ [14, ty, na]) (na.toNat + 1) (.letE T V B) := by
  have W1 := w_new hs 16 v b
  have hs' : (s ++ [16, v, b]).length = 3 * (na.toNat + 1) := by simp; omega
  have W := w_new hs' 14 ty na
  have := ht.lt hs; have := hb.lt hs; have := hv.lt hs
  have q : ∀ j, j < 3 → w (s ++ [16, v, b] ++ [14, ty, na]) (3 * na.toNat + j) =
      w (s ++ [16, v, b]) (3 * na.toNat + j) := fun j hj => w_append (by simp; omega)
  have q0 := q 0 (by omega); have q1 := q 1 (by omega); have q2 := q 2 (by omega)
  simp only [Nat.add_zero] at q0
  rw [W1.1] at q0; rw [W1.2.1] at q1; rw [W1.2.2] at q2
  have m (u : UInt64) (U' : Expr) (h : ExIn nms lits s u.toNat U') :
      ExAt nms lits (s ++ [16, v, b] ++ [14, ty, na]) u.toNat U' := by
    rw [List.append_assoc]; exact (h.mono _).1
  refine ⟨.letE W.1 (by rw [W.2.1]; omega) (by rw [W.2.2]; omega) ?_ ?_ ?_ (by rw [W.2.1]; exact m _ _ ht) ?_ ?_,
    by simp; omega⟩
  · rw [W.2.2]; simpa using q0
  · rw [W.2.2, q1]; omega
  · rw [W.2.2, q2]; omega
  · rw [W.2.2, q1]; exact m _ _ hv
  · rw [W.2.2, q2]; exact m _ _ hb

end Nb

/-! ## Transitions -/

section T
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr}
variable {s k : Buf} {na z : UInt64} {σ : SemX}

theorem AI.len {na : UInt64} (h : AI s na) : s.length < 2 ^ 42 := by unfold AI at h; omega

theorem XT_U : Step20 nms lits vb VS s k σ (.inl (s', na', U)) := fun h => absurd rfl h

theorem XT_fin {v : UInt64} {r : Expr} (hA : AI s na) (hv : ExIn nms lits s v.toNat r) (hans : r = AnsX σ) :
    Step20 nms lits vb VS s k σ (.inl (s, na, v)) := fun _ => ⟨[], by simp, hA, hans ▸ hv⟩

/-- return a value (after appending `L` to the arena) -/
theorem XT_ret {L : Buf} {na' z' y : UInt64} {r : Expr} {st : List FrX} {o p q x c : UInt64}
    (hA : AI (s ++ L) na') (hV : VRelX nms lits vb VS s) (hy : ExIn nms lits (s ++ L) y.toNat r)
    (hz : StkX nms lits VS s k z'.toNat st) (hans : KX st r = AnsX σ) :
    Step20 nms lits vb VS s k σ (C20 (s ++ L) na' k z' 1 o p q x c y) :=
  ⟨L, .ret r st, rfl, ⟨hA, hV.mono L, rfl, hy, hz.monoS L⟩, hans, by simp⟩

/-- continue with a new task, same stack -/
theorem XT_ev {o p q x c v : UInt64} {op : Op} {cc : Nat} {e : Expr} {st : List FrX} (hA : AI s na)
    (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op) (hx : ExIn nms lits s x.toNat e)
    (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) (hans : KX st (rb op cc e) = AnsX σ) :
    Step20 nms lits vb VS s k σ (C20 s na k z 0 o p q x c v) :=
  ⟨[], .eval op cc e st, by simp, ⟨hA, hV, rfl, ho, hx, hc, hz⟩, hans, by simp⟩

/-- push a frame onto the stack whose top is `z'`, and continue with a task -/
theorem XT_push {z' o p q x c v h o1 p1 q1 n1 c1 u1 r1 : UInt64} {op : Op} {cc : Nat} {e : Expr} {fr : FrX}
    {st : List FrX} (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64)
    (ho : OpAt nms lits VS s o p q op) (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc)
    (hz : StkX nms lits VS s k z'.toNat st) (hf : FrAt nms lits VS s h o1 p1 q1 n1 c1 u1 r1 fr)
    (hans : KX (fr :: st) (rb op cc e) = AnsX σ) :
    Step20 nms lits vb VS s k σ (C20 s na (f20 k h o1 p1 q1 n1 c1 u1 r1 z') (bsize k + 1) 0 o p q x c v) :=
  ⟨[], .eval op cc e (fr :: st), by simp, ⟨hA, hV, rfl, ho, hx, hc, hz.push hk hf⟩, hans, by simp [f20_eq]⟩

end T

theorem tn_add {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) : (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem tn_sub {a b : UInt64} (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat :=
  UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)

theorem ueq (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp [h, this]

theorem g20_ok {i c p q : UInt64} (h : (g20 i c p q == 1) = true) :
    i.toNat < 2 ^ 40 ∧ c.toNat < 2 ^ 40 ∧ p.toNat < 2 ^ 40 ∧ q.toNat < 2 ^ 40 := by
  simp only [g20] at h
  by_cases h1 : i < 1099511627776 <;> by_cases h2 : c < 1099511627776 <;> by_cases h3 : p < 1099511627776 <;>
    by_cases h4 : q < 1099511627776 <;> simp_all (config := {decide := true}) [UInt64.lt_iff_toNat_lt]

theorem AI.new1 {s : Buf} {na : UInt64} (hA : AI s na) (hn : na.toNat < 2 ^ 40) (L : Buf) (hL : L.length = 3) :
    AI (s ++ L) (na + 1) := by
  unfold AI at hA ⊢; rw [tn_add (by simp; omega)]; simp [hL]; omega

theorem AI.new2 {s : Buf} {na : UInt64} (hA : AI s na) (hn : na.toNat < 2 ^ 40) (L M : Buf) (hL : L.length = 3)
    (hM : M.length = 3) : AI (s ++ L ++ M) (na + 2) := by
  unfold AI at hA ⊢; rw [tn_add (by simp; omega)]; simp [hL, hM]; omega

theorem nalt {na : UInt64} (h : na < 1099511627776) : na.toNat < 2 ^ 40 := by
  rw [UInt64.lt_iff_toNat_lt] at h; simpa using h

section T2
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr}
variable {s k : Buf} {na z : UInt64} {σ : SemX}

theorem XT_ret0 {y : UInt64} {r : Expr} {st : List FrX} {o p q x c : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hy : ExIn nms lits s y.toNat r)
    (hz : StkX nms lits VS s k z.toNat st) (hans : KX st r = AnsX σ) :
    Step20 nms lits vb VS s k σ (C20 s na k z 1 o p q x c y) := by
  have := XT_ret (L := []) (σ := σ) (o := o) (p := p) (q := q) (x := x) (c := c) (by simpa using hA) hV
    (by simpa using hy) hz hans
  simpa using this

theorem XT_nbv {j : UInt64} {J : Nat} {st : List FrX} {o p q x c : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hn : na.toNat < 2 ^ 40)
    (hz : StkX nms lits VS s k z.toNat st) (hj : j.toNat = J) (hans : KX st (.bvar J) = AnsX σ) :
    Step20 nms lits vb VS s k σ (C20 (a20 s 5 j 0) (na + 1) k z 1 o p q x c na) := by
  rw [a20_eq]
  exact XT_ret (hA.new1 hn _ rfl) hV (hj ▸ nb_bvar hA.1 j) hz hans

end T2

section Ev
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr}

set_option maxHeartbeats 1000000 in
theorem ev_bvar {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc I : Nat} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.bvar I)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc (.bvar I) st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  have ri := rdX_bvar hx hs
  simp (config := {decide := true}) only [S20, tg, tagX, ↓reduceIte]
  generalize bget s (3 * x + 1) = i at ri ⊢
  cases hg : (g20 i c p q == 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact XT_U
  obtain ⟨bi, bc, bp, bq⟩ := g20_ok hg
  simp only [↓reduceIte]
  have hret : ∀ {r : Expr}, r = .bvar I → KX st r = AnsX (.eval op cc (.bvar I) st) → Step20 nms lits vb VS s k
      (.eval op cc (.bvar I) st) (C20 s na k z 1 o p q x c x) := fun hr ha => XT_ret0 hA hV (hr ▸ hx) hz ha
  cases op with
  | i1 w0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, ueq, UInt64.lt_iff_toNat_lt, ri, hc, UInt64.reduceToNat]
    by_cases h1 : I = cc
    · simp only [h1, decide_true, ↓reduceIte]
      exact XT_ret0 hA hV hw hz (by simp [AnsX, rb, bvL])
    · by_cases h2 : cc < I
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hn : na.toNat < 1099511627776
        · simp only [hn, ↓reduceIte]
          exact XT_nbv hA hV hn hz (tn_sub (by simp only [UInt64.reduceToNat]; try omega)) (by simp [AnsX, rb, bvL, h1, h2, ri])
        · simp only [hn, ↓reduceIte]; exact XT_U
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
      by_cases hn : na.toNat < 1099511627776
      · simp only [hn, ↓reduceIte]
        exact XT_nbv hA hV hn hz (tn_add (by omega)) (by simp [AnsX, rb, bvL, ri, hw, h1'])
      · simp only [hn, ↓reduceIte]; exact XT_U
  | i1l w0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, ueq, UInt64.lt_iff_toNat_lt, ri, hc, UInt64.reduceToNat]
    by_cases h1 : I = cc
    · simp only [h1, decide_true, ↓reduceIte]
      exact XT_ev (op := .lf cc) hA hV ⟨rfl, hc⟩ hw rfl hz (by simp [AnsX, rb, bvL, rb_lf])
    · by_cases h2 : cc < I
      · simp only [h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hn : na.toNat < 1099511627776
        · simp only [hn, ↓reduceIte]
          exact XT_nbv hA hV hn hz (tn_sub (by simp only [UInt64.reduceToNat]; try omega)) (by simp [AnsX, rb, bvL, h1, h2, ri])
        · simp only [hn, ↓reduceIte]; exact XT_U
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
        refine XT_ev (op := .il (VS.take (I - cc))) hA hV ⟨rfl, ?_, by rw [hic]⟩ (hV.2 _ hJ) hc hz ?_
        · rw [hic]; omega
        · simp only [AnsX, rb, bvL, h1, ↓reduceIte, List.length_take, rb_il]
          rw [dite_eq_left (by omega)]
          simp [List.take_take, Nat.min_eq_left (show I - cc ≤ q.toNat by omega)]
      · simp only [h2, ↓reduceIte]
        by_cases hn : na.toNat < 1099511627776
        · simp only [hn, ↓reduceIte]
          refine XT_nbv hA hV hn hz (tn_sub (by omega)) ?_
          simp only [AnsX, rb, bvL, h1, ↓reduceIte, List.length_take]
          rw [dite_eq_right (by omega), ri, Nat.min_eq_left hq]
        · simp only [hn, ↓reduceIte]; exact XT_U

set_option maxHeartbeats 1000000 in
theorem ev_fvar {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc I : Nat} {ty : Expr} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.fvar I ty)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc (.fvar I ty) st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  have ri := rdX_fvar hx hs
  simp (config := {decide := true}) only [S20, tg, tagX, ↓reduceIte]
  generalize bget s (3 * x + 1) = i at ri ⊢
  cases hg : (g20 i c p q == 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact XT_U
  obtain ⟨bi, bc, bp, bq⟩ := g20_ok hg
  simp only [↓reduceIte]
  have hret : KX st (.fvar I ty) = AnsX (.eval op cc (.fvar I ty) st) → Step20 nms lits vb VS s k
      (.eval op cc (.fvar I ty) st) (C20 s na k z 1 o p q x c x) := fun ha => XT_ret0 hA hV hx hz ha
  cases op
  case a1 d0 =>
    obtain ⟨rfl, hw⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte, ueq, UInt64.lt_iff_toNat_lt, ri, hw,
      UInt64.reduceToNat]
    by_cases h1 : I = d0
    · simp only [h1, decide_true, ↓reduceIte]
      by_cases hn : na.toNat < 1099511627776
      · simp only [hn, ↓reduceIte]
        exact XT_nbv hA hV hn hz hc (by simp [AnsX, rb, fvL])
      · simp only [hn, ↓reduceIte]; exact XT_U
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
        by_cases hn : na.toNat < 1099511627776
        · simp only [hn, ↓reduceIte]
          have e1 : (p + q - 1).toNat = d0 + k0 - 1 := by rw [tn_sub (by simp; omega), hpq]; rfl
          have e2 : (p + q - 1 - i).toNat = d0 + k0 - 1 - I := by rw [tn_sub (by omega), e1, ri]
          have e3 : (c + (p + q - 1 - i)).toNat = cc + (d0 + k0 - 1 - I) := by
            rw [tn_add (by rw [e2]; omega), e2, hc]
          have h3 : d0 ≤ I ∧ I < d0 + k0 := by omega
          exact XT_nbv hA hV hn hz e3 (by simp only [AnsX, rb, fvL, h3, and_self, ↓reduceIte])
        · simp only [hn, ↓reduceIte]; exact XT_U
      · have h3 : ¬ (d0 ≤ I ∧ I < d0 + k0) := by omega
        simp only [h2, ↓reduceIte]; exact hret (by simp only [AnsX, rb, fvL, h3, ↓reduceIte])
  all_goals
    obtain ⟨rfl, _⟩ := ho
    simp (config := {decide := true}) only [↓reduceIte]
    exact hret (by simp [AnsX, rb, fvL])

theorem ev_app {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc : Nat} {f a : Expr} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.app f a)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc (.app f a) st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  have rd := rdX_app hx hs
  simp (config := {decide := true}) only [S20, tg, tagX, ↓reduceIte]
  exact XT_push (fr := .appA op cc a) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2, hc⟩ (by simp [KX, AnsX, rb])

theorem ev_bin {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc : Nat} {l : Bool} {ty b : Expr}
    {m : BinderMeta} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (mkB l ty b m)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc (mkB l ty b m) st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  have rd := rdX_bin hx hs
  have hans : KX (.binA l op cc b m :: st) (rb op cc ty) = AnsX (.eval op cc (mkB l ty b m) st) := by
    cases l <;> simp [KX, AnsX, rb, mkB]
  cases l
  · simp only [mkB, Bool.false_eq_true, ↓reduceIte, tagX] at tg
    simp (config := {decide := true}) only [S20, tg, ↓reduceIte]
    exact XT_push (fr := .binA false op cc b m) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2.1, hc, rfl, rd.2.2⟩ hans
  · simp only [mkB, ↓reduceIte, tagX] at tg
    simp (config := {decide := true}) only [S20, tg, ↓reduceIte]
    exact XT_push (fr := .binA true op cc b m) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2.1, hc, rfl, rd.2.2⟩ hans

theorem ev_let {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc : Nat} {ty val b : Expr} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.letE ty val b)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc (.letE ty val b) st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  have rd := rdX_let hx hs
  simp (config := {decide := true}) only [S20, tg, tagX, ↓reduceIte]
  exact XT_push (fr := .letA op cc val b) hA hV hk ho rd.1 hc hz ⟨rfl, ho, rd.2.1, hc, rd.2.2⟩
    (by simp [KX, AnsX, rb])

theorem ev_proj {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc : Nat} {sn : Name} {i : Nat} {e : Expr}
    {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat (.proj sn i e)) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc (.proj sn i e) st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  have rd := rdX_proj hx hs
  simp (config := {decide := true}) only [S20, tg, tagX, ↓reduceIte]
  exact XT_push (fr := .projA sn i) hA hV hk ho rd.1 hc hz ⟨rfl, rd.2⟩ (by simp [KX, AnsX, rb])

theorem ev_id {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc : Nat} {e : Expr} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc)
    (hz : StkX nms lits VS s k z.toNat st) (he : tagX e = 7 ∨ tagX e = 8 ∨ tagX e = 17) (hr : rb op cc e = e) :
    Step20 nms lits vb VS s k (.eval op cc e st) (S20 vb s na k z 0 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rdX_tag hx hs
  rcases he with he | he | he <;> rw [he] at tg <;>
    simp (config := {decide := true}) only [S20, tg, ↓reduceIte] <;>
    exact XT_ret0 hA hV hx hz (by simp [AnsX, hr])

theorem stepX_eval {s k : Buf} {na z o p q x c v : UInt64} {op : Op} {cc : Nat} {e : Expr} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.eval op cc e st) (S20 vb s na k z 0 o p q x c v) := by
  cases e with
  | bvar i => exact ev_bvar hA hV ho hx hc hz
  | fvar i ty => exact ev_fvar hA hV ho hx hc hz
  | sort u => exact ev_id hA hV hx hc hz (by simp [tagX]) rfl
  | const n us => exact ev_id hA hV hx hc hz (by simp [tagX]) rfl
  | app f a => exact ev_app hA hV hk ho hx hc hz
  | lam ty b m => exact ev_bin (l := true) hA hV hk ho hx hc hz
  | forallE ty b m => exact ev_bin (l := false) hA hV hk ho hx hc hz
  | letE ty val b => exact ev_let hA hV hk ho hx hc hz
  | lit l => exact ev_id hA hV hx hc hz (by simp [tagX]) rfl
  | proj sn i e => exact ev_proj hA hV hk ho hx hc hz

end Ev

section Ret
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr}

theorem cUp {c : UInt64} {cc : Nat} (hc : c.toNat = cc) (h : c.toNat < 2 ^ 40) : (c + 1).toNat = cc + 1 := by
  rw [tn_add (by simp; omega)]; simp [hc]

set_option maxHeartbeats 2000000 in
theorem stepX_ret {s k : Buf} {na z o p q x c v : UInt64} {rr : Expr} {st : List FrX}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hk : k.length + 9 < 2 ^ 64)
    (hv : ExIn nms lits s v.toNat rr) (hz : StkX nms lits VS s k z.toNat st) :
    Step20 nms lits vb VS s k (.ret rr st) (S20 vb s na k z 1 o p q x c v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    simp (config := {decide := true}) only [S20, ↓reduceIte]
    exact XT_fin hA hv (by simp [AnsX, KX])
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
    simp (config := {decide := true}) only [S20, hz0, Bool.false_eq_true, ↓reduceIte, rm, r0, r1, r2, r3, r4,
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
      exact XT_push (fr := .appB rr) hA hV hk ho ha hc hst' ⟨rfl, hv⟩ (by simp [KX, AnsX])
    | appB f =>
      obtain ⟨rfl, hf'⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : na.toNat < 1099511627776
      · simp only [hn, ↓reduceIte, a20_eq]
        exact XT_ret (hA.new1 hn _ rfl) hV (nb_app hA.1 hf' hv) hst' (by simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact XT_U
    | binA l op cc b m =>
      obtain ⟨rfl, ho, hb, hc, hu, hpw⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : W5.toNat < 1099511627776
      · simp only [hn, ↓reduceIte]
        exact XT_push (fr := .binB l rr m) hA hV hk ho hb (cUp hc hn) hst' ⟨rfl, hv, hu, hpw⟩
          (by cases l <;> simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact XT_U
    | binB l ty m =>
      obtain ⟨rfl, hty, rfl, hpw⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : na.toNat < 1099511627776
      · simp only [hn, ↓reduceIte, a20_eq]
        have hb := nb_bin (l := l) hA.1 (by omega) hty hv hpw
        have hm : (⟨m.pw⟩ : BinderMeta) = m := by cases m; rfl
        rw [hm] at hb
        have hn2 : (na + 1).toNat = na.toNat + 1 := by rw [tn_add (by simp; omega)]; simp
        rw [← hn2] at hb
        have hA2 := hA.new2 hn [15, v, W7] [if l = true then 12 else 13, W4, na] rfl rfl
        rw [List.append_assoc] at hA2 hb ⊢
        exact XT_ret hA2 hV hb hst' (by cases l <;> simp [KX, AnsX, mkB])
      · simp only [hn, ↓reduceIte]; exact XT_U
    | letA op cc val b =>
      obtain ⟨rfl, ho, hval, hc, hb⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      exact XT_push (fr := .letB op cc b rr) hA hV hk ho hval hc hst' ⟨rfl, ho, hb, hc, hv⟩ (by simp [KX, AnsX])
    | letB op cc b ty =>
      obtain ⟨rfl, ho, hb, hc, hty⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : W5.toNat < 1099511627776
      · simp only [hn, ↓reduceIte]
        exact XT_push (fr := .letC ty rr) hA hV hk ho hb (cUp hc hn) hst' ⟨rfl, hty, hv⟩ (by simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact XT_U
    | letC ty val =>
      obtain ⟨rfl, hty, hval⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : na.toNat < 1099511627776
      · simp only [hn, ↓reduceIte, a20_eq]
        have hb := nb_let hA.1 (by omega) hty hval hv
        have hn2 : (na + 1).toNat = na.toNat + 1 := by rw [tn_add (by simp; omega)]; simp
        rw [← hn2] at hb
        have hA2 := hA.new2 hn [16, W7, v] [14, W6, na] rfl rfl
        rw [List.append_assoc] at hA2 hb ⊢
        exact XT_ret hA2 hV hb hst' (by simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact XT_U
    | projA sn i =>
      obtain ⟨rfl, hq⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
      by_cases hn : na.toNat < 1099511627776
      · simp only [hn, ↓reduceIte, a20_eq]
        exact XT_ret (hA.new1 hn _ rfl) hV (nb_proj hA.1 hv hq) hst' (by simp [KX, AnsX])
      · simp only [hn, ↓reduceIte]; exact XT_U

end Ret

section Run
variable {nms : List Name} {lits : List Literal} {vb : Buf} {VS : List Expr}

theorem x20_run : ∀ (n : Nat) (s : Buf) (na : UInt64) (k : Buf) (z m o p q x c v : UInt64) (σ : SemX),
    RX nms lits vb VS (s, na, k, z, m, o, p, q, x, c, v) σ → k.length + 9 * n < 2 ^ 64 →
    (x20 n vb s na k z m o p q x c v).2.2 ≠ U →
    ∃ t, (x20 n vb s na k z m o p q x c v).1 = s ++ t ∧
      AI (x20 n vb s na k z m o p q x c v).1 (x20 n vb s na k z m o p q x c v).2.1 ∧
      ExIn nms lits (x20 n vb s na k z m o p q x c v).1 (x20 n vb s na k z m o p q x c v).2.2.toNat (AnsX σ) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | succ n ih =>
    intro s na k z m o p q x c v σ hR hk hU
    have hS : Step20 nms lits vb VS s k σ (S20 vb s na k z m o p q x c v) := by
      cases σ with
      | eval op cc e st =>
        obtain ⟨hA, hV, rfl, ho, hx, hc, hz⟩ := hR
        exact stepX_eval hA hV (by omega) ho hx hc hz
      | ret r st =>
        obtain ⟨hA, hV, rfl, hv, hz⟩ := hR
        exact stepX_ret hA hV (by omega) hv hz
    rw [x20_succ] at hU ⊢
    revert hS hU
    cases S20 vb s na k z m o p q x c v with
    | inl res =>
      obtain ⟨s', na', y⟩ := res
      intro hU hS
      exact hS hU
    | inr st =>
      obtain ⟨s', na', k', z', m', o', p', q', x', c', v'⟩ := st
      rintro hU ⟨t, σ', hs', hR', hA', hlen⟩
      simp only at hs' hlen
      obtain ⟨t2, h1, h2, h3⟩ := ih s' na' k' z' m' o' p' q' x' c' v' σ' hR' (by omega) hU
      refine ⟨t ++ t2, ?_, h2, ?_⟩
      · simp only [G20, Sum.elim_inr]; rw [h1, hs', List.append_assoc]
      · rw [← hA']; exact h3

/-- **`x21` refines the generic rebuild.** Started on node `x` encoding `e`, at depth `c`, with op words encoding
`op`: any answer other than `U` is a node of the extended arena encoding `rb op cc e`; the arena only grows. -/
theorem x21_ok {s : Buf} {na o p q x c : UInt64} {op : Op} {cc : Nat} {e : Expr} {b : Buf} {nb y : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (ho : OpAt nms lits VS s o p q op)
    (hx : ExIn nms lits s x.toNat e) (hc : c.toNat = cc) (h : x21 vb s na o p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (rb op cc e) := by
  have := x20_run (nms := nms) (lits := lits) (VS := VS) 4294967296 s na bnew 0 0 o p q x c 0 (.eval op cc e [])
    ⟨hA, hV, rfl, ho, hx, hc, .nil⟩ (by simp [bnew]) (by simp only [x21] at h; rw [h]; exact hy)
  simp only [x21] at h
  rw [h] at this
  simpa [AnsX, KX] using this

/-! Instances: each con-leche operation. -/

theorem x21_inst1 {s : Buf} {na p x c : UInt64} {v e : Expr} {b : Buf} {nb y q : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hp : ExIn nms lits s p.toNat v) (hx : ExIn nms lits s x.toNat e)
    (h : x21 vb s na 0 p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (e.instantiate1 v c.toNat) := by
  rw [← rb_i1]; exact x21_ok (op := .i1 v) hA hV ⟨rfl, hp⟩ hx rfl h hy

theorem x21_lift {s : Buf} {na p x c : UInt64} {e : Expr} {b : Buf} {nb y q : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e)
    (h : x21 vb s na 1 p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (Expr.liftLooseBVars p.toNat c.toNat e) := by
  rw [← rb_lf]; exact x21_ok (op := .lf p.toNat) hA hV ⟨rfl, rfl⟩ hx rfl h hy

theorem x21_inst1Lift {s : Buf} {na p x c : UInt64} {v e : Expr} {b : Buf} {nb y q : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hp : ExIn nms lits s p.toNat v) (hx : ExIn nms lits s x.toNat e)
    (h : x21 vb s na 2 p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (e.instantiate1Lift v c.toNat) := by
  rw [← rb_i1l]; exact x21_ok (op := .i1l v) hA hV ⟨rfl, hp⟩ hx rfl h hy

theorem x21_abstract1 {s : Buf} {na p x c : UInt64} {e : Expr} {b : Buf} {nb y q : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e)
    (h : x21 vb s na 3 p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (e.abstract1 p.toNat c.toNat) := by
  rw [← rb_a1]; exact x21_ok (op := .a1 p.toNat) hA hV ⟨rfl, rfl⟩ hx rfl h hy

theorem x21_abstractRange {s : Buf} {na p q x c : UInt64} {e : Expr} {b : Buf} {nb y : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hx : ExIn nms lits s x.toNat e)
    (h : x21 vb s na 4 p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (e.abstractRange p.toNat q.toNat c.toNat) := by
  rw [← rb_ar]; exact x21_ok (op := .ar p.toNat q.toNat) hA hV ⟨rfl, rfl, rfl⟩ hx rfl h hy

/-- `instantiateList` with the first `q` values of `vb` (`VS.take q`) -/
theorem x21_instList {s : Buf} {na p q x c : UInt64} {e : Expr} {b : Buf} {nb y : UInt64}
    (hA : AI s na) (hV : VRelX nms lits vb VS s) (hq : q.toNat ≤ VS.length) (hx : ExIn nms lits s x.toNat e)
    (h : x21 vb s na 5 p q x c = (b, nb, y)) (hy : y ≠ U) :
    ∃ t, b = s ++ t ∧ AI b nb ∧ ExIn nms lits b y.toNat (e.instantiateList (VS.take q.toNat) c.toNat) := by
  rw [← rb_il]; exact x21_ok (op := .il (VS.take q.toNat)) hA hV ⟨rfl, hq, rfl⟩ hx rfl h hy

end Run

end Depfree
