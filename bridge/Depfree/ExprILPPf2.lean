import Depfree.ExprILPPf

/-! DEPFREE M2, slice 3 proofs, part B: `x25` computes `Expr.instantiateLevelParams` (partial refinement).
Values are expressions, levels or level lists (`Vx`); the spec is `ilpV`. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev St24 := Buf × UInt64 × Buf × UInt64 × UInt64 × UInt64 × UInt64

def C24 (s : Buf) (na : UInt64) (k : Buf) (z m x v : UInt64) : Buf ⊕ St24 := .inr (s, na, k, z, m, x, v)

def S24 (kb ub s : Buf) (na : UInt64) (k : Buf) (z m x v : UInt64) : Buf ⊕ St24 :=
    if na < 1099511627776 then
      (if m == 0 then
        (let t := bget s (3 * x);
        if t == 4 then
          (let j := y3 4294967296 kb (bget s (3 * x + 1)) 0;
          if j == 18446744073709551615 then .inl (a20 s 23 U U)
          else if j < bsize kb then C24 s na k z 1 x (bget ub j)
          else C24 s na k z 1 x x)
        else if t == 1 then C24 s na (f24 k 0 1 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 7 then C24 s na (f24 k 0 7 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 18 then
          C24 s na (f24 k 0 18 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 6 then
          C24 s na (f24 k 1 6 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2)) v
        else if t == 8 then
          C24 s na (f24 k 1 8 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2)) v
        else if t == 2 then
          C24 s na (f24 k 2 2 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 3 then
          C24 s na (f24 k 2 3 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 10 then
          C24 s na (f24 k 2 10 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 11 then
          C24 s na (f24 k 2 11 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 12 then
          C24 s na (f24 k 4 12 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 13 then
          C24 s na (f24 k 4 13 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else if t == 14 then
          C24 s na (f24 k 6 14 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1)) v
        else C24 s na k z 1 x x)
      else if z == 0 then .inl (a20 s 23 v (na + 1))
      else
        (let h := bget k (z - 1);
        let t := bget k z;
        let a := bget k (z + 1);
        let r := bget k (z + 3);
        if h == 0 then C24 (a20 s t v a) (na + 1) k r 1 x na
        else if h == 1 then C24 (a20 s t a v) (na + 1) k r 1 x na
        else if h == 2 then C24 s na (f24 k 3 t v 0 r) (bsize k + 1) 0 a v
        else if h == 3 then C24 (a20 s t a v) (na + 1) k r 1 x na
        else if h == 4 then C24 s na (f24 k 5 t v a r) (bsize k + 1) 0 (bget s (3 * a + 1)) v
        else if h == 5 then
          (let b := bget k (z + 2);
          let s1 := q23 kb ub s na (bget s (3 * b + 2));
          let p := bget s1 (bsize s1 - 2);
          let na1 := bget s1 (bsize s1 - 1);
          if p == 18446744073709551615 then .inl (a20 s1 23 U U)
          else if na1 < 1099511627776 then C24 (a20 (a20 s1 15 v p) t a na1) (na1 + 2) k r 1 x (na1 + 1)
          else .inl (a20 s1 23 U U))
        else if h == 6 then C24 s na (f24 k 7 v a 0 r) (bsize k + 1) 0 (bget s (3 * a + 1)) v
        else if h == 7 then C24 s na (f24 k 8 t v (bget s (3 * a + 2)) r) (bsize k + 1) 0 (bget s (3 * a + 2)) v
        else if h == 8 then C24 (a20 (a20 s 16 a v) 14 t na) (na + 2) k r 1 x (na + 1)
        else .inl (a20 s 23 U U)))
    else .inl (a20 s 23 U U)

def G24 (n : Nat) (kb ub : Buf) : Buf ⊕ St24 → Buf :=
  Sum.elim id (fun t => x24 n kb ub t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2)

theorem x24_succ (n : Nat) (kb ub s : Buf) (na : UInt64) (k : Buf) (z m x v : UInt64) :
    x24 (n + 1) kb ub s na k z m x v = G24 n kb ub (S24 kb ub s na k z m x v) := by
  simp only [x24, S24, C24]
  simp only [apply_ite (G24 n kb ub)]
  simp only [G24, Sum.elim_inl, Sum.elim_inr, id, U]

/-! ## Semantics -/

inductive Vx where
  | e (x : Expr)
  | l (x : Level)
  | ls (x : List Level)

/-- sort of a value: 0 expr, 1 level, 2 level list -/
def srt : Vx → Nat
  | .e _ => 0
  | .l _ => 1
  | .ls _ => 2

def junk : Vx := .e (.bvar 0)

section Sp
variable (ks : List Name) (us : List Level)

def ilpV : Vx → Vx
  | .e x => .e (x.instantiateLevelParams ks us)
  | .l x => .l (Level.subst ks us x)
  | .ls xs => .ls (xs.map (Level.subst ks us))

theorem srt_ilpV (x : Vx) : srt (ilpV ks us x) = srt x := by cases x <;> rfl

/-- the two child sorts and the result sort of the binary node kinds -/
def fstS (T : Nat) : Nat := if T = 11 then 0 else 1
def sndS (T : Nat) : Nat := if T = 11 then 0 else if T = 10 then 2 else 1
def binS (T : Nat) : Nat := if T = 11 then 0 else if T = 10 then 2 else 1

def binV : Nat → Vx → Vx → Vx
  | 2, .l a, .l b => .l (.max a b)
  | 3, .l a, .l b => .l (.imax a b)
  | 10, .l a, .ls b => .ls (a :: b)
  | 11, .e a, .e b => .e (.app a b)
  | _, _, _ => junk

inductive FrI where
  | succF | sortF | projF (sn : Name) (i : Nat) | fvarF (idx : Nat) | constF (n : Name)
  | bin1 (T : Nat) (b : Vx) | bin2 (T : Nat) (a : Vx)
  | bnd1 (l : Bool) (b : Expr) (m : BinderMeta) | bnd2 (l : Bool) (ty : Expr) (m : BinderMeta)
  | let1 (v b : Expr) | let2 (ty b : Expr) | let3 (ty v : Expr)

def expS : FrI → Nat
  | .succF => 1 | .sortF => 1 | .constF _ => 2
  | .bin1 T _ => fstS T | .bin2 T _ => sndS T
  | _ => 0

def outS : FrI → Nat
  | .succF => 1
  | .bin1 T _ => binS T | .bin2 T _ => binS T
  | _ => 0

def apF : FrI → Vx → Vx
  | .succF, .l x => .l (.succ x)
  | .sortF, .l x => .e (.sort x)
  | .projF sn i, .e x => .e (.proj sn i x)
  | .fvarF idx, .e x => .e (.fvar idx x)
  | .constF n, .ls xs => .e (.const n xs)
  | .bin1 T b, r => binV T r (ilpV ks us b)
  | .bin2 T a, r => binV T a r
  | .bnd1 l b m, .e r => .e (mkB l r (b.instantiateLevelParams ks us) ⟨Level.substPW ks us m.pw⟩)
  | .bnd2 l ty m, .e r => .e (mkB l ty r ⟨Level.substPW ks us m.pw⟩)
  | .let1 v b, .e r => .e (.letE r (v.instantiateLevelParams ks us) (b.instantiateLevelParams ks us))
  | .let2 ty b, .e r => .e (.letE ty r (b.instantiateLevelParams ks us))
  | .let3 ty v, .e r => .e (.letE ty v r)
  | _, _ => junk

def KI : List FrI → Vx → Vx
  | [], r => r
  | fr :: st, r => KI st (apF ks us fr r)

inductive SemI where
  | eval (x : Vx) (st : List FrI)
  | ret (r : Vx) (st : List FrI)

def AnsI : SemI → Vx
  | .eval x st => KI ks us st (ilpV ks us x)
  | .ret r st => KI ks us st r

end Sp

/-! ## Encoding -/

section EI
variable (nms : List Name) (lits : List Literal) (kb ub : Buf) (ks : List Name) (us : List Level)

def LsIn (s : Buf) (k : Nat) (xs : List Level) : Prop := LsAt nms s k xs ∧ 3 * k + 3 ≤ s.length

def VAt (s : Buf) (k : Nat) : Vx → Prop
  | .e x => ExIn nms lits s k x
  | .l x => LvIn nms s k x
  | .ls xs => LsIn nms s k xs

/-- binder helper node `[15, body, pw]` -/
def BQ (s : Buf) (q : Nat) (b : Expr) (pw : PropWhen) : Prop :=
  3 * q + 3 ≤ s.length ∧ w s (3 * q) = 15 ∧ ExIn nms lits s (w s (3 * q + 1)) b ∧ PwIn nms s (w s (3 * q + 2)) pw

/-- let helper node `[16, val, body]` -/
def LQ (s : Buf) (q : Nat) (v b : Expr) : Prop :=
  3 * q + 3 ≤ s.length ∧ w s (3 * q) = 16 ∧ ExIn nms lits s (w s (3 * q + 1)) v ∧ ExIn nms lits s (w s (3 * q + 2)) b

def FrIAt (s : Buf) (h T A B : UInt64) : FrI → Prop
  | .succF => h = 0 ∧ T = 1 ∧ A = 0
  | .sortF => h = 0 ∧ T = 7 ∧ A = 0
  | .projF sn i => h = 0 ∧ T = 18 ∧ PrjQ nms s A.toNat sn i
  | .fvarF idx => h = 1 ∧ T = 6 ∧ A.toNat = idx
  | .constF n => h = 1 ∧ T = 8 ∧ nms[A.toNat]? = some n
  | .bin1 T' b => h = 2 ∧ T.toNat = T' ∧ (T' = 2 ∨ T' = 3 ∨ T' = 10 ∨ T' = 11) ∧ VAt nms lits s A.toNat b ∧
      srt b = sndS T'
  | .bin2 T' a => h = 3 ∧ T.toNat = T' ∧ (T' = 2 ∨ T' = 3 ∨ T' = 10 ∨ T' = 11) ∧ VAt nms lits s A.toNat a ∧
      srt a = fstS T'
  | .bnd1 l b m => h = 4 ∧ T = (if l then 12 else 13) ∧ BQ nms lits s A.toNat b m.pw
  | .bnd2 l ty m => h = 5 ∧ T = (if l then 12 else 13) ∧ ExIn nms lits s A.toNat ty ∧
      ∃ b, BQ nms lits s B.toNat b m.pw
  | .let1 v b => h = 6 ∧ T = 14 ∧ LQ nms lits s A.toNat v b
  | .let2 ty b => h = 7 ∧ ExIn nms lits s T.toNat ty ∧ ∃ v, LQ nms lits s A.toNat v b
  | .let3 ty v => h = 8 ∧ ExIn nms lits s T.toNat ty ∧ ExIn nms lits s A.toNat v

/-- the typed frame list: values returned into it have sort `e` -/
inductive StkI (s k : Buf) : Nat → List FrI → Nat → Prop
  | nil {e} : StkI s k 0 [] e
  | cons {z z' : Nat} {fr : FrI} {st : List FrI} {e : Nat} : 1 ≤ z → z + 4 ≤ k.length →
      FrIAt nms lits s (k.getD (z - 1) 0) (k.getD z 0) (k.getD (z + 1) 0) (k.getD (z + 2) 0) fr →
      expS fr = e → w k (z + 3) = z' → z' < z → StkI s k z' st (outS fr) → StkI s k z (fr :: st) e

def RI : St24 → SemI → Prop
  | (s, na, k, z, m, x, _), .eval val st => AI s na ∧ KU nms s kb ub ks us ∧ m = 0 ∧
      VAt nms lits s x.toNat val ∧ StkI nms lits s k z.toNat st (srt val)
  | (s, na, k, z, m, _, v), .ret r st => AI s na ∧ KU nms s kb ub ks us ∧ m = 1 ∧
      VAt nms lits s v.toNat r ∧ StkI nms lits s k z.toNat st (srt r)

/-- the final buffer: arena, new nodes, trailer `[23, y, nb]`; `y` a node for the answer -/
def FinI (s b : Buf) (r : Vx) : Prop :=
  ∃ t y nb, b = s ++ t ++ [23, y, nb] ∧
    (y ≠ U → AI (s ++ t ++ [23, y, nb]) nb ∧ VAt nms lits (s ++ t ++ [23, y, nb]) y.toNat r)

def StepI (s k : Buf) (σ : SemI) : Buf ⊕ St24 → Prop
  | .inl b => FinI nms lits s b (AnsI ks us σ)
  | .inr st => ∃ t σ', st.1 = s ++ t ∧ RI nms lits kb ub ks us st σ' ∧ AnsI ks us σ' = AnsI ks us σ ∧
      st.2.2.1.length ≤ k.length + 5

end EI

section MI
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level}

theorem LsIn.mono {s : Buf} (t : Buf) {k : Nat} {xs : List Level} (h : LsIn nms s k xs) : LsIn nms (s ++ t) k xs :=
  ⟨h.1.mono t h.2, by have := h.2; simp; omega⟩

theorem VAt.mono {s : Buf} (t : Buf) {k : Nat} {x : Vx} (h : VAt nms lits s k x) : VAt nms lits (s ++ t) k x := by
  cases x
  · exact ExIn.mono t h
  · exact LvIn.mono t h
  · exact LsIn.mono t h

theorem VAt.bd {s : Buf} {k : Nat} {x : Vx} (h : VAt nms lits s k x) : 3 * k + 3 ≤ s.length := by
  cases x
  · exact h.2
  · exact h.2
  · exact h.2

theorem BQ.mono {s : Buf} (t : Buf) {q : Nat} {b : Expr} {pw : PropWhen} (h : BQ nms lits s q b pw) :
    BQ nms lits (s ++ t) q b pw := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨by simp; omega, by rw [w_append (by omega)]; exact h1, ?_, ?_⟩
  · rw [w_append (by omega)]; exact h2.mono t
  · rw [w_append (by omega)]; exact h3.mono t

theorem LQ.mono {s : Buf} (t : Buf) {q : Nat} {v b : Expr} (h : LQ nms lits s q v b) : LQ nms lits (s ++ t) q v b := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  refine ⟨by simp; omega, by rw [w_append (by omega)]; exact h1, ?_, ?_⟩
  · rw [w_append (by omega)]; exact h2.mono t
  · rw [w_append (by omega)]; exact h3.mono t

theorem FrIAt.mono {s : Buf} (t : Buf) {h T A B : UInt64} {fr : FrI} (H : FrIAt nms lits s h T A B fr) :
    FrIAt nms lits (s ++ t) h T A B fr := by
  cases fr <;> simp only [FrIAt] at H ⊢
  · exact H
  · exact H
  · exact ⟨H.1, H.2.1, H.2.2.mono t⟩
  · exact H
  · exact H
  · exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1.mono t, H.2.2.2.2⟩
  · exact ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1.mono t, H.2.2.2.2⟩
  · exact ⟨H.1, H.2.1, H.2.2.mono t⟩
  · obtain ⟨b, hb⟩ := H.2.2.2; exact ⟨H.1, H.2.1, H.2.2.1.mono t, b, hb.mono t⟩
  · exact ⟨H.1, H.2.1, H.2.2.mono t⟩
  · obtain ⟨v, hv⟩ := H.2.2; exact ⟨H.1, H.2.1.mono t, v, hv.mono t⟩
  · exact ⟨H.1, H.2.1.mono t, H.2.2.mono t⟩

theorem StkI.monoS {s k : Buf} (t : Buf) {z : Nat} {st : List FrI} {e : Nat} (h : StkI nms lits s k z st e) :
    StkI nms lits (s ++ t) k z st e := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 hf he hp hlt _ ih => exact .cons h1 h2 (hf.mono t) he hp hlt ih

theorem StkI.le {s k : Buf} {z : Nat} {st : List FrI} {e : Nat} (h : StkI nms lits s k z st e) : z ≤ k.length := by
  cases h <;> omega

theorem StkI.monoK {s k : Buf} (b : Buf) {z : Nat} {st : List FrI} {e : Nat} (h : StkI nms lits s k z st e) :
    StkI nms lits s (k ++ b) z st e := by
  induction h with
  | nil => exact .nil
  | @cons z z' fr st e h1 h2 hf he hp hlt _ ih =>
    have g0 : (k ++ b).getD (z - 1) 0 = k.getD (z - 1) 0 := getD_append_lt (by omega)
    have gz : ∀ i, i ≤ 3 → (k ++ b).getD (z + i) 0 = k.getD (z + i) 0 := fun i hi => getD_append_lt (by omega)
    have g1 := gz 0 (by omega); have g2 := gz 1 (by omega); have g3 := gz 2 (by omega); have g4 := gz 3 (by omega)
    simp only [Nat.add_zero] at g1
    refine .cons h1 (by simp; omega) ?_ he (by simp only [w]; rw [g4]; exact hp) hlt ih
    rw [g0, g1, g2, g3]; exact hf

theorem f24_eq (k : Buf) (h t a b z : UInt64) : f24 k h t a b z = k ++ [h, t, a, b, z] := by simp [f24, bpush]

theorem StkI.push {s k : Buf} {z : UInt64} {st : List FrI} {fr : FrI} (H : StkI nms lits s k z.toNat st (outS fr))
    (hk : k.length + 5 < 2 ^ 64) {h T A B : UInt64} (hf : FrIAt nms lits s h T A B fr) :
    StkI nms lits s (f24 k h T A B z) (bsize k + 1).toNat (fr :: st) (expS fr) := by
  have hz := H.le
  have e1 : (bsize k + 1).toNat = k.length + 1 := by
    simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
  rw [f24_eq, e1]
  have g : ∀ i, (k ++ [h, T, A, B, z]).getD (k.length + i) 0 = [h, T, A, B, z].getD i 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g0 : (k ++ [h, T, A, B, z]).getD k.length 0 = h := by simp
  have ga : ∀ i, k.length + 1 + i = k.length + (i + 1) := fun i => by omega
  refine .cons (by omega) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) ?_ rfl ?_
    (by omega) (H.monoK _)
  · simp only [Nat.add_one_sub_one, g0, ga, g]; simpa using hf
  · simp only [w, ga, g]; rfl

theorem RI_mono {s : Buf} (t : Buf) (hK : KU nms s kb ub ks us) : KU nms (s ++ t) kb ub ks us := hK.mono t

end MI

/-! ## New nodes (levels, lists, leaves) -/

section NI
variable {nms : List Name} {lits : List Literal}

theorem nbL_succ {s : Buf} {N : Nat} (hs : s.length = 3 * N) {v : UInt64} {l : Level} (hv : LvIn nms s v.toNat l) :
    LvIn nms (s ++ [1, v, 0]) N (.succ l) := by
  have W := w_new hs 1 v 0
  have := hv.lt hs
  exact ⟨.succ W.1 (by rw [W.2.1]; omega) (by rw [W.2.1]; exact (hv.mono _).1), by simp; omega⟩

theorem nbL_bin {s : Buf} {N : Nat} (hs : s.length = 3 * N) {a b : UInt64} {la lb : Level}
    (ha : LvIn nms s a.toNat la) (hb : LvIn nms s b.toNat lb) :
    LvIn nms (s ++ [2, a, b]) N (.max la lb) ∧ LvIn nms (s ++ [3, a, b]) N (.imax la lb) := by
  have W2 := w_new hs 2 a b; have W3 := w_new hs 3 a b
  have := ha.lt hs; have := hb.lt hs
  refine ⟨⟨.max W2.1 (by rw [W2.2.1]; omega) (by rw [W2.2.2]; omega) ?_ ?_, by simp; omega⟩,
    ⟨.imax W3.1 (by rw [W3.2.1]; omega) (by rw [W3.2.2]; omega) ?_ ?_, by simp; omega⟩⟩
  · rw [W2.2.1]; exact (ha.mono _).1
  · rw [W2.2.2]; exact (hb.mono _).1
  · rw [W3.2.1]; exact (ha.mono _).1
  · rw [W3.2.2]; exact (hb.mono _).1

theorem nbLs_cons {s : Buf} {N : Nat} (hs : s.length = 3 * N) {a b : UInt64} {l : Level} {xs : List Level}
    (ha : LvIn nms s a.toNat l) (hb : LsIn nms s b.toNat xs) : LsIn nms (s ++ [10, a, b]) N (l :: xs) := by
  have W := w_new hs 10 a b
  have := ha.lt hs; have := hb.2
  exact ⟨.cons W.1 (by rw [W.2.1]; omega) (by rw [W.2.1]; exact (ha.mono _).1) (by rw [W.2.2]; omega)
    (by rw [W.2.2]; exact (hb.mono _).1), by simp; omega⟩

theorem nb_sort {s : Buf} {N : Nat} (hs : s.length = 3 * N) {v : UInt64} {u : Level} (hv : LvIn nms s v.toNat u) :
    ExIn nms lits (s ++ [7, v, 0]) N (.sort u) := by
  have W := w_new hs 7 v 0
  have := hv.lt hs
  exact ⟨.sort W.1 (by rw [W.2.1]; omega) (by rw [W.2.1]; exact (hv.mono _).1), by simp; omega⟩

theorem nb_fvar {s : Buf} {N : Nat} (hs : s.length = 3 * N) {A v : UInt64} {ty : Expr}
    (hv : ExIn nms lits s v.toNat ty) : ExIn nms lits (s ++ [6, A, v]) N (.fvar A.toNat ty) := by
  have W := w_new hs 6 A v
  have := hv.lt hs
  rw [← W.2.1]
  exact ⟨.fvar W.1 (by rw [W.2.2]; omega) (by rw [W.2.2]; exact (hv.mono _).1), by simp; omega⟩

theorem nb_const {s : Buf} {N : Nat} (hs : s.length = 3 * N) {A v : UInt64} {n : Name} {xs : List Level}
    (hn : nms[A.toNat]? = some n) (hv : LsIn nms s v.toNat xs) : ExIn nms lits (s ++ [8, A, v]) N (.const n xs) := by
  have W := w_new hs 8 A v
  have := hv.2
  exact ⟨.const W.1 (by rw [W.2.1]; exact hn) (by rw [W.2.2]; omega) (by rw [W.2.2]; exact (hv.mono _).1),
    by simp; omega⟩

theorem nb_binV {s : Buf} {N : Nat} (hs : s.length = 3 * N) {T : Nat} (hT : T = 2 ∨ T = 3 ∨ T = 10 ∨ T = 11)
    {a v : UInt64} {A R : Vx} (ha : VAt nms lits s a.toNat A) (hA : srt A = fstS T) (hv : VAt nms lits s v.toNat R)
    (hR : srt R = sndS T) :
    VAt nms lits (s ++ [UInt64.ofNat T, a, v]) N (binV T A R) ∧ srt (binV T A R) = binS T := by
  rcases hT with rfl | rfl | rfl | rfl <;> cases A <;> cases R <;>
    simp (config := {decide := true}) [srt, fstS, sndS] at hA hR <;> simp only [binV, VAt, srt, binS]
  · exact ⟨(nbL_bin hs ha hv).1, rfl⟩
  · exact ⟨(nbL_bin hs ha hv).2, rfl⟩
  · exact ⟨nbLs_cons hs ha hv, rfl⟩
  · exact ⟨nb_app hs ha hv, rfl⟩

end NI

section TI
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level}
variable {s k : Buf} {na z : UInt64} {σ : SemI}

theorem FI_U {r : Vx} : FinI nms lits s (a20 s 23 U U) r := ⟨[], U, U, by simp [a20_eq], fun h => absurd rfl h⟩

theorem FI_U' {b : Buf} {r : Vx} (hb : ∃ t, b = s ++ t) : FinI nms lits s (a20 b 23 U U) r := by
  obtain ⟨t, rfl⟩ := hb; exact ⟨t, U, U, by simp [a20_eq], fun h => absurd rfl h⟩

theorem FI_fin {v : UInt64} {r : Vx} (hA : AI s na) (hn : na.toNat < 2 ^ 40) (hv : VAt nms lits s v.toNat r) :
    FinI nms lits s (a20 s 23 v (na + 1)) r := by
  refine ⟨[], v, na + 1, by simp [a20_eq], fun _ => ⟨?_, ?_⟩⟩
  · simpa using hA.new1 hn [23, v, na + 1] rfl
  · simpa using hv.mono [23, v, na + 1]

theorem FinI.pre {t b : Buf} {r : Vx} (h : FinI nms lits (s ++ t) b r) : FinI nms lits s b r := by
  obtain ⟨t2, y, nb, rfl, h2⟩ := h
  exact ⟨t ++ t2, y, nb, by simp, by simpa using h2⟩

theorem TI_ret {L : Buf} {na' z' x y : UInt64} {r : Vx} {st : List FrI}
    (hA : AI (s ++ L) na') (hK : KU nms s kb ub ks us) (hy : VAt nms lits (s ++ L) y.toNat r)
    (hz : StkI nms lits s k z'.toNat st (srt r)) (hans : KI ks us st r = AnsI ks us σ) :
    StepI nms lits kb ub ks us s k σ (C24 (s ++ L) na' k z' 1 x y) :=
  ⟨L, .ret r st, rfl, ⟨hA, hK.mono L, rfl, hy, hz.monoS L⟩, hans, by simp⟩

theorem TI_ret0 {x y : UInt64} {r : Vx} {st : List FrI}
    (hA : AI s na) (hK : KU nms s kb ub ks us) (hy : VAt nms lits s y.toNat r)
    (hz : StkI nms lits s k z.toNat st (srt r)) (hans : KI ks us st r = AnsI ks us σ) :
    StepI nms lits kb ub ks us s k σ (C24 s na k z 1 x y) := by
  have := TI_ret (L := []) (σ := σ) (x := x) (y := y) (by simpa using hA) hK (by simpa using hy) hz hans
  simpa using this

theorem TI_push {z' x v h T A B : UInt64} {val : Vx} {fr : FrI} {st : List FrI}
    (hA : AI s na) (hK : KU nms s kb ub ks us) (hk : k.length + 5 < 2 ^ 64) (hx : VAt nms lits s x.toNat val)
    (he : srt val = expS fr) (hz : StkI nms lits s k z'.toNat st (outS fr)) (hf : FrIAt nms lits s h T A B fr)
    (hans : KI ks us (fr :: st) (ilpV ks us val) = AnsI ks us σ) :
    StepI nms lits kb ub ks us s k σ (C24 s na (f24 k h T A B z') (bsize k + 1) 0 x v) :=
  ⟨[], .eval val (fr :: st), by simp, ⟨hA, hK, rfl, hx, he ▸ hz.push hk hf⟩, hans, by simp [f24_eq]⟩

end TI

section RdI
variable {nms : List Name} {lits : List Literal}

theorem rdX_sort {s : Buf} {x : UInt64} {u : Level} (h : ExIn nms lits s x.toNat (.sort u)) (hs : s.length < 2 ^ 64) :
    LvIn nms s (bget s (3 * x + 1)).toNat u := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.1]; cases h.1 with | sort _ h1 hu => exact ⟨hu, by omega⟩

theorem rdX_fvarT {s : Buf} {x : UInt64} {i : Nat} {ty : Expr} (h : ExIn nms lits s x.toNat (.fvar i ty))
    (hs : s.length < 2 ^ 64) : ExIn nms lits s (bget s (3 * x + 2)).toNat ty := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.2]; cases h.1 with | fvar _ h1 ht => exact ⟨ht, by omega⟩

theorem rdX_const {s : Buf} {x : UInt64} {n : Name} {xs : List Level} (h : ExIn nms lits s x.toNat (.const n xs))
    (hs : s.length < 2 ^ 64) :
    nms[(bget s (3 * x + 1)).toNat]? = some n ∧ LsIn nms s (bget s (3 * x + 2)).toNat xs := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.1, (rdx h.2 hs).2.2]; cases h.1 with | const _ h1 h2' hl => exact ⟨h1, hl, by omega⟩

theorem rdX_binQ {s : Buf} {x : UInt64} {l : Bool} {ty b : Expr} {m : BinderMeta}
    (h : ExIn nms lits s x.toNat (mkB l ty b m)) (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat ty ∧ BQ nms lits s (bget s (3 * x + 2)).toNat b m.pw := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.1, (rdx h.2 hs).2.2]
  cases l
  · simp only [mkB, Bool.false_eq_true, ↓reduceIte] at h
    cases h.1 with
    | forallE _ h1 h2' h3 h4 h5 d1 d2 dp => exact ⟨⟨d1, by omega⟩, by omega, h3, ⟨d2, by omega⟩, ⟨dp, by omega⟩⟩
  · simp only [mkB, ↓reduceIte] at h
    cases h.1 with
    | lam _ h1 h2' h3 h4 h5 d1 d2 dp => exact ⟨⟨d1, by omega⟩, by omega, h3, ⟨d2, by omega⟩, ⟨dp, by omega⟩⟩

theorem rdX_letQ {s : Buf} {x : UInt64} {ty v b : Expr} (h : ExIn nms lits s x.toNat (.letE ty v b))
    (hs : s.length < 2 ^ 64) :
    ExIn nms lits s (bget s (3 * x + 1)).toNat ty ∧ LQ nms lits s (bget s (3 * x + 2)).toNat v b := by
  have h2 := h.2
  rw [(rdx h.2 hs).2.1, (rdx h.2 hs).2.2]
  cases h.1 with
  | letE _ h1 h2' h3 h4 h5 d1 d2 d3 => exact ⟨⟨d1, by omega⟩, by omega, h3, ⟨d2, by omega⟩, ⟨d3, by omega⟩⟩

theorem rdLs {s : Buf} {x : UInt64} {xs : List Level} (h : LsIn nms s x.toNat xs) (hs : s.length < 2 ^ 64) :
    (xs = [] ∧ bget s (3 * x) = 9) ∨
      ∃ l r, xs = l :: r ∧ bget s (3 * x) = 10 ∧ LvIn nms s (bget s (3 * x + 1)).toNat l ∧
        LsIn nms s (bget s (3 * x + 2)).toNat r := by
  have h2 := h.2
  have R := rdx h.2 hs
  cases h.1 with
  | nil h0 => exact .inl ⟨rfl, toU (by rw [R.1]; exact h0) (by decide)⟩
  | cons h0 h1 hu h2' hr =>
    exact .inr ⟨_, _, rfl, toU (by rw [R.1]; exact h0) (by decide), by rw [R.2.1]; exact ⟨hu, by omega⟩,
      by rw [R.2.2]; exact ⟨hr, by omega⟩⟩

/-- a BQ/LQ helper node's words -/
theorem rdQ {s : Buf} {q : UInt64} (h : 3 * q.toNat + 3 ≤ s.length) (hs : s.length < 2 ^ 64) :
    (bget s (3 * q + 1)).toNat = w s (3 * q.toNat + 1) ∧ (bget s (3 * q + 2)).toNat = w s (3 * q.toNat + 2) :=
  (rdx h hs).2

end RdI

section EvI
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level}

set_option maxHeartbeats 4000000 in
theorem stepI_eval {s k : Buf} {na z x v : UInt64} {val : Vx} {st : List FrI} (hI : Inj nms)
    (hkb : kb.length + 1 < 2 ^ 64) (hk : k.length + 5 < 2 ^ 64) (hA : AI s na) (hK : KU nms s kb ub ks us)
    (hx : VAt nms lits s x.toNat val) (hz : StkI nms lits s k z.toNat st (srt val)) :
    StepI nms lits kb ub ks us s k (.eval val st) (S24 kb ub s na k z 0 x v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  simp (config := {decide := true}) only [S24, ↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  by_cases hn : ¬ na.toNat < 1099511627776
  · simp only [hn, ↓reduceIte]; exact FI_U
  replace hn : na.toNat < 1099511627776 := Decidable.of_not_not hn
  simp only [hn, ↓reduceIte]
  have hid : ∀ (val' : Vx), val' = val → ilpV ks us val = val → StepI nms lits kb ub ks us s k (.eval val st)
      (C24 s na k z 1 x x) := fun _ _ he => TI_ret0 hA hK hx hz (by simp [AnsI, he])
  cases val with
  | l lv =>
    have tg := rd_tag hx hs
    cases lv with
    | zero =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      exact hid _ rfl (by simp [ilpV, Level.subst])
    | succ a =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      exact TI_push (val := .l a) (fr := .succF) hA hK hk (rd_succ hx hs) rfl hz ⟨rfl, rfl, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Level.subst])
    | max a b =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have rd := rd_max hx hs
      exact TI_push (val := .l a) (fr := .bin1 2 (.l b)) hA hK hk rd.1 rfl hz ⟨rfl, rfl, by decide, rd.2, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Level.subst, binV])
    | imax a b =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have rd := rd_imax hx hs
      exact TI_push (val := .l a) (fr := .bin1 3 (.l b)) hA hK hk rd.1 rfl hz ⟨rfl, rfl, by decide, rd.2, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Level.subst, binV])
    | param n =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have hid' := rdL_param hx hs
      rcases look hK hI hkb hid' 4294967296 with hU | ⟨hlt, hlu, hgo⟩ | ⟨heq, hgo⟩
      · simp only [hU, U, beq_self_eq_true, ↓reduceIte]; exact FI_U
      · generalize y3 4294967296 kb (bget s (3 * x + 1)) 0 = j at hlt hlu hgo ⊢
        simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
        have hb : j.toNat < (bsize kb).toNat := by simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
        simp only [hb, ↓reduceIte]
        exact TI_ret0 (r := .l us[j.toNat]) hA hK (by simpa [bget, VAt] using hK.2.2.2 _ hlu) hz
          (by simp [AnsI, ilpV, Level.subst, hgo])
      · generalize y3 4294967296 kb (bget s (3 * x + 1)) 0 = j at heq hgo ⊢
        simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
        have hb : ¬ j.toNat < (bsize kb).toNat := by simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hb, ↓reduceIte]
        exact hid _ rfl (by simp [ilpV, Level.subst, hgo])
  | ls xs =>
    rcases rdLs hx hs with ⟨rfl, tg⟩ | ⟨l, r, rfl, tg, hl, hr⟩
    · simp (config := {decide := true}) only [tg, ↓reduceIte]
      exact hid _ rfl (by simp [ilpV])
    · simp (config := {decide := true}) only [tg, ↓reduceIte]
      exact TI_push (val := .l l) (fr := .bin1 10 (.ls r)) hA hK hk hl rfl hz ⟨rfl, rfl, by decide, hr, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, binV])
  | e ex =>
    have tg := rdX_tag hx hs
    cases ex with
    | bvar i =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      exact hid _ rfl (by simp [ilpV, Expr.instantiateLevelParams])
    | lit l =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      exact hid _ rfl (by simp [ilpV, Expr.instantiateLevelParams])
    | sort u =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      exact TI_push (val := .l u) (fr := .sortF) hA hK hk (rdX_sort hx hs) rfl hz ⟨rfl, rfl, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | proj sn i e =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_proj hx hs
      exact TI_push (val := .e e) (fr := .projF sn i) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | fvar i ty =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      exact TI_push (val := .e ty) (fr := .fvarF i) hA hK hk (rdX_fvarT hx hs) rfl hz ⟨rfl, rfl, rdX_fvar hx hs⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | const n xs =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_const hx hs
      exact TI_push (val := .ls xs) (fr := .constF n) hA hK hk rd.2 rfl hz ⟨rfl, rfl, rd.1⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | app f a =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_app hx hs
      exact TI_push (val := .e f) (fr := .bin1 11 (.e a)) hA hK hk rd.1 rfl hz ⟨rfl, rfl, by decide, rd.2, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams, binV])
    | lam ty b m =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_binQ (l := true) hx hs
      exact TI_push (val := .e ty) (fr := .bnd1 true b m) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams, mkB])
    | forallE ty b m =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_binQ (l := false) hx hs
      exact TI_push (val := .e ty) (fr := .bnd1 false b m) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams, mkB])
    | letE ty v' b =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_letQ hx hs
      exact TI_push (val := .e ty) (fr := .let1 v' b) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])

end EvI

section RetI
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level}

theorem trl {b : Buf} {y nb : UInt64} (hb : b.length + 3 < 2 ^ 64) :
    bget (b ++ [23, y, nb]) (bsize (b ++ [23, y, nb]) - 2) = y ∧
      bget (b ++ [23, y, nb]) (bsize (b ++ [23, y, nb]) - 1) = nb := by
  have e : (bsize (b ++ [23, y, nb])).toNat = b.length + 3 := by
    simp [bsize]; omega
  have e2 : (bsize (b ++ [23, y, nb]) - 2).toNat = b.length + 1 := by
    rw [tn_sub (by simp; omega), e]; simp
  have e1 : (bsize (b ++ [23, y, nb]) - 1).toNat = b.length + 2 := by
    rw [tn_sub (by simp; omega), e]; simp
  simp [bget, e2, e1, List.getD_eq_getElem?_getD]

theorem toU' {a : UInt64} {n : Nat} (h : a.toNat = n) : a = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp; rw [h]; have := a.toNat_lt; simp; omega

set_option maxHeartbeats 4000000 in
theorem stepI_ret {s k : Buf} {na z x v : UInt64} {r : Vx} {st : List FrI} (hI : Inj nms)
    (hkb : kb.length + 1 < 2 ^ 64) (hk : k.length + 5 < 2 ^ 64) (hA : AI s na) (hK : KU nms s kb ub ks us)
    (hv : VAt nms lits s v.toNat r) (hz : StkI nms lits s k z.toNat st (srt r)) :
    StepI nms lits kb ub ks us s k (.ret r st) (S24 kb ub s na k z 1 x v) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  simp (config := {decide := true}) only [S24, ↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  by_cases hn : ¬ na.toNat < 1099511627776
  · simp only [hn, ↓reduceIte]; exact FI_U
  replace hn : na.toNat < 1099511627776 := Decidable.of_not_not hn
  simp only [hn, ↓reduceIte]
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    simp (config := {decide := true}) only [↓reduceIte]
    exact FI_fin hA hn hv
  | @cons zn z' fr st' e h1 h4 hf he hp hlt hst =>
    have hz0 : (z == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hzn; omega
    have rk : ∀ i : Nat, i ≤ 3 → bget k (z + UInt64.ofNat i) = k.getD (zn + i) 0 := fun i hi => by
      rw [bget_zi i (by omega) (by omega), hzn]
    have r0 : bget k z = k.getD zn 0 := by simpa using rk 0 (by omega)
    have r1 := rk 1 (by omega); have r2 := rk 2 (by omega); have r3 := rk 3 (by omega)
    simp only [UInt64.reduceOfNat] at r1 r2 r3
    have rm : bget k (z - 1) = k.getD (zn - 1) 0 := by rw [bget_zm1 (by omega), hzn]
    have hst' : StkI nms lits s k (k.getD (zn + 3) 0).toNat st' (outS fr) := by
      have : (k.getD (zn + 3) 0).toNat = z' := hp
      rw [this]; exact hst
    simp (config := {decide := true}) only [hz0, Bool.false_eq_true, ↓reduceIte, rm, r0, r1, r2, r3]
    generalize k.getD (zn - 1) 0 = H at hf ⊢
    generalize k.getD zn 0 = T at hf ⊢
    generalize k.getD (zn + 1) 0 = A at hf ⊢
    generalize k.getD (zn + 2) 0 = B at hf ⊢
    generalize k.getD (zn + 3) 0 = R at hst' ⊢
    have hna1 : (na + 1).toNat = na.toNat + 1 := by rw [tn_add (by simp; omega)]; simp
    cases fr with
    | succF =>
      obtain ⟨rfl, rfl, rfl⟩ := hf
      cases r with
      | l rl =>
        simp (config := {decide := true}) only [↓reduceIte, a20_eq]
        exact TI_ret (r := .l rl.succ) (hA.new1 hn _ rfl) hK (nbL_succ hA.1 hv) hst' (by simp [KI, AnsI, apF])
      | e _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | sortF =>
      obtain ⟨rfl, rfl, rfl⟩ := hf
      cases r with
      | l rl =>
        simp (config := {decide := true}) only [↓reduceIte, a20_eq]
        exact TI_ret (r := .e (.sort rl)) (hA.new1 hn _ rfl) hK (nb_sort hA.1 hv) hst' (by simp [KI, AnsI, apF])
      | e _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | projF sn i =>
      obtain ⟨rfl, rfl, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte, a20_eq]
        exact TI_ret (r := .e (.proj sn i re)) (hA.new1 hn _ rfl) hK (nb_proj hA.1 hv hq) hst'
          (by simp [KI, AnsI, apF])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | fvarF idx =>
      obtain ⟨rfl, rfl, hA'⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte, a20_eq]
        exact TI_ret (r := .e (.fvar idx re)) (hA.new1 hn _ rfl) hK (hA' ▸ nb_fvar hA.1 hv) hst'
          (by simp [KI, AnsI, apF])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | constF n =>
      obtain ⟨rfl, rfl, hA'⟩ := hf
      cases r with
      | ls re =>
        simp (config := {decide := true}) only [↓reduceIte, a20_eq]
        exact TI_ret (r := .e (.const n re)) (hA.new1 hn _ rfl) hK (nb_const hA.1 hA' hv) hst'
          (by simp [KI, AnsI, apF])
      | l _ => simp [srt, expS] at he
      | e _ => simp [srt, expS] at he
    | bin1 T' b =>
      obtain ⟨rfl, hT, hT', hb, hbs⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      exact TI_push (val := b) (fr := .bin2 T' r) hA hK hk hb (by simpa [expS] using hbs) (by simpa [outS] using hst')
        ⟨rfl, hT, hT', hv, by simpa [expS] using he.symm⟩ (by simp [KI, AnsI, apF])
    | bin2 T' a =>
      obtain ⟨rfl, hT, hT', ha, has⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte, a20_eq]
      have hb := nb_binV hA.1 hT' ha has hv (by simpa [expS] using he.symm)
      rw [← toU' hT] at hb
      exact TI_ret (hA.new1 hn _ rfl) hK hb.1 (by rw [hb.2]; simpa [outS] using hst') (by simp [KI, AnsI, apF])
    | bnd1 l b m =>
      obtain ⟨rfl, rfl, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hb1 : ExIn nms lits s (bget s (3 * A + 1)).toNat b := by rw [(rdQ hq.1 hs).1]; exact hq.2.2.1
        exact TI_push (val := .e b) (fr := .bnd2 l re m) hA hK hk hb1 rfl (by simpa [outS] using hst')
          ⟨rfl, rfl, hv, b, hq⟩ (by cases l <;> simp [KI, AnsI, apF, ilpV, mkB])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | let1 v' b =>
      obtain ⟨rfl, rfl, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hv1 : ExIn nms lits s (bget s (3 * A + 1)).toNat v' := by rw [(rdQ hq.1 hs).1]; exact hq.2.2.1
        exact TI_push (val := .e v') (fr := .let2 re b) hA hK hk hv1 rfl (by simpa [outS] using hst')
          ⟨rfl, hv, v', hq⟩ (by simp [KI, AnsI, apF, ilpV])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | let2 ty b =>
      obtain ⟨rfl, hty, v', hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hb1 : ExIn nms lits s (bget s (3 * A + 2)).toNat b := by rw [(rdQ hq.1 hs).2]; exact hq.2.2.2
        exact TI_push (val := .e b) (fr := .let3 ty re) hA hK hk hb1 rfl (by simpa [outS] using hst')
          ⟨rfl, hty, hv⟩ (by simp [KI, AnsI, apF, ilpV])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | let3 ty v' =>
      obtain ⟨rfl, hty, hv'⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte, a20_eq]
        have hb := nb_let hA.1 (by omega) hty hv' hv
        rw [← hna1] at hb
        have hA2 := hA.new2 hn [16, A, v] [14, T, na] rfl rfl
        rw [List.append_assoc] at hA2 hb ⊢
        exact TI_ret (r := .e (.letE ty v' re)) hA2 hK hb hst' (by simp [KI, AnsI, apF])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | bnd2 l ty m =>
      obtain ⟨rfl, rfl, hty, b, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hpw : PwIn nms s (bget s (3 * B + 2)).toNat m.pw := by rw [(rdQ hq.1 hs).2]; exact hq.2.2.2
        obtain ⟨t, y, nb, heq, hl, hy⟩ := q23_ok (ks := ks) (us := us) hI hkb hA hK hpw
        generalize q23 kb ub s na (bget s (3 * B + 2)) = s1 at heq ⊢
        subst heq
        rw [(trl (by omega)).1, (trl (by omega)).2]
        by_cases hyU : y = U
        · subst hyU; simp only [U, beq_self_eq_true, ↓reduceIte]; exact FI_U' ⟨_, (List.append_assoc _ _ _)⟩
        have hyU' : (y == 18446744073709551615) = false := by
          rw [beq_eq_false_iff_ne]; exact hyU
        simp only [hyU', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hA1, hP⟩ := hy hyU
        by_cases hn1 : nb.toNat < 1099511627776
        · simp only [hn1, ↓reduceIte, a20_eq]
          have hty1 : ExIn nms lits (s ++ t ++ [23, y, nb]) A.toNat ty := by
            rw [List.append_assoc]; exact hty.mono _
          have hv1 : ExIn nms lits (s ++ t ++ [23, y, nb]) v.toNat re := by
            rw [List.append_assoc]; exact hv.mono _
          have hb := nb_bin (l := l) hA1.1 (by omega) hty1 hv1 hP
          have hnb : (nb + 1).toNat = nb.toNat + 1 := by rw [tn_add (by simp; omega)]; simp
          rw [← hnb] at hb
          have hA2 := hA1.new2 hn1 [15, v, y] [if l = true then 12 else 13, A, nb] rfl rfl
          simp only [List.append_assoc] at hb hA2 ⊢
          exact TI_ret (r := .e (mkB l ty re ⟨Level.substPW ks us m.pw⟩)) hA2 hK hb hst'
            (by simp [KI, AnsI, apF])
        · simp only [hn1, ↓reduceIte]; exact FI_U' ⟨_, (List.append_assoc _ _ _)⟩
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he

end RetI

section RunI
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level}

theorem x24_run (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) :
    ∀ (n : Nat) (s : Buf) (na : UInt64) (k : Buf) (z m x v : UInt64) (σ : SemI),
    RI nms lits kb ub ks us (s, na, k, z, m, x, v) σ → k.length + 5 * n < 2 ^ 64 →
    FinI nms lits s (x24 n kb ub s na k z m x v) (AnsI ks us σ) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _; exact FI_U
  | succ n ih =>
    intro s na k z m x v σ hR hk
    have hS : StepI nms lits kb ub ks us s k σ (S24 kb ub s na k z m x v) := by
      cases σ with
      | eval val st =>
        obtain ⟨hA, hK, rfl, hx, hz⟩ := hR; exact stepI_eval hI hkb (by omega) hA hK hx hz
      | ret r st =>
        obtain ⟨hA, hK, rfl, hv, hz⟩ := hR; exact stepI_ret hI hkb (by omega) hA hK hv hz
    rw [x24_succ]
    revert hS
    cases S24 kb ub s na k z m x v with
    | inl b => intro hS; exact hS
    | inr st =>
      obtain ⟨s', na', k', z', m', x', v'⟩ := st
      rintro ⟨t, σ', hs', hR', hE, hlen⟩
      simp only at hs' hlen
      have := ih s' na' k' z' m' x' v' σ' hR' (by omega)
      rw [hE] at this
      simp only [G24, Sum.elim_inr]
      subst hs'
      exact this.pre

/-- **`x25` computes `Expr.instantiateLevelParams`.** The buffer is the arena, new nodes, and a trailer
`[23, y, nb]`; unless `y = U`, node `y` encodes `e.instantiateLevelParams ks us`, `nb` is the node count, and the
old arena is a prefix. Hypotheses: the ids `kb` intern `ks` (`Inj`), the nodes `ub` encode `us`, same lengths. -/
theorem x25_ok (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) {s : Buf} {na x : UInt64} {e : Expr}
    (hA : AI s na) (hK : KU nms s kb ub ks us) (hx : ExIn nms lits s x.toNat e) :
    FinI nms lits s (x25 kb ub s na x) (.e (e.instantiateLevelParams ks us)) := by
  have := x24_run (lits := lits) hI hkb 4294967296 s na bnew 0 0 x 0 (.eval (.e e) [])
    ⟨hA, hK, rfl, hx, .nil⟩ (by simp [bnew])
  simpa [x25, AnsI, KI, ilpV] using this

end RunI

end Depfree
