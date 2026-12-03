import Depfree.ILPInternPf

/-! DEPFREE M3a step 4 proofs, part B: `x37` computes `Expr.instantiateLevelParams` on an interned arena and keeps
`AJ`. The semantic machine is ExprILPPf2's (`SemI`, frames `FrI`, `FrIAt`, `StkI`); the `.ret` relation gains
mode 2 (frame 9 on top, the `substPW` answer in hand) and mode 3 (the helper built; frame 9 or `let3` on top). -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev St36 := Ar4 × Buf × UInt64 × UInt64 × UInt64

def C36 (a : Ar4) (k : Buf) (z m x : UInt64) : Ar4 ⊕ St36 := .inr (a, k, z, m, x)

/-- one iteration of `x36` after the `U` check (verbatim) -/
def T36 (kb ub : Buf) (cp : UInt64) (s ht : Buf) (na v : UInt64) (k : Buf) (z m x : UInt64) : Ar4 ⊕ St36 :=
    if m == 0 then
      (let t := bget s (3 * x);
      if t == 4 then
        (let j := y3 4294967296 kb (bget s (3 * x + 1)) 0;
        if j == 18446744073709551615 then .inl (s, ht, na, U)
        else if j < bsize kb then C36 (s, ht, na, bget ub j) k z 1 x
        else C36 (s, ht, na, x) k z 1 x)
      else if t == 1 then C36 (s, ht, na, v) (f24 k 0 1 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 7 then C36 (s, ht, na, v) (f24 k 0 7 0 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 18 then
        C36 (s, ht, na, v) (f24 k 0 18 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 6 then
        C36 (s, ht, na, v) (f24 k 1 6 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2))
      else if t == 8 then
        C36 (s, ht, na, v) (f24 k 1 8 (bget s (3 * x + 1)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 2))
      else if t == 2 then
        C36 (s, ht, na, v) (f24 k 2 2 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 3 then
        C36 (s, ht, na, v) (f24 k 2 3 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 10 then
        C36 (s, ht, na, v) (f24 k 2 10 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 11 then
        C36 (s, ht, na, v) (f24 k 2 11 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 12 then
        C36 (s, ht, na, v) (f24 k 4 12 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 13 then
        C36 (s, ht, na, v) (f24 k 4 13 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else if t == 14 then
        C36 (s, ht, na, v) (f24 k 6 14 (bget s (3 * x + 2)) 0 z) (bsize k + 1) 0 (bget s (3 * x + 1))
      else C36 (s, ht, na, x) k z 1 x)
    else if m == 1 then
      (if z == 0 then .inl (s, ht, na, v)
      else
        (let h := bget k (z - 1);
        let t := bget k z;
        let a := bget k (z + 1);
        let r := bget k (z + 3);
        if h == 0 then C36 (m32 s ht na cp t v a) k r 1 x
        else if h == 1 then C36 (m32 s ht na cp t a v) k r 1 x
        else if h == 2 then C36 (s, ht, na, v) (f24 k 3 t v 0 r) (bsize k + 1) 0 a
        else if h == 3 then C36 (m32 s ht na cp t a v) k r 1 x
        else if h == 4 then C36 (s, ht, na, v) (f24 k 5 t v a r) (bsize k + 1) 0 (bget s (3 * a + 1))
        else if h == 5 then
          C36 (q35 kb ub (s, ht, na, v) cp (bget s (3 * bget k (z + 2) + 2))) (f24 k 9 t a v r)
            (bsize k + 1) 2 x
        else if h == 6 then C36 (s, ht, na, v) (f24 k 7 v a 0 r) (bsize k + 1) 0 (bget s (3 * a + 1))
        else if h == 7 then
          C36 (s, ht, na, v) (f24 k 8 t v (bget s (3 * a + 2)) r) (bsize k + 1) 0 (bget s (3 * a + 2))
        else if h == 8 then C36 (m32 s ht na cp 16 a v) k z 3 x
        else .inl (s, ht, na, U)))
    else if m == 2 then C36 (m32 s ht na cp 15 (bget k (z + 2)) v) k z 3 x
    else
      (let h := bget k (z - 1);
      if h == 9 then C36 (m32 s ht na cp (bget k z) (bget k (z + 1)) v) k (bget k (z + 3)) 1 x
      else if h == 8 then C36 (m32 s ht na cp 14 (bget k z) v) k (bget k (z + 3)) 1 x
      else .inl (s, ht, na, U))

def S36 (kb ub : Buf) (cp : UInt64) (s ht : Buf) (na v : UInt64) (k : Buf) (z m x : UInt64) : Ar4 ⊕ St36 :=
  if v == 18446744073709551615 then .inl (s, ht, na, U) else T36 kb ub cp s ht na v k z m x

def G36 (n : Nat) (kb ub : Buf) (cp : UInt64) : Ar4 ⊕ St36 → Ar4 :=
  Sum.elim id (fun t => x36 n kb ub t.1 cp t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)

theorem x36_succ (n : Nat) (kb ub s ht : Buf) (na v cp : UInt64) (k : Buf) (z m x : UInt64) :
    x36 (n + 1) kb ub (s, ht, na, v) cp k z m x = G36 n kb ub cp (S36 kb ub cp s ht na v k z m x) := by
  simp only [x36, S36, T36, C36]
  simp only [apply_ite (G36 n kb ub cp)]
  simp only [G36, Sum.elim_inl, Sum.elim_inr, id, U]

theorem x36_U (n : Nat) (kb ub s ht : Buf) (na cp : UInt64) (k : Buf) (z m x : UInt64) :
    (x36 n kb ub (s, ht, na, U) cp k z m x).2.2.2 = U := by
  cases n <;> simp [x36, U]

/-! ## Decoding interned level / list / leaf nodes (children below the node by `Ord`) -/

section NbJ
variable {nms : List Name} {lits : List Literal}

theorem nbIL_succ {s : Buf} {N y a : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 1) (h1 : w s (3 * y + 1) = a) {l : Level} (ha : LvIn nms s a l) : LvIn nms s y (.succ l) := by
  have o1 := (hO y hy).1 (by rw [h0]; unfold Pp1; omega)
  subst h1; exact ⟨.succ h0 o1 ha.1, by omega⟩

theorem nbI_sort {s : Buf} {N y a : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 7) (h1 : w s (3 * y + 1) = a) {l : Level} (ha : LvIn nms s a l) :
    ExIn nms lits s y (.sort l) := by
  have o1 := (hO y hy).1 (by rw [h0]; unfold Pp1; omega)
  subst h1; exact ⟨.sort h0 o1 ha.1, by omega⟩

theorem nbI_fvar {s : Buf} {N y b : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 6) (h2 : w s (3 * y + 2) = b) {ty : Expr} (hb : ExIn nms lits s b ty) :
    ExIn nms lits s y (.fvar (w s (3 * y + 1)) ty) := by
  have o2 := (hO y hy).2 (by rw [h0]; unfold Pp2; omega)
  subst h2; exact ⟨.fvar h0 o2 hb.1, by omega⟩

theorem nbI_const {s : Buf} {N y b : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N)
    (h0 : w s (3 * y) = 8) {n : Name} (h1 : nms[w s (3 * y + 1)]? = some n) (h2 : w s (3 * y + 2) = b)
    {xs : List Level} (hb : LsIn nms s b xs) : ExIn nms lits s y (.const n xs) := by
  have o2 := (hO y hy).2 (by rw [h0]; unfold Pp2; omega)
  subst h2; exact ⟨.const h0 h1 o2 hb.1, by omega⟩

theorem nbI_binV {s : Buf} {N y a v : Nat} (hO : Ord s N) (hl : s.length = 3 * N) (hy : y < N) {T : Nat}
    (hT : T = 2 ∨ T = 3 ∨ T = 10 ∨ T = 11) (h0 : w s (3 * y) = T) (h1 : w s (3 * y + 1) = a)
    (h2 : w s (3 * y + 2) = v) {A R : Vx} (ha : VAt nms lits s a A) (hA : srt A = fstS T)
    (hv : VAt nms lits s v R) (hR : srt R = sndS T) :
    VAt nms lits s y (binV T A R) ∧ srt (binV T A R) = binS T := by
  have o1 := (hO y hy).1 (by rw [h0]; unfold Pp1; omega)
  have o2 := (hO y hy).2 (by rw [h0]; unfold Pp2; omega)
  subst h1 h2
  rcases hT with rfl | rfl | rfl | rfl <;> cases A <;> cases R <;>
    simp (config := {decide := true}) [srt, fstS, sndS] at hA hR <;> simp only [binV, VAt, srt, binS]
  · exact ⟨⟨.max h0 o1 o2 ha.1 hv.1, by omega⟩, rfl⟩
  · exact ⟨⟨.imax h0 o1 o2 ha.1 hv.1, by omega⟩, rfl⟩
  · exact ⟨⟨.cons h0 o1 ha.1 o2 hv.1, by omega⟩, rfl⟩
  · exact ⟨⟨.app h0 o1 o2 ha.1 hv.1, by omega⟩, rfl⟩

theorem VAt.lt {s : Buf} {N k : Nat} {x : Vx} (hl : s.length = 3 * N) (h : VAt nms lits s k x) : k < N := by
  have := h.bd; omega

end NbJ

/-! ## Encoding of the `x36` state -/

/-- frame 9 `[9, tag, ty, body, parent]` at word `z - 1`: a binder whose helper is being built -/
def H9 (nms : List Name) (lits : List Literal) (s k : Buf) (z : Nat) (l : Bool) (ty b : Expr) (z' : Nat) : Prop :=
  1 ≤ z ∧ z + 4 ≤ k.length ∧ k.getD (z - 1) 0 = 9 ∧ k.getD z 0 = (if l then 12 else 13) ∧
    ExIn nms lits s (k.getD (z + 1) 0).toNat ty ∧ ExIn nms lits s (k.getD (z + 2) 0).toNat b ∧ w k (z + 3) = z' ∧
    z' < z

theorem H9.monoS {nms : List Name} {lits : List Literal} {s k : Buf} (t : Buf) {z : Nat} {l : Bool} {ty b : Expr}
    {z' : Nat} (h : H9 nms lits s k z l ty b z') : H9 nms lits (s ++ t) k z l ty b z' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1.mono t, h.2.2.2.2.2.1.mono t, h.2.2.2.2.2.2⟩

theorem BQ.mono' {nms : List Name} {lits : List Literal} {s : Buf} (t : Buf) {q : Nat} {b : Expr} {pw : PropWhen}
    (h : BQ nms lits s q b pw) : BQ nms lits (s ++ t) q b pw := h.mono t

section EJ
variable (nms : List Name) (lits : List Literal) (kb ub : Buf) (ks : List Name) (us : List Level) (cp : UInt64)
  (NN : Nat)

def RJ : St36 → SemI → Prop
  | ((s, ht, na, _), k, z, m, x), .eval val st => AJ cp NN s ht na ∧ KU nms s kb ub ks us ∧ m = 0 ∧
      VAt nms lits s x.toNat val ∧ StkI nms lits s k z.toNat st (srt val)
  | ((s, ht, na, v), k, z, m, _), .ret r st => AJ cp NN s ht na ∧ KU nms s kb ub ks us ∧
      ((m = 1 ∧ VAt nms lits s v.toNat r ∧ StkI nms lits s k z.toNat st (srt r)) ∨
       (∃ l ty b P z', r = .e (mkB l ty b ⟨P⟩) ∧ H9 nms lits s k z.toNat l ty b z' ∧ StkI nms lits s k z' st 0 ∧
          ((m = 2 ∧ PwIn nms s v.toNat P) ∨ (m = 3 ∧ BQ nms lits s v.toNat b P))) ∨
       (∃ ty val b, m = 3 ∧ r = .e (.letE ty val b) ∧ StkI nms lits s k z.toNat (.let3 ty val :: st) 0 ∧
          LQ nms lits s v.toNat val b))

def StepJ (s k : Buf) (σ : SemI) : Ar4 ⊕ St36 → Prop
  | .inl (s', ht', na', y) => y ≠ U → ∃ t, s' = s ++ t ∧ AJ cp NN s' ht' na' ∧
      VAt nms lits s' y.toNat (AnsI ks us σ)
  | .inr st => st.1.2.2.2 = U ∨ ∃ t σ', st.1.1 = s ++ t ∧ RJ nms lits kb ub ks us cp NN st σ' ∧
      AnsI ks us σ' = AnsI ks us σ ∧ st.2.1.length ≤ k.length + 5

end EJ

section TJ
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level} {cp : UInt64}
  {NN : Nat}
variable {s ht k : Buf} {na v z : UInt64} {σ : SemI}

theorem TJ_U {s' ht' : Buf} {na' : UInt64} : StepJ nms lits kb ub ks us cp NN s k σ (.inl (s', ht', na', U)) :=
  fun h => absurd rfl h

theorem TJ_ret0 {x y : UInt64} {r : Vx} {st : List FrI}
    (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us) (hy : VAt nms lits s y.toNat r)
    (hz : StkI nms lits s k z.toNat st (srt r)) (hans : KI ks us st r = AnsI ks us σ) :
    StepJ nms lits kb ub ks us cp NN s k σ (C36 (s, ht, na, y) k z 1 x) :=
  .inr ⟨[], .ret r st, by simp, ⟨hA, hK, .inl ⟨rfl, hy, hz⟩⟩, hans, by simp⟩

theorem TJ_push {z' x y h T A B : UInt64} {val : Vx} {fr : FrI} {st : List FrI}
    (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us) (hk : k.length + 5 < 2 ^ 64) (hx : VAt nms lits s x.toNat val)
    (he : srt val = expS fr) (hz : StkI nms lits s k z'.toNat st (outS fr)) (hf : FrIAt nms lits s h T A B fr)
    (hans : KI ks us (fr :: st) (ilpV ks us val) = AnsI ks us σ) :
    StepJ nms lits kb ub ks us cp NN s k σ (C36 (s, ht, na, y) (f24 k h T A B z') (bsize k + 1) 0 x) :=
  .inr ⟨[], .eval val (fr :: st), by simp, ⟨hA, hK, rfl, hx, he ▸ hz.push hk hf⟩, hans, by simp [f24_eq]⟩

/-- one interning build, then any state the new node allows -/
theorem TJ_mk {T A B : UInt64} {k' : Buf} {z' m' x' : UInt64} {σ' : SemI}
    (hA : AJ cp NN s ht na) (ht0 : T ≠ 18446744073709551615)
    (hF : Fit T.toNat A.toNat B.toNat na.toNat) (hP : PadT T.toNat A.toNat B.toNat) (hS : SrtT s T.toNat A.toNat B.toNat)
    (hR : ∀ (L : Buf) (ht' : Buf) (na' y : UInt64), AJ cp NN (s ++ L) ht' na' → y.toNat < na'.toNat →
      w (s ++ L) (3 * y.toNat) = T.toNat → w (s ++ L) (3 * y.toNat + 1) = A.toNat →
      w (s ++ L) (3 * y.toNat + 2) = B.toNat → RJ nms lits kb ub ks us cp NN ((s ++ L, ht', na', y), k', z', m', x') σ')
    (hans : AnsI ks us σ' = AnsI ks us σ) (hk : k'.length ≤ k.length + 5) :
    StepJ nms lits kb ub ks us cp NN s k σ (C36 (m32 s ht na cp T A B) k' z' m' x') := by
  generalize hr : m32 s ht na cp T A B = R
  by_cases hv : R.2.2.2 = U
  · exact .inl hv
  obtain ⟨hA', ⟨L, hL⟩, hlt, w0, w1, w2⟩ := mk_ok hA ht0 hF hP hS hr hv
  obtain ⟨s', ht', na', y⟩ := R
  simp only at hA' hL hlt w0 w1 w2 hv
  subst hL
  exact .inr ⟨L, σ', rfl, hR L ht' na' y hA' hlt w0 w1 w2, hans, hk⟩

end TJ

section EvJ
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level} {cp : UInt64}
  {NN : Nat}

set_option maxHeartbeats 4000000 in
theorem stepJ_eval {s ht k : Buf} {na v z x : UInt64} {val : Vx} {st : List FrI} (hI : Inj nms)
    (hkb : kb.length + 1 < 2 ^ 64) (hk : k.length + 5 < 2 ^ 64) (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us)
    (hx : VAt nms lits s x.toNat val) (hz : StkI nms lits s k z.toNat st (srt val)) :
    StepJ nms lits kb ub ks us cp NN s k (.eval val st) (T36 kb ub cp s ht na v k z 0 x) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  simp (config := {decide := true}) only [T36, ↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  have hid : ∀ (val' : Vx), val' = val → ilpV ks us val = val → StepJ nms lits kb ub ks us cp NN s k (.eval val st)
      (C36 (s, ht, na, x) k z 1 x) := fun _ _ he => TJ_ret0 hA hK hx hz (by simp [AnsI, he])
  cases val with
  | l lv =>
    have tg := rd_tag hx hs
    cases lv with
    | zero =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      exact hid _ rfl (by simp [ilpV, Level.subst])
    | succ a =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      exact TJ_push (val := .l a) (fr := .succF) hA hK hk (rd_succ hx hs) rfl hz ⟨rfl, rfl, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Level.subst])
    | max a b =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have rd := rd_max hx hs
      exact TJ_push (val := .l a) (fr := .bin1 2 (.l b)) hA hK hk rd.1 rfl hz ⟨rfl, rfl, by decide, rd.2, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Level.subst, binV])
    | imax a b =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have rd := rd_imax hx hs
      exact TJ_push (val := .l a) (fr := .bin1 3 (.l b)) hA hK hk rd.1 rfl hz ⟨rfl, rfl, by decide, rd.2, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Level.subst, binV])
    | param n =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have hid' := rdL_param hx hs
      rcases look hK hI hkb hid' 4294967296 with hU | ⟨hlt, hlu, hgo⟩ | ⟨heq, hgo⟩
      · simp only [hU, U, beq_self_eq_true, ↓reduceIte]; exact TJ_U
      · generalize y3 4294967296 kb (bget s (3 * x + 1)) 0 = j at hlt hlu hgo ⊢
        simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
        have hb : j.toNat < (bsize kb).toNat := by simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
        simp only [hb, ↓reduceIte]
        exact TJ_ret0 (r := .l us[j.toNat]) hA hK (by simpa [bget, VAt] using hK.2.2.2 _ hlu) hz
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
      exact TJ_push (val := .l l) (fr := .bin1 10 (.ls r)) hA hK hk hl rfl hz ⟨rfl, rfl, by decide, hr, rfl⟩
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
      exact TJ_push (val := .l u) (fr := .sortF) hA hK hk (rdX_sort hx hs) rfl hz ⟨rfl, rfl, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | proj sn i e =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_proj hx hs
      exact TJ_push (val := .e e) (fr := .projF sn i) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | fvar i ty =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      exact TJ_push (val := .e ty) (fr := .fvarF i) hA hK hk (rdX_fvarT hx hs) rfl hz ⟨rfl, rfl, rdX_fvar hx hs⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | const n xs =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_const hx hs
      exact TJ_push (val := .ls xs) (fr := .constF n) hA hK hk rd.2 rfl hz ⟨rfl, rfl, rd.1⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])
    | app f a =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_app hx hs
      exact TJ_push (val := .e f) (fr := .bin1 11 (.e a)) hA hK hk rd.1 rfl hz ⟨rfl, rfl, by decide, rd.2, rfl⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams, binV])
    | lam ty b m =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_binQ (l := true) hx hs
      exact TJ_push (val := .e ty) (fr := .bnd1 true b m) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams, mkB])
    | forallE ty b m =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_binQ (l := false) hx hs
      exact TJ_push (val := .e ty) (fr := .bnd1 false b m) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams, mkB])
    | letE ty v' b =>
      simp (config := {decide := true}) only [tg, tagX, ↓reduceIte]
      have rd := rdX_letQ hx hs
      exact TJ_push (val := .e ty) (fr := .let1 v' b) hA hK hk rd.1 rfl hz ⟨rfl, rfl, rd.2⟩
        (by simp [KI, AnsI, apF, ilpV, Expr.instantiateLevelParams])

end EvJ

section RetJ
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level} {cp : UInt64}
  {NN : Nat}

theorem fitV {s : Buf} {N : Nat} (hl : s.length = 3 * N) {u : UInt64} {x : Vx} (h : VAt nms lits s u.toNat x) :
    u.toNat < N := VAt.lt hl h

set_option maxHeartbeats 4000000 in
theorem stepJ_ret {s ht k : Buf} {na v z x : UInt64} {r : Vx} {st : List FrI} (hI : Inj nms)
    (hkb : kb.length + 1 < 2 ^ 64) (hN : nms.length < 2 ^ 64) (hk : k.length + 5 < 2 ^ 64) (hA : AJ cp NN s ht na)
    (hK : KU nms s kb ub ks us) (hv : VAt nms lits s v.toNat r) (hz : StkI nms lits s k z.toNat st (srt r)) :
    StepJ nms lits kb ub ks us cp NN s k (.ret r st) (T36 kb ub cp s ht na v k z 1 x) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have hl := hA.len.1
  simp (config := {decide := true}) only [T36, ↓reduceIte]
  have hz00 := hz
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    simp (config := {decide := true}) only [↓reduceIte]
    exact fun _ => ⟨[], by simp, hA, by simpa [AnsI, KI] using hv⟩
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
    cases fr with
    | succF =>
      obtain ⟨rfl, rfl, rfl⟩ := hf
      cases r with
      | l rl =>
        simp (config := {decide := true}) only [↓reduceIte]
        refine TJ_mk (σ' := .ret (.l rl.succ) st') hA (by decide) ⟨fun _ => fitV hl hv, fun h => by simp [Pp2] at h⟩
          (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA' hy w0 w1 w2 => ⟨hA', hK.mono L, .inl ⟨rfl,
            nbIL_succ hA'.od hA'.len.1 hy (by simpa using w0) w1 (hv.mono L), hst'.monoS L⟩⟩)
          (by simp [KI, AnsI, apF]) (by simp)
      | e _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | sortF =>
      obtain ⟨rfl, rfl, rfl⟩ := hf
      cases r with
      | l rl =>
        simp (config := {decide := true}) only [↓reduceIte]
        refine TJ_mk (σ' := .ret (.e (.sort rl)) st') hA (by decide) ⟨fun _ => fitV hl hv, fun h => by simp [Pp2] at h⟩
          (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA' hy w0 w1 w2 => ⟨hA', hK.mono L, .inl ⟨rfl,
            nbI_sort hA'.od hA'.len.1 hy (by simpa using w0) w1 (hv.mono L), hst'.monoS L⟩⟩)
          (by simp [KI, AnsI, apF]) (by simp)
      | e _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | projF sn i =>
      obtain ⟨rfl, rfl, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hql : A.toNat < na.toNat := by have := hq.1; omega
        refine TJ_mk (σ' := .ret (.e (.proj sn i re)) st') hA (by decide) ⟨fun _ => fitV hl hv, fun _ => hql⟩
          (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA' hy w0 w1 w2 => ⟨hA', hK.mono L, .inl ⟨rfl,
            nbI_proj hA'.od hA'.len.1 hy (by simpa using w0) w1 w2 (hv.mono L) (hq.mono L), hst'.monoS L⟩⟩)
          (by simp [KI, AnsI, apF]) (by simp)
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | fvarF idx =>
      obtain ⟨rfl, rfl, hA'⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        refine TJ_mk (σ' := .ret (.e (.fvar idx re)) st') hA (by decide) ⟨fun h => by simp [Pp1] at h,
          fun _ => fitV hl hv⟩ (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA2 hy w0 w1 w2 => ⟨hA2,
            hK.mono L, .inl ⟨rfl, ?_, hst'.monoS L⟩⟩)
          (by simp [KI, AnsI, apF]) (by simp)
        rw [← hA', ← w1]; exact nbI_fvar hA2.od hA2.len.1 hy (by simpa using w0) w2 (hv.mono L)
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | constF n =>
      obtain ⟨rfl, rfl, hA'⟩ := hf
      cases r with
      | ls re =>
        simp (config := {decide := true}) only [↓reduceIte]
        refine TJ_mk (σ' := .ret (.e (.const n re)) st') hA (by decide) ⟨fun h => by simp [Pp1] at h,
          fun _ => fitV hl hv⟩ (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA2 hy w0 w1 w2 => ⟨hA2,
            hK.mono L, .inl ⟨rfl, nbI_const hA2.od hA2.len.1 hy (by simpa using w0) (by rw [w1]; exact hA') w2
              (hv.mono L), hst'.monoS L⟩⟩)
          (by simp [KI, AnsI, apF]) (by simp)
      | l _ => simp [srt, expS] at he
      | e _ => simp [srt, expS] at he
    | bin1 T' b =>
      obtain ⟨rfl, hT, hT', hb, hbs⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      exact TJ_push (val := b) (fr := .bin2 T' r) hA hK hk hb (by simpa [expS] using hbs) (by simpa [outS] using hst')
        ⟨rfl, hT, hT', hv, by simpa [expS] using he.symm⟩ (by simp [KI, AnsI, apF])
    | bin2 T' a =>
      obtain ⟨rfl, hT, hT', ha, has⟩ := hf
      simp (config := {decide := true}) only [↓reduceIte]
      have hTT : T ≠ 18446744073709551615 := by
        intro e; subst e; simp at hT; omega
      refine TJ_mk (σ' := .ret (binV T' a r) st') hA hTT ⟨fun _ => fitV hl ha, fun _ => fitV hl hv⟩
        (by rw [hT]; unfold PadT; omega) (by rw [hT]; unfold SrtT; omega) (fun L ht' na' y hA2 hy w0 w1 w2 => ?_)
        (by simp [KI, AnsI, apF]) (by simp)
      have hb := nbI_binV hA2.od hA2.len.1 hy hT' (by rw [w0, hT]) w1 w2 (ha.mono L) has (hv.mono L)
        (by simpa [expS] using he.symm)
      exact ⟨hA2, hK.mono L, .inl ⟨rfl, hb.1, by rw [hb.2]; simpa [outS] using hst'.monoS L⟩⟩
    | bnd1 l b m =>
      obtain ⟨rfl, rfl, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hb1 : ExIn nms lits s (bget s (3 * A + 1)).toNat b := by rw [(rdQ hq.1 hs).1]; exact hq.2.2.1
        exact TJ_push (val := .e b) (fr := .bnd2 l re m) hA hK hk hb1 rfl (by simpa [outS] using hst')
          ⟨rfl, rfl, hv, b, hq⟩ (by cases l <;> simp [KI, AnsI, apF, ilpV, mkB])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | let1 v' b =>
      obtain ⟨rfl, rfl, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hv1 : ExIn nms lits s (bget s (3 * A + 1)).toNat v' := by rw [(rdQ hq.1 hs).1]; exact hq.2.2.1
        exact TJ_push (val := .e v') (fr := .let2 re b) hA hK hk hv1 rfl (by simpa [outS] using hst')
          ⟨rfl, hv, v', hq⟩ (by simp [KI, AnsI, apF, ilpV])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | let2 ty b =>
      obtain ⟨rfl, hty, v', hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hb1 : ExIn nms lits s (bget s (3 * A + 2)).toNat b := by rw [(rdQ hq.1 hs).2]; exact hq.2.2.2
        exact TJ_push (val := .e b) (fr := .let3 ty re) hA hK hk hb1 rfl (by simpa [outS] using hst')
          ⟨rfl, hty, hv⟩ (by simp [KI, AnsI, apF, ilpV])
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | let3 ty v' =>
      obtain ⟨rfl, hty, hv'⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        refine TJ_mk (σ' := .ret (.e (.letE ty v' re)) st') hA (by decide) ⟨fun _ => fitV (x := .e v') hl hv',
          fun _ => fitV hl hv⟩ (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA2 hy w0 w1 w2 => ⟨hA2,
            hK.mono L, .inr (.inr ⟨ty, v', re, rfl, rfl, ?_, by have := hA2.len.1; omega, by simpa using w0, by rw [w1]; exact hv'.mono L,
              by rw [w2]; exact hv.mono L⟩)⟩) (by simp [KI, AnsI, apF]) (by simp)
        have := hz00.monoS L
        simpa [srt] using this
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he
    | bnd2 l ty m =>
      obtain ⟨rfl, rfl, hty, b, hq⟩ := hf
      cases r with
      | e re =>
        simp (config := {decide := true}) only [↓reduceIte]
        have hpw : PwIn nms s (bget s (3 * B + 2)).toNat m.pw := by rw [(rdQ hq.1 hs).2]; exact hq.2.2.2
        generalize hQ : q35 kb ub (s, ht, na, v) cp (bget s (3 * B + 2)) = Q
        by_cases hQU : Q.2.2.2 = U
        · exact .inl hQU
        obtain ⟨⟨L, hL⟩, hA2, hP⟩ := q35_ok hI hkb hN hA hK hpw hQ hQU
        obtain ⟨s2, ht2, na2, p⟩ := Q
        simp only at hL hA2 hP hQU
        subst hL
        have e1 : (bsize k + 1).toNat = k.length + 1 := by
          simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
        have hR := hst'.le
        have g : ∀ i, (k ++ [9, if l = true then 12 else 13, A, v, R]).getD (k.length + i) 0 =
            [9, if l = true then 12 else 13, A, v, R].getD i 0 := by
          intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
        have q0 : (k ++ [9, if l = true then 12 else 13, A, v, R]).getD (k.length + 1 - 1) 0 = 9 := by
          simpa using g 0
        have q1 : (k ++ [9, if l = true then 12 else 13, A, v, R]).getD (k.length + 1) 0 =
            (if l = true then 12 else 13) := by simpa using g 1
        have q2 : (k ++ [9, if l = true then 12 else 13, A, v, R]).getD (k.length + 1 + 1) 0 = A := by
          rw [show k.length + 1 + 1 = k.length + 2 by omega]; simpa using g 2
        have q3 : (k ++ [9, if l = true then 12 else 13, A, v, R]).getD (k.length + 1 + 2) 0 = v := by
          rw [show k.length + 1 + 2 = k.length + 3 by omega]; simpa using g 3
        have q4 : (k ++ [9, if l = true then 12 else 13, A, v, R]).getD (k.length + 1 + 3) 0 = R := by
          rw [show k.length + 1 + 3 = k.length + 4 by omega]; simpa using g 4
        have h9 : H9 nms lits (s ++ L) (f24 k 9 (if l = true then 12 else 13) A v R) (bsize k + 1).toNat l ty re
            R.toNat := by
          rw [e1, f24_eq]
          refine ⟨by omega, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, q0, q1, by rw [q2]; exact hty.mono L, by rw [q3]; exact hv.mono L,
            by simp only [w]; rw [q4], by omega⟩
        have hst2 : StkI nms lits (s ++ L) (f24 k 9 (if l = true then 12 else 13) A v R) R.toNat st' 0 := by
          rw [f24_eq]; exact StkI.monoK _ (by simpa [outS] using hst'.monoS L)
        exact .inr ⟨L, .ret (.e (mkB l ty re ⟨Level.substPW ks us m.pw⟩)) st', rfl, ⟨hA2, hK.mono L, .inr (.inl
          ⟨l, ty, re, _, R.toNat, rfl, h9, hst2, .inl ⟨rfl, hP⟩⟩)⟩, by simp [KI, AnsI, apF], by simp [f24_eq]⟩
      | l _ => simp [srt, expS] at he
      | ls _ => simp [srt, expS] at he

end RetJ

section ModeJ
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level} {cp : UInt64}
  {NN : Nat}

theorem rdk {k : Buf} {z : UInt64} (i : Nat) (hi : i ≤ 3) (h : z.toNat + 4 ≤ k.length) (hk : k.length < 2 ^ 64) :
    bget k (z + UInt64.ofNat i) = k.getD (z.toNat + i) 0 := bget_zi i (by omega) (by omega)

/-- mode 2: build the binder's helper `[15, body, pw]` -/
theorem stepJ_m2 {s ht k : Buf} {na v z x : UInt64} {l : Bool} {ty b : Expr} {P : PropWhen} {z' : Nat}
    {st : List FrI} (hk : k.length + 5 < 2 ^ 64) (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us)
    (h9 : H9 nms lits s k z.toNat l ty b z') (hst : StkI nms lits s k z' st 0) (hP : PwIn nms s v.toNat P) :
    StepJ nms lits kb ub ks us cp NN s k (.ret (.e (mkB l ty b ⟨P⟩)) st) (T36 kb ub cp s ht na v k z 2 x) := by
  have hl := hA.len.1
  obtain ⟨h1, h4, h0, hT, hty, hb, hp, hlt⟩ := h9
  have r2 := rdk (k := k) (z := z) 2 (by omega) h4 (by omega)
  simp only [UInt64.reduceOfNat] at r2
  simp (config := {decide := true}) only [T36, ↓reduceIte, r2]
  have hbl : (k.getD (z.toNat + 2) 0).toNat < na.toNat := by have := hb.2; omega
  have hpl : v.toNat < na.toNat := by have := hP.2; omega
  refine TJ_mk (σ' := .ret (.e (mkB l ty b ⟨P⟩)) st) hA (by decide) ⟨fun _ => hbl, fun _ => hpl⟩ (by simp [PadT])
    (by simp [SrtT]) (fun L ht' na' y hA2 hy w0 w1 w2 => ⟨hA2, hK.mono L, .inr (.inl ⟨l, ty, b, P, z', rfl,
      ⟨h1, h4, h0, hT, hty.mono L, hb.mono L, hp, hlt⟩, hst.monoS L, .inr ⟨rfl, by have := hA2.len.1; omega,
        by simpa using w0, by rw [w1]; exact hb.mono L, by rw [w2]; exact hP.mono L⟩⟩)⟩) rfl (by simp)

/-- mode 3, binder: build `[tag, ty, helper]` and pop frame 9 -/
theorem stepJ_m3b {s ht k : Buf} {na v z x : UInt64} {l : Bool} {ty b : Expr} {P : PropWhen} {z' : Nat}
    {st : List FrI} (hk : k.length + 5 < 2 ^ 64) (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us)
    (h9 : H9 nms lits s k z.toNat l ty b z') (hst : StkI nms lits s k z' st 0) (hq : BQ nms lits s v.toNat b P) :
    StepJ nms lits kb ub ks us cp NN s k (.ret (.e (mkB l ty b ⟨P⟩)) st) (T36 kb ub cp s ht na v k z 3 x) := by
  have hl := hA.len.1
  obtain ⟨h1, h4, h0, hT, hty, hb, hp, hlt⟩ := h9
  have r0 : bget k z = k.getD z.toNat 0 := by simpa using rdk (k := k) (z := z) 0 (by omega) h4 (by omega)
  have r1 := rdk (k := k) (z := z) 1 (by omega) h4 (by omega)
  have r3 := rdk (k := k) (z := z) 3 (by omega) h4 (by omega)
  simp only [UInt64.reduceOfNat] at r1 r3
  have rm : bget k (z - 1) = k.getD (z.toNat - 1) 0 := bget_zm1 (by omega)
  simp (config := {decide := true}) only [T36, ↓reduceIte, rm, h0, r0, r1, r3, hT]
  have htl : (k.getD (z.toNat + 1) 0).toNat < na.toNat := by have := hty.2; omega
  have hql : v.toNat < na.toNat := by have := hq.1; omega
  have hst' : StkI nms lits s k (k.getD (z.toNat + 3) 0).toNat st 0 := by
    have : (k.getD (z.toNat + 3) 0).toNat = z' := hp
    rw [this]; exact hst
  refine TJ_mk (σ' := .ret (.e (mkB l ty b ⟨P⟩)) st) hA (by cases l <;> decide) ⟨fun _ => htl, fun _ => hql⟩
    (by cases l <;> simp [PadT]) (by cases l <;> simp [SrtT]) (fun L ht' na' y hA2 hy w0 w1 w2 => ⟨hA2, hK.mono L,
      .inl ⟨rfl, ?_, hst'.monoS L⟩⟩) rfl (by simp)
  obtain ⟨q0, q1, q2, q3⟩ := hq
  exact nbI_bin hA2.od hA2.len.1 hy l (by cases l <;> simpa using w0) w1 w2
    (by rw [w_append (by omega)]; exact q1) (w_append (by omega)) (w_append (by omega)) (hty.mono L) (q2.mono L)
    (q3.mono L)

/-- mode 3, `let`: build `[14, ty, helper]` and pop the `let3` frame -/
theorem stepJ_m3l {s ht k : Buf} {na v z x : UInt64} {ty val b : Expr} {st : List FrI}
    (hk : k.length + 5 < 2 ^ 64) (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us)
    (hz : StkI nms lits s k z.toNat (.let3 ty val :: st) 0) (hq : LQ nms lits s v.toNat val b) :
    StepJ nms lits kb ub ks us cp NN s k (.ret (.e (.letE ty val b)) st) (T36 kb ub cp s ht na v k z 3 x) := by
  have hl := hA.len.1
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | @cons zn z' fr st' e h1 h4 hf he hp hlt hst =>
    obtain ⟨h8, hty, hval⟩ := hf
    have r0 : bget k z = k.getD zn 0 := by
      rw [← hzn]; simpa using rdk (k := k) (z := z) 0 (by omega) (by omega) (by omega)
    have r3 : bget k (z + 3) = k.getD (zn + 3) 0 := by
      rw [← hzn]; simpa using rdk (k := k) (z := z) 3 (by omega) (by omega) (by omega)
    have rm : bget k (z - 1) = k.getD (zn - 1) 0 := by rw [bget_zm1 (by omega), hzn]
    simp (config := {decide := true}) only [T36, ↓reduceIte, rm, h8, r0, r3]
    have htl : (k.getD zn 0).toNat < na.toNat := by have := hty.2; omega
    have hql : v.toNat < na.toNat := by have := hq.1; omega
    have hst' : StkI nms lits s k (k.getD (zn + 3) 0).toNat st 0 := by
      have : (k.getD (zn + 3) 0).toNat = z' := hp
      rw [this]; simpa [outS] using hst
    refine TJ_mk (σ' := .ret (.e (.letE ty val b)) st) hA (by decide) ⟨fun _ => htl, fun _ => hql⟩
      (by simp [PadT]) (by simp [SrtT]) (fun L ht' na' y hA2 hy w0 w1 w2 => ⟨hA2, hK.mono L,
        .inl ⟨rfl, ?_, hst'.monoS L⟩⟩) rfl (by simp)
    obtain ⟨q0, q1, q2, q3⟩ := hq
    exact nbI_let hA2.od hA2.len.1 hy (by simpa using w0) w1 w2 (by rw [w_append (by omega)]; exact q1)
      (w_append (by omega)) (w_append (by omega)) (hty.mono L) (q2.mono L) (q3.mono L)

end ModeJ

section RunJ
variable {nms : List Name} {lits : List Literal} {kb ub : Buf} {ks : List Name} {us : List Level} {cp : UInt64}
  {NN : Nat}

theorem stepJ (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) (hN : nms.length < 2 ^ 64) {s ht k : Buf}
    {na v z m x : UInt64} {σ : SemI} (hR : RJ nms lits kb ub ks us cp NN ((s, ht, na, v), k, z, m, x) σ)
    (hk : k.length + 5 < 2 ^ 64) :
    StepJ nms lits kb ub ks us cp NN s k σ (S36 kb ub cp s ht na v k z m x) := by
  unfold S36
  split
  · exact TJ_U
  · cases σ with
    | eval val st =>
      obtain ⟨hA, hK, rfl, hx, hz⟩ := hR
      exact stepJ_eval hI hkb hk hA hK hx hz
    | ret r st =>
      obtain ⟨hA, hK, ⟨rfl, hv, hz⟩ | ⟨l, ty, b, P, z', rfl, h9, hst, ⟨rfl, hP⟩ | ⟨rfl, hq⟩⟩ |
        ⟨ty, val, b, rfl, rfl, hz, hq⟩⟩ := hR
      · exact stepJ_ret hI hkb hN hk hA hK hv hz
      · exact stepJ_m2 hk hA hK h9 hst hP
      · exact stepJ_m3b hk hA hK h9 hst hq
      · exact stepJ_m3l hk hA hK hz hq

theorem x36_run (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) (hN : nms.length < 2 ^ 64) :
    ∀ (n : Nat) (s ht : Buf) (na v : UInt64) (k : Buf) (z m x : UInt64) (σ : SemI),
    RJ nms lits kb ub ks us cp NN ((s, ht, na, v), k, z, m, x) σ → k.length + 5 * n < 2 ^ 64 →
    ∀ R, x36 n kb ub (s, ht, na, v) cp k z m x = R → R.2.2.2 ≠ U →
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ VAt nms lits R.1 R.2.2.2.toNat (AnsI ks us σ) := by
  intro n
  induction n with
  | zero =>
    intro s ht na v k z m x σ _ _ R hr hU
    simp only [x36] at hr; subst hr; exact absurd rfl hU
  | succ n ih =>
    intro s ht na v k z m x σ hR hk R hr hU
    have hS := stepJ hI hkb hN hR (by omega)
    rw [x36_succ] at hr
    revert hS hr
    cases S36 kb ub cp s ht na v k z m x with
    | inl res =>
      obtain ⟨s', ht', na', y⟩ := res
      intro hr hS
      simp only [G36, Sum.elim_inl, id] at hr; subst hr
      exact hS hU
    | inr st =>
      obtain ⟨⟨s', ht', na', v'⟩, k', z', m', x'⟩ := st
      intro hr hS
      simp only [G36, Sum.elim_inr] at hr
      rcases hS with hU' | ⟨t, σ', hs', hR', hA', hlen⟩
      · subst hU'; subst hr; exact absurd (x36_U _ _ _ _ _ _ _ _ _ _ _) hU
      · simp only at hs' hlen
        obtain ⟨t2, h1, h2, h3⟩ := ih s' ht' na' v' k' z' m' x' σ' hR' (by omega) R hr hU
        refine ⟨t ++ t2, ?_, h2, ?_⟩
        · rw [h1, hs', List.append_assoc]
        · rw [← hA']; exact h3

/-- **`x37` computes `Expr.instantiateLevelParams` on an interned arena.** Started on node `x` encoding `e`, with
`kb`/`ub` encoding `ks`/`us` and the arena/table pair satisfying `AJ`: unless the answer is `U`, it is a node of the
grown arena encoding `e.instantiateLevelParams ks us`, the arena only grows, and `AJ` holds for the result. -/
theorem x37_ok (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) (hN : nms.length < 2 ^ 64) {s ht : Buf}
    {na x : UInt64} {e : Expr} {R : Ar4} (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us)
    (hx : ExIn nms lits s x.toNat e) (h : x37 kb ub s ht na cp x = R) (hy : R.2.2.2 ≠ U) :
    ∃ t, R.1 = s ++ t ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ ExIn nms lits R.1 R.2.2.2.toNat (e.instantiateLevelParams ks us) := by
  have := x36_run (lits := lits) (ks := ks) (us := us) hI hkb hN 4294967296 s ht na 0 bnew 0 0 x (.eval (.e e) [])
    ⟨hA, hK, rfl, hx, .nil⟩ (by simp [bnew]) R h hy
  simpa [AnsI, KI, ilpV, VAt] using this

end RunJ

end Depfree
