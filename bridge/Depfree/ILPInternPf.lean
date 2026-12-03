import Depfree.ILPIntern
import Depfree.ExprInternPf
import Depfree.ExprILPPf2

/-! DEPFREE M3a step 4 proofs, part A: `y35` collects the ids of `substPW`'s answer (partial refinement), up to
membership (`Eqv`), as `y23` did (ExprILPPf.lean, whose semantics `SemP`/`AnsP`/`zl`/`sl` are reused). -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev St35 := Buf × UInt64 × UInt64 × UInt64 × UInt64 × Buf

def C35 (k : Buf) (z m h l : UInt64) (ib : Buf) : Buf ⊕ St35 := .inr (k, z, m, h, l, ib)

/-- one iteration of `y35` (verbatim body) -/
def S35 (kb ub s : Buf) (k : Buf) (z m h l : UInt64) (ib : Buf) : Buf ⊕ St35 :=
    if m == 0 then
      (let t := bget s (3 * h);
      if t == 22 then .inl (bpush ib 0)
      else if t == 21 then
        (let j := y3 4294967296 kb (bget s (3 * h + 1)) 0;
        if j == 18446744073709551615 then .inl (bpush ib 2)
        else if j < bsize kb then C35 k 0 1 (bget s (3 * h + 2)) (bget ub j) ib
        else C35 k z 0 (bget s (3 * h + 2)) l (bpush ib (bget s (3 * h + 1))))
      else .inl (bpush ib 2))
    else
      (let t := bget s (3 * l);
      if t == 1 then .inl (bpush ib 1)
      else if t == 2 then
        C35 (bpush (bpush k (bget s (3 * l + 2))) z) (bsize k + 1) 1 h (bget s (3 * l + 1)) ib
      else if t == 3 then C35 k z 1 h (bget s (3 * l + 2)) ib
      else if t == 0 then
        (if z == 0 then C35 k z 0 h l ib
        else C35 k (bget k z) 1 h (bget k (z - 1)) ib)
      else if t == 4 then
        (if z == 0 then C35 k z 0 h l (bpush ib (bget s (3 * l + 1)))
        else C35 k (bget k z) 1 h (bget k (z - 1)) (bpush ib (bget s (3 * l + 1))))
      else .inl (bpush ib 2))

def G35 (n : Nat) (kb ub s : Buf) : Buf ⊕ St35 → Buf :=
  Sum.elim id (fun t => y35 n kb ub s t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2)

theorem y35_succ (n : Nat) (kb ub s k : Buf) (z m h l : UInt64) (ib : Buf) :
    y35 (n + 1) kb ub s k z m h l ib = G35 n kb ub s (S35 kb ub s k z m h l ib) := by
  simp only [y35, S35, C35]
  simp only [apply_ite (G35 n kb ub s)]
  simp only [G35, Sum.elim_inl, Sum.elim_inr, id]

/-! ## The collected ids -/

/-- the id buffer `ib` lists the ids of the names `A`, in order -/
def IbRel (nms : List Name) (ib : Buf) (A : List Name) : Prop :=
  ib.length = A.length ∧ ∀ (m : Nat) (h : m < A.length), nms[(ib.getD m 0).toNat]? = some A[m]

theorem IbRel.nil (nms : List Name) : IbRel nms [] [] := ⟨rfl, fun m h => by simp at h⟩

theorem IbRel.push {nms : List Name} {ib : Buf} {A : List Name} (h : IbRel nms ib A) {id : UInt64} {n : Name}
    (hid : nms[id.toNat]? = some n) : IbRel nms (bpush ib id) (A ++ [n]) := by
  refine ⟨by simp [bpush, h.1], fun m hm => ?_⟩
  simp only [bpush, List.length_append, List.length_cons, List.length_nil] at hm ⊢
  have hl := h.1
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), List.getElem_append_left hm,
      ← List.getD_eq_getElem?_getD]; exact h.2 m hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [h.1, hid]

theorem eqv_app (n : Name) (X : Option (List Name)) (A : List Name) :
    Eqv (oc X (some (A ++ [n]))) (oc (some [n]) (oc X (some A))) := by
  refine ⟨by cases X <;> simp [oc], fun m => ?_⟩
  cases X <;> simp [oc] <;> constructor <;> rintro (h | h | h) <;> simp [h]

theorem Eqv.trans' {a b c : Option (List Name)} (h : Eqv a b) (h' : Eqv b c) : Eqv a c :=
  ⟨h.1.trans h'.1, fun n => (h.2 n).trans (h'.2 n)⟩

section M35
variable (nms : List Name) (kb ub s : Buf) (ks : List Name) (us : List Level)

def R35 : St35 → SemP → Prop
  | (_, _, m, h, _, ib), .lst ps A => KU nms s kb ub ks us ∧ m = 0 ∧ NlIn nms s h.toNat ps ∧ IbRel nms ib A
  | (k, z, m, h, l, ib), .lev lv stk ps A => KU nms s kb ub ks us ∧ m = 1 ∧ LvIn nms s l.toNat lv ∧
      StkL nms s k z.toNat stk ∧ NlIn nms s h.toNat ps ∧ IbRel nms ib A

/-- `y35`'s answer: ids then a status word; 0 = the ids of a name list `Eqv` to `P`, 1 = `P = none` (never) -/
def Fin35 (b : Buf) (P : Option (List Name)) : Prop :=
  ∃ ib st, b = ib ++ [st] ∧ (st = 0 → ∃ A, IbRel nms ib A ∧ Eqv (some A) P) ∧ (st = 1 → P = none)

def Step35 (k ib : Buf) (σ : SemP) : Buf ⊕ St35 → Prop
  | .inl b => Fin35 nms b (AnsP ks us σ) ∧ b.length ≤ ib.length + 1
  | .inr st => ∃ σ', R35 nms kb ub s ks us st σ' ∧ Eqv (AnsP ks us σ') (AnsP ks us σ) ∧ st.1.length ≤ k.length + 2 ∧
      st.2.2.2.2.2.length ≤ ib.length + 1

end M35

section T35
variable {nms : List Name} {kb ub s : Buf} {ks : List Name} {us : List Level}

theorem Fin35.eqv {b : Buf} {P Q : Option (List Name)} (h : Fin35 nms b P) (e : Eqv P Q) : Fin35 nms b Q := by
  obtain ⟨ib, st, rfl, h0, h1⟩ := h
  refine ⟨ib, st, rfl, fun hs => ?_, fun hs => e.1.mp (h1 hs)⟩
  obtain ⟨A, hA, hE⟩ := h0 hs; exact ⟨A, hA, hE.trans' e⟩

theorem F35_2 {ib : Buf} {P : Option (List Name)} : Fin35 nms (bpush ib 2) P :=
  ⟨ib, 2, by simp [bpush], fun h => by simp at h, fun h => by simp at h⟩

set_option maxHeartbeats 1000000 in
theorem step35_lst {k : Buf} {z h l : UInt64} {ib : Buf} {ps A : List Name} (hI : Inj nms)
    (hkb : kb.length + 1 < 2 ^ 64) (hs : s.length < 2 ^ 64)
    (hR : R35 nms kb ub s ks us (k, z, 0, h, l, ib) (.lst ps A)) :
    Step35 nms kb ub s ks us k ib (.lst ps A) (S35 kb ub s k z 0 h l ib) := by
  obtain ⟨hK, -, hh, hib⟩ := hR
  simp (config := {decide := true}) only [S35, ↓reduceIte]
  cases ps with
  | nil =>
    simp (config := {decide := true}) only [rdN_nil hh hs, ↓reduceIte]
    refine ⟨⟨ib, 0, by simp [bpush], fun _ => ⟨A, hib, ?_⟩, fun h => by simp at h⟩, by simp [bpush]⟩
    simp only [AnsP, sl, oc_nil]; exact Eqv.refl _
  | cons n rest =>
    obtain ⟨t21, hid, hrest⟩ := rdN_cons hh hs
    simp (config := {decide := true}) only [t21, ↓reduceIte]
    rcases look hK hI hkb hid 4294967296 with hU | ⟨hlt, hlu, hgo⟩ | ⟨heq, hgo⟩
    · simp only [hU, U, beq_self_eq_true, ↓reduceIte]; exact ⟨F35_2, by simp [bpush]⟩
    · generalize y3 4294967296 kb (bget s (3 * h + 1)) 0 = j at hlt hlu hgo ⊢
      simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
      have hb : j.toNat < (bsize kb).toNat := by
        simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
      simp only [UInt64.lt_iff_toNat_lt, hb, ↓reduceIte]
      refine ⟨.lev us[j.toNat] [] rest A, ⟨hK, rfl, ?_, .nil, hrest, hib⟩, ?_, by simp, by simp⟩
      · simpa [bget] using hK.2.2.2 _ hlu
      · simp only [AnsP, sl, hgo, zlL, oc_nil, oc_assoc]; exact Eqv.refl _
    · generalize y3 4294967296 kb (bget s (3 * h + 1)) 0 = j at heq hgo ⊢
      simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
      have hb : ¬ j.toNat < (bsize kb).toNat := by
        simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [UInt64.lt_iff_toNat_lt, hb, ↓reduceIte]
      refine ⟨.lst rest (A ++ [n]), ⟨hK, rfl, hrest, hib.push hid⟩, ?_, by simp, by simp [bpush]⟩
      simp only [AnsP, sl, hgo, zl, oc_assoc]; exact eqv_app n _ A

set_option maxHeartbeats 1000000 in
theorem step35_lev {k : Buf} {z h l : UInt64} {ib : Buf} {lv : Level} {stk : List Level} {ps A : List Name}
    (hk : k.length + 2 < 2 ^ 64) (hs : s.length < 2 ^ 64)
    (hR : R35 nms kb ub s ks us (k, z, 1, h, l, ib) (.lev lv stk ps A)) :
    Step35 nms kb ub s ks us k ib (.lev lv stk ps A) (S35 kb ub s k z 1 h l ib) := by
  obtain ⟨hK, -, hl, hz, hh, hib⟩ := hR
  have tg := rd_tag hl hs
  simp (config := {decide := true}) only [S35, ↓reduceIte]
  cases lv with
  | zero =>
    simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
    by_cases h0 : z.toNat = 0
    · have hz0 : (z == 0) = true := by rw [ueq]; simpa using h0
      simp only [hz0, ↓reduceIte]
      cases stk0 hz h0
      refine ⟨.lst ps A, ⟨hK, rfl, hh, hib⟩, ?_, by simp, by simp⟩
      simp only [AnsP, zl, zlL, oc_nil]; exact Eqv.refl _
    · have hz0 : (z == 0) = false := by rw [ueq]; simpa using h0
      simp only [hz0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨l', st', rfl, hl', hz'⟩ := pop2 hz h0
      refine ⟨.lev l' st' ps A, ⟨hK, rfl, hl', hz', hh, hib⟩, ?_, by simp, by simp⟩
      simp only [AnsP, zl, zlL, oc_nil, oc_assoc]; exact Eqv.refl _
  | succ a =>
    simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
    exact ⟨⟨ib, 1, by simp [bpush], fun h => by simp at h, fun _ => by simp [AnsP, zl, oc]⟩, by simp [bpush]⟩
  | max a b =>
    simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
    have rd := rd_max hl hs
    refine ⟨.lev a (b :: stk) ps A, ⟨hK, rfl, rd.1, hz.push hk rd.2, hh, hib⟩, ?_, by simp [bpush], by simp⟩
    simp only [AnsP, zl, zlL, oc_assoc]; exact Eqv.refl _
  | imax a b =>
    simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
    have rd := rd_imax hl hs
    refine ⟨.lev b stk ps A, ⟨hK, rfl, rd.2, hz, hh, hib⟩, ?_, by simp, by simp⟩
    simp only [AnsP, zl]; exact Eqv.refl _
  | param n =>
    simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
    have hid := rdL_param hl hs
    by_cases h0 : z.toNat = 0
    · have hz0 : (z == 0) = true := by rw [ueq]; simpa using h0
      simp only [hz0, ↓reduceIte]
      cases stk0 hz h0
      refine ⟨.lst ps (A ++ [n]), ⟨hK, rfl, hh, hib.push hid⟩, ?_, by simp, by simp [bpush]⟩
      simp only [AnsP, zl, zlL, oc_nil]; exact eqv_app n _ A
    · have hz0 : (z == 0) = false := by rw [ueq]; simpa using h0
      simp only [hz0, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨l', st', rfl, hl', hz'⟩ := pop2 hz h0
      refine ⟨.lev l' st' ps (A ++ [n]), ⟨hK, rfl, hl', hz', hh, hib.push hid⟩, ?_, by simp, by simp [bpush]⟩
      have := eqv_app n (oc (zl l') (oc (zlL st') (sl ks us ps))) A
      simp only [AnsP, zl, zlL, oc_assoc] at this ⊢; exact this

theorem y35_run (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) (hs : s.length < 2 ^ 64) :
    ∀ (n : Nat) (k : Buf) (z m h l : UInt64) (ib : Buf) (σ : SemP),
    R35 nms kb ub s ks us (k, z, m, h, l, ib) σ → k.length + 2 * n < 2 ^ 64 → ib.length + n + 1 < 2 ^ 64 →
    Fin35 nms (y35 n kb ub s k z m h l ib) (AnsP ks us σ) ∧ (y35 n kb ub s k z m h l ib).length < 2 ^ 64 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ hib; exact ⟨F35_2, by simp [y35, bpush]; omega⟩
  | succ n ih =>
    intro k z m h l ib σ hR hk hib
    have hS : Step35 nms kb ub s ks us k ib σ (S35 kb ub s k z m h l ib) := by
      cases σ with
      | lst ps A => have hm : m = 0 := hR.2.1; subst hm; exact step35_lst hI hkb hs hR
      | lev lv stk ps A => have hm : m = 1 := hR.2.1; subst hm; exact step35_lev (by omega) hs hR
    rw [y35_succ]
    revert hS
    cases S35 kb ub s k z m h l ib with
    | inl b => intro hS; exact ⟨hS.1, by have := hS.2; simp only [G35, Sum.elim_inl, id]; omega⟩
    | inr st =>
      obtain ⟨k', z', m', h', l', ib'⟩ := st
      rintro ⟨σ', hR', hE, hlen, hlen'⟩
      simp only at hlen hlen'
      have := ih k' z' m' h' l' ib' σ' hR' (by omega) (by omega)
      exact ⟨this.1.eqv hE, this.2⟩

end T35

/-! ## `e35`: emitting the collected ids as a strictly sorted list -/

section E35
variable {nms : List Name} {cp : UInt64} {NN : Nat} {ib : Buf} {g : UInt64}

/-- the loop invariant: `v` is a name list holding exactly the collected ids `≥ cur`, headed by `cur`; the scan of
`ib[0..i)` has found `best` = the largest id below `cur` (or `U`: none yet) -/
def EI (nms : List Name) (cp : UInt64) (NN : Nat) (ib : Buf) (g : Nat) (s ht : Buf) (na v cur best i : UInt64) :
    Prop :=
  AJ cp NN s ht na ∧ (w s (3 * v.toNat) = 21 → w s (3 * v.toNat + 1) = cur.toNat) ∧
  (∃ L, NlIn nms s v.toNat L ∧
    ∀ n, n ∈ L ↔ ∃ j, j < g ∧ cur.toNat ≤ (ib.getD j 0).toNat ∧ nms[(ib.getD j 0).toNat]? = some n) ∧
  i.toNat ≤ g ∧
  (best = U → ∀ j, j < i.toNat → cur.toNat ≤ (ib.getD j 0).toNat) ∧
  (best ≠ U → best.toNat < cur.toNat ∧ (∃ j, j < i.toNat ∧ ib.getD j 0 = best) ∧
    ∀ j, j < i.toNat → (ib.getD j 0).toNat < cur.toNat → (ib.getD j 0).toNat ≤ best.toNat)

theorem e35_U (n : Nat) (s ht : Buf) (na : UInt64) (ib : Buf) (g cur best i : UInt64) :
    (e35 n (s, ht, na, U) cp ib g cur best i).2.2.2 = U := by
  cases n <;> simp [e35, U]

theorem bget_ib (ib : Buf) (i : UInt64) : bget ib i = ib.getD i.toNat 0 := by simp [bget]

set_option maxHeartbeats 1000000 in
theorem e35_ok (hval : ∀ j, j < g.toNat → ∃ n, nms[(ib.getD j 0).toNat]? = some n) :
    ∀ (n : Nat) (s ht : Buf) (na v cur best i : UInt64), EI nms cp NN ib g.toNat s ht na v cur best i →
    ∀ R, e35 n (s, ht, na, v) cp ib g cur best i = R → R.2.2.2 ≠ U →
    (∃ t, R.1 = s ++ t) ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ ∃ L, NlIn nms R.1 R.2.2.2.toNat L ∧
      ∀ n, n ∈ L ↔ ∃ j, j < g.toNat ∧ nms[(ib.getD j 0).toNat]? = some n := by
  intro n
  induction n with
  | zero => intro s ht na v cur best i _ R hr hU; simp only [e35] at hr; subst hr; exact absurd rfl hU
  | succ n ih =>
    intro s ht na v cur best i hE R hr hU
    obtain ⟨hA, hhd, ⟨L, hL, hmem⟩, hig, hb1, hb2⟩ := hE
    have hs := hA.len.1
    simp only [e35] at hr
    by_cases hvU : v = U
    · subst hvU; simp [U] at hr; subst hr; exact absurd rfl hU
    have hv' : (v == 18446744073709551615) = false := by simpa [U] using hvU
    simp only [hv', Bool.false_eq_true, ↓reduceIte] at hr
    by_cases hi : i.toNat < g.toNat
    · -- scanning
      have hi' : (i < g) = True := by simp [UInt64.lt_iff_toNat_lt, hi]
      simp only [hi', ↓reduceIte, bget_ib] at hr
      have hi1 : (i + 1).toNat = i.toNat + 1 := by have := g.toNat_lt; rw [UInt64.toNat_add]; simp; omega
      have hcU : cur.toNat ≤ 2 ^ 64 - 1 := by have := cur.toNat_lt; omega
      generalize hb : ib.getD i.toNat 0 = b at hr
      by_cases hbc : b.toNat < cur.toNat
      · have hbc' : (b < cur) = True := by simp [UInt64.lt_iff_toNat_lt, hbc]
        simp only [hbc', ↓reduceIte] at hr
        have hbU : b ≠ U := by intro e; subst e; simp [U] at hbc; omega
        by_cases hbe : best = U
        · subst hbe
          simp only [U, beq_self_eq_true, ↓reduceIte] at hr
          refine ih s ht na v cur b (i + 1) ⟨hA, hhd, ⟨L, hL, hmem⟩, by omega, fun e => absurd e hbU, fun _ => ?_⟩
            R hr hU
          refine ⟨hbc, ⟨i.toNat, by omega, hb⟩, fun j hj hjc => ?_⟩
          rw [hi1] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · have := hb1 rfl j hj; omega
          · rw [hb]; exact Nat.le_refl _
        · have hbe' : (best == 18446744073709551615) = false := by simpa [U] using hbe
          simp only [hbe', Bool.false_eq_true, ↓reduceIte] at hr
          obtain ⟨hbc0, ⟨j0, hj0, hj0e⟩, hmax⟩ := hb2 hbe
          by_cases hlt : best.toNat < b.toNat
          · have hlt' : (best < b) = True := by simp [UInt64.lt_iff_toNat_lt, hlt]
            simp only [hlt', ↓reduceIte] at hr
            refine ih s ht na v cur b (i + 1) ⟨hA, hhd, ⟨L, hL, hmem⟩, by omega, fun e => absurd e hbU, fun _ => ?_⟩
              R hr hU
            refine ⟨hbc, ⟨i.toNat, by omega, hb⟩, fun j hj hjc => ?_⟩
            rw [hi1] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · have := hmax j hj hjc; omega
            · rw [hb]; exact Nat.le_refl _
          · have hlt' : (best < b) = False := by simp [UInt64.lt_iff_toNat_lt, hlt]
            simp only [hlt', ↓reduceIte] at hr
            refine ih s ht na v cur best (i + 1) ⟨hA, hhd, ⟨L, hL, hmem⟩, by omega, fun e => absurd e hbe,
              fun _ => ?_⟩ R hr hU
            refine ⟨hbc0, ⟨j0, by omega, hj0e⟩, fun j hj hjc => ?_⟩
            rw [hi1] at hj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact hmax j hj hjc
            · rw [hb]; omega
      · have hbc' : (b < cur) = False := by simp [UInt64.lt_iff_toNat_lt, hbc]
        simp only [hbc', ↓reduceIte] at hr
        refine ih s ht na v cur best (i + 1) ⟨hA, hhd, ⟨L, hL, hmem⟩, by omega, fun e j hj => ?_, fun e => ?_⟩
          R hr hU
        · rw [hi1] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hb1 e j hj
          · rw [hb]; omega
        · obtain ⟨hbc0, ⟨j0, hj0, hj0e⟩, hmax⟩ := hb2 e
          refine ⟨hbc0, ⟨j0, by omega, hj0e⟩, fun j hj hjc => ?_⟩
          rw [hi1] at hj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
          · exact hmax j hj hjc
          · rw [hb] at hjc; omega
    · -- end of a scan
      have hi' : (i < g) = False := by simp [UInt64.lt_iff_toNat_lt, hi]
      simp only [hi', ↓reduceIte] at hr
      have hig' : i.toNat = g.toNat := by omega
      by_cases hbe : best = U
      · subst hbe
        simp only [U, beq_self_eq_true, ↓reduceIte] at hr
        subst hr
        refine ⟨⟨[], by simp⟩, hA, L, hL, fun m => ?_⟩
        rw [hmem m]
        constructor
        · rintro ⟨j, hj, -, hn⟩; exact ⟨j, hj, hn⟩
        · rintro ⟨j, hj, hn⟩; exact ⟨j, hj, hb1 rfl j (by omega), hn⟩
      · have hbe' : (best == 18446744073709551615) = false := by simpa [U] using hbe
        simp only [hbe', Bool.false_eq_true, ↓reduceIte] at hr
        obtain ⟨hbc0, ⟨j0, hj0, hj0e⟩, hmax⟩ := hb2 hbe
        obtain ⟨nb, hnb⟩ := hval j0 (by omega)
        rw [hj0e] at hnb
        have hvl : v.toNat < na.toNat := by have := hL.2; omega
        generalize hr' : m32 s ht na cp 21 best v = R' at hr
        by_cases hR'U : R'.2.2.2 = U
        · obtain ⟨s', ht', na', y⟩ := R'
          simp only at hR'U; subst hR'U
          rw [← hr] at hU; exact absurd (e35_U _ _ _ _ _ _ _ _ _) hU
        obtain ⟨hA', ⟨T, hT⟩, hlt, w0, w1, w2⟩ := mk_ok hA (by decide) ⟨fun h => by simp [Pp1] at h,
          fun _ => hvl⟩ (by simp [PadT]) (fun _ h21 => by rw [hhd h21]; exact hbc0) hr' hR'U
        obtain ⟨s', ht', na', y⟩ := R'
        simp only at hA' hT hlt w0 w1 w2 hR'U
        subst hT
        have hl' := hA'.len.1
        have o2 := (hA'.od y.toNat hlt).2 (by rw [w0]; simp [Pp2])
        rw [w2] at o2
        have hm2 : ∀ m, m ∈ nb :: L ↔ ∃ j, j < g.toNat ∧ best.toNat ≤ (ib.getD j 0).toNat ∧
            nms[(ib.getD j 0).toNat]? = some m := by
          intro m
          simp only [List.mem_cons, hmem m]
          constructor
          · rintro (rfl | ⟨j, hj, hc, hn⟩)
            · exact ⟨j0, by omega, by rw [hj0e]; exact Nat.le_refl _, by rw [hj0e]; exact hnb⟩
            · exact ⟨j, hj, by omega, hn⟩
          · rintro ⟨j, hj, hc, hn⟩
            by_cases hjc : (ib.getD j 0).toNat < cur.toNat
            · have := hmax j (by omega) hjc
              have e : ib.getD j 0 = best := UInt64.toNat_inj.mp (by omega)
              rw [e, hnb] at hn; exact .inl (Option.some.inj hn).symm
            · exact .inr ⟨j, hj, by omega, hn⟩
        obtain ⟨⟨t2, h1⟩, h2, L2, h3, h4⟩ := ih (s ++ T) ht' na' y best U 0 ⟨hA', fun _ => w1, ⟨nb :: L, ⟨.cons
          (by rw [w0]; rfl) (by rw [w1]; exact hnb) (by rw [w2]; exact o2) (by rw [w2]; exact (hL.mono T).1),
          by omega⟩, hm2⟩, by simp, fun _ j hj => by simp at hj, fun e => absurd rfl e⟩ R hr hU
        exact ⟨⟨T ++ t2, by rw [h1, List.append_assoc]⟩, h2, L2, h3, h4⟩

end E35

/-! ## `q35` = `Level.substPW` on an interned arena -/

section Q35
variable {nms : List Name} {kb ub : Buf} {ks : List Name} {us : List Level} {cp : UInt64} {NN : Nat}

set_option maxHeartbeats 1000000 in
/-- **`q35` computes `Level.substPW`** on an arena/table pair with `AJ`: unless the answer is `U`, it is a PropWhen
node of the grown arena for `substPW ks us pw` (a canonical, strictly sorted name list), and `AJ` holds. -/
theorem q35_ok (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) (hN : nms.length < 2 ^ 64) {s ht : Buf}
    {na v h : UInt64} {pw : PropWhen} {R : Ar4} (hA : AJ cp NN s ht na) (hK : KU nms s kb ub ks us)
    (hp : PwIn nms s h.toNat pw) (hr : q35 kb ub (s, ht, na, v) cp h = R) (hU : R.2.2.2 ≠ U) :
    (∃ t, R.1 = s ++ t) ∧ AJ cp NN R.1 R.2.1 R.2.2.1 ∧ PwIn nms R.1 R.2.2.2.toNat (Level.substPW ks us pw) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len'; omega
  have hl := hA.len.1
  have r0 := (rdx hp.2 hs).1
  simp only [q35] at hr
  rcases hp.1 with ⟨h20, rfl⟩ | ⟨ns, hns, rfl⟩
  · have t20 : (bget s (3 * h) == 20) = true := by rw [ueq, r0, h20]; rfl
    simp only [t20, ↓reduceIte] at hr
    subst hr
    simp only [Level.substPW, PropWhen.bindZ_never]
    exact ⟨⟨[], by simp⟩, hA, hp⟩
  · have t20 : (bget s (3 * h) == 20) = false := by
      rw [ueq, r0]; cases hns <;> simp_all
    simp only [t20, Bool.false_eq_true, ↓reduceIte] at hr
    have hY := y35_run (ks := ks) (us := us) hI hkb hs 4294967296 bnew 0 0 h 0 bnew (.lst ns [])
      ⟨hK, rfl, ⟨hns, hp.2⟩, IbRel.nil nms⟩ (by simp [bnew]) (by simp [bnew])
    generalize y35 4294967296 kb ub s bnew 0 0 h 0 bnew = ib at hY hr
    obtain ⟨⟨ids, st, rfl, hst0, hst1⟩, hlen⟩ := hY
    simp only [AnsP, oc_nil_r] at hst0 hst1
    rw [substPW_ifAllZero]
    have hb1 : (bsize (ids ++ [st]) - 1).toNat = ids.length := by
      simp only [bsize, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]
      simp; omega
    have hst : bget (ids ++ [st]) (bsize (ids ++ [st]) - 1) = st := by
      rw [bget_ib, hb1]; simp [List.getD_eq_getElem?_getD]
    simp only [hst] at hr
    by_cases e1 : st = 1
    · -- never
      subst e1
      simp only [beq_self_eq_true, ↓reduceIte] at hr
      have hP : sl ks us ns = none := hst1 rfl
      obtain ⟨hA', hpre, hlt, w0, w1, w2⟩ := mk_ok hA (by decide) (by simp [Fit, Pp1, Pp2]) (by simp [PadT])
        (by simp [SrtT]) hr hU
      refine ⟨hpre, hA', ?_⟩
      rw [hP]
      exact ⟨.inl ⟨by simpa using w0, rfl⟩, by have := hA'.len.1; omega⟩
    · have e1' : (st == 1) = false := by simpa using e1
      simp only [e1', Bool.false_eq_true, ↓reduceIte] at hr
      by_cases e0 : st = 0
      · subst e0
        simp only [beq_self_eq_true, ↓reduceIte] at hr
        obtain ⟨A, hib, hE⟩ := hst0 rfl
        generalize hr0 : m32 s ht na cp 22 0 0 = R0 at hr
        by_cases hR0 : R0.2.2.2 = U
        · obtain ⟨s0, ht0, na0, y0⟩ := R0
          simp only at hR0; subst hR0
          rw [← hr] at hU; exact absurd (e35_U _ _ _ _ _ _ _ _ _) hU
        obtain ⟨hA0, ⟨T, hT⟩, hlt0, w0, w1, w2⟩ := mk_ok hA (by decide) (by simp [Fit, Pp1, Pp2]) (by simp [PadT])
          (by simp [SrtT]) hr0 hR0
        obtain ⟨s0, ht0, na0, y0⟩ := R0
        simp only at hA0 hT hlt0 w0 w1 w2 hR0
        subst hT
        have hg : ∀ j, j < ids.length → (ids ++ [0]).getD j 0 = ids.getD j 0 := fun j hj => by
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
        have hval : ∀ j, j < (bsize (ids ++ [0]) - 1).toNat →
            ∃ n, nms[((ids ++ [0]).getD j 0).toNat]? = some n := by
          intro j hj; rw [hb1] at hj; rw [hg j hj]
          exact ⟨A[j]'(by have := hib.1; omega), hib.2 j (by have := hib.1; omega)⟩
        have hEI : EI nms cp NN (ids ++ [0]) (bsize (ids ++ [0]) - 1).toNat (s ++ T) ht0 na0 y0 U U 0 := by
          refine ⟨hA0, fun h21 => by rw [w0] at h21; simp at h21, ⟨[], ⟨.nil (by simpa using w0), by
            have := hA0.len.1; omega⟩, fun m => ?_⟩, by simp, fun _ j hj => by simp at hj, fun e => absurd rfl e⟩
          simp only [List.not_mem_nil, false_iff, not_exists, not_and]
          intro j hj hU' hn
          have h1 := (List.getElem?_eq_some_iff.mp hn).1
          have h3 : U.toNat = 2 ^ 64 - 1 := rfl
          omega
        obtain ⟨⟨t2, h1⟩, h2, L, h3, h4⟩ := e35_ok hval _ _ _ _ _ _ _ _ hEI R hr hU
        refine ⟨⟨T ++ t2, by rw [h1, List.append_assoc]⟩, h2, ?_⟩
        have hEL : Eqv (some L) (some A) := by
          refine ⟨by simp, fun m => ?_⟩
          simp only [Option.getD_some, h4 m, hb1]
          constructor
          · rintro ⟨j, hj, hn⟩
            rw [hg j hj, hib.2 j (by have := hib.1; omega)] at hn
            exact List.mem_iff_getElem.mpr ⟨j, by have := hib.1; omega, Option.some.inj hn⟩
          · intro hm
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
            exact ⟨j, by have := hib.1; omega, by rw [hg j (by have := hib.1; omega)]; exact hib.2 j hj⟩
        rw [← optPW_eqv (hEL.trans' hE)]
        exact ⟨.inr ⟨L, h3.1, rfl⟩, h3.2⟩
      · have e0' : (st == 0) = false := by simpa using e0
        simp only [e0', Bool.false_eq_true, ↓reduceIte] at hr
        subst hr; exact absurd rfl hU

end Q35

end Depfree
