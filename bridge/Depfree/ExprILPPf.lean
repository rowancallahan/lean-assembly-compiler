import Depfree.ExprILP

/-! DEPFREE M2, slice 3 proofs, part A: `q23` computes `Level.substPW` (partial refinement).

Semantics: a zero-ness datum as `Option (List Name)` (`none` = `never`, `some ns` = `ifAllZero ns`); `zl` is
`zeronessOf`, `sl` the `bindZ` fold of `substPW`. The machine prepends names, so its answer agrees up to
membership (`Eqv`), which is all `ifAllZero` sees (`eq_of_mem_iff`). -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

abbrev St23 := Buf × UInt64 × Buf × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def C23 (s : Buf) (na : UInt64) (k : Buf) (z m h l acc : UInt64) : Buf ⊕ St23 := .inr (s, na, k, z, m, h, l, acc)

def S23 (kb ub s : Buf) (na : UInt64) (k : Buf) (z m h l acc : UInt64) : Buf ⊕ St23 :=
    if na < 1099511627776 then
      (if m == 0 then
        (let t := bget s (3 * h);
        if t == 22 then .inl (a20 s 23 acc (na + 1))
        else if t == 21 then
          (let j := y3 4294967296 kb (bget s (3 * h + 1)) 0;
          if j == 18446744073709551615 then .inl (a20 s 23 U U)
          else if j < bsize kb then C23 s na k 0 1 (bget s (3 * h + 2)) (bget ub j) acc
          else C23 (a20 s 21 (bget s (3 * h + 1)) acc) (na + 1) k z 0 (bget s (3 * h + 2)) l na)
        else .inl (a20 s 23 U U))
      else
        (let t := bget s (3 * l);
        if t == 1 then .inl (a20 (a20 s 20 0 0) 23 na (na + 2))
        else if t == 2 then
          C23 s na (bpush (bpush k (bget s (3 * l + 2))) z) (bsize k + 1) 1 h (bget s (3 * l + 1)) acc
        else if t == 3 then C23 s na k z 1 h (bget s (3 * l + 2)) acc
        else if t == 0 then
          (if z == 0 then C23 s na k z 0 h l acc
          else C23 s na k (bget k z) 1 h (bget k (z - 1)) acc)
        else if t == 4 then
          (if z == 0 then C23 (a20 s 21 (bget s (3 * l + 1)) acc) (na + 1) k z 0 h l na
          else C23 (a20 s 21 (bget s (3 * l + 1)) acc) (na + 1) k (bget k z) 1 h (bget k (z - 1)) na)
        else .inl (a20 s 23 U U)))
    else .inl (a20 s 23 U U)

def G23 (n : Nat) (kb ub : Buf) : Buf ⊕ St23 → Buf :=
  Sum.elim id (fun t => y23 n kb ub t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2)

theorem y23_succ (n : Nat) (kb ub s : Buf) (na : UInt64) (k : Buf) (z m h l acc : UInt64) :
    y23 (n + 1) kb ub s na k z m h l acc = G23 n kb ub (S23 kb ub s na k z m h l acc) := by
  simp only [y23, S23, C23]
  simp only [apply_ite (G23 n kb ub)]
  simp only [G23, Sum.elim_inl, Sum.elim_inr, id, U]

/-! ## Semantics of zero-ness data -/

def oc (a b : Option (List Name)) : Option (List Name) :=
  match a, b with
  | some x, some y => some (x ++ y)
  | _, _ => none

def optPW : Option (List Name) → PropWhen
  | none => .never
  | some ns => .ifAllZero ns

def zl : Level → Option (List Name)
  | .zero => some []
  | .succ _ => none
  | .param n => some [n]
  | .max a b => oc (zl a) (zl b)
  | .imax _ b => zl b

def sl (ks : List Name) (us : List Level) : List Name → Option (List Name)
  | [] => some []
  | n :: rest => oc (zl (Level.subst.go ks us n)) (sl ks us rest)

theorem optPW_oc (a b : Option (List Name)) : optPW (oc a b) = (optPW a).inter (optPW b) := by
  cases a <;> cases b <;> simp [oc, optPW]

theorem zeronessOf_eq : ∀ l : Level, Level.zeronessOf l = optPW (zl l)
  | .zero => by simp [Level.zeronessOf, zl, optPW]
  | .succ _ => by simp [Level.zeronessOf, zl, optPW]
  | .param _ => by simp [Level.zeronessOf, zl, optPW]
  | .max a b => by simp [Level.zeronessOf, zl, optPW_oc, zeronessOf_eq a, zeronessOf_eq b]
  | .imax _ b => by simp [Level.zeronessOf, zl, zeronessOf_eq b]

theorem bindZ_go_eq (ks : List Name) (us : List Level) : ∀ ps : List Name,
    PropWhen.bindZ.go (fun n => Level.zeronessOf (Level.subst.go ks us n)) ps = optPW (sl ks us ps)
  | [] => by simp [sl, optPW]
  | n :: rest => by
    rw [PropWhen.bindZ.go, bindZ_go_eq ks us rest, sl, optPW_oc, zeronessOf_eq]

theorem substPW_ifAllZero (ks : List Name) (us : List Level) (ps : List Name) :
    Level.substPW ks us (.ifAllZero ps) = optPW (sl ks us ps) := by
  simp only [Level.substPW, PropWhen.bindZ_ifAllZero, bindZ_go_eq]

/-- agreement up to membership -/
def Eqv (a b : Option (List Name)) : Prop :=
  (a = none ↔ b = none) ∧ ∀ n, n ∈ a.getD [] ↔ n ∈ b.getD []

theorem Eqv.refl (a : Option (List Name)) : Eqv a a := ⟨Iff.rfl, fun _ => Iff.rfl⟩
theorem Eqv.symm {a b : Option (List Name)} (h : Eqv a b) : Eqv b a := ⟨h.1.symm, fun n => (h.2 n).symm⟩
theorem Eqv.trans {a b c : Option (List Name)} (h : Eqv a b) (h' : Eqv b c) : Eqv a c :=
  ⟨h.1.trans h'.1, fun n => (h.2 n).trans (h'.2 n)⟩

theorem optPW_eqv {a b : Option (List Name)} (h : Eqv a b) : optPW a = optPW b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some y => exact absurd (h.1.mp rfl) (by simp)
  | some x => cases b with
    | none => exact absurd (h.1.mpr rfl) (by simp)
    | some y =>
      simp only [optPW]
      apply PropWhen.eq_of_mem_iff (by simp) (by simp)
      intro n
      simp only [PropWhen.mem_toList_ifAllZero]
      exact h.2 n

theorem getD_oc (a b : Option (List Name)) (n : Name) (ha : a ≠ none) (hb : b ≠ none) :
    n ∈ (oc a b).getD [] ↔ n ∈ a.getD [] ∨ n ∈ b.getD [] := by
  cases a <;> cases b <;> simp_all [oc]

theorem oc_none {a b : Option (List Name)} : oc a b = none ↔ a = none ∨ b = none := by
  cases a <;> cases b <;> simp [oc]

/-- `oc` respects `Eqv`, is associative and commutative up to `Eqv` -/
theorem Eqv.oc {a b c d : Option (List Name)} (h1 : Eqv a b) (h2 : Eqv c d) : Eqv (oc a c) (oc b d) := by
  refine ⟨by rw [oc_none, oc_none, h1.1, h2.1], fun n => ?_⟩
  by_cases ha : a = none
  · have hb : b = none := h1.1.mp ha; subst ha hb; simp [Depfree.oc]
  by_cases hc : c = none
  · have hd : d = none := h2.1.mp hc; subst hc hd; cases a <;> cases b <;> simp [Depfree.oc]
  have hb : b ≠ none := fun e => ha (h1.1.mpr e)
  have hd : d ≠ none := fun e => hc (h2.1.mpr e)
  rw [getD_oc _ _ _ ha hc, getD_oc _ _ _ hb hd, h1.2, h2.2]

theorem oc_assoc (a b c : Option (List Name)) : oc (oc a b) c = oc a (oc b c) := by
  cases a <;> cases b <;> cases c <;> simp [oc]

theorem oc_comm (a b : Option (List Name)) : Eqv (oc a b) (oc b a) := by
  refine ⟨by rw [oc_none, oc_none, or_comm], fun n => ?_⟩
  cases a <;> cases b <;> simp [oc, or_comm]

theorem oc_nil (a : Option (List Name)) : oc (some []) a = a := by cases a <;> simp [oc]

/-! ## Encoding of the `y23` state -/

section E23
variable (nms : List Name)

def NlIn (s : Buf) (k : Nat) (ns : List Name) : Prop := NlAt nms s k ns ∧ 3 * k + 3 ≤ s.length

theorem NlIn.mono {nms : List Name} {s : Buf} (t : Buf) {k : Nat} {ns : List Name} (h : NlIn nms s k ns) :
    NlIn nms (s ++ t) k ns := ⟨h.1.mono t h.2, by have := h.2; simp; omega⟩

/-- the pending level nodes: 2-word frames `[node, parent]` at word `z - 1` -/
inductive StkL (s k : Buf) : Nat → List Level → Prop
  | nil : StkL s k 0 []
  | cons {z z' : Nat} {l : Level} {st : List Level} : 1 ≤ z → z + 1 ≤ k.length → LvIn nms s (w k (z - 1)) l →
      w k z = z' → z' < z → StkL s k z' st → StkL s k z (l :: st)

/-- `kb`/`ub` encode `ks`/`us` (same lengths) -/
def KU (s kb ub : Buf) (ks : List Name) (us : List Level) : Prop :=
  KRel nms kb ks ∧ ub.length = kb.length ∧ us.length = ks.length ∧
    ∀ (m : Nat) (h : m < us.length), LvIn nms s (ub.getD m 0).toNat us[m]

end E23

theorem StkL.monoS {nms : List Name} {s k : Buf} (t : Buf) {z : Nat} {st : List Level} (h : StkL nms s k z st) :
    StkL nms (s ++ t) k z st := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 hl hp hlt _ ih => exact .cons h1 h2 (hl.mono t) hp hlt ih

theorem StkL.le {nms : List Name} {s k : Buf} {z : Nat} {st : List Level} (h : StkL nms s k z st) : z ≤ k.length := by
  cases h <;> omega

theorem StkL.monoK {nms : List Name} {s k : Buf} (b : Buf) {z : Nat} {st : List Level} (h : StkL nms s k z st) :
    StkL nms s (k ++ b) z st := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 hl hp hlt _ ih =>
    refine .cons h1 (by simp; omega) ?_ ?_ hlt ih
    · rw [w_append (by omega)]; exact hl
    · rw [w_append (by omega)]; exact hp

theorem StkL.push {nms : List Name} {s k : Buf} {z : UInt64} {st : List Level} (h : StkL nms s k z.toNat st)
    (hk : k.length + 2 < 2 ^ 64) {b : UInt64} {l : Level} (hl : LvIn nms s b.toNat l) :
    StkL nms s (bpush (bpush k b) z) (bsize k + 1).toNat (l :: st) := by
  have hz := h.le
  have e1 : (bsize k + 1).toNat = k.length + 1 := by
    simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
  have p2 : bpush (bpush k b) z = k ++ [b, z] := by simp [bpush]
  rw [p2, e1]
  refine .cons (by omega) (by simp) ?_ ?_ (by omega) (h.monoK _)
  · simp only [w, Nat.add_one_sub_one]; simpa using hl
  · simp [w, List.getD_eq_getElem?_getD]

theorem KU.mono {nms : List Name} {s kb ub : Buf} {ks : List Name} {us : List Level} (t : Buf)
    (h : KU nms s kb ub ks us) : KU nms (s ++ t) kb ub ks us :=
  ⟨h.1, h.2.1, h.2.2.1, fun m hm => (h.2.2.2 m hm).mono t⟩

/-- the name lookup of `y23`/`x24`: `y3` over the ids of `ks` -/
theorem look {nms : List Name} {s kb ub : Buf} {ks : List Name} {us : List Level} (hK : KU nms s kb ub ks us)
    (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) {id : UInt64} {n : Name} (hid : nms[id.toNat]? = some n)
    (f : Nat) :
    y3 f kb id 0 = U ∨
      ((y3 f kb id 0).toNat < kb.length ∧ ∃ h : (y3 f kb id 0).toNat < us.length,
        Level.subst.go ks us n = us[(y3 f kb id 0).toNat]) ∨
      ((y3 f kb id 0).toNat = kb.length ∧ Level.subst.go ks us n = .param n) := by
  obtain ⟨⟨hkl, hkn⟩, hul, hus, _⟩ := hK
  have neq : ∀ m, m < kb.length → kb.getD m 0 ≠ id → ks[m]? ≠ some n := by
    intro m hm hne he
    have := hkn m hm; rw [he] at this
    exact hne (UInt64.toNat_inj.mp (hI _ _ _ this hid))
  rcases y3_ok hkb f 0 (by simp) with h | ⟨h1, h2, _, h4⟩ | ⟨h1, h4⟩
  · exact .inl h
  · refine .inr (.inl ⟨h1, by omega, ?_⟩)
    apply go_found (j := (y3 f kb id 0).toNat)
    · have := hkn _ h1; rw [h2] at this; rw [← this, hid]
    · simp
    · intro m hm; exact neq m (by omega) (h4 m (by simp) hm)
  · refine .inr (.inr ⟨h1, go_none fun m => ?_⟩)
    by_cases hm : m < kb.length
    · exact neq m hm (h4 m (by simp) hm)
    · rw [List.getElem?_eq_none (by omega)]; simp

theorem rdL_param {nms : List Name} {s : Buf} {x : UInt64} {n : Name} (h : LvIn nms s x.toNat (.param n))
    (hs : s.length < 2 ^ 64) : nms[(bget s (3 * x + 1)).toNat]? = some n := by
  have e := rd_w (d := s) (x := x) 1 (by omega) h.2 hs
  simp only [UInt64.reduceOfNat] at e
  rw [e]; cases h.1 with | param _ h1 => exact h1

theorem rdN_cons {nms : List Name} {s : Buf} {h : UInt64} {n : Name} {ns : List Name}
    (H : NlIn nms s h.toNat (n :: ns)) (hs : s.length < 2 ^ 64) :
    bget s (3 * h) = 21 ∧ nms[(bget s (3 * h + 1)).toNat]? = some n ∧ NlIn nms s (bget s (3 * h + 2)).toNat ns := by
  have r := rdx H.2 hs
  have h2 := H.2
  cases H.1 with
  | cons h0 h1 hlt hrest =>
    exact ⟨toU (by rw [r.1]; exact h0) (by decide), by rw [r.2.1]; exact h1, by rw [r.2.2]; exact ⟨hrest, by omega⟩⟩

theorem rdN_nil {nms : List Name} {s : Buf} {h : UInt64} (H : NlIn nms s h.toNat []) (hs : s.length < 2 ^ 64) :
    bget s (3 * h) = 22 := by
  have r := rdx H.2 hs
  cases H.1 with
  | nil h0 => exact toU (by rw [r.1]; exact h0) (by decide)

/-! ## The `y23` machine -/

inductive SemP where
  | lst (ps A : List Name)
  | lev (l : Level) (stk : List Level) (ps A : List Name)

def zlL : List Level → Option (List Name)
  | [] => some []
  | l :: r => oc (zl l) (zlL r)

def AnsP (ks : List Name) (us : List Level) : SemP → Option (List Name)
  | .lst ps A => oc (sl ks us ps) (some A)
  | .lev l stk ps A => oc (zl l) (oc (zlL stk) (oc (sl ks us ps) (some A)))

section M23
variable (nms : List Name) (kb ub : Buf) (ks : List Name) (us : List Level)

def R23 : St23 → SemP → Prop
  | (s, na, _, _, m, h, _, acc), .lst ps A => AI s na ∧ KU nms s kb ub ks us ∧ m = 0 ∧
      NlIn nms s h.toNat ps ∧ NlIn nms s acc.toNat A
  | (s, na, k, z, m, h, l, acc), .lev lv stk ps A => AI s na ∧ KU nms s kb ub ks us ∧ m = 1 ∧
      LvIn nms s l.toNat lv ∧ StkL nms s k z.toNat stk ∧ NlIn nms s h.toNat ps ∧ NlIn nms s acc.toNat A

/-- the final buffer: the arena, a trailer `[23, y, nb]`; `y` a PropWhen node for the answer -/
def Fin23 (s b : Buf) (P : PropWhen) : Prop :=
  ∃ t y nb, b = s ++ t ++ [23, y, nb] ∧ (s ++ t).length < 2 ^ 42 ∧
    (y ≠ U → AI (s ++ t ++ [23, y, nb]) nb ∧ PwIn nms (s ++ t ++ [23, y, nb]) y.toNat P)

def Step23 (s k : Buf) (σ : SemP) : Buf ⊕ St23 → Prop
  | .inl b => Fin23 nms s b (optPW (AnsP ks us σ))
  | .inr st => ∃ t σ', st.1 = s ++ t ∧ R23 nms kb ub ks us st σ' ∧ Eqv (AnsP ks us σ') (AnsP ks us σ) ∧
      st.2.2.1.length ≤ k.length + 2

end M23

section T23
variable {nms : List Name} {kb ub : Buf} {ks : List Name} {us : List Level}

theorem F_U {s : Buf} {P : PropWhen} (hs : s.length < 2 ^ 42) : Fin23 nms s (a20 s 23 U U) P :=
  ⟨[], U, U, by simp [a20_eq], by simpa using hs, fun h => absurd rfl h⟩

theorem F_nl {s : Buf} {na acc : UInt64} {A : List Name} (hA : AI s na) (hn : na.toNat < 2 ^ 40)
    (hacc : NlIn nms s acc.toNat A) : Fin23 nms s (a20 s 23 acc (na + 1)) (.ifAllZero A) := by
  refine ⟨[], acc, na + 1, by simp [a20_eq], by simpa using hA.len, fun _ => ⟨?_, ?_⟩⟩
  · simpa using hA.new1 hn [23, acc, na + 1] rfl
  · simp only [List.append_nil]; exact ⟨.inr ⟨A, (hacc.mono _).1, rfl⟩, by have := hacc.2; simp; omega⟩

theorem F_nv {s : Buf} {na : UInt64} (hA : AI s na) (hn : na.toNat < 2 ^ 40) :
    Fin23 nms s (a20 (a20 s 20 0 0) 23 na (na + 2)) .never := by
  refine ⟨[20, 0, 0], na, na + 2, by simp [a20_eq], by have := hA.1; simp; omega, fun _ => ⟨?_, ?_⟩⟩
  · exact hA.new2 hn _ _ rfl rfl
  · have W := w_new hA.1 20 0 0
    have hs := hA.1
    refine ⟨.inl ⟨?_, rfl⟩, by simp; omega⟩
    rw [w_append (by simp; omega)]; simpa using W.1

theorem eqv_move (n : Name) (X : Option (List Name)) (A : List Name) :
    Eqv (oc X (some (n :: A))) (oc (some [n]) (oc X (some A))) := by
  refine ⟨by cases X <;> simp [oc], fun m => ?_⟩
  cases X <;> simp [oc, or_left_comm]

theorem nl_new {s : Buf} {na id acc : UInt64} {n : Name} {A : List Name} (hA : AI s na)
    (hid : nms[id.toNat]? = some n) (hacc : NlIn nms s acc.toNat A) :
    NlIn nms (s ++ [21, id, acc]) na.toNat (n :: A) := by
  have W := w_new hA.1 21 id acc
  have := hacc.2
  refine ⟨.cons W.1 (by rw [W.2.1]; exact hid) (by rw [W.2.2]; unfold AI at hA; omega) ?_, by simp; unfold AI at hA; omega⟩
  rw [W.2.2]; exact (hacc.mono _).1

end T23

section S23
variable {nms : List Name} {kb ub : Buf} {ks : List Name} {us : List Level}

theorem oc3 (T R P Z : Option (List Name)) : oc T (oc R (oc P Z)) = oc (oc T (oc R P)) Z := by
  rw [oc_assoc, oc_assoc]

theorem kbU {kb : Buf} {j : UInt64} (hkb : kb.length + 1 < 2 ^ 64) (h : j.toNat ≤ kb.length) :
    (j == 18446744073709551615) = false := by
  rw [ueq]; simp; omega

set_option maxHeartbeats 1000000 in
theorem step23_lst {s k : Buf} {na z h l acc : UInt64} {ps A : List Name} (hI : Inj nms)
    (hkb : kb.length + 1 < 2 ^ 64) (hR : R23 nms kb ub ks us (s, na, k, z, 0, h, l, acc) (.lst ps A)) :
    Step23 nms kb ub ks us s k (.lst ps A) (S23 kb ub s na k z 0 h l acc) := by
  obtain ⟨hA, hK, -, hh, hacc⟩ := hR
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  simp (config := {decide := true}) only [S23, ↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  by_cases hn : na.toNat < 1099511627776
  · simp only [hn, ↓reduceIte]
    cases ps with
    | nil =>
      simp (config := {decide := true}) only [rdN_nil hh hs, ↓reduceIte]
      have := F_nl (nms := nms) hA hn hacc
      simpa [Step23, AnsP, sl, oc, optPW] using this
    | cons n rest =>
      obtain ⟨t21, hid, hrest⟩ := rdN_cons hh hs
      simp (config := {decide := true}) only [t21, ↓reduceIte]
      rcases look hK hI hkb hid 4294967296 with hU | ⟨hlt, hlu, hgo⟩ | ⟨heq, hgo⟩
      · simp only [hU, U, beq_self_eq_true, ↓reduceIte]; exact F_U hA.len
      · generalize y3 4294967296 kb (bget s (3 * h + 1)) 0 = j at hlt hlu hgo ⊢
        simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
        have hb : j.toNat < (bsize kb).toNat := by
          simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; exact hlt
        simp only [hb, ↓reduceIte]
        refine ⟨[], .lev us[j.toNat] [] rest A, by simp,
          ⟨hA, hK, rfl, ?_, .nil, hrest, hacc⟩, ?_, by simp⟩
        · simpa [bget] using hK.2.2.2 _ hlu
        · simp only [AnsP, sl, hgo, zlL, oc_nil, oc_assoc]; exact Eqv.refl _
      · generalize y3 4294967296 kb (bget s (3 * h + 1)) 0 = j at heq hgo ⊢
        simp only [kbU (j := j) hkb (by omega), Bool.false_eq_true, ↓reduceIte]
        have hb : ¬ j.toNat < (bsize kb).toNat := by
          simp [bsize]; rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hb, ↓reduceIte, a20_eq]
        refine ⟨[21, bget s (3 * h + 1), acc], .lst rest (n :: A), rfl,
          ⟨hA.new1 hn _ rfl, hK.mono _, rfl, hrest.mono _, ?_⟩, ?_, by simp⟩
        · exact nl_new hA hid hacc
        · simp only [AnsP, sl, hgo, zl, oc_assoc]; exact eqv_move n _ A
  · simp only [hn, ↓reduceIte]; exact F_U hA.len

theorem pop2 {s k : Buf} {z : UInt64} {st : List Level} (H : StkL nms s k z.toNat st) (hz : z.toNat ≠ 0) :
    ∃ l st', st = l :: st' ∧ LvIn nms s (bget k (z - 1)).toNat l ∧ StkL nms s k (bget k z).toNat st' := by
  generalize hzn : z.toNat = zn at H
  cases H with
  | nil => exact absurd hzn hz
  | @cons zn z' l st' h1 h2 hl hp hlt hst =>
    refine ⟨l, st', rfl, ?_, ?_⟩
    · rw [bget_zm1 (by omega), hzn]; exact hl
    · have : bget k z = k.getD zn 0 := by simp [bget, hzn]
      rw [this]; simp only [w] at hp; rw [hp]; exact hst

theorem stk0 {s k : Buf} {z : UInt64} {st : List Level} (H : StkL nms s k z.toNat st) (hz : z.toNat = 0) :
    st = [] := by
  generalize hzn : z.toNat = zn at H
  cases H with
  | nil => rfl
  | cons h1 => omega

set_option maxHeartbeats 1000000 in
theorem step23_lev {s k : Buf} {na z h l acc : UInt64} {lv : Level} {stk : List Level} {ps A : List Name}
    (hk : k.length + 2 < 2 ^ 64)
    (hR : R23 nms kb ub ks us (s, na, k, z, 1, h, l, acc) (.lev lv stk ps A)) :
    Step23 nms kb ub ks us s k (.lev lv stk ps A) (S23 kb ub s na k z 1 h l acc) := by
  obtain ⟨hA, hK, -, hl, hz, hh, hacc⟩ := hR
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have tg := rd_tag hl hs
  simp (config := {decide := true}) only [S23, ↓reduceIte, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat]
  by_cases hn : na.toNat < 1099511627776
  · simp only [hn, ↓reduceIte]
    cases lv with
    | zero =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      by_cases h0 : z.toNat = 0
      · have hz0 : (z == 0) = true := by rw [ueq]; simpa using h0
        simp only [hz0, ↓reduceIte]
        cases stk0 hz h0
        refine ⟨[], .lst ps A, by simp, ⟨hA, hK, rfl, hh, hacc⟩, ?_, by simp⟩
        simp only [AnsP, zl, zlL, oc_nil]; exact Eqv.refl _
      · have hz0 : (z == 0) = false := by rw [ueq]; simpa using h0
        simp only [hz0, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨l', st', rfl, hl', hz'⟩ := pop2 hz h0
        refine ⟨[], .lev l' st' ps A, by simp, ⟨hA, hK, rfl, hl', hz', hh, hacc⟩, ?_, by simp⟩
        simp only [AnsP, zl, zlL, oc_nil, oc_assoc]; exact Eqv.refl _
    | succ a =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have := F_nv (nms := nms) hA hn
      simpa [Step23, AnsP, zl, oc, optPW] using this
    | max a b =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have rd := rd_max hl hs
      refine ⟨[], .lev a (b :: stk) ps A, by simp, ⟨hA, hK, rfl, rd.1, hz.push hk rd.2, hh, hacc⟩, ?_,
        by simp [bpush]⟩
      simp only [AnsP, zl, zlL, oc_assoc]; exact Eqv.refl _
    | imax a b =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte]
      have rd := rd_imax hl hs
      refine ⟨[], .lev b stk ps A, by simp, ⟨hA, hK, rfl, rd.2, hz, hh, hacc⟩, ?_, by simp⟩
      simp only [AnsP, zl]; exact Eqv.refl _
    | param n =>
      simp (config := {decide := true}) only [tg, tagOf, ↓reduceIte, a20_eq]
      have hid := rdL_param hl hs
      have hna : (na + 1).toNat = na.toNat + 1 := by rw [tn_add (by simp; omega)]; simp
      by_cases h0 : z.toNat = 0
      · have hz0 : (z == 0) = true := by rw [ueq]; simpa using h0
        simp only [hz0, ↓reduceIte]
        cases stk0 hz h0
        refine ⟨_, .lst ps (n :: A), rfl, ⟨hA.new1 hn _ rfl, hK.mono _, rfl, hh.mono _, nl_new hA hid hacc⟩, ?_,
          by simp⟩
        simp only [AnsP, zl, zlL, oc_nil]; exact eqv_move n _ A
      · have hz0 : (z == 0) = false := by rw [ueq]; simpa using h0
        simp only [hz0, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨l', st', rfl, hl', hz'⟩ := pop2 hz h0
        refine ⟨_, .lev l' st' ps (n :: A), rfl,
          ⟨hA.new1 hn _ rfl, hK.mono _, rfl, hl'.mono _, hz'.monoS _, hh.mono _, nl_new hA hid hacc⟩, ?_, by simp⟩
        have := eqv_move n (oc (zl l') (oc (zlL st') (sl ks us ps))) A
        simp only [AnsP, zl, zlL, oc_assoc] at this ⊢; exact this
  · simp only [hn, ↓reduceIte]; exact F_U hA.len

theorem Fin23.pre {s t b : Buf} {P : PropWhen} (h : Fin23 nms (s ++ t) b P) : Fin23 nms s b P := by
  obtain ⟨t2, y, nb, rfl, hl, h2⟩ := h
  exact ⟨t ++ t2, y, nb, by simp, by simpa using hl, by simpa using h2⟩

theorem oc_nil_r (a : Option (List Name)) : oc a (some []) = a := by cases a <;> simp [oc]

theorem y23_run (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) :
    ∀ (n : Nat) (s : Buf) (na : UInt64) (k : Buf) (z m h l acc : UInt64) (σ : SemP),
    R23 nms kb ub ks us (s, na, k, z, m, h, l, acc) σ → k.length + 2 * n < 2 ^ 64 →
    Fin23 nms s (y23 n kb ub s na k z m h l acc) (optPW (AnsP ks us σ)) := by
  intro n
  induction n with
  | zero =>
    intro s _ _ _ _ _ _ _ σ hR _
    cases σ with
    | lst => exact F_U hR.1.len
    | lev => exact F_U hR.1.len
  | succ n ih =>
    intro s na k z m h l acc σ hR hk
    have hS : Step23 nms kb ub ks us s k σ (S23 kb ub s na k z m h l acc) := by
      cases σ with
      | lst ps A => have hm : m = 0 := hR.2.2.1; subst hm; exact step23_lst hI hkb hR
      | lev lv stk ps A => have hm : m = 1 := hR.2.2.1; subst hm; exact step23_lev (by omega) hR
    rw [y23_succ]
    revert hS
    cases S23 kb ub s na k z m h l acc with
    | inl b => intro hS; exact hS
    | inr st =>
      obtain ⟨s', na', k', z', m', h', l', acc'⟩ := st
      rintro ⟨t, σ', hs', hR', hE, hlen⟩
      simp only at hs' hlen
      have := ih s' na' k' z' m' h' l' acc' σ' hR' (by omega)
      rw [optPW_eqv hE] at this
      simp only [G23, Sum.elim_inr]
      subst hs'
      exact this.pre

/-- **`q23` computes `Level.substPW`.** The buffer is the arena, then new nodes, then a trailer `[23, y, nb]`; unless
`y = U`, `y` is a PropWhen node for `substPW ks us pw` and `nb` the node count. -/
theorem q23_ok (hI : Inj nms) (hkb : kb.length + 1 < 2 ^ 64) {s : Buf} {na h : UInt64} {pw : PropWhen}
    (hA : AI s na) (hK : KU nms s kb ub ks us) (hp : PwIn nms s h.toNat pw) :
    Fin23 nms s (q23 kb ub s na h) (Level.substPW ks us pw) := by
  have hs : s.length < 2 ^ 64 := by have := hA.len; omega
  have r0 := (rdx hp.2 hs).1
  unfold q23
  rcases hp.1 with ⟨h20, rfl⟩ | ⟨ns, hns, rfl⟩
  · have t20 : (bget s (3 * h) == 20) = true := by rw [ueq, r0, h20]; rfl
    simp only [t20, ↓reduceIte, Level.substPW, PropWhen.bindZ_never]
    by_cases hn : na < 1099511627776
    · simp only [hn, ↓reduceIte]
      refine ⟨[], h, na + 1, by simp [a20_eq], by simpa using hA.len, fun _ => ⟨?_, ?_⟩⟩
      · simpa using hA.new1 (nalt hn) [23, h, na + 1] rfl
      · simpa using hp.mono [23, h, na + 1]
    · simp only [hn, ↓reduceIte]; exact F_U hA.len
  · have t20 : (bget s (3 * h) == 20) = false := by
      rw [ueq, r0]; cases hns <;> simp_all
    simp only [t20, Bool.false_eq_true, ↓reduceIte]
    by_cases hn : na < 1099511627776
    · simp only [hn, ↓reduceIte]
      have hA1 := hA.new1 (nalt hn) [22, 0, 0] rfl
      have W := w_new hA.1 22 0 0
      have hnil : NlIn nms (s ++ [22, 0, 0]) na.toNat [] := ⟨.nil (by simpa using W.1), by simp; unfold AI at hA; omega⟩
      have := y23_run (ks := ks) (us := us) hI hkb 4294967296 (s ++ [22, 0, 0]) (na + 1) bnew 0 0 h 0 na
        (.lst ns []) ⟨hA1, hK.mono _, rfl, ⟨(hns.mono _ hp.2), by have := hp.2; simp; omega⟩, hnil⟩ (by simp [bnew])
      simp only [AnsP, oc_nil_r] at this
      rw [substPW_ifAllZero, a20_eq]
      exact this.pre
    · simp only [hn, ↓reduceIte]; exact F_U hA.len

end S23

end Depfree
