/- Nano/Lexer/TypSum: types whose constructors have fields in the types stage: where the fields of a constructor stand (`t372`), and the words of
a value around them (`t373` to `t376`, Typ.lean, against `zer`, `conA`, `conZ`, TypSpec.lean). -/
import Nano.Lexer.TypPart
namespace TypSound
open C DsSpec TypSpec
variable {t u : Buf} {ss : List S} {P : List UInt64} {ds : List D}

/-! ### rows -/
/-- rows up to the place `v` and from there on -/
theorem Rows.cut {α} {R : α → UInt64 → UInt64 → Prop} (hu : u.length < 33554432) : ∀ {l : List α} {a b : UInt64} (k : Nat), Rows R u a b l → k ≤ l.length →
    ∀ v : UInt64, v.toNat = a.toNat + 2 * k → Rows R u a v (l.take k) ∧ Rows R u v b (l.drop k)
  | l, a, b, 0, H, _, v, hv => by
    have : v = a := UInt64.toNat_inj.1 (by omega)
    subst this; exact ⟨.nil, H⟩
  | [], _, _, k + 1, _, h, _, _ => by simp at h
  | f :: l, a, b, k + 1, H, h, v, hv => by
    cases H with | cons h1 h2 h3 =>
    have a2 : (a + 2).toNat = a.toNat + 2 := by
      have := h1.lt; simp only [List.length_cons, List.length_nil] at this; rw [toU (by simp; omega)]; rfl
    obtain ⟨g1, g2⟩ := Rows.cut hu k h3 (by simpa using h) v (by omega)
    exact ⟨.cons h1 h2 g1, g2⟩
theorem Rows.map {α β} {R : α → UInt64 → UInt64 → Prop} {R' : β → UInt64 → UInt64 → Prop} {g : α → β} (hR : ∀ f x p, R f x p → R' (g f) x p) {l a b} (H : Rows R u a b l) : Rows R' u a b (l.map g) := by
  induction H with
  | nil => exact .nil
  | cons h1 h2 _ ih => exact .cons h1 (hR _ _ _ h2) ih
theorem Rows.tys {l a b} (H : Rows (FldR t ss P) u a b l) : Rows (ParR P) u a b (l.map (·.ty)) := H.map fun _ _ _ h => h.2.2.1
theorem At.one {p : Nat} {a b : UInt64} (h : At u p [a]) (h' : At u p [b]) : a = b := by
  have h := h.get 0 (by simp); rw [h'.get 0 (by simp)] at h; exact h.symm
theorem at_sum (l : List Nat) (i : Nat) : (l.take (i + 1)).sum = (l.take i).sum + l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i with
    | zero => simp
    | succ i => simp only [List.take_succ_cons, List.sum_cons, ih i, List.getD_cons_succ]; omega
theorem sum_le (l : List Nat) (i : Nat) : (l.take i).sum ≤ l.sum := by
  have := congrArg List.sum (List.take_append_drop i l); rw [List.sum_append] at this; omega

/-! ### the constructors of a type -/
theorem cends_len (b : Nat) (cs : List W) (ar : List Nat) : (cends b cs ar).length = cs.length := by
  induction cs generalizing b ar with
  | nil => rfl
  | cons c cs ih => simp only [cends, List.length_cons, ih]
theorem cends_at {b : Nat} {cs : List W} {ar : List Nat} {k : Nat} {c : W} (h : cs[k]? = some c) : (cends b cs ar)[k]? = some (c, b + 2 * (ar.take (k + 1)).sum) := by
  induction cs generalizing b ar k with
  | nil => simp at h
  | cons d cs ih =>
    cases k with
    | zero => simp at h; subst h; cases ar <;> simp [cends]
    | succ k =>
      simp only [cends, List.getElem?_cons_succ] at h ⊢
      rw [ih h]; cases ar with
      | nil => simp
      | cons a ar => simp only [List.headD_cons, List.tail_cons, List.take_succ_cons, List.sum_cons]; congr 2; omega
theorem isM_lt {c : Nat} (h : isM ss c = true) : 4 ≤ c := by
  rcases Nat.lt_or_ge c 4 with h' | h'
  · simp [isM, row, h'] at h
  · exact h'
/-- what stands in the row of a type with constructors -/
theorem TyR.ctr (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) : ∃ s a b f e, row ss c = some s ∧ s.ctrs ≠ [] ∧ flds ss c = s.flds.tail ∧ nc ss c = s.ctrs.length ∧
    At u (p.toNat + 4) [a, b] ∧ 10 ≤ a.toNat ∧ Rows (FldR t ss P) u a b s.flds.tail ∧ At u (p.toNat + 10) [f, e, knd s] ∧ 10 ≤ f.toNat ∧ Rows (CtrR t) u f e (cends a.toNat s.ctrs s.ars) ∧ s.ctrs.length ≤ 62 ∧
    s.flds.tail.length = s.ars.sum := by
  obtain ⟨s, -, -, r, a, a0, f, e, h1, -, h3, h4, h5, h6, -, h7, -⟩ := h.en Wd (isM_lt hM)
  have cs : s.ctrs ≠ [] := by simpa [isM, r] using hM
  have fl : flds ss c = s.flds.tail := by simp [flds, r, cs]
  obtain ⟨q, x, k, a', b, a0', a1, a2, a3, g1, g2, g3, -⟩ := h.trow Wd
  have g4 : At u (p.toNat + 4) [a', b] := At.left (b := [a0', a1, a2, a3]) (At.right (a := [q, x, k, p]) g1)
  have := At.one h1 (At.left (b := [b]) g4); subst this
  exact ⟨s, a, b, f, e, r, cs, fl, by simp [nc, r], g4, g2, fl ▸ g3, h3, h4, h5, h6, h7 cs⟩
theorem step (f y : UInt64) : f + (y + 1) * 2 - 1 = f + y * 2 + 1 := by grind
/-- `t372`: where the fields of the constructor `x` start -/
theorem t372_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) {s : S} (r : row ss c = some s) {x : Nat} (hx : x ≤ nc ss c) :
    (t372 u p (UInt64.ofNat x)).toNat = (bget u (p + 4)).toNat + 2 * (s.ars.take x).sum := by
  obtain ⟨s', a, b, f, e, r', -, -, n, A, -, -, B, hf, R, h62, -⟩ := h.ctr Wd hM
  rw [r] at r'; injection r' with r'; subst r'
  rw [n] at hx
  have a4 : bget u (p + 4) = a := by simpa using A.rdo (k := 4) hu (by simp)
  have b10 : bget u (p + 10) = f := by simpa using B.rdo (k := 10) hu (by simp)
  have x0 : (UInt64.ofNat x = 0) ↔ x = 0 := by rw [← UInt64.toNat_inj]; simp; omega
  simp only [t372, beq_iff_eq, x0, a4, b10]
  cases x with
  | zero => simp
  | succ k =>
    simp only [Nat.add_one_ne_zero, ite_false]
    obtain ⟨c', hc'⟩ : ∃ c', s.ctrs[k]? = some c' := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have L := R.lt hu; rw [cends_len] at L
    have fl := L.2 (by intro h; have := congrArg List.length h; rw [cends_len] at this; simp at this; rw [this] at hx; simp at hx)
    have xn : (UInt64.ofNat (k + 1)).toNat = k + 1 := by simp; omega
    have k2 : (UInt64.ofNat (2 * k)).toNat = 2 * k := by simp; omega
    have fk : (f + UInt64.ofNat (2 * k)).toNat = f.toNat + 2 * k := by rw [toU (by omega), k2]
    obtain ⟨y, q, C, ⟨-, -, D⟩, -⟩ := R.at hu (cends_at hc') _ fk
    have := C.rd hu 1 (by simp)
    have ee : f + UInt64.ofNat (k + 1) * 2 - 1 = f + UInt64.ofNat (2 * k) + 1 := by
      have : UInt64.ofNat (k + 1) = UInt64.ofNat k + 1 := by simp
      have h2 : UInt64.ofNat (2 * k) = UInt64.ofNat k * 2 := by rw [Nat.mul_comm]; simp
      rw [this, h2]; exact step _ _
    rw [ee, this]; exact D

/-! ### the zeros -/
theorem t314_ok {k : Nat} (hk : k ≤ 62) (o : W) : t314 (UInt64.ofNat k) o = o ++ 5 :: LexSpec.le8 k := by
  have e : LexSpec.le8 k = [UInt64.ofNat k, 0, 0, 0, 0, 0, 0, 0] := by
    have : ∀ k ≤ 62, LexSpec.le8 k = [UInt64.ofNat k, 0, 0, 0, 0, 0, 0, 0] := by decide
    exact this k hk
  rw [e]; simp [t314, t260, bpush]
theorem t315_ok {k : Nat} (hk : k ≤ 62) (o : W) : t315 (UInt64.ofNat k) o = o ++ ctrW k := by
  have : ∀ o : W, t260 6 211114822736902 o = o ++ ([6] ++ UID ++ [6]) := fun o => by simp [t260, bpush]; decide
  simp [t315, this, t314_ok hk, ctrW, bpush, UID]
theorem t373_ok (hu : u.length < 33554432) : ∀ (ws : W) (n : Nat) (a b : UInt64) (z : Bool) (o : W), ws.length < n → At u a.toNat ws → b.toNat = a.toNat + ws.length →
    t373 n u a b (if z then 1 else 0) o = o ++ zer z ws
  | [], n + 1, a, b, z, o, _, _, hb => by
    have : ¬ a < b := by rw [UInt64.lt_iff_toNat_lt]; simp at hb; omega
    simp [t373, this, zer]
  | _, 0, _, _, _, _, h, _, _ => by omega
  | [w], n + 1, a, b, true, o, hn, A, hb => by
    have L := A.lt; simp only [List.length_cons, List.length_nil] at L hn hb
    have a1 : (a + 1).toNat = a.toNat + 1 := by rw [toU (by simp; omega)]; rfl
    have a2 : (a + 2).toNat = a.toNat + 2 := by rw [toU (by simp; omega)]; rfl
    have E : ∀ (m : Nat) (c s : UInt64), b.toNat ≤ c.toNat → t373 m u c b s o = o := fun m c s h => by
      have : ¬ c < b := by rw [UInt64.lt_iff_toNat_lt]; omega
      cases m <;> simp [t373, this]
    simp only [t373, ite_true, E n (a + 1) _ (by omega), E n (a + 2) _ (by omega), zer, ite_self]; simp
  | w :: c :: ws, n + 1, a, b, true, o, hn, A, hb => by
    have L := A.lt; simp only [List.length_cons] at L hn hb
    have ab : a < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    have a1 : (a + 1).toNat = a.toNat + 1 := by rw [toU (by simp; omega)]; rfl
    have a2 : (a + 2).toNat = a.toNat + 2 := by rw [toU (by simp; omega)]; rfl
    have w0 := A.rd0 (by simp); simp only [List.getD_cons_zero] at w0
    have I1 := t373_ok hu (c :: ws) n (a + 1) b false o (by simp; omega) (by rw [a1]; exact At.right (a := [w]) A) (by simp; omega)
    have I2 := t373_ok hu ws n (a + 2) b true o (by omega) (by rw [a2]; exact At.right (a := [w, c]) A) (by omega)
    simp only [ite_true, Bool.false_eq_true, ite_false] at I1 I2
    simp only [t373, ab, ite_true, w0, beq_iff_eq, I1, I2, zer]; split <;> simp
  | w :: ws, n + 1, a, b, false, o, hn, A, hb => by
    have L := A.lt; simp only [List.length_cons] at L hn hb
    have ab : a < b := by rw [UInt64.lt_iff_toNat_lt]; omega
    have a1 : (a + 1).toNat = a.toNat + 1 := by rw [toU (by simp; omega)]; rfl
    have w0 := A.rd0 (by simp); simp only [List.getD_cons_zero] at w0
    have IH := fun z o => t373_ok hu ws n (a + 1) b z o (by omega) (by rw [a1]; exact At.right (a := [w]) A) (by omega)
    simp only [t373, ab, ite_true, w0, beq_iff_eq]
    · by_cases w1 : w = 256
      · have T := t315_ok (k := 0) (by omega) o
        have := IH true (t315 0 o)
        simp only [ite_true] at this
        simp only [w1, ite_true, Bool.false_eq_true, ite_false, show ¬ ((0 : UInt64) = 1) by decide, zer, H, this]
        rw [show t315 0 o = o ++ ctrW 0 from T, List.append_assoc]
      · have := IH false (bpush o w)
        simp only [Bool.false_eq_true, ite_false] at this
        simp only [w1, ite_false, Bool.false_eq_true, show ¬ ((0 : UInt64) = 1) by decide, zer, H, this]; simp [bpush]
theorem zeroW_eq (c : Nat) : zeroW ss c = zer false (valT ss c) := rfl
theorem t374_ok (hu : u.length < 33554432) (Wd : World t ss P u) : ∀ (l : List Fld) (n : Nat) (a b : UInt64) (o : W), l.length < n → Rows (FldR t ss P) u a b l →
    t374 n u a b o = o ++ (l.map (·.ty)).flatMap fun c => [15] ++ zeroW ss c
  | [], n + 1, a, b, o, _, H => by cases H; simp [t374]
  | _, 0, _, _, _, h, _ => by omega
  | f :: l, n + 1, a, b, o, hn, H => by
    have L := H.lt hu
    cases H with | cons h1 h2 h3 =>
    obtain ⟨q, x', k', a', b', a0, a1, a2, a3, r1, -, -, -, r2, -, -, r3, r4, r5⟩ := h2.2.2.1.trow Wd
    have ab : a < b := by rw [UInt64.lt_iff_toNat_lt]; simp only [List.length_cons] at L; omega
    have w1 := h1.rd hu 1 (by simp); have w7 := r1.rd hu 7 (by simp); have w8 := r1.rd hu 8 (by simp)
    simp only [List.getD_cons_succ, List.getD_cons_zero, UInt64.reduceToNat] at w1 w7 w8
    simp only [t374, ab, ite_true, w1, w7, w8]
    have := t373_ok hu (valT ss f.ty) 16777216 a1 a2 false (bpush o 15) (by omega) r2 r3
    simp only [Bool.false_eq_true, ite_false] at this
    rw [this, t374_ok hu Wd l n (a + 2) b _ (by simp at hn; omega) h3]
    simp [bpush, zeroW_eq]

/-! ### the words around the fields -/
theorem kd_gt {c : Nat} (hM : isM ss c = true) : 2 < kd ss c ↔ isSum ss c = false := by
  unfold kd isSum; unfold isM at hM
  cases r : row ss c with
  | none => simp [r] at hM
  | some s =>
    have cs : s.ctrs ≠ [] := by simpa [r] using hM
    simp only [knd, cs, ite_false]
    by_cases f : s.flds = []
    · simp only [f, ite_true]; cases s.eq <;> simp
    · simp only [f, ite_false]; cases s.opt <;> simp [cs, f]
theorem ar_sum (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) {x : Nat} (hx : arity ss c x ≠ 0) : isSum ss c = true := by
  obtain ⟨s, _, _, _, _, r, cs, -, -, -, -, -, -, -, -, -, hs⟩ := h.ctr Wd hM
  have := sum_le s.ars (x + 1); rw [at_sum] at this
  simp only [arity, r] at hx
  have f : s.flds ≠ [] := fun e => by rw [e] at hs; simp only [List.tail_nil, List.length_nil] at hs; omega
  simp [isSum, r, cs, f]
theorem isSum_isM {c : Nat} (h : isSum ss c = true) : isM ss c = true := by
  unfold isSum at h; unfold isM; split at h <;> simp_all
/-- the field rows of the constructor `x`: those before, its own, those after -/
theorem ctr_rows (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) {x : Nat} (hx : x < nc ss c) :
    let fs := bget u (p + 4); let m := t372 u p (UInt64.ofNat x); let e := t372 u p (UInt64.ofNat x + 1); let b := bget u (p + 5)
    ∃ l0 l1 l2, Rows (FldR t ss P) u fs m l0 ∧ Rows (FldR t ss P) u m e l1 ∧ Rows (FldR t ss P) u e b l2 ∧
      l0.map (·.ty) = part ss c x 0 ∧ l1.map (·.ty) = part ss c x 1 ∧ l2.map (·.ty) = part ss c x 2 ∧ l1.length = arity ss c x ∧ l0.length + l1.length + l2.length < 16777216 := by
  obtain ⟨s, a, b, f, e, r, -, -, n, A, -, R, -, -, -, h62, hs⟩ := h.ctr Wd hM
  have T0 := t372_ok hu Wd h hM r (Nat.le_of_lt hx)
  have T1 := t372_ok hu Wd h hM r (x := x + 1) hx
  have x1 : UInt64.ofNat (x + 1) = UInt64.ofNat x + 1 := by simp
  rw [x1, at_sum] at T1
  have a4 : bget u (p + 4) = a := by simpa using A.rdo (k := 4) hu (by simp)
  have a5 : bget u (p + 5) = b := by simpa using (At.right (a := [a]) A).rdo (k := 5) hu (by simp)
  simp only [a4, a5] at T0 T1 ⊢
  have s1 := sum_le s.ars (x + 1); rw [at_sum] at s1
  obtain ⟨R0, R'⟩ := R.cut hu (s.ars.take x).sum (by omega) _ T0
  obtain ⟨R1, R2⟩ := R'.cut hu (s.ars.getD x 0) (by rw [List.length_drop]; omega) (t372 u p (UInt64.ofNat x + 1)) (by omega)
  have FL := R.lt hu
  refine ⟨_, _, _, R0, R1, R2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [part, r, List.map_take]
  · simp [part, r, List.map_take, List.map_drop]
  · simp only [part, r, List.map_drop, List.drop_drop]; simp
  · simp only [arity, r, List.length_take, List.length_drop]; omega
  · simp only [List.length_take, List.length_drop]
    by_cases h : s.flds.tail = []
    · rw [h]; simp
    · have := FL.2 h; omega
theorem Rows.nil_iff {α} {R : α → UInt64 → UInt64 → Prop} {l : List α} {a b : UInt64} (hu : u.length < 33554432) (H : Rows R u a b l) : a = b ↔ l.length = 0 := by
  have := (H.lt hu).1; rw [← UInt64.toNat_inj]; omega
theorem t375_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) {x : Nat} (hx : x < nc ss c) (o : W) :
    t375 u p (UInt64.ofNat x) o = o ++ conA ss c x := by
  have x62 : x ≤ 62 := by obtain ⟨_, _, _, _, _, _, _, _, n, _, _, _, _, _, _, h62, _⟩ := h.ctr Wd hM; omega
  obtain ⟨l0, l1, l2, R0, R1, R2, p0, p1, p2, ar, ll⟩ := ctr_rows hu Wd h hM hx
  have K := kd_gt hM
  simp only [t375, t311_ok hu Wd (.inr h), K]
  unfold conA
  cases hs : isSum ss c with
  | false => simp [t315_ok x62]
  | true =>
    simp only [Bool.true_eq_false, ite_false, ite_true, beq_iff_eq, R1.nil_iff hu, ar, t315_ok x62, t374_ok hu Wd l0 16777216 _ _ _ (by omega) R0, p0]
    by_cases a0 : arity ss c x = 0 <;> simp [a0, bpush]
theorem t376_ok (hu : u.length < 33554432) (Wd : World t ss P u) {c : Nat} {p : UInt64} (h : TyR P c p) (hM : isM ss c = true) {x : Nat} (hx : x < nc ss c) (o : W) :
    t376 u p (UInt64.ofNat x) o = o ++ conZ ss c x := by
  obtain ⟨l0, l1, l2, R0, R1, R2, p0, p1, p2, ar, ll⟩ := ctr_rows hu Wd h hM hx
  have K := kd_gt hM
  simp only [t376, t311_ok hu Wd (.inr h), K]
  unfold conZ
  cases hs : isSum ss c with
  | false => simp
  | true => simp [t374_ok hu Wd l2 16777216 _ _ _ (by omega) R2, p2, bpush]
end TypSound
