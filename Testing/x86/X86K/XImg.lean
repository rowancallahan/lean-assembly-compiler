/- The IMAGE of a J program under the J → x86-64 translator (X86K/JX86.lean): ONE BLOCK PER J INSTRUCTION, every J pc
an anchor, nothing dead.  The block of J pc `i` is the translator's own field-level emitter `C.e141` applied to the
J instruction's fields (`jk jA jB jC jop`, Nano/Run/NatEnc.lean) and the offset table; its length is `C.e140` (0:
rejected).  Offsets are prefix sums of the lengths (every block at least one byte, so the layout is injective; past
the end, one byte per J pc).
* `xoffs`, `ztab`, `xblk`, `xcode`, `ximg`; `XWf` (what the translator's pass 1 checks); `XV C I := I = ximg C ∧ XWf C`.
* the emitters write after their buffer (`*_app`) and their lengths (`*_len`). -/
import X86K.XSem
import Nano.Run.GTarget
import Nano.Run.NatEnc
import Nano.Run.JNorm
set_option autoImplicit false
namespace X86K
open Proven.Top JT SimW CallProbe

/-! ## the emitters append -/

@[simp] theorem e133_cat (o o2 : Buf) (u vl : UInt64) : C.e133 (o ++ o2) u vl = o ++ C.e133 o2 u vl := by
  simp [C.e133, bpush]
theorem e133_app (o : Buf) (u vl : UInt64) : C.e133 o u vl = o ++ C.e133 [] u vl := by
  simpa using e133_cat o [] u vl
@[simp] theorem e132_cat (o o2 : Buf) (u vl w : UInt64) : C.e132 (o ++ o2) u vl w = o ++ C.e132 o2 u vl w := by
  simp [C.e132, bpush]
theorem e132_app (o : Buf) (u vl w : UInt64) : C.e132 o u vl w = o ++ C.e132 [] u vl w := by
  simpa using e132_cat o [] u vl w
@[simp] theorem e103_cat (o o2 : Buf) (vl : UInt64) : C.e103 (o ++ o2) vl = o ++ C.e103 o2 vl := by
  simp [C.e103, C.e133, bpush]
theorem e103_app (o : Buf) (vl : UInt64) : C.e103 o vl = o ++ C.e103 [] vl := by
  simpa using e103_cat o [] vl
@[simp] theorem e106_cat (o o2 : Buf) (p t b : UInt64) : C.e106 (o ++ o2) p t b = o ++ C.e106 o2 p t b := by
  simp [C.e106, C.e132, bpush]
theorem e106_app (o : Buf) (p t b : UInt64) : C.e106 o p t b = o ++ C.e106 [] p t b := by
  simpa using e106_cat o [] p t b
@[simp] theorem e107_cat (o o2 : Buf) (p t b f : UInt64) : C.e107 (o ++ o2) p t b f = o ++ C.e107 o2 p t b f := by
  simp [C.e107, C.e132, C.e103, C.e133, bpush]
theorem e107_app (o : Buf) (p t b f : UInt64) : C.e107 o p t b f = o ++ C.e107 [] p t b f := by
  simpa using e107_cat o [] p t b f
@[simp] theorem e108_cat (o o2 : Buf) (t b f : UInt64) : C.e108 (o ++ o2) t b f = o ++ C.e108 o2 t b f := by
  simp [C.e108, C.e132, C.e103, C.e133, bpush]
theorem e108_app (o : Buf) (t b f : UInt64) : C.e108 o t b f = o ++ C.e108 [] t b f := by
  simpa using e108_cat o [] t b f
@[simp] theorem e109_cat (o o2 : Buf) (t b f : UInt64) : C.e109 (o ++ o2) t b f = o ++ C.e109 o2 t b f := by
  simp [C.e109, C.e132, C.e103, C.e133, bpush]
theorem e109_app (o : Buf) (t b f : UInt64) : C.e109 o t b f = o ++ C.e109 [] t b f := by
  simpa using e109_cat o [] t b f
@[simp] theorem e110_cat (o o2 : Buf) (b f : UInt64) : C.e110 (o ++ o2) b f = o ++ C.e110 o2 b f := by
  simp [C.e110, C.e132, C.e103, C.e133, bpush]
theorem e110_app (o : Buf) (b f : UInt64) : C.e110 o b f = o ++ C.e110 [] b f := by
  simpa using e110_cat o [] b f
@[simp] theorem e111_cat (o o2 : Buf) (p x d : UInt64) : C.e111 (o ++ o2) p x d = o ++ C.e111 o2 p x d := by
  simp [C.e111, C.e132, bpush]
theorem e111_app (o : Buf) (p x d : UInt64) : C.e111 o p x d = o ++ C.e111 [] p x d := by
  simpa using e111_cat o [] p x d
@[simp] theorem e112_cat (o o2 : Buf) (p x d vl : UInt64) : C.e112 (o ++ o2) p x d vl = o ++ C.e112 o2 p x d vl := by
  simp [C.e112, C.e111, C.e132, C.e103, C.e133, bpush]
theorem e112_app (o : Buf) (p x d vl : UInt64) : C.e112 o p x d vl = o ++ C.e112 [] p x d vl := by
  simpa using e112_cat o [] p x d vl
@[simp] theorem e113_cat (o o2 : Buf) (x d k : UInt64) : C.e113 (o ++ o2) x d k = o ++ C.e113 o2 x d k := by
  simp [C.e113, C.e111, C.e132, bpush]
theorem e113_app (o : Buf) (x d k : UInt64) : C.e113 o x d k = o ++ C.e113 [] x d k := by
  simpa using e113_cat o [] x d k
@[simp] theorem e114_cat (o o2 : Buf) (c vl : UInt64) : C.e114 (o ++ o2) c vl = o ++ C.e114 o2 c vl := by
  simp [C.e114, C.e103, C.e133, bpush]
theorem e114_app (o : Buf) (c vl : UInt64) : C.e114 o c vl = o ++ C.e114 [] c vl := by
  simpa using e114_cat o [] c vl
@[simp] theorem e115_cat (o o2 : Buf) (y k t : UInt64) : C.e115 (o ++ o2) y k t = o ++ C.e115 o2 y k t := by
  simp [C.e115, C.e132, C.e133, bpush]
theorem e115_app (o : Buf) (y k t : UInt64) : C.e115 o y k t = o ++ C.e115 [] y k t := by
  simpa using e115_cat o [] y k t
@[simp] theorem e116_cat (o o2 : Buf) (t : UInt64) : C.e116 (o ++ o2) t = o ++ C.e116 o2 t := by
  simp [C.e116, C.e132, bpush]
theorem e116_app (o : Buf) (t : UInt64) : C.e116 o t = o ++ C.e116 [] t := by
  simpa using e116_cat o [] t
@[simp] theorem e130_cat (o o2 : Buf) (d s : UInt64) : C.e130 (o ++ o2) d s = o ++ C.e130 o2 d s := by
  simp [C.e130, C.e133, bpush]
theorem e130_app (o : Buf) (d s : UInt64) : C.e130 o d s = o ++ C.e130 [] d s := by
  simpa using e130_cat o [] d s
@[simp] theorem e135_cat (o o2 : Buf) (t vl : UInt64) : C.e135 (o ++ o2) t vl = o ++ C.e135 o2 t vl := by
  simp [C.e135, C.e132, C.e103, C.e133, bpush]
theorem e135_app (o : Buf) (t vl : UInt64) : C.e135 o t vl = o ++ C.e135 [] t vl := by
  simpa using e135_cat o [] t vl
@[simp] theorem e117_cat (o o2 : Buf) (q d g b : UInt64) : C.e117 (o ++ o2) q d g b = o ++ C.e117 o2 q d g b := by
  simp only [C.e117, e115_cat, e112_cat, e106_cat, e111_cat, e114_cat, e107_cat]
theorem e117_app (o : Buf) (q d g b : UInt64) : C.e117 o q d g b = o ++ C.e117 [] q d g b := by
  simpa using e117_cat o [] q d g b
theorem ite_app {c : Prop} [Decidable c] (o a b : Buf) : (if c then o ++ a else o ++ b) = o ++ if c then a else b := by
  split <;> rfl

@[simp] theorem e141_cat (z o o2 : Buf) (i k g b x q : UInt64) : C.e141 z (o ++ o2) i k g b x q = o ++ C.e141 z o2 i k g b x q := by
  simp only [C.e141, e103_cat, e106_cat, e107_cat, e108_cat, e109_cat, e110_cat, e111_cat, e112_cat, e113_cat, e114_cat,
    e116_cat, e117_cat, e130_cat, e135_cat, bpush, List.append_assoc, ite_app]
theorem e141_app (z o : Buf) (i k g b x q : UInt64) : C.e141 z o i k g b x q = o ++ C.e141 z [] i k g b x q := by
  simpa using e141_cat z o [] i k g b x q


/-! ## the emitters' lengths -/
@[simp] theorem e133_len (o : Buf) {u vl : UInt64} : (C.e133 o u vl).length = o.length + 2 := by
  simp [C.e133, bpush]
@[simp] theorem e132_len (o : Buf) {u vl w : UInt64} : (C.e132 o u vl w).length = o.length + 3 := by
  simp [C.e132, bpush]
@[simp] theorem e103_len (o : Buf) {vl : UInt64} : (C.e103 o vl).length = o.length + 4 := by
  simp [C.e103, C.e133, bpush]
@[simp] theorem e106_len (o : Buf) {p t b : UInt64} : (C.e106 o p t b).length = o.length + 3 := by
  simp [C.e106, C.e132, bpush]
@[simp] theorem e107_len (o : Buf) {p t b f : UInt64} : (C.e107 o p t b f).length = o.length + 8 := by
  simp [C.e107, C.e132, C.e103, C.e133, bpush]
@[simp] theorem e108_len (o : Buf) {t b f : UInt64} : (C.e108 o t b f).length = o.length + 9 := by
  simp [C.e108, C.e132, C.e103, C.e133, bpush]
@[simp] theorem e109_len (o : Buf) {t b f : UInt64} : (C.e109 o t b f).length = o.length + 8 := by
  simp [C.e109, C.e132, C.e103, C.e133, bpush]
@[simp] theorem e110_len (o : Buf) {b f : UInt64} : (C.e110 o b f).length = o.length + 12 := by
  simp [C.e110, C.e132, C.e103, C.e133, bpush]
@[simp] theorem e111_len (o : Buf) {p x d : UInt64} : (C.e111 o p x d).length = o.length + 3 := by
  simp [C.e111, C.e132, bpush]
@[simp] theorem e112_len (o : Buf) {p x d vl : UInt64} : (C.e112 o p x d vl).length = o.length + 7 := by
  simp [C.e112, C.e111, C.e132, C.e103, C.e133, bpush]
@[simp] theorem e113_len (o : Buf) {x d k : UInt64} : (C.e113 o x d k).length = o.length + 4 := by
  simp [C.e113, C.e111, C.e132, bpush]
@[simp] theorem e114_len (o : Buf) {c vl : UInt64} : (C.e114 o c vl).length = o.length + 6 := by
  simp [C.e114, C.e103, C.e133, bpush]
@[simp] theorem e115_len (o : Buf) {y k t : UInt64} : (C.e115 o y k t).length = o.length + 5 := by
  simp [C.e115, C.e132, C.e133, bpush]
@[simp] theorem e116_len (o : Buf) {t : UInt64} : (C.e116 o t).length = o.length + 3 := by
  simp [C.e116, C.e132, bpush]
@[simp] theorem e130_len (o : Buf) {d s : UInt64} : (C.e130 o d s).length = o.length + 4 := by
  simp [C.e130, C.e133, bpush]
@[simp] theorem e135_len (o : Buf) {t vl : UInt64} : (C.e135 o t vl).length = o.length + 12 := by
  simp [C.e135, C.e132, C.e103, C.e133, bpush]
@[simp] theorem e117_len (o : Buf) {q d g b : UInt64} : (C.e117 o q d g b).length = o.length + 150 := by
  simp only [C.e117, e115_len, e112_len, e106_len, e111_len, e114_len, e107_len]

theorem len_ite {c : Prop} [Decidable c] (a b : Buf) : (if c then a else b).length = if c then a.length else b.length := by
  split <;> rfl

/-- a block's length does not depend on the offset table -/
theorem e141_len_z (z z' o : Buf) (i k g b x q : UInt64) :
    (C.e141 z o i k g b x q).length = (C.e141 z' o i k g b x q).length := by
  simp only [C.e141, e103_len, e106_len, e107_len, e108_len, e109_len, e110_len, e111_len, e112_len, e113_len, e114_len,
    e116_len, e117_len, e130_len, e135_len, bpush, List.length_append, List.length_cons, List.length_nil, len_ite]

/-! ## the image -/

/-- the hardware register of J register `r` (16: not mapped) -/
def xReg (r : Nat) : Nat := (C.e101 r.toUInt64).toNat

/-- the validity of the J instruction `j` at J pc `i` of `n` (the translator's `e140`, ≠ 0) -/
def xok (n i : Nat) (j : J) : Prop := C.e140 n.toUInt64 i.toUInt64 (jk j) (jA j) (jB j) (jC j) (jop j) ≠ 0

/-- the block of J instruction `j` at J pc `i`, offset table `z` -/
def xb (z : Buf) (i : Nat) (j : J) : Buf := C.e141 z [] i.toUInt64 (jk j) (jA j) (jB j) (jC j) (jop j)

/-- the length of the block at J pc `i` (at least 1; 1 past the end) -/
def lenAt (C : List J) (i : Nat) : Nat :=
  match C[i]? with
  | some j => max 1 (xb [] i j).length
  | none => 1

/-- **the byte offset of J pc `p`** -/
def xoffs (C : List J) : Nat → Nat
  | 0 => 0
  | p + 1 => xoffs C p + lenAt C p

/-- the offset table (the translator's pass 1) -/
def ztab (C : List J) : Buf := (List.range (C.length + 1)).map fun i => (xoffs C i).toUInt64

/-- the block of J pc `i` -/
def xblk (C : List J) (i : Nat) : Buf :=
  match C[i]? with
  | some j => xb (ztab C) i j
  | none => []

/-- **the code** -/
def xcode (C : List J) : Buf := (List.range C.length).flatMap (xblk C)

theorem lenAt_pos (C : List J) (i : Nat) : 0 < lenAt C i := by
  unfold lenAt; split <;> omega

theorem xoffs_mono (C : List J) {p q : Nat} (h : p < q) : xoffs C p < xoffs C q := by
  induction q with
  | zero => omega
  | succ q ih =>
    have := lenAt_pos C q
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | rfl
    · have := ih h'; simp only [xoffs]; omega
    · simp only [xoffs]; omega

theorem xoffs_inj (C : List J) {p q : Nat} (h : xoffs C p = xoffs C q) : p = q := by
  rcases Nat.lt_trichotomy p q with h' | h' | h'
  · have := xoffs_mono C h'; omega
  · exact h'
  · have := xoffs_mono C h'; omega

open Classical in
/-- the J pc at offset `a` -/
noncomputable def xun (C : List J) (a : Nat) : Nat := if h : ∃ p, xoffs C p = a then Classical.choose h else 0

theorem xinv (C : List J) (p : Nat) : xun C (xoffs C p) = p := by
  have h : ∃ q, xoffs C q = xoffs C p := ⟨p, rfl⟩
  unfold xun; rw [dite_eq_left_of_eq_true (eq_true h)]
  exact xoffs_inj C (Classical.choose_spec h)

/-- **the image**: every J pc an anchor, nothing dead -/
noncomputable def ximg (C : List J) : Img where
  code := bs (xcode C)
  ly := ⟨xoffs C, xun C, xinv C⟩
  vis := fun _ => True
  dead := fun _ _ => False

/-- **what the translator checks** -/
structure XWf (C : List J) : Prop where
  pos : 0 < C.length
  small : C.length ≤ 262144
  ok : ∀ (i : Nat) (j : J), C[i]? = some j → xok C.length i j
  size : xoffs C C.length < 2 ^ 30
  jok : ∀ j ∈ C, SimW.JOK j

/-- **the image relation of the x86-64 target** -/
def XV (C : List J) (I : Img) : Prop := I = ximg C ∧ XWf C

/-! ## the code, block by block -/

theorem pos_ite {c : Prop} [Decidable c] {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < if c then a else b := by
  split <;> assumption

theorem xb_pos (z : Buf) (i : Nat) (j : J) : 0 < (xb z i j).length := by
  simp only [xb, C.e141, e103_len, e106_len, e107_len, e108_len, e109_len, e110_len, e111_len, e112_len, e113_len,
    e114_len, e116_len, e117_len, e130_len, e135_len, bpush, List.length_append, List.length_cons, List.length_nil, len_ite]
  repeat' apply pos_ite
  all_goals omega

theorem xblk_len (C : List J) (i : Nat) (h : i < C.length) : (xblk C i).length = lenAt C i := by
  unfold xblk lenAt
  rw [List.getElem?_eq_getElem h]
  simp only
  have := xb_pos (ztab C) i C[i]
  rw [show (xb [] i C[i]).length = (xb (ztab C) i C[i]).length from e141_len_z _ _ _ _ _ _ _ _ _]
  omega

/-- the code of the first `m` J instructions -/
def xcodeTo (C : List J) (m : Nat) : Buf := (List.range m).flatMap (xblk C)

theorem xcodeTo_succ (C : List J) (m : Nat) : xcodeTo C (m + 1) = xcodeTo C m ++ xblk C m := by
  simp [xcodeTo, List.range_succ, List.flatMap_append]

theorem xcodeTo_len (C : List J) : ∀ m, m ≤ C.length → (xcodeTo C m).length = xoffs C m
  | 0, _ => rfl
  | m + 1, h => by rw [xcodeTo_succ, List.length_append, xcodeTo_len C m (by omega), xblk_len C m (by omega)]; rfl

theorem xcode_len (C : List J) : (xcode C).length = xoffs C C.length := xcodeTo_len C C.length (Nat.le_refl _)

/-- the code = the first `i` blocks ++ block `i` ++ the rest -/
theorem xcode_split (C : List J) (i : Nat) (h : i < C.length) :
    ∃ rest, xcode C = xcodeTo C i ++ xblk C i ++ rest := by
  have e : ∀ k, i + 1 + k ≤ C.length → ∃ rest, xcodeTo C (i + 1 + k) = xcodeTo C i ++ xblk C i ++ rest := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], by rw [Nat.add_zero, xcodeTo_succ, List.append_nil]⟩
    | succ k ih =>
      intro hk
      obtain ⟨r, hr⟩ := ih (by omega)
      exact ⟨r ++ xblk C (i + 1 + k), by rw [show i + 1 + (k + 1) = i + 1 + k + 1 by omega, xcodeTo_succ, hr]; simp⟩
  obtain ⟨r, hr⟩ := e (C.length - (i + 1)) (by omega)
  exact ⟨r, by rw [← hr, show i + 1 + (C.length - (i + 1)) = C.length by omega]; rfl⟩

/-- **byte `k` of block `i` is byte `xoffs C i + k` of the code** -/
theorem xcode_get (C : List J) (i : Nat) (h : i < C.length) (k : Nat) (hk : k < (xblk C i).length) :
    (xcode C)[xoffs C i + k]? = (xblk C i)[k]? := by
  obtain ⟨r, hr⟩ := xcode_split C i h
  rw [hr, ← xcodeTo_len C i (by omega), List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hk]

end X86K
