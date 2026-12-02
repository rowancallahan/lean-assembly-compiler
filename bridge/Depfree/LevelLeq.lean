import Depfree.LevelSimp

/-! DEPFREE M1, the G5 pilot: con-leche's `Level.leqCore` (mutual, branching recursion) as an explicit-stack machine.

Pilot scope: every arm of `leqCore`/`rest` except the `imax` ones (`imaxRules`, `byCases` and the `imax`/`imax`
shortcut): an `imax` arm makes the machine stop with `U` (undetermined; partial refinement allows it).

Machine state: mode `m` (0 evaluate the task `(l, r, e, f)`, 1 return the value `v`), the task (level nodes `l`, `r`
of arena `s`, `e` = diff + 2^63, `f` = con-leche's fuel), the stack top `z`. The stack is an append-only list of
6-word frames in `k` (frame at word `z - 1`: kind 0 AND / 1 OR, pending `l`, `r`, `e`, `f`, parent `z`); `z = 0` is
the empty stack. Results: 0/1, or `U`. -/

set_option linter.unusedVariables false

-- nk:begin
def y8 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, s, k, z, m, l, r, e, f, v => 18446744073709551615
  | n + 1, s, k, z, m, l, r, e, f, v =>
    if m == 0 then
      (if f == 0 then 18446744073709551615 else
      let a := bget s (3 * l);
      let b := bget s (3 * r);
      let q := (if a == 0 then (if e < 9223372036854775808 then 0 else 1) else 0);
      let w := (if b == 0 then (if e < 9223372036854775808 then 1 else 0) else 0);
      let g := f - 1;
      if q == 1 then y8 n s k z 1 l r e f 1 else
      if w == 1 then y8 n s k z 1 l r e f 0 else
      if a == 4 then
        (if b == 4 then
          (let t := (if bget s (3 * l + 1) == bget s (3 * r + 1) then (if e < 9223372036854775808 then 0 else 1) else 0);
            y8 n s k z 1 l r e f t)
        else if b == 0 then y8 n s k z 1 l r e f 0
        else if b == 1 then y8 n s k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y8 n s (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) z) (bsize k + 1)
            0 l (bget s (3 * r + 1)) e g v
        else 18446744073709551615)
      else if a == 0 then
        (if b == 4 then (let t := (if e < 9223372036854775808 then 0 else 1); y8 n s k z 1 l r e f t)
        else if b == 1 then y8 n s k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y8 n s (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) z) (bsize k + 1)
            0 l (bget s (3 * r + 1)) e g v
        else 18446744073709551615)
      else if a == 1 then y8 n s k z 0 (bget s (3 * l + 1)) r (e - 1) g v
      else if b == 1 then y8 n s k z 0 l (bget s (3 * r + 1)) (e + 1) g v
      else if a == 2 then
        y8 n s (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) z) (bsize k + 1)
          0 (bget s (3 * l + 1)) r e g v
      else 18446744073709551615)
    else
      (if v == 18446744073709551615 then 18446744073709551615 else
      if z == 0 then v else
      let c := bget k (z - 1);
      if c == 0 then
        (if v == 1 then y8 n s k (bget k (z + 4)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v
        else y8 n s k (bget k (z + 4)) 1 l r e f 0)
      else
        (if v == 1 then y8 n s k (bget k (z + 4)) 1 l r e f 1
        else y8 n s k (bget k (z + 4)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v))
-- nk:end

/-! ## Proof: `y8` refines `leqCore` (partial refinement)

* `S8` is one iteration of `y8` (`y8_succ`: `y8 (n+1) = G8 n s ∘ S8`), so no `split` of the loop body is needed.
* Semantic machine: a state is a task `(l, r, d, f)` or a returned verdict, over a frame list; `K` runs the
  frames on a result (an AND frame continues on `true`, an OR frame on `false`; `none` absorbs), and
  `Ans` is the final answer. Every non-aborting step preserves `Ans`.
* `R8` relates an nk state to a semantic one (`LvIn` for task nodes, `Dec` for the biased diff, `StkAt` for the
  frame list in the append-only buffer `k`). `step_ret`/`step_eval` are the one-step simulation, `y8_run` the
  induction on the loop fuel, `y8_sound` the headline. -/

namespace Depfree
open ConLeche

abbrev St8 := Buf × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64

def C8 (k : Buf) (z m l r e f v : UInt64) : UInt64 ⊕ St8 := .inr (k, z, m, l, r, e, f, v)

/-- one iteration of `y8`: a final value, or the next state -/
def S8 (s k : Buf) (z m l r e f v : UInt64) : UInt64 ⊕ St8 :=
    if m == 0 then
      (if f == 0 then .inl U else
      let a := bget s (3 * l);
      let b := bget s (3 * r);
      let q := (if a == 0 then (if e < 9223372036854775808 then 0 else 1) else 0);
      let w := (if b == 0 then (if e < 9223372036854775808 then 1 else 0) else 0);
      let g := f - 1;
      if q == 1 then C8 k z 1 l r e f 1 else
      if w == 1 then C8 k z 1 l r e f 0 else
      if a == 4 then
        (if b == 4 then
          (let t := (if bget s (3 * l + 1) == bget s (3 * r + 1) then (if e < 9223372036854775808 then 0 else 1) else 0);
            C8 k z 1 l r e f t)
        else if b == 0 then C8 k z 1 l r e f 0
        else if b == 1 then C8 k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          C8 (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) z) (bsize k + 1)
            0 l (bget s (3 * r + 1)) e g v
        else .inl U)
      else if a == 0 then
        (if b == 4 then (let t := (if e < 9223372036854775808 then 0 else 1); C8 k z 1 l r e f t)
        else if b == 1 then C8 k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          C8 (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) z) (bsize k + 1)
            0 l (bget s (3 * r + 1)) e g v
        else .inl U)
      else if a == 1 then C8 k z 0 (bget s (3 * l + 1)) r (e - 1) g v
      else if b == 1 then C8 k z 0 l (bget s (3 * r + 1)) (e + 1) g v
      else if a == 2 then
        C8 (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) z) (bsize k + 1)
          0 (bget s (3 * l + 1)) r e g v
      else .inl U)
    else
      (if v == 18446744073709551615 then .inl U else
      if z == 0 then .inl v else
      let c := bget k (z - 1);
      if c == 0 then
        (if v == 1 then C8 k (bget k (z + 4)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v
        else C8 k (bget k (z + 4)) 1 l r e f 0)
      else
        (if v == 1 then C8 k (bget k (z + 4)) 1 l r e f 1
        else C8 k (bget k (z + 4)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v))

def G8 (n : Nat) (s : Buf) : UInt64 ⊕ St8 → UInt64 :=
  Sum.elim id (fun q => y8 n s q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2)

theorem y8_succ (n : Nat) (s k : Buf) (z m l r e f v : UInt64) :
    y8 (n + 1) s k z m l r e f v = G8 n s (S8 s k z m l r e f v) := by
  simp only [y8, S8, C8]
  simp only [apply_ite (G8 n s)]
  simp only [G8, Sum.elim_inl, Sum.elim_inr, id, U]
structure Fr where
  isAnd : Bool
  l : Level
  r : Level
  d : Int
  f : Nat

def K : List Fr → Option Bool → Option Bool
  | [], o => o
  | _ :: _, none => none
  | fr :: st, some b =>
    if fr.isAnd then (if b then K st (Level.leqCore fr.f fr.l fr.r fr.d) else K st (some false))
    else (if b then K st (some true) else K st (Level.leqCore fr.f fr.l fr.r fr.d))

theorem K_none : ∀ st, K st none = none
  | [] => rfl
  | _ :: _ => rfl

theorem rest_max (f : Nat) (a b r : Level) (d : Int) (h : ∀ x, r ≠ .succ x) :
    Level.rest f (.max a b) r d = (Level.leqCore f a r d).bind (fun x => if x then Level.leqCore f b r d else some false) := by
  cases r <;> simp_all [Level.rest] <;> rfl

/-- the semantic machine state -/
inductive Sem where
  | eval (l r : Level) (d : Int) (f : Nat) (st : List Fr)
  | ret (b : Bool) (st : List Fr)

def Ans : Sem → Option Bool
  | .eval l r d f st => K st (Level.leqCore f l r d)
  | .ret b st => K st (some b)

/-- `e` encodes the diff `d` (bias 2^63) -/
def Dec (e : UInt64) (d : Int) : Prop := (e.toNat : Int) = d + 2 ^ 63

/-- the frame list at word `z - 1` of `k` encodes `st` (`z = 0`: empty) -/
inductive StkAt (nms : List Name) (s k : Buf) : Nat → List Fr → Prop
  | nil : StkAt nms s k 0 []
  | cons {z z' : Nat} {fr : Fr} {st : List Fr} : 1 ≤ z → z + 5 ≤ k.length →
      w k (z - 1) = (if fr.isAnd then 0 else 1) → LvIn nms s (w k z) fr.l → LvIn nms s (w k (z + 1)) fr.r →
      Dec (k.getD (z + 2) 0) fr.d → w k (z + 3) = fr.f → fr.d.natAbs + fr.f < 2 ^ 62 →
      w k (z + 4) = z' → z' < z → StkAt nms s k z' st → StkAt nms s k z (fr :: st)

def R8 (nms : List Name) (s : Buf) : St8 → Sem → Prop
  | (k, z, m, l, r, e, f, _), .eval lv rv d fn st => m = 0 ∧ LvIn nms s l.toNat lv ∧ LvIn nms s r.toNat rv ∧
      Dec e d ∧ f.toNat = fn ∧ d.natAbs + fn < 2 ^ 62 ∧ StkAt nms s k z.toNat st
  | (k, z, m, _, _, _, _, v), .ret b st => m = 1 ∧ v = enc b ∧ StkAt nms s k z.toNat st

/-- what one step must achieve -/
def Step8 (nms : List Name) (s k : Buf) (σ : Sem) : UInt64 ⊕ St8 → Prop
  | .inl x => x ≠ U → Ans σ = some (x == 1)
  | .inr q => ∃ σ', R8 nms s q σ' ∧ Ans σ' = Ans σ ∧ q.1.length ≤ k.length + 6

theorem bget_zi {k : Buf} {z : UInt64} (i : Nat) (hi : i < 2 ^ 64) (h : z.toNat + i < 2 ^ 64) :
    bget k (z + UInt64.ofNat i) = k.getD (z.toNat + i) 0 := by
  simp [bget, UInt64.toNat_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt h]

theorem bget_zm1 {k : Buf} {z : UInt64} (h : 1 ≤ z.toNat) : bget k (z - 1) = k.getD (z.toNat - 1) 0 := by
  have : (z - 1).toNat = z.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]; · rfl
    · rw [UInt64.le_iff_toNat_le]; simpa using h
  simp [bget, this]

theorem w_eq {k : Buf} {j c : Nat} (h : w k j = c) (hc : c < 2 ^ 64) : k.getD j 0 = UInt64.ofNat c := by
  apply UInt64.toNat_inj.mp; rw [UInt64.toNat_ofNat_of_lt' hc]; exact h

theorem enc_beq (b : Bool) : (enc b == 1) = b := by cases b <;> decide

theorem b10 : ((1 : UInt64) == 0) = false := by decide
theorem b00 : ((0 : UInt64) == 0) = true := by decide
theorem b11 : ((1 : UInt64) == 1) = true := by decide
theorem b01 : ((0 : UInt64) == 1) = false := by decide
theorem b0U : ((0 : UInt64) == 18446744073709551615) = false := by decide
theorem b1U : ((1 : UInt64) == 18446744073709551615) = false := by decide

/-- return mode -/
theorem step_ret {nms : List Name} {s k : Buf} {z l r e f v : UInt64} {b : Bool} {st : List Fr}
    (hk : k.length + 6 < 2 ^ 64) (hv : v = enc b) (hz : StkAt nms s k z.toNat st) :
    Step8 nms s k (.ret b st) (S8 s k z 1 l r e f v) := by
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    have hvU : (v == 18446744073709551615) = false := by subst hv; cases b <;> decide
    simp only [S8, Step8, hvU]
    simp [Ans, K, hv, enc_beq]
  | @cons zn z' fr st' h1 h5 hc hl hr hd hf hB hp hlt hst =>
    have hz0 : (z == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro h; subst h; simp at hzn; omega
    have rk : ∀ i : Nat, i ≤ 4 → bget k (z + UInt64.ofNat i) = k.getD (zn + i) 0 := fun i hi => by
      rw [bget_zi i (by omega) (by omega), hzn]
    have r0 : bget k z = k.getD zn 0 := by simpa using rk 0 (by omega)
    have r1 := rk 1 (by omega); have r2 := rk 2 (by omega); have r3 := rk 3 (by omega); have r4 := rk 4 (by omega)
    simp only [UInt64.reduceOfNat] at r1 r2 r3 r4
    have rc : bget k (z - 1) = if fr.isAnd then 0 else 1 := by
      rw [bget_zm1 (by omega), hzn, w_eq hc (by split <;> decide)]; split <;> rfl
    have rp : (bget k (z + 4)).toNat = z' := by rw [r4]; exact hp
    have rf : (bget k (z + 3)).toNat = fr.f := by rw [r3]; exact hf
    have rl : LvIn nms s (bget k z).toNat fr.l := by rw [r0]; exact hl
    have rr : LvIn nms s (bget k (z + 1)).toNat fr.r := by rw [r1]; exact hr
    have rd : Dec (bget k (z + 2)) fr.d := by rw [r2]; exact hd
    have ev : ∀ v', Ans (.ret b (fr :: st')) = K st' (Level.leqCore fr.f fr.l fr.r fr.d) →
        Step8 nms s k (.ret b (fr :: st')) (.inr (k, bget k (z + 4), 0, bget k z, bget k (z + 1), bget k (z + 2),
        bget k (z + 3), v')) := fun v' ha =>
      ⟨.eval fr.l fr.r fr.d fr.f st', ⟨rfl, rl, rr, rd, rf, hB, by rw [rp]; exact hst⟩, ha.symm, by simp⟩
    have rt : ∀ c : Bool, Ans (.ret b (fr :: st')) = K st' (some c) →
        Step8 nms s k (.ret b (fr :: st')) (.inr (k, bget k (z + 4), 1, l, r, e, f, enc c)) := fun c ha =>
      ⟨.ret c st', ⟨rfl, rfl, by rw [rp]; exact hst⟩, ha.symm, by simp⟩
    cases hA : fr.isAnd <;> cases b
    all_goals simp only [S8, C8, hz0, rc, hA, hv, enc, b0U, b1U, b10, b00, b11, b01, Bool.false_eq_true, ↓reduceIte]
    · exact ev _ (by simp [Ans, K, hA])
    · exact rt true (by simp [Ans, K, hA])
    · exact rt false (by simp [Ans, K, hA])
    · exact ev _ (by simp [Ans, K, hA])

theorem StkAt.le {nms : List Name} {s k : Buf} {z : Nat} {st : List Fr} (h : StkAt nms s k z st) : z ≤ k.length := by
  cases h <;> omega

theorem StkAt.mono {nms : List Name} {s k : Buf} (b : Buf) {z : Nat} {st : List Fr} (h : StkAt nms s k z st) :
    StkAt nms s (k ++ b) z st := by
  induction h with
  | nil => exact .nil
  | @cons z z' fr st h1 h5 hc hl hr hd hf hB hp hlt _ ih =>
    refine .cons h1 (by simp; omega) ?_ ?_ ?_ ?_ ?_ hB ?_ hlt ih
    · rw [w_append (by omega)]; exact hc
    · rw [w_append (by omega)]; exact hl
    · rw [w_append (by omega)]; exact hr
    · rw [getD_append_lt (by omega)]; exact hd
    · rw [w_append (by omega)]; exact hf
    · rw [w_append (by omega)]; exact hp

theorem push6 (k : Buf) (a b c d e f : UInt64) :
    bpush (bpush (bpush (bpush (bpush (bpush k a) b) c) d) e) f = k ++ [a, b, c, d, e, f] := by simp [bpush]

theorem StkAt.push {nms : List Name} {s k : Buf} {z : UInt64} {st : List Fr} (h : StkAt nms s k z.toNat st)
    (hk : k.length + 6 < 2 ^ 64) {c l2 r2 e2 f2 : UInt64} {fr : Fr}
    (hc : c = if fr.isAnd then 0 else 1) (hl : LvIn nms s l2.toNat fr.l) (hr : LvIn nms s r2.toNat fr.r)
    (hd : Dec e2 fr.d) (hf : f2.toNat = fr.f) (hB : fr.d.natAbs + fr.f < 2 ^ 62) :
    StkAt nms s (bpush (bpush (bpush (bpush (bpush (bpush k c) l2) r2) e2) f2) z) (bsize k + 1).toNat (fr :: st) := by
  have hz := h.le
  have e1 : (bsize k + 1).toNat = k.length + 1 := by
    simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
  rw [push6, e1]
  have g : ∀ i, (k ++ [c, l2, r2, e2, f2, z]).getD (k.length + i) 0 = [c, l2, r2, e2, f2, z].getD i 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g0 : (k ++ [c, l2, r2, e2, f2, z]).getD k.length 0 = c := by simp
  refine .cons (by omega) (by simp) ?_ ?_ ?_ ?_ ?_ hB ?_ (by omega) (h.mono _)
  · simp only [w, Nat.add_one_sub_one, g0]; subst hc; split <;> rfl
  · simp only [w, g 1]; exact hl
  · simp only [w, Nat.add_assoc, g]; exact hr
  · simp only [Nat.add_assoc, g]; exact hd
  · simp only [w, Nat.add_assoc, g]; exact hf
  · simp only [w, Nat.add_assoc, g]; rfl

theorem dec_lt {e : UInt64} {d : Int} (h : Dec e d) : e < 9223372036854775808 ↔ d < 0 := by
  simp only [Dec] at h; rw [UInt64.lt_iff_toNat_lt]; simp; omega

theorem dec_add {e : UInt64} {d : Int} (h : Dec e d) (hb : d.natAbs < 2 ^ 62) : Dec (e + 1) (d + 1) := by
  simp only [Dec] at h ⊢
  have : (e + 1).toNat = e.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  rw [this]; push_cast; omega

theorem dec_sub {e : UInt64} {d : Int} (h : Dec e d) (hb : d.natAbs < 2 ^ 62) : Dec (e - 1) (d - 1) := by
  simp only [Dec] at h ⊢
  rw [UInt64.toNat_sub_of_le]
  · simp; omega
  · rw [UInt64.le_iff_toNat_le]; simp; omega

theorem rd_w {d : Buf} {x : UInt64} (i : Nat) (hi : i < 3) (h : 3 * x.toNat + 3 ≤ d.length) (hd : d.length < 2 ^ 64) :
    (bget d (3 * x + UInt64.ofNat i)).toNat = w d (3 * x.toNat + i) := by
  have : (3 * x + UInt64.ofNat i).toNat = 3 * x.toNat + i := by
    simp [UInt64.toNat_add, mul3 (by omega : 3 * x.toNat + 3 ≤ 2 ^ 64), Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)]
    omega
  simp [bget, w, this]

theorem rd_max {nms : List Name} {d : Buf} {x : UInt64} {a b : Level} (h : LvIn nms d x.toNat (.max a b))
    (hd : d.length < 2 ^ 64) :
    LvIn nms d (bget d (3 * x + 1)).toNat a ∧ LvIn nms d (bget d (3 * x + 2)).toNat b := by
  have h2 := h.2
  have e1 := rd_w (d := d) (x := x) 1 (by omega) h2 hd
  have e2 := rd_w (d := d) (x := x) 2 (by omega) h2 hd
  simp only [UInt64.reduceOfNat] at e1 e2
  rw [e1, e2]
  cases h.1 with
  | max _ h1 h2' d1 d2 => exact ⟨⟨d1, by omega⟩, ⟨d2, by omega⟩⟩

theorem rd_param {nms : List Name} {d : Buf} {x y : UInt64} {a b : Name} (hx : LvIn nms d x.toNat (.param a))
    (hy : LvIn nms d y.toNat (.param b)) (hd : d.length < 2 ^ 64) (hI : Inj nms) :
    (bget d (3 * x + 1) == bget d (3 * y + 1)) = decide (a = b) := by
  have e1 := rd_w (d := d) (x := x) 1 (by omega) hx.2 hd
  have e2 := rd_w (d := d) (x := y) 1 (by omega) hy.2 hd
  simp only [UInt64.reduceOfNat] at e1 e2
  cases hx.1 with
  | param _ na =>
  cases hy.1 with
  | param _ nb =>
  rw [← e1] at na; rw [← e2] at nb
  by_cases hab : a = b
  · subst hab
    have := hI _ _ _ na nb
    simp [UInt64.toNat_inj.mp this]
  · have : bget d (3 * x + 1) ≠ bget d (3 * y + 1) := by
      intro h; rw [h] at na; rw [na] at nb; exact hab (Option.some.inj nb)
    simp [this, hab]

theorem rest_orP (f : Nat) (a : Name) (x y : Level) (d : Int) :
    Level.rest f (.param a) (.max x y) d =
      (Level.leqCore f (.param a) x d).bind (fun b => if b then some true else Level.leqCore f (.param a) y d) := by
  simp [Level.rest]
theorem rest_orZ (f : Nat) (x y : Level) (d : Int) :
    Level.rest f .zero (.max x y) d =
      (Level.leqCore f .zero x d).bind (fun b => if b then some true else Level.leqCore f .zero y d) := by
  simp [Level.rest]

theorem K_and_bind {fr : Fr} {st : List Fr} (h : fr.isAnd = true) (o : Option Bool) :
    K st (o.bind fun x => if x then Level.leqCore fr.f fr.l fr.r fr.d else some false) = K (fr :: st) o := by
  cases o with
  | none => simp [K_none, K]
  | some b => cases b <;> simp [K, h]
theorem K_or_bind {fr : Fr} {st : List Fr} (h : fr.isAnd = false) (o : Option Bool) :
    K st (o.bind fun x => if x then some true else Level.leqCore fr.f fr.l fr.r fr.d) = K (fr :: st) o := by
  cases o with
  | none => simp [K_none, K]
  | some b => cases b <;> simp [K, h]

section T
variable {nms : List Name} {s k : Buf} {z l r e f v : UInt64} {lv rv : Level} {d : Int} {n : Nat} {st : List Fr}

theorem T_U : Step8 nms s k σ (.inl U) := fun h => absurd rfl h

theorem T_ret (b : Bool) {c : UInt64} (hc : c = enc b) (hz : StkAt nms s k z.toNat st)
    (h : Level.leqCore (n + 1) lv rv d = some b) :
    Step8 nms s k (.eval lv rv d (n + 1) st) (.inr (k, z, 1, l, r, e, f, c)) :=
  ⟨.ret b st, ⟨rfl, hc, hz⟩, by simp [Ans, h], by simp⟩

theorem T_ev {l' r' e' f' : UInt64} {lv' rv' : Level} {d' : Int} (hl : LvIn nms s l'.toNat lv')
    (hr : LvIn nms s r'.toNat rv') (he : Dec e' d') (hf : f'.toNat = n) (hB : d'.natAbs + n < 2 ^ 62)
    (hz : StkAt nms s k z.toNat st) (h : Level.leqCore (n + 1) lv rv d = Level.leqCore n lv' rv' d') :
    Step8 nms s k (.eval lv rv d (n + 1) st) (.inr (k, z, 0, l', r', e', f', v)) :=
  ⟨.eval lv' rv' d' n st, ⟨rfl, hl, hr, he, hf, hB, hz⟩, by simp [Ans, h], by simp⟩

theorem T_push {c l' r' l2 r2 g : UInt64} {lv' rv' : Level} (fr : Fr) (hk : k.length + 6 < 2 ^ 64)
    (hz : StkAt nms s k z.toNat st)
    (hc : c = if fr.isAnd then 0 else 1) (hl2 : LvIn nms s l2.toNat fr.l) (hr2 : LvIn nms s r2.toNat fr.r)
    (hfd : fr.d = d) (hff : fr.f = n)
    (hl : LvIn nms s l'.toNat lv') (hr : LvIn nms s r'.toNat rv') (he : Dec e d) (hg : g.toNat = n)
    (hB : d.natAbs + n < 2 ^ 62)
    (h : K (fr :: st) (Level.leqCore n lv' rv' d) = K st (Level.leqCore (n + 1) lv rv d)) :
    Step8 nms s k (.eval lv rv d (n + 1) st)
      (.inr (bpush (bpush (bpush (bpush (bpush (bpush k c) l2) r2) e) g) z, bsize k + 1, 0, l', r', e, g, v)) := by
  subst hfd hff
  refine ⟨.eval lv' rv' fr.d fr.f (fr :: st), ⟨rfl, hl, hr, he, hg, hB, ?_⟩, h, by simp [bpush]⟩
  exact hz.push hk hc hl2 hr2 he hg hB

theorem T_and {a b : Level} {g : UInt64} (hs : s.length < 2 ^ 64) (hk : k.length + 6 < 2 ^ 64) (hz : StkAt nms s k z.toNat st)
    (hl : LvIn nms s l.toNat (.max a b)) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hg : g.toNat = n)
    (hB : d.natAbs + n < 2 ^ 62) (hrv : ∀ x, rv ≠ .succ x) (hw : ¬(rv = .zero ∧ d < 0)) :
    Step8 nms s k (.eval (.max a b) rv d (n + 1) st)
      (.inr (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) z, bsize k + 1, 0,
        bget s (3 * l + 1), r, e, g, v)) := by
  refine T_push ⟨true, b, rv, d, n⟩ hk hz rfl (rd_max hl hs).2 hr rfl rfl (rd_max hl hs).1 hr he hg hB ?_
  rw [← K_and_bind (fr := ⟨true, b, rv, d, n⟩) rfl]
  congr 1
  simp only [Level.leqCore]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp)), ite_eq_right_of_eq_false _ _ (eq_false hw), rest_max _ _ _ _ _ hrv]

theorem T_pp {a x : Name} {c : UInt64} (hs : s.length < 2 ^ 64) (hI : Inj nms) (hz : StkAt nms s k z.toNat st)
    (hl : LvIn nms s l.toNat (.param a)) (hr : LvIn nms s r.toNat (.param x))
    (hc : c = if (bget s (3 * l + 1) == bget s (3 * r + 1)) = true then (if d < 0 then 0 else 1) else 0) :
    Step8 nms s k (.eval (.param a) (.param x) d (n + 1) st) (.inr (k, z, 1, l, r, e, f, c)) := by
  rw [rd_param hl hr hs hI] at hc
  refine T_ret (decide (a = x) && decide (0 ≤ d)) ?_ hz (by simp [Level.leqCore, Level.rest])
  subst hc; by_cases h1 : a = x <;> by_cases h2 : d < 0 <;> simp [h1, h2, enc] <;> omega

end T

-- `first` below: a simp argument used by some goals only is reported unused
set_option linter.unusedSimpArgs false in
attribute [local irreducible] Step8 in
theorem step_eval {nms : List Name} {s k : Buf} {z l r e f v : UInt64} {lv rv : Level} {d : Int} {fn : Nat}
    {st : List Fr} (hs : s.length + 3 < 2 ^ 64) (hk : k.length + 6 < 2 ^ 64) (hI : Inj nms)
    (hl : LvIn nms s l.toNat lv) (hr : LvIn nms s r.toNat rv) (he : Dec e d) (hf : f.toNat = fn)
    (hB : d.natAbs + fn < 2 ^ 62) (hz : StkAt nms s k z.toNat st) :
    Step8 nms s k (.eval lv rv d fn st) (S8 s k z 0 l r e f v) := by
  by_cases f0 : f = 0
  · subst f0; simp [S8, Step8]
  obtain ⟨n, rfl⟩ : ∃ n, fn = n + 1 := ⟨fn - 1, by have : f.toNat ≠ 0 := fun h => f0 (UInt64.toNat_inj.mp (by simpa using h)); omega⟩
  have hg : (f - 1).toNat = n := by
    rw [UInt64.toNat_sub_of_le]; · simp; omega
    · rw [UInt64.le_iff_toNat_le]; simp; omega
  have hf0 : (f == 0) = false := by simpa using f0
  have ta := rd_tag hl (by omega)
  have tb := rd_tag hr (by omega)
  have hlt := dec_lt he
  have hA : Ans (.eval lv rv d (n + 1) st) = K st (Level.leqCore (n + 1) lv rv d) := rfl

  cases lv <;> cases rv <;> by_cases hd : d < 0 <;>
    simp (config := {decide := true}) only [S8, C8, hf0, ta, tb, tagOf, hlt, hd, ↓reduceIte]
  all_goals have hd' : 0 ≤ d ↔ ¬ d < 0 := by omega
  all_goals first
    | exact T_U
    | (refine T_ret false rfl hz ?_; simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_ret true rfl hz ?_; simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_ev (rd_succ hl (by omega)) hr (dec_sub he (by omega)) hg (by omega) hz ?_
       simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_ev hl (rd_succ hr (by omega)) (dec_add he (by omega)) hg (by omega) hz ?_
       simp [Level.leqCore, Level.rest, hd, hd']; done)
    | (refine T_and (by omega) hk hz hl hr he hg (by omega) (fun _ h => Level.noConfusion h) (by simp [hd]); done)
    | (refine T_push ⟨false, _, _, d, n⟩ hk hz rfl hl (rd_max hr (by omega)).2 rfl rfl hl (rd_max hr (by omega)).1 he hg
         (by omega) ?_
       rw [← K_or_bind (fr := ⟨false, _, _, d, n⟩) rfl]
       simp only [Level.leqCore, rest_orP, rest_orZ]
       simp [hd, hd']; done)
    | (refine T_pp (by omega) hI hz hl hr (by simp [hd]); done)

theorem step8 {nms : List Name} {s k : Buf} {z m l r e f v : UInt64} {σ : Sem} (hs : s.length + 3 < 2 ^ 64)
    (hk : k.length + 6 < 2 ^ 64) (hI : Inj nms) (h : R8 nms s (k, z, m, l, r, e, f, v) σ) :
    Step8 nms s k σ (S8 s k z m l r e f v) := by
  cases σ with
  | eval lv rv d fn st =>
    obtain ⟨rfl, hl, hr, he, hf, hB, hz⟩ := h
    exact step_eval hs hk hI hl hr he hf hB hz
  | ret b st =>
    obtain ⟨rfl, hv, hz⟩ := h
    exact step_ret hk hv hz

theorem y8_run {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (hI : Inj nms) :
    ∀ n (k : Buf) (z m l r e f v : UInt64) (σ : Sem), R8 nms s (k, z, m, l, r, e, f, v) σ →
      k.length + 6 * n < 2 ^ 64 → y8 n s k z m l r e f v ≠ U → Ans σ = some (y8 n s k z m l r e f v == 1) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; exact absurd rfl h
  | succ n ih =>
    intro k z m l r e f v σ hR hk hU
    have hS := step8 hs (by omega) hI hR
    rw [y8_succ] at hU ⊢
    revert hS hU
    cases S8 s k z m l r e f v with
    | inl x => intro hU hS; exact hS hU
    | inr q =>
      obtain ⟨k', z', m', l', r', e', f', v'⟩ := q
      rintro hU ⟨σ', hR', hA, hlen⟩
      rw [← hA]
      exact ih k' z' m' l' r' e' f' v' σ' hR' (by simp at hlen; omega) hU

/-- **G5 pilot, soundness of `y8`.** Started on the task `(i, j, d, f)` with an empty stack, any answer other than `U`
is con-leche's `leqCore` verdict (partial refinement: `U` covers fuel exhaustion and the `imax` arms). -/
theorem y8_sound {nms : List Name} {s k : Buf} {i j e f : UInt64} {l r : Level} {d : Int} (n : Nat)
    (hs : s.length + 3 < 2 ^ 64) (hk : k.length + 6 * n < 2 ^ 64) (hI : Inj nms)
    (hl : LvIn nms s i.toNat l) (hr : LvIn nms s j.toNat r) (he : (e.toNat : Int) = d + 2 ^ 63)
    (hB : d.natAbs + f.toNat < 2 ^ 62) (hU : y8 n s k 0 0 i j e f 0 ≠ U) :
    Level.leqCore f.toNat l r d = some (y8 n s k 0 0 i j e f 0 == 1) :=
  y8_run hs hI n k 0 0 i j e f 0 (.eval l r d f.toNat []) ⟨rfl, hl, hr, he, rfl, hB, .nil⟩ hk hU

end Depfree
