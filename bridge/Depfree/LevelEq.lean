import Depfree.LevelLeq

/-! DEPFREE M1: structural equality of two level nodes (`l = r` on `Level`), as an explicit-stack machine.

Needed by `isEquiv` (`simplify l = simplify r`) and by `leqCore`'s `imax`/`imax` shortcut (`a = x && b = y`).
`y9 n s k z x y`: compare nodes `x`, `y` of arena `s`; the pending pairs are an append-only list of 3-word frames
in `k` (frame at word `z - 1`: `x2`, `y2`, parent `z`; `z = 0` is the empty stack). Result 1 (equal), 0, or `U`
(out of fuel, or a malformed tag). -/

set_option linter.unusedVariables false

-- nk:begin
def y9 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, s, k, z, x, y => 18446744073709551615
  | n + 1, s, k, z, x, y =>
    let zk := bsize k + 1;
    let kz0 := bget k z;
    let kzm := bget k (z - 1);
    let kz1 := bget k (z + 1);
    let c := bget s (3 * x);
    if c == bget s (3 * y) then
      (if c == 0 then (if z == 0 then 1 else y9 n s k kz1 kzm kz0)
      else if c == 4 then
        (if bget s (3 * x + 1) == bget s (3 * y + 1) then
          (if z == 0 then 1 else y9 n s k kz1 kzm kz0)
        else 0)
      else if c == 1 then y9 n s k z (bget s (3 * x + 1)) (bget s (3 * y + 1))
      else if c == 2 then
        y9 n s (bpush (bpush (bpush k (bget s (3 * x + 2))) (bget s (3 * y + 2))) z) zk
          (bget s (3 * x + 1)) (bget s (3 * y + 1))
      else if c == 3 then
        y9 n s (bpush (bpush (bpush k (bget s (3 * x + 2))) (bget s (3 * y + 2))) z) zk
          (bget s (3 * x + 1)) (bget s (3 * y + 1))
      else 18446744073709551615)
    else 0
-- nk:end

/-! ## Proof: `y9` decides `Level` equality (partial refinement), as for `y8`: a step function `S9`, the semantic
answer `Ans9` (current pair equal, and every pending pair equal), one-step preservation, induction on the fuel. -/

namespace Depfree
open ConLeche

abbrev St9 := Buf × UInt64 × UInt64 × UInt64

def C9 (k : Buf) (z x y : UInt64) : UInt64 ⊕ St9 := .inr (k, z, x, y)

/-- one iteration of `y9` -/
def S9 (s k : Buf) (z x y : UInt64) : UInt64 ⊕ St9 :=
    let c := bget s (3 * x);
    if c == bget s (3 * y) then
      (if c == 0 then (if z == 0 then .inl 1 else C9 k (bget k (z + 1)) (bget k (z - 1)) (bget k z))
      else if c == 4 then
        (if bget s (3 * x + 1) == bget s (3 * y + 1) then
          (if z == 0 then .inl 1 else C9 k (bget k (z + 1)) (bget k (z - 1)) (bget k z))
        else .inl 0)
      else if c == 1 then C9 k z (bget s (3 * x + 1)) (bget s (3 * y + 1))
      else if c == 2 then
        C9 (bpush (bpush (bpush k (bget s (3 * x + 2))) (bget s (3 * y + 2))) z) (bsize k + 1)
          (bget s (3 * x + 1)) (bget s (3 * y + 1))
      else if c == 3 then
        C9 (bpush (bpush (bpush k (bget s (3 * x + 2))) (bget s (3 * y + 2))) z) (bsize k + 1)
          (bget s (3 * x + 1)) (bget s (3 * y + 1))
      else .inl U)
    else .inl 0

def G9 (n : Nat) (s : Buf) : UInt64 ⊕ St9 → UInt64 := Sum.elim id (fun q => y9 n s q.1 q.2.1 q.2.2.1 q.2.2.2)

theorem y9_succ (n : Nat) (s k : Buf) (z x y : UInt64) : y9 (n + 1) s k z x y = G9 n s (S9 s k z x y) := by
  simp only [y9, S9, C9]
  simp only [apply_ite (G9 n s)]
  simp only [G9, Sum.elim_inl, Sum.elim_inr, id, U]

/-- every pending pair is equal -/
def allEq : List (Level × Level) → Bool
  | [] => true
  | (a, b) :: st => decide (a = b) && allEq st

/-- the pending pairs at word `z - 1` of `k` -/
inductive StkE (nms : List Name) (s k : Buf) : Nat → List (Level × Level) → Prop
  | nil : StkE nms s k 0 []
  | cons {z z' : Nat} {a b : Level} {st : List (Level × Level)} : 1 ≤ z → z + 2 ≤ k.length →
      LvIn nms s (w k (z - 1)) a → LvIn nms s (w k z) b → w k (z + 1) = z' → z' < z → StkE nms s k z' st →
      StkE nms s k z ((a, b) :: st)

theorem StkE.le {nms : List Name} {s k : Buf} {z : Nat} {st : List (Level × Level)} (h : StkE nms s k z st) :
    z ≤ k.length := by
  cases h <;> omega

theorem StkE.mono {nms : List Name} {s k : Buf} (b : Buf) {z : Nat} {st : List (Level × Level)}
    (h : StkE nms s k z st) : StkE nms s (k ++ b) z st := by
  induction h with
  | nil => exact .nil
  | @cons z z' a b st h1 h2 ha hb hp hlt _ ih =>
    refine .cons h1 (by simp; omega) ?_ ?_ ?_ hlt ih
    · rw [w_append (by omega)]; exact ha
    · rw [w_append (by omega)]; exact hb
    · rw [w_append (by omega)]; exact hp

theorem StkE.push {nms : List Name} {s k : Buf} {z : UInt64} {st : List (Level × Level)} (h : StkE nms s k z.toNat st)
    (hk : k.length + 3 < 2 ^ 64) {x2 y2 : UInt64} {a b : Level} (ha : LvIn nms s x2.toNat a)
    (hb : LvIn nms s y2.toNat b) :
    StkE nms s (bpush (bpush (bpush k x2) y2) z) (bsize k + 1).toNat ((a, b) :: st) := by
  have hz := h.le
  have e1 : (bsize k + 1).toNat = k.length + 1 := by
    simp [bsize, UInt64.toNat_add, Nat.mod_eq_of_lt (show k.length < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show k.length + 1 < 2 ^ 64 by omega)]
  have p3 : bpush (bpush (bpush k x2) y2) z = k ++ [x2, y2, z] := by simp [bpush]
  rw [p3, e1]
  have g : ∀ i, (k ++ [x2, y2, z]).getD (k.length + i) 0 = [x2, y2, z].getD i 0 := by
    intro i; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
  have g0 : (k ++ [x2, y2, z]).getD k.length 0 = x2 := by simp
  refine .cons (by omega) (by simp) ?_ ?_ ?_ (by omega) (h.mono _)
  · simp only [w, Nat.add_one_sub_one, g0]; exact ha
  · simp only [w, g 1]; exact hb
  · simp only [w, Nat.add_assoc, g]; rfl

theorem rd_imax {nms : List Name} {d : Buf} {x : UInt64} {a b : Level} (h : LvIn nms d x.toNat (.imax a b))
    (hd : d.length < 2 ^ 64) :
    LvIn nms d (bget d (3 * x + 1)).toNat a ∧ LvIn nms d (bget d (3 * x + 2)).toNat b := by
  have h2 := h.2
  have e1 := rd_w (d := d) (x := x) 1 (by omega) h2 hd
  have e2 := rd_w (d := d) (x := x) 2 (by omega) h2 hd
  simp only [UInt64.reduceOfNat] at e1 e2
  rw [e1, e2]
  cases h.1 with
  | imax _ h1 h2' d1 d2 => exact ⟨⟨d1, by omega⟩, ⟨d2, by omega⟩⟩

def R9 (nms : List Name) (s : Buf) : St9 → Level × Level × List (Level × Level) → Prop
  | (k, z, x, y), (lx, ly, st) => LvIn nms s x.toNat lx ∧ LvIn nms s y.toNat ly ∧ StkE nms s k z.toNat st

def Ans9 : Level × Level × List (Level × Level) → Bool
  | (lx, ly, st) => decide (lx = ly) && allEq st

def Step9 (nms : List Name) (s k : Buf) (σ : Level × Level × List (Level × Level)) : UInt64 ⊕ St9 → Prop
  | .inl v => v ≠ U → Ans9 σ = (v == 1)
  | .inr q => ∃ σ', R9 nms s q σ' ∧ Ans9 σ' = Ans9 σ ∧ q.1.length ≤ k.length + 3

section T9
variable {nms : List Name} {s k : Buf} {z : UInt64} {lx ly : Level} {st : List (Level × Level)}

theorem T9_U : Step9 nms s k σ (.inl U) := fun h => absurd rfl h

theorem T9_ne (h : lx ≠ ly) : Step9 nms s k (lx, ly, st) (.inl 0) := fun _ => by simp [Ans9, h]

/-- the current pair is equal: pop the next pending pair, or answer 1 -/
theorem T9_pop (hs : s.length < 2 ^ 64) (hk : k.length + 3 < 2 ^ 64) (hz : StkE nms s k z.toNat st) (h : lx = ly) :
    Step9 nms s k (lx, ly, st)
      (if (z == 0) = true then .inl 1 else C9 k (bget k (z + 1)) (bget k (z - 1)) (bget k z)) := by
  generalize hzn : z.toNat = zn at hz
  cases hz with
  | nil =>
    have : z = 0 := UInt64.toNat_inj.mp (by simpa using hzn)
    subst this
    intro _; simp [Ans9, allEq, h]
  | @cons zn z' a b st' h1 h2 ha hb hp hlt hst =>
    have hz0 : (z == 0) = false := by
      rw [beq_eq_false_iff_ne]; intro e; subst e; simp at hzn; omega
    have r0 : bget k z = k.getD zn 0 := by simp [bget, hzn]
    have r1 : bget k (z + 1) = k.getD (zn + 1) 0 := by
      have := bget_zi (k := k) (z := z) 1 (by omega) (by omega); simpa [hzn] using this
    have rm : bget k (z - 1) = k.getD (zn - 1) 0 := by rw [bget_zm1 (by omega), hzn]
    simp only [hz0, Bool.false_eq_true, ↓reduceIte, C9]
    refine ⟨(a, b, st'), ⟨?_, ?_, ?_⟩, by simp [Ans9, allEq, h], by simp⟩
    · rw [rm]; exact ha
    · rw [r0]; exact hb
    · have : (bget k (z + 1)).toNat = z' := by rw [r1]; exact hp
      rw [this]; exact hst

theorem T9_go {x' y' : UInt64} {a b : Level} (ha : LvIn nms s x'.toNat a) (hb : LvIn nms s y'.toNat b)
    (hz : StkE nms s k z.toNat st) (h : decide (lx = ly) = decide (a = b)) :
    Step9 nms s k (lx, ly, st) (C9 k z x' y') :=
  ⟨(a, b, st), ⟨ha, hb, hz⟩, by simp [Ans9, h], by simp⟩

theorem T9_push {x' y' x2 y2 : UInt64} {a b a2 b2 : Level} (hk : k.length + 3 < 2 ^ 64)
    (ha : LvIn nms s x'.toNat a) (hb : LvIn nms s y'.toNat b) (ha2 : LvIn nms s x2.toNat a2)
    (hb2 : LvIn nms s y2.toNat b2) (hz : StkE nms s k z.toNat st)
    (h : decide (lx = ly) = (decide (a = b) && decide (a2 = b2))) :
    Step9 nms s k (lx, ly, st) (C9 (bpush (bpush (bpush k x2) y2) z) (bsize k + 1) x' y') :=
  ⟨(a, b, (a2, b2) :: st), ⟨ha, hb, hz.push hk ha2 hb2⟩, by simp [Ans9, allEq, h, Bool.and_assoc],
    by simp [bpush]⟩

theorem T9_pp {x y : UInt64} {a b : Name} (hs : s.length < 2 ^ 64) (hI : Inj nms) (hk : k.length + 3 < 2 ^ 64)
    (hz : StkE nms s k z.toNat st) (hx : LvIn nms s x.toNat (.param a)) (hy : LvIn nms s y.toNat (.param b)) :
    Step9 nms s k (.param a, .param b, st)
      (if (bget s (3 * x + 1) == bget s (3 * y + 1)) = true then
        (if (z == 0) = true then .inl 1 else C9 k (bget k (z + 1)) (bget k (z - 1)) (bget k z))
      else .inl 0) := by
  rw [rd_param hx hy hs hI]
  by_cases h : a = b
  · subst h; simp only [decide_true, ↓reduceIte]; exact T9_pop hs hk hz rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact T9_ne (by simp [h])

end T9

set_option linter.unusedSimpArgs false in
attribute [local irreducible] Step9 in
theorem step9 {nms : List Name} {s k : Buf} {z x y : UInt64} {lx ly : Level} {st : List (Level × Level)}
    (hs : s.length + 3 < 2 ^ 64) (hk : k.length + 3 < 2 ^ 64) (hI : Inj nms)
    (hx : LvIn nms s x.toNat lx) (hy : LvIn nms s y.toNat ly) (hz : StkE nms s k z.toNat st) :
    Step9 nms s k (lx, ly, st) (S9 s k z x y) := by
  have ta := rd_tag hx (by omega)
  have tb := rd_tag hy (by omega)
  cases lx <;> cases ly <;> simp (config := {decide := true}) only [S9, ta, tb, tagOf, ↓reduceIte]
  all_goals first
    | (exact T9_ne (by simp); done)
    | (exact T9_pop (by omega) hk hz rfl)
    | (refine T9_go (rd_succ hx (by omega)) (rd_succ hy (by omega)) hz ?_; simp; done)
    | (refine T9_push hk (rd_max hx (by omega)).1 (rd_max hy (by omega)).1 (rd_max hx (by omega)).2
         (rd_max hy (by omega)).2 hz ?_; simp [Bool.decide_and]; done)
    | (refine T9_push hk (rd_imax hx (by omega)).1 (rd_imax hy (by omega)).1 (rd_imax hx (by omega)).2
         (rd_imax hy (by omega)).2 hz ?_; simp [Bool.decide_and]; done)
    | (exact T9_pp (by omega) hI hk hz hx hy)

end Depfree

namespace Depfree
open ConLeche

theorem y9_run {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (hI : Inj nms) :
    ∀ n (k : Buf) (z x y : UInt64) (σ : Level × Level × List (Level × Level)), R9 nms s (k, z, x, y) σ →
      k.length + 3 * n < 2 ^ 64 → y9 n s k z x y ≠ U → Ans9 σ = (y9 n s k z x y == 1) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ h; exact absurd rfl h
  | succ n ih =>
    intro k z x y σ hR hk hU
    obtain ⟨lx, ly, st⟩ := σ
    obtain ⟨hx, hy, hz⟩ := hR
    have hS := step9 hs (by omega) hI hx hy hz
    rw [y9_succ] at hU ⊢
    revert hS hU
    cases S9 s k z x y with
    | inl v => intro hU hS; exact hS hU
    | inr q =>
      obtain ⟨k', z', x', y'⟩ := q
      rintro hU ⟨σ', hR', hA, hlen⟩
      rw [← hA]
      exact ih k' z' x' y' σ' hR' (by simp at hlen; omega) hU

/-- **`y9` decides structural equality.** Started on nodes `i`, `j` with an empty stack, any answer other than `U` is
`decide (l = r)` as a 0/1 flag. -/
theorem y9_sound {nms : List Name} {s k : Buf} {i j : UInt64} {l r : Level} (n : Nat)
    (hs : s.length + 3 < 2 ^ 64) (hk : k.length + 3 * n < 2 ^ 64) (hI : Inj nms)
    (hl : LvIn nms s i.toNat l) (hr : LvIn nms s j.toNat r) (hU : y9 n s k 0 i j ≠ U) :
    (y9 n s k 0 i j == 1) = decide (l = r) := by
  have := y9_run hs hI n k 0 i j (l, r, []) ⟨hl, hr, .nil⟩ hk hU
  simpa [Ans9, allEq] using this.symm

end Depfree
