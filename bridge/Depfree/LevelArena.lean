import Depfree.Tab
import ConLeche.Kernel.Level

/-! DEPFREE M1, pilot: con-leche levels as a `Buf` arena, and `isNeverZero` by bottom-up tabulation.

Arena layout: node `k` occupies words `3k, 3k+1, 3k+2` = `tag, a, b`.
  tag 0 `zero`; 1 `succ a`; 2 `max a b`; 3 `imax a b`; 4 `param` (a = interned name id).
Children are node indices, always `< k` (pushed before the parent).

The `nk` code (`z1`, `y2`, `z2`) is in nano's source subset: fuel loops with tail self-calls, `Buf` prims only.
Partial refinement: every entry produced is correct for every level its node encodes (2 = undetermined, for
`allParamsDefined`, whose inner search can run out of fuel). Each tabulation equals an instance of `Depfree.tab`. -/

set_option linter.unusedVariables false

namespace Depfree
open ConLeche

/-- word `i` of the arena, as `bget` reads it -/
def w (a : Buf) (i : Nat) : Nat := (a.getD i 0).toNat

/-- `LvAt nms a k l`: node `k` of arena `a` encodes the level `l` (names interned in `nms`). -/
inductive LvAt (nms : List Name) (a : Buf) : Nat → Level → Prop
  | zero {k} : w a (3*k) = 0 → LvAt nms a k .zero
  | succ {k l} : w a (3*k) = 1 → w a (3*k+1) < k → LvAt nms a (w a (3*k+1)) l → LvAt nms a k (.succ l)
  | max {k l r} : w a (3*k) = 2 → w a (3*k+1) < k → w a (3*k+2) < k →
      LvAt nms a (w a (3*k+1)) l → LvAt nms a (w a (3*k+2)) r → LvAt nms a k (.max l r)
  | imax {k l r} : w a (3*k) = 3 → w a (3*k+1) < k → w a (3*k+2) < k →
      LvAt nms a (w a (3*k+1)) l → LvAt nms a (w a (3*k+2)) r → LvAt nms a k (.imax l r)
  | param {k n} : w a (3*k) = 4 → nms[w a (3*k+1)]? = some n → LvAt nms a k (.param n)


/-- reading the words of node `k` at `p = 3k` -/
theorem rd0 {s : Buf} {p : UInt64} {k : Nat} (hp : p.toNat = 3 * k) : bget s p = s.getD (3 * k) 0 := by
  simp [bget, hp]

theorem rdi {s : Buf} {p : UInt64} {k i : Nat} (hp : p.toNat = 3 * k) (hi : 3 * k + i < 2 ^ 64) :
    (bget s (p + UInt64.ofNat i)).toNat = w s (3 * k + i) := by
  have : i < 2 ^ 64 := by omega
  simp [bget, w, UInt64.toNat_add, hp, Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt hi]

theorem tagEq {s : Buf} {p : UInt64} {k m : Nat} (hp : p.toNat = 3 * k) (hm : w s (3 * k) = m) (hlt : m < 2 ^ 64) :
    bget s p = UInt64.ofNat m := by
  rw [rd0 hp]; apply UInt64.toNat_inj.mp; simp [w] at hm; simp [hm, Nat.mod_eq_of_lt hlt]

def enc (b : Bool) : UInt64 := if b then 1 else 0

end Depfree

/-! ## `isNeverZero` -/

/-- `nk`: `isNeverZero` of every node, tabulated; `o` holds 1/0 per node, `p` = 3 · (nodes done). -/
-- nk:begin
def z1 : Nat → Buf → Buf → UInt64 → Buf
  | 0, s, o, p => o
  | n + 1, s, o, p =>
    if p < bsize s then
      let t := bget s p;
      let v := (if t == 1 then 1 else
        if t == 2 then (if bget o (bget s (p + 1)) == 1 then 1 else bget o (bget s (p + 2))) else
        if t == 3 then bget o (bget s (p + 2)) else 0);
      z1 n s (bpush o v) (p + 3)
    else o
-- nk:end

namespace Depfree
open ConLeche

def F1 (s o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p
  if t == 1 then 1 else
    if t == 2 then (if bget o (bget s (p + 1)) == 1 then 1 else bget o (bget s (p + 2))) else
    if t == 3 then bget o (bget s (p + 2)) else 0

theorem z1_eq (s : Buf) : ∀ n o p, z1 n s o p = tab s (F1 s) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z1, tab, F1, ih]

def P1 (nms : List Name) (s : Buf) (k : Nat) (v : UInt64) : Prop := ∀ l, LvAt nms s k l → v = enc l.isNeverZero

theorem step1 {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) :
    ∀ o p, Good (P1 nms s) o → p.toNat = 3 * o.length → p.toNat < s.length → P1 nms s o.length (F1 s o p) := by
  intro o p g hp hlt l hl
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  have br : ∀ i : UInt64, bget o i = o.getD i.toNat 0 := fun _ => rfl
  simp only [F1]
  cases hl with
  | zero h => rw [tagEq hp h (by decide)]; simp [Level.isNeverZero, enc]
  | succ h _ _ => rw [tagEq hp h (by decide)]; simp [Level.isNeverZero, enc]
  | max h hc1 hc2 d1 d2 =>
    rw [tagEq hp h (by decide)]
    have g1 := g _ hc1 _ d1; have g2 := g _ hc2 _ d2
    simp only [br, e1, e2, g1, g2]
    simp [Level.isNeverZero, enc]; split <;> split <;> simp_all [enc]
  | imax h _ hc2 _ d2 =>
    rw [tagEq hp h (by decide)]
    have g2 := g _ hc2 _ d2
    simp only [br, e2, g2]; simp [Level.isNeverZero, enc]; split <;> simp_all
  | param h _ => rw [tagEq hp h (by decide)]; simp [Level.isNeverZero, enc]

/-- `nk`'s tabulated `isNeverZero` agrees with con-leche's on every node it reports -/
theorem z1_sound {nms : List Name} {s : Buf} (hs : s.length + 3 < 2 ^ 64) (n k : Nat) {l : Level}
    (hk : k < (z1 n s bnew 0).length) (hl : LvAt nms s k l) :
    bget (z1 n s bnew 0) (UInt64.ofNat k) = enc l.isNeverZero := by
  rw [z1_eq] at hk ⊢; exact tab_sound hs (step1 hs) n k hk l hl

end Depfree

/-! ## `allParamsDefined` -/

/-- `nk`: is `x` among `q[i..]`? 1 yes, 0 no, 2 out of fuel -/
-- nk:begin
def y2 : Nat → Buf → UInt64 → UInt64 → UInt64
  | 0, q, x, i => 2
  | n + 1, q, x, i => if i < bsize q then (if bget q i == x then 1 else y2 n q x (i + 1)) else 0

/-- `nk`: `allParamsDefined` of every node against the parameter ids `q`; 1/0, or 2 = undetermined -/
def z2 : Nat → Buf → Buf → Buf → UInt64 → Buf
  | 0, s, q, o, p => o
  | n + 1, s, q, o, p =>
    if p < bsize s then
      let t := bget s p;
      let v := (if t == 0 then 1 else
        if t == 1 then bget o (bget s (p + 1)) else
        if t == 4 then y2 4294967296 q (bget s (p + 1)) 0 else
        if bget o (bget s (p + 1)) == 0 then 0 else if bget o (bget s (p + 2)) == 0 then 0 else
        if bget o (bget s (p + 1)) == 2 then 2 else bget o (bget s (p + 2)));
      z2 n s q (bpush o v) (p + 3)
    else o
-- nk:end

namespace Depfree
open ConLeche

theorem y2_ok {q : Buf} (hq : q.length < 2 ^ 64) {x : UInt64} :
    ∀ n (i : UInt64), (y2 n q x i = 1 → ∃ j, j < q.length ∧ q.getD j 0 = x) ∧
      (y2 n q x i = 0 → ∀ j, i.toNat ≤ j → j < q.length → q.getD j 0 ≠ x) := by
  intro n; induction n with
  | zero => intro i; simp [y2]
  | succ n ih =>
    intro i
    have hlt : i < bsize q ↔ i.toNat < q.length := by
      simp [UInt64.lt_iff_toNat_lt, bsize, Nat.mod_eq_of_lt hq]
    simp only [y2]
    by_cases h : i < bsize q
    · have hi := hlt.mp h
      simp only [h, ↓reduceIte]
      by_cases he : bget q i = x
      · simp only [he, beq_self_eq_true, ↓reduceIte]
        exact ⟨fun _ => ⟨i.toNat, hi, he⟩, by simp⟩
      · have hne : (bget q i == x) = false := by simpa using he
        simp only [hne]
        have hi1 : (i + 1).toNat = i.toNat + 1 := by
          simp [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega : i.toNat + 1 < 2 ^ 64)]
        refine ⟨(ih (i + 1)).1, fun h0 j hj hjq => ?_⟩
        rcases Nat.lt_or_eq_of_le hj with hj | hj
        · exact (ih (i + 1)).2 h0 j (by omega) hjq
        · subst hj; exact he
    · have hi := mt hlt.mpr h
      simp only [h, ↓reduceIte]
      exact ⟨by simp, fun _ j hj hjq => absurd (by omega) hi⟩

def F2 (s q o : Buf) (p : UInt64) : UInt64 :=
  let t := bget s p
  if t == 0 then 1 else
    if t == 1 then bget o (bget s (p + 1)) else
    if t == 4 then y2 4294967296 q (bget s (p + 1)) 0 else
    if bget o (bget s (p + 1)) == 0 then 0 else if bget o (bget s (p + 2)) == 0 then 0 else
    if bget o (bget s (p + 1)) == 2 then 2 else bget o (bget s (p + 2))

theorem z2_eq (s q : Buf) : ∀ n o p, z2 n s q o p = tab s (F2 s q) n o p := by
  intro n; induction n with
  | zero => intro o p; rfl
  | succ n ih => intro o p; simp only [z2, tab, F2, ih]

/-- the parameter ids `q` name exactly `params`, and interning is injective -/
structure PRel (nms : List Name) (q : Buf) (params : List Name) : Prop where
  mem : ∀ n, params.contains n = true ↔ ∃ j, j < q.length ∧ nms[(q.getD j 0).toNat]? = some n
  inj : ∀ (i j : Nat) (n : Name), nms[i]? = some n → nms[j]? = some n → i = j
  len : q.length < 2 ^ 64

def P2 (nms : List Name) (s : Buf) (params : List Name) (k : Nat) (v : UInt64) : Prop :=
  ∀ l, LvAt nms s k l → v = 2 ∨ v = enc (l.allParamsDefined params)

theorem and2 {c d : UInt64} {x y : Bool} (hc : c = 2 ∨ c = enc x) (hd : d = 2 ∨ d = enc y) :
    (if c == 0 then 0 else if d == 0 then 0 else if c == 2 then 2 else d) = (2 : UInt64) ∨
    (if c == 0 then 0 else if d == 0 then 0 else if c == 2 then 2 else d) = enc (x && y) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> cases x <;> cases y <;> decide

theorem step2 {nms : List Name} {s q : Buf} {params : List Name} (hs : s.length + 3 < 2 ^ 64)
    (hq : PRel nms q params) :
    ∀ o p, Good (P2 nms s params) o → p.toNat = 3 * o.length → p.toNat < s.length →
      P2 nms s params o.length (F2 s q o p) := by
  intro o p g hp hlt l hl
  have e1 : (bget s (p + 1)).toNat = w s (3 * o.length + 1) := rdi (i := 1) hp (by omega)
  have e2 : (bget s (p + 2)).toNat = w s (3 * o.length + 2) := rdi (i := 2) hp (by omega)
  have br : ∀ i : UInt64, bget o i = o.getD i.toNat 0 := fun _ => rfl
  simp only [F2]
  cases hl with
  | zero h => rw [tagEq hp h (by decide)]; simp [Level.allParamsDefined, enc]
  | succ h hc1 d1 =>
    rw [tagEq hp h (by decide)]; simp only [br, e1]
    simpa [Level.allParamsDefined] using g _ hc1 _ d1
  | max h hc1 hc2 d1 d2 =>
    rw [tagEq hp h (by decide)]; simp only [br, e1, e2]
    simpa [Level.allParamsDefined] using and2 (g _ hc1 _ d1) (g _ hc2 _ d2)
  | imax h hc1 hc2 d1 d2 =>
    rw [tagEq hp h (by decide)]; simp only [br, e1, e2]
    simpa [Level.allParamsDefined] using and2 (g _ hc1 _ d1) (g _ hc2 _ d2)
  | @param _ n h hn =>
    rw [tagEq hp h (by decide)]
    simp only [show ((UInt64.ofNat 4 == 0) = false) from rfl, show ((UInt64.ofNat 4 == 1) = false) from rfl,
      show ((UInt64.ofNat 4 == 4) = true) from rfl, ↓reduceIte, Bool.false_eq_true, ↓reduceIte, Level.allParamsDefined]
    rw [← e1] at hn
    have ok := y2_ok hq.len (x := bget s (p + 1)) 4294967296 0
    generalize hv : y2 4294967296 q (bget s (p + 1)) 0 = v at ok ⊢
    by_cases v1 : v = 1
    · right; subst v1
      obtain ⟨j, hj, hqj⟩ := ok.1 rfl
      have : params.contains n = true := (hq.mem n).mpr ⟨j, hj, by rw [hqj]; exact hn⟩
      simp [enc]; simpa using this
    · by_cases v0 : v = 0
      · right; subst v0
        have : params.contains n = false := by
          cases hc : params.contains n with
          | false => rfl
          | true =>
            obtain ⟨j, hj, hnj⟩ := (hq.mem n).mp hc
            have := hq.inj _ _ _ hnj hn
            exact absurd (UInt64.toNat_inj.mp this) (ok.2 rfl j (by simp) hj)
        simp [enc]; simpa using this
      · left
        -- y2 only returns 0, 1 or 2
        have : ∀ m (i : UInt64), y2 m q (bget s (p + 1)) i = 0 ∨ y2 m q (bget s (p + 1)) i = 1 ∨
            y2 m q (bget s (p + 1)) i = 2 := by
          intro m; induction m with
          | zero => intro i; simp [y2]
          | succ m ih =>
            intro i; simp only [y2]
            split
            · split
              · simp
              · exact ih _
            · simp
        rcases this 4294967296 0 with h' | h' | h' <;> rw [hv] at h' <;> simp_all

/-- `nk`'s tabulated `allParamsDefined` agrees with con-leche's on every node it reports (or says 2) -/
theorem z2_sound {nms : List Name} {s q : Buf} {params : List Name} (hs : s.length + 3 < 2 ^ 64)
    (hq : PRel nms q params) (n k : Nat) {l : Level}
    (hk : k < (z2 n s q bnew 0).length) (hl : LvAt nms s k l) :
    bget (z2 n s q bnew 0) (UInt64.ofNat k) = 2 ∨
      bget (z2 n s q bnew 0) (UInt64.ofNat k) = enc (l.allParamsDefined params) := by
  rw [z2_eq] at hk ⊢; exact tab_sound hs (step2 hs hq) n k hk l hl

end Depfree
