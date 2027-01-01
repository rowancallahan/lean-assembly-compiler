-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
import SparseX86
/-! The two loops of nano's translator to x86-64 (`e122`: where each instruction begins; `e123`: the code) in pieces, in the tree form of SparseX86.lean. -/
set_option autoImplicit false
namespace Made
open CS

/- Equality of trees as a plain recursion: with `deriving DecidableEq` the kernel needs many GB for two small trees -/
def treeEq : T → T → Bool
  | .nil, .nil => true
  | .node v l r, .node v' l' r' => v == v' && treeEq l l' && treeEq r r'
  | _, _ => false
theorem treeEq_sound : ∀ a b : T, treeEq a b = true → a = b
  | .nil, .nil, _ => rfl
  | .nil, .node .., h => by simp [treeEq] at h
  | .node .., .nil, h => by simp [treeEq] at h
  | .node v l r, .node v' l' r', h => by
    simp only [treeEq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, treeEq_sound l l' h.1.2, treeEq_sound r r' h.2]

structure TS where
  (i : UInt64)
  (z o : SB)

def sbEq (a b : SB) : Bool := a.n == b.n && treeEq a.t b.t
theorem sbEq_sound (a b : SB) (h : sbEq a b = true) : a = b := by
  obtain ⟨n, t⟩ := a; obtain ⟨m, u⟩ := b
  simp only [sbEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, treeEq_sound _ _ h.2]
def tsEq (a b : TS) : Bool := a.i == b.i && sbEq a.z b.z && sbEq a.o b.o
theorem tsEq_sound (a b : TS) (h : tsEq a b = true) : a = b := by
  obtain ⟨i, z, o⟩ := a; obtain ⟨j, y, q⟩ := b
  simp only [tsEq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, sbEq_sound _ _ h.1.2, sbEq_sound _ _ h.2]

def goes (c : SB) (n : UInt64) (s : TS) : Bool := decide (s.i < n) && !(CS.e120 c n s.i == 0)
def step122 (c : SB) (n : UInt64) (s : TS) : TS :=
  let o1 := CS.e121 c n s.z s.o s.i
  ⟨s.i + 1, spush s.z (ssize o1), o1⟩
def step123 (c : SB) (n : UInt64) (z : SB) (s : TS) : TS := ⟨s.i + 1, s.z, CS.e121 c n z s.o s.i⟩
def iter122 (c : SB) (n : UInt64) : Nat → TS → TS
  | 0, s => s
  | k + 1, s => if goes c n s then iter122 c n k (step122 c n s) else s
def iter123 (c : SB) (n : UInt64) (z : SB) : Nat → TS → TS
  | 0, s => s
  | k + 1, s => if s.i < n then iter123 c n z k (step123 c n z s) else s

theorem iter122_add (c : SB) (n : UInt64) (a b : Nat) : ∀ s, iter122 c n (a + b) s = iter122 c n b (iter122 c n a s) := by
  induction a with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro s
    rw [Nat.add_right_comm]
    by_cases h : goes c n s = true
    · simp only [iter122, h, ite_true]; exact ih _
    · simp only [iter122, h]
      cases b <;> simp [iter122, h]
theorem iter123_add (c : SB) (n : UInt64) (z : SB) (a b : Nat) : ∀ s, iter123 c n z (a + b) s = iter123 c n z b (iter123 c n z a s) := by
  induction a with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro s
    rw [Nat.add_right_comm]
    by_cases h : s.i < n
    · simp only [iter123, h, ite_true]; exact ih _
    · simp only [iter123, h, ite_false]
      cases b <;> simp [iter123, h]

theorem e122_iter (c : SB) (n : UInt64) (m : Nat) : ∀ k s, CS.e122 (m + 1 + k) c n s.i s.z s.o =
    CS.e122 (m + 1) c n (iter122 c n k s).i (iter122 c n k s).z (iter122 c n k s).o
  | 0, _ => rfl
  | k + 1, s => by
    rw [show m + 1 + (k + 1) = (m + 1 + k) + 1 from rfl]
    by_cases h : goes c n s = true
    · have g := h
      simp only [goes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at g
      have e : (CS.e120 c n s.i == 0) = false := g.2
      simp only [iter122, h, ite_true]
      rw [CS.e122.eq_2]
      simp only [g.1, ite_true, e, Bool.false_eq_true, ite_false]
      exact e122_iter c n m k (step122 c n s)
    · simp only [iter122, h]
      simp only [Bool.false_eq_true, ite_false]
      simp only [goes, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      by_cases hi : s.i < n
      · have e : (CS.e120 c n s.i == 0) = true := by
          cases hb : (CS.e120 c n s.i == 0)
          · exact absurd ⟨hi, hb⟩ h
          · rfl
        rw [CS.e122.eq_2, CS.e122.eq_2]; simp only [hi, ite_true, e]
      · rw [CS.e122.eq_2, CS.e122.eq_2]; simp only [hi, ite_false]
theorem e123_iter (c : SB) (n : UInt64) (z : SB) (m : Nat) : ∀ k s, CS.e123 (m + k) c n z s.i s.o =
    CS.e123 m c n z (iter123 c n z k s).i (iter123 c n z k s).o
  | 0, _ => rfl
  | k + 1, s => by
    rw [show m + (k + 1) = (m + k) + 1 from rfl]
    by_cases h : s.i < n
    · simp only [iter123, h, ite_true]
      rw [CS.e123.eq_2]; simp only [h, ite_true]
      exact e123_iter c n z m k (step123 c n z s)
    · simp only [iter123, h, ite_false]
      rw [CS.e123.eq_2]; simp only [h, ite_false]
      cases m with
      | zero => rfl
      | succ m => rw [CS.e123.eq_2]; simp only [h, ite_false]

/-- `CS.e124` with the loops' fuel as a letter -/
def e124At (fuel : Nat) (c : SB) : SB :=
  let n := ssize c;
  if n == 0 then snew else if 262144 < n then snew else
  let z := CS.e122 fuel c n 0 (spush snew 0) snew;
  if ssize z == 0 then snew else CS.e123 fuel c n z 0 snew
theorem e124_at (c : SB) : CS.e124 c = e124At 16777216 c := by delta CS.e124 e124At; rfl

/-- `e124At` from its two loops -/
theorem e124_of (fuel k1 k2 : Nat) (c : SB) (e1 e2 : TS) (f1 : k1 < fuel) (f2 : k2 ≤ fuel)
    (some_ : ¬ (ssize c == 0) = true) (few : ¬ 262144 < ssize c)
    (all1 : iter122 c (ssize c) k1 ⟨0, spush snew 0, snew⟩ = e1) (done1 : ¬ e1.i < ssize c) (fits : sget e1.z (ssize c) < 1073741824)
    (z0 : ¬ (ssize e1.z == 0) = true)
    (all2 : iter123 c (ssize c) e1.z k2 ⟨0, e1.z, snew⟩ = e2) (done2 : ¬ e2.i < ssize c) : e124At fuel c = e2.o := by
  have z : CS.e122 fuel c (ssize c) 0 (spush snew 0) snew = e1.z := by
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 + k1 := ⟨fuel - 1 - k1, by omega⟩
    have q := e122_iter c (ssize c) m k1 ⟨0, spush snew 0, snew⟩
    rw [all1] at q; rw [q, CS.e122.eq_2]; simp only [done1, ite_false, fits, ite_true]
  have o : CS.e123 fuel c (ssize c) e1.z 0 snew = e2.o := by
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m + k2 := ⟨fuel - k2, by omega⟩
    have q := e123_iter c (ssize c) e1.z m k2 ⟨0, e1.z, snew⟩
    rw [all2] at q; rw [q]
    cases m with
    | zero => rfl
    | succ m => rw [CS.e123.eq_2]; simp only [done2, ite_false]
  unfold e124At
  simp only [ite_eq_right some_, ite_eq_right few, z, ite_eq_right z0, o]
end Made
