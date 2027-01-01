-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
import X86K.JX86Top
import Nano.Run.GenWords
/-! The main loop of nano's code generator (`C.g39`) in pieces, so that the kernel can run one piece at a time. The way is BOXLINK's (branch keep_round1_boxlink, Testing/restricted/Link/BytesStep.lean), here for `C.e70` of the x86-64 compiler. Also `C.e72` from a plain check of the list. -/
set_option autoImplicit false
namespace Made
open C

structure GS where
  (r o k t f : Buf)
deriving DecidableEq

def gStep (x : Buf) (s : GS) : GS :=
  let (r1, y) := g54 x s.r s.o s.k s.t s.f
  let (o1, y1) := y
  let (k1, y2) := y1
  let (t1, f1) := y2
  ⟨r1, o1, k1, t1, f1⟩

/-- `k` steps, or fewer if the loop is done -/
def gIter (x : Buf) : Nat → GS → GS
  | 0, s => s
  | k + 1, s => if g55 x s.r s.o == 1 then s else gIter x k (gStep x s)

theorem gIter_stop (x : Buf) (k : Nat) (s : GS) (h : (g55 x s.r s.o == 1) = true) : gIter x k s = s := by
  cases k <;> simp [gIter, h]

theorem gIter_add (x : Buf) (a : Nat) : ∀ b s, gIter x (a + b) s = gIter x b (gIter x a s) := by
  induction a with
  | zero => intro b s; rw [Nat.zero_add]; rfl
  | succ a ih =>
    intro b s
    rw [Nat.add_right_comm]
    by_cases h : (g55 x s.r s.o == 1) = true
    · simp only [gIter, h, ite_true, gIter_stop x b s h]
    · simp only [gIter, h]
      exact ih b (gStep x s)

theorem g39_iter (x : Buf) (n : Nat) : ∀ k s,
    g39 (n + 1 + k) x s.r s.o s.k s.t s.f =
      g39 (n + 1) x (gIter x k s).r (gIter x k s).o (gIter x k s).k (gIter x k s).t (gIter x k s).f
  | 0, _ => rfl
  | k + 1, s => by
    by_cases h : (g55 x s.r s.o == 1) = true
    · simp only [gIter, h, ite_true]
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 from rfl, g39.eq_2, ite_eq_left h, g39.eq_2, ite_eq_left h]
    · simp only [gIter, h]
      rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 from rfl, g39.eq_2, ite_eq_right h]
      exact g39_iter x n k (gStep x s)

/-- the loop with `fuel` steps at hand, from `s`, after `k` steps is done and ends with `res`. `fuel` stays a letter here, so that the kernel never counts it down -/
theorem g39_ends (x : Buf) (fuel k : Nat) (s e : GS) (res : Buf × Buf) (hk : k < fuel) (all : gIter x k s = e)
    (done : (g55 x e.r e.o == 1) = true) (ending : g56 e.r e.o e.t = res) : g39 fuel x s.r s.o s.k s.t s.f = res := by
  obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 + k := ⟨fuel - 1 - k, by omega⟩
  rw [g39_iter, all, g39.eq_2, ite_eq_left done, ending]

/-- `C.e70` with the loop's fuel as a letter -/
def e70At (fuel : Nat) (x : Buf) (u : UInt64) : Buf :=
  if 2147483647 < bsize x then bnew else
  if bget x 0 == 2 then
    let (x2, w) := g53 x;
    if w == 0 then bnew else
    let r := bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) u;
    let (r1, o) := g39 fuel x2 r (g34 bnew) bnew bnew bnew;
    if bget r1 4 == 1 then bnew else if 16777215 < bsize o then bnew else if 262143 < bsize o then bnew else o
  else bnew
theorem e70_at (x : Buf) (u : UInt64) : C.e70 x u = e70At 16777216 x u := by
  delta C.e70 e70At; rfl

/-- `e70At` from its parts -/
theorem e70_of (fuel : Nat) (x : Buf) (u : UInt64) (w : UInt64) (r1 o : Buf) (short : ¬ 2147483647 < bsize x) (irv : (bget x 0 == 2) = true)
    (width : g53 x = (x, w)) (w0 : ¬ (w == 0) = true)
    (run : g39 fuel x (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush bnew 1) 0) 0) 0) 0) 0) 0) 0) 0) u) (g34 bnew) bnew bnew bnew = (r1, o))
    (good : ¬ (bget r1 4 == 1) = true) (s1 : ¬ 16777215 < bsize o) (s2 : ¬ 262143 < bsize o) : e70At fuel x u = o := by
  unfold e70At
  rw [ite_eq_right short, ite_eq_left irv]
  simp only [width]
  rw [ite_eq_right w0]
  simp only [run]
  rw [ite_eq_right good, ite_eq_right s1, ite_eq_right s2]

/-- `C.e72` says yes if every word is below 2^32 -/
theorem e72_of (w : Buf) (hw : w.length < 2 ^ 64) (small : ∀ v ∈ w, ¬ 4294967295 < v) : ∀ (k i : Nat), w.length < i + k → i ≤ w.length → C.e72 k w i.toUInt64 = 1
  | 0, i, h, hi => by omega
  | k + 1, i, h, hi => by
    have e : (i.toUInt64 < bsize w) = (i < w.length) := by
      rw [GenRef.bsize_u]; exact propext (U64.toU_lt _ _ (by omega) hw)
    simp only [C.e72, e]
    split
    · rename_i hlt
      have g : bget w i.toUInt64 ∈ w := by
        unfold bget
        have : i.toUInt64.toNat = i := by simp [Nat.toUInt64]; omega
        rw [this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact List.getElem_mem hlt
      rw [ite_eq_right (small _ g), show i.toUInt64 + 1 = (i + 1).toUInt64 by simp [Nat.toUInt64]]
      exact e72_of w hw small k (i + 1) (by omega) (by omega)
    · rfl
end Made
