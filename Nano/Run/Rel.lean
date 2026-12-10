/- SCALAR_FREE (Testing/notes/SCALAR_FREE.md): a RELEASING prim, BSIZE / BGET whose buffer operand is not a LOCAL
(Gen `g59`), saves the heap top before its operands (Gen's visit: `g22 o 30`, the checked push of t5) and restores it
after the prim (`g60`).  Semantics `relS`, heap image `relH`, templates `restT`. -/
import Nano.Run.EVXP
import Nano.Run.Expr
import Nano.Parser.ParSpec
namespace Templates
open CallProbe ParSpec

/-- Gen `g59`: BSIZE (6) or BGET (7) whose first operand is not a LOCAL -/
def relP (pn : Nat) (as : List Nd) : Bool :=
  match as with
  | .loc _ _ :: _ => false
  | _ => pn == 6 || pn == 7

/-- the heap image after a releasing prim: the saved top `t`; the cells the inner result knew (below its top) -/
def relH (t : Nat) (H : Hp) : Hp := ⟨t, fun a => if a < H.top then H.m a else none⟩

/-- the releasing wrapper: a checked push of the heap top, the inner node one word lower, the top restored -/
def freeS (S : SemW) : SemW := fun env sp H =>
  if H.top + 8 ≤ sp then (S env (sp - 8) H).map fun r => (r.1, relH H.top r.2) else none

/-- `freeS` when `b` -/
def relS (b : Bool) (S : SemW) : SemW := if b then freeS S else S

/-- Gen `g60`: `ld t0,0(t6); ld t1,8(t6); t6 += 8; t5 := t1; sd t0,0(t6)` -/
def restT : List J := [.ld 5 31 0, .ld 6 31 8, .addi 31 31 8, .addi 30 6 0, .sd 5 31 0]

/-- the template of a releasing node at word h around the inner template `t` (at h + 4) -/
def relT (b : Bool) (h : Nat) (t : List J) : List J := if b then pushA 1 h 30 ++ t ++ restT else t

/-- the extra words of a releasing node -/
def relN (b : Bool) : Nat := if b then 9 else 0

/-- where the inner template starts -/
def relO (b : Bool) : Nat := if b then 4 else 0

theorem relT_len (b : Bool) (h : Nat) (t : List J) : (relT b h t).length = t.length + relN b := by
  cases b <;> simp [relT, relN, pushA, push, restT] <;> omega

theorem relP_of {pn : Nat} (as : List Nd) (h6 : pn ≠ 6) (h7 : pn ≠ 7) : relP pn as = false := by
  unfold relP; split <;> simp [h6, h7]

theorem relP_true {pn : Nat} {as : List Nd} (h : relP pn as = true) : pn = 6 ∨ pn = 7 := by
  unfold relP at h; split at h
  · cases h
  · simpa using h

@[simp] theorem relS_false (S : SemW) : relS false S = S := rfl
@[simp] theorem relS_true (S : SemW) : relS true S = freeS S := rfl
@[simp] theorem relN_false : relN false = 0 := rfl
@[simp] theorem relO_false : relO false = 0 := rfl
@[simp] theorem relT_false (h : Nat) (t : List J) : relT false h t = t := rfl

end Templates
