/- Nano/Run/AllocCode: the words of the allocator's two routines (what they do: Nano/Run/AllocRun.lean). -/
import Nano.Run.Alloc
import Nano.Run.Expr
namespace CallProbe
open Templates

/-- free: the block in t0 becomes the first free one of its size.  x14 := the heap's start; x15 := the head for the size, x7 := the room of that size, from the smallest one on
(words 5 to 8) until it is the room of the block -/
def giveT : List J := [.ld 6 5 8, .ld 14 30 (-8), .alu 2 14 30 14, .addi 15 14 0, .addi 7 0 4,
  .bgeu 7 6 4, .slli 7 7 1, .addi 15 15 8, .jal 0 (-3),
  .ld 6 15 0, .sd 6 5 0, .alu 2 6 5 14, .sd 6 15 0, .jalr 0 1]

/-- bnew: the first free block of size `i`, else new memory; its address is pushed (word 9 is never reached: a `beq` of this machine jumps 2 or 7 words) -/
def takeT (tgt q i : Nat) : List J :=
  let W : UInt64 := UInt64.ofNat ((capOf i + 2) * 8)
  let l := (liT 6 W).length
  let l' := (liT 7 (UInt64.ofNat (capOf i))).length
  [.ld 6 30 (-8), .alu 2 6 30 6, .ld 7 6 (8 * i), .beq 7 0 7, .alu 1 5 6 7, .ld 7 5 0, .sd 7 6 (8 * i), .sd 0 5 0, .jal 0 ((13 + l + l' : Nat) : Int), .jal 0 0] ++ ([.addi 5 30 (-8)] ++
    (liT 6 W ++ ([.alu 1 6 6 30, .bgeu 31 6 2, .jal 0 ((tgt : Int) - ((q + 11 + l + 2 : Nat) : Int))] ++
    (liT 7 (UInt64.ofNat (capOf i)) ++ ([.sd 7 5 8, .ld 7 5 0, .alu 1 7 7 6, .alu 2 7 7 30, .sd 0 5 0, .addi 30 6 0, .sd 7 30 (-8)] ++
      (pushA tgt (q + 21 + l + l') 5 ++ [.jalr 0 1]))))))

/-- the start: heads of the 27 lists of free blocks := 0, the word below the top := the distance to the heap's start, which is x12 + 16 -/
def initT : List J := [.addi 5 12 16, .addi 6 12 232, .bgeu 5 6 4, .sd 0 5 0, .addi 5 5 8, .jal 0 (-3), .addi 5 0 224, .sd 5 6 0, .jalr 0 1]

/-- the program `C` has the two routines at their words -/
structure Routines (C : List J) : Prop where
  give : At C 11 giveT
  take : At C 25 (takeT 1 25 iniSize)

theorem Routines.lt {C} (h : Routines C) : 25 < C.length := by
  have := h.take 0 (by simp [takeT])
  rcases Nat.lt_or_ge 25 C.length with q | q
  · exact q
  · rw [List.getElem?_eq_none q] at this; simp [takeT] at this

end CallProbe
