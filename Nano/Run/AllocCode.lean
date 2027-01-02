/- Nano/Run/AllocCode: the words of the allocator's routines (what they do: Nano/Run/AllocRun.lean, Nano/Run/GrowRun.lean). -/
import Nano.Run.Alloc
import Nano.Run.Expr
namespace CallProbe
open Templates

/-- x14 := the heap's start; x15 := the head of the free blocks of size 0, x7 := their room -/
def headT : List J := [.ld 14 30 (-8), .alu 2 14 30 14, .addi 15 14 0, .addi 7 0 4]
/-- from size to size until the room x7 is that of the block, x6 -/
def sizeT : List J := [.bgeu 7 6 4, .slli 7 7 1, .addi 15 15 8, .jal 0 (-3)]

/-- free: the block in t0 becomes the first free one of its size -/
def giveT : List J := .ld 6 5 8 :: (headT ++ (sizeT ++ [.ld 6 15 0, .sd 6 5 0, .alu 2 6 5 14, .sd 6 15 0, .jalr 0 1]))

/-- take a block: x14 = the heap's start, x15 = the head for the size, x7 = its room.  The first free block, else new memory; its address is pushed, and in t0
(new memory leaves 2,000 bytes free below the stack: 2016 = 16 + 2000; word 7 is never reached: a `beq` of this machine jumps 2 or 7 words) -/
def takeT (tgt q : Nat) : List J :=
  [.ld 5 15 0, .beq 5 0 7, .alu 1 5 5 14, .ld 6 5 0, .sd 6 15 0, .sd 0 5 0, .jal 0 13, .jal 0 0,
   .slli 6 7 3, .addi 6 6 2016, .alu 1 6 6 30, .bgeu 31 6 2, .jal 0 ((tgt : Int) - ((q + 12 : Nat) : Int)),
   .addi 5 30 (-8), .sd 0 5 0, .sd 7 5 8, .addi 30 6 (-2000), .alu 2 6 30 14, .sd 6 30 (-8)] ++ (pushR tgt (q + 19) 5 ++ [.jalr 0 1])

/-- the copy loop: x7 numbers from the block x14 to the block x15, four in each round (a block's room is 4, 8, 16, ..) -/
def copyT : List J := [.ld 11 14 16, .sd 11 15 16, .ld 11 14 24, .sd 11 15 24, .ld 11 14 32, .sd 11 15 32, .ld 11 14 40, .sd 11 15 40,
  .addi 14 14 32, .addi 15 15 32, .addi 7 7 (-4), .beq 7 0 2, .jal 0 (-12)]

/-- a push finds its list full.  On the stack: the number (its word is still there, below the stack pointer) and the list b.  A block of the next size is taken (word 29), the
numbers are copied, b is given back (word 11).  Then b's place on the stack and t0 hold the new block, x6 the number, x7 the length with it.  A block of the largest size: to the stub for a full list, word 6 -/
def growT (q : Nat) : List J :=
  [.addi 10 1 0, .addi 31 31 (-8), .ld 5 31 8, .ld 6 5 8, .addi 7 0 1, .slli 7 7 28, .bgeu 6 7 2, .jal 0 2, .jal 0 ((6 : Int) - ((q + 8 : Nat) : Int))] ++
  (headT ++ (sizeT ++ ([.slli 7 7 1, .addi 15 15 8, .jal 1 (((29 : Nat) : Int) - ((q + 19 : Nat) : Int)), .ld 14 31 16, .ld 7 14 0, .sd 7 5 0, .addi 15 5 0] ++
  (copyT ++ [.ld 5 31 16, .jal 1 (((11 : Nat) : Int) - ((q + 38 : Nat) : Int)), .ld 5 31 0, .addi 31 31 16, .sd 5 31 0, .ld 6 31 (-8), .ld 7 5 0, .addi 7 7 1, .addi 1 10 0, .jalr 0 1]))))

/-- the start: heads of the 27 lists of free blocks := 0, the word below the top := the distance to the heap's start, which is x12 + 16 -/
def initT : List J := [.addi 5 12 16, .addi 6 12 232, .bgeu 5 6 4, .sd 0 5 0, .addi 5 5 8, .jal 0 (-3), .addi 5 0 224, .sd 5 6 0, .jalr 0 1]

/-- the program `C` has the routines at their words; a new list is `headT` (size 0) followed by `takeT` -/
structure Routines (C : List J) : Prop where
  give : At C 11 giveT
  head : At C 25 headT
  take : At C 29 (takeT 1 29)
  grow : At C 53 (growT 53)
  init : At C 100 initT

theorem Routines.lt {C} (h : Routines C) : 108 < C.length := (List.getElem?_eq_some_iff.1 (h.init 8 (by decide))).1

end CallProbe
