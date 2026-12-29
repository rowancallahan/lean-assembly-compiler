/- Nano/Run/AllocCode: the words of the allocator's two routines (what they do: Nano/Run/AllocRun.lean). -/
import Nano.Run.Expr
namespace CallProbe

/-- free: the block in t0 becomes the first of the list -/
def giveT : List J := [.ld 6 30 (-8), .sd 6 5 0, .alu 2 6 30 5, .sd 6 30 (-8), .jalr 0 1]

/-- bnew: the first free block, else new memory; its address is pushed (word 7 is never reached: a `beq` of this machine jumps 2 or 7 words) -/
def takeT (tgt q κ : Nat) : List J :=
  let W : UInt64 := UInt64.ofNat ((κ + 2) * 8)
  let l := (liT 6 W).length
  let l' := (liT 7 (UInt64.ofNat κ)).length
  [.ld 6 30 (-8), .beq 6 0 7, .alu 2 5 30 6, .ld 6 5 0, .sd 6 30 (-8), .sd 0 5 0, .jal 0 ((10 + l + l' : Nat) : Int), .jal 0 0] ++ ([.addi 5 30 (-8)] ++
    (liT 6 W ++ ([.alu 1 6 6 30, .bgeu 31 6 2, .jal 0 ((tgt : Int) - ((q + 9 + l + 2 : Nat) : Int))] ++
    (liT 7 (UInt64.ofNat κ) ++ ([.sd 0 5 0, .sd 7 5 8, .addi 30 6 0, .sd 0 30 (-8)] ++ (pushA tgt (q + 16 + l + l') 5 ++ [.jalr 0 1]))))))

/-- the program `C` has the two routines at their words -/
structure Routines (C : List J) (κ : Nat) : Prop where
  give : At C 11 giveT
  take : At C 16 (takeT 1 16 κ)

theorem Routines.lt {C κ} (h : Routines C κ) : 16 < C.length := by
  have := h.take 0 (by simp [takeT])
  rcases Nat.lt_or_ge 16 C.length with q | q
  · exact q
  · rw [List.getElem?_eq_none q] at this; simp [takeT] at this

end CallProbe
