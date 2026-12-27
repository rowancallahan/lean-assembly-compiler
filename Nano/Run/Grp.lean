/- The template of a group (Gen's g78, step B of Testing/notes/CODE_SIZE_2.md): the words of the leading leaf operands of a
PAIR / CALL / PRIM are stored behind ONE room check, `t6 -= 8 n; bgeu t6 t5; jal oom`, then per word `load t0; sd t0 off(t6)`.
A new kind of word (`PushW.PW`) is one more case of `pwJ`, `pwV` and `pw_srun` (GrpRun.lean). -/
import Nano.Run.Expr
import Nano.Base.PushW
namespace Templates
open CallProbe PushW

/-- load one word to t0 -/
def pwJ (p : Nat) : PW → List J
  | .c v => liT 5 v
  | .s k => [.ld 5 8 (offOf p k)]
/-- its value -/
def pwV (env : Nat → UInt64) : PW → UInt64
  | .c v => v
  | .s k => env k
/-- the word's slot is in the frame -/
def pwOk (nl : Nat) : PW → Prop
  | .c _ => True
  | .s k => k < nl
/-- the stores, the last word at t6 -/
def grpJ (p : Nat) : List PW → List J
  | [] => []
  | w :: ws => pwJ p w ++ [.sd 5 31 (8 * (ws.length : Int))] ++ grpJ p ws
def grpT (p : Nat) (ws : List PW) (h : Nat) : List J :=
  if ws = [] then [] else
  [.addi 31 31 (-(8 * (ws.length : Int))), .bgeu 31 30 2, .jal 0 ((1 : Int) - ((h : Int) + 2))] ++ grpJ p ws
def grpL (ws : List PW) : Nat := (grpT 0 ws 0).length

theorem pwJ_len (p q : Nat) (w : PW) : (pwJ p w).length = (pwJ q w).length := by cases w <;> rfl
theorem grpJ_len (p q : Nat) : ∀ ws, (grpJ p ws).length = (grpJ q ws).length
  | [] => rfl
  | w :: ws => by simp [grpJ, pwJ_len p q w, grpJ_len p q ws]
theorem grpT_len (p : Nat) (ws : List PW) (h : Nat) : (grpT p ws h).length = grpL ws := by
  unfold grpL grpT; split
  · rfl
  · simp [grpJ_len p 0 ws]
@[simp] theorem grpT_nil (p h : Nat) : grpT p [] h = [] := rfl
@[simp] theorem grpL_nil : grpL [] = 0 := rfl

end Templates
