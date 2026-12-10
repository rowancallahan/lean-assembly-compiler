/- LOOP / CONTINUE: definitions for Gen's fuel loop on the abstract machine J.  This file holds no run theorem.
Layout (g36 LOOP + g37 items 11/10): HEAD: ld t0, fuel(s0); beq t0, x0, +2; jal STEP; zero arm …(exits to E);
STEP: addi t0, t0, −1; sd t0, fuel(s0); step arm …(exits to E, or CONTINUE: new state into the slots, jal HEAD).
Contents: `upd2` (two updates at one key), `dec` (the fuel decrement), `head` (the three HEAD instructions), and
`LoopR` (a loop semantics as an inductive relation over abstract arm results `QZ`, `QS` and a CONTINUE relation
`Cont`; it has no user).  The loop rule in use is `loopXS` (EVSLoop.lean), with semantics `loopS` (EVXL.lean). -/
import Nano.Run.Call

namespace LoopT
open CallProbe

abbrev Env := Nat → UInt64

theorem upd2 {α} (f : Nat → α) (k : Nat) (a b : α) : upd (upd f k a) k b = upd f k b := by
  funext i; by_cases h : i = k <;> simp [upd, h]

/-- the fuel decrement STEP performs -/
def dec (env : Env) : Env := upd env 0 (UInt64.ofNat (ea (env 0) (-1)))

inductive LoopR (QZ QS : Env → St → Prop) (Cont : Env → Env → Prop) : Env → St → Prop
  | zero {env s'} : env 0 = 0 → QZ env s' → LoopR QZ QS Cont env s'
  | exit {env s'} : env 0 ≠ 0 → QS (dec env) s' → LoopR QZ QS Cont env s'
  | cont {env env' s'} : env 0 ≠ 0 → Cont (dec env) env' → LoopR QZ QS Cont env' s' → LoopR QZ QS Cont env s'

def head (off0 : Int) (dS : Int) : List J := [.ld 5 8 off0, .beq 5 0 2, .jal 0 dS]

end LoopT
