/- Machine bridge (Opus box E): semantics of leaves and prim closings: `leafS`, `localS` (+ `localT_succ`),
`fin1S` / `fin2S` / `fin3S`.  Run theorems: EVSLeaf.lean / EVSFin.lean. -/
import Nano.Run.EVXC
import Nano.Run.ExprEV
namespace Templates
open CallProbe

/-- one push of `V env`.  The code does not ask for room; the meaning does, and a run never hears "no": Nano/Run/Open.lean -/
def leafS (V : Env → UInt64) : SemW := fun env sp H => if H.top + 8 ≤ sp then some ([V env], H) else none

/-- LOCAL k w: w single pushes -/
def localS (k : Nat) : Nat → SemW
  | 0 => nilS
  | w + 1 => pairS 1 (leafS (fun env => env k)) (localS (k + 1) w)

theorem localT_succ (p k w : Nat) : localT p k (w + 1) = localT p k 1 ++ localT p (k + 1) w := by
  simp [localT]

/-! ## operand block + closing fragment -/

def fin1S (SP : SemW) (F : UInt64 → Nat → Hp → Option (UInt64 × Hp)) : SemW :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a] => (F a (sp - 8) r.2).map fun x => ([x.1], x.2)
    | _ => none
def fin2S (SP : SemW) (F : UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)) : SemW :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b] => (F a b (sp - 16) r.2).map fun x => ([x.1], x.2)
    | _ => none
def fin3S (SP : SemW) (F : UInt64 → UInt64 → UInt64 → Nat → Hp → Option (UInt64 × Hp)) : SemW :=
  fun env sp H => (SP env sp H).bind fun r => match r.1 with
    | [a, b, c] => (F a b c (sp - 24) r.2).map fun x => ([x.1], x.2)
    | _ => none

end Templates
