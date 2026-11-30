import Lean
open Lean Meta
/-- follow kernel whnf into the major premise of a stuck match/casesOn/rec/proj until a head that does not reduce -/
partial def stuck (e : Expr) (fuel : Nat := 200) : MetaM Unit := do
  let env ← getEnv
  logInfo m!"pre: {e.getAppFn.constName?} {e.getAppFn.ctorName}"
  let w ← ofExceptKernelException (Kernel.whnf env {} e)
  let f := w.getAppFn
  logInfo m!"step: {(w.getAppFn.constName?)} | {(← ppExpr w).pretty.take 300}"
  if fuel == 0 then logInfo m!"fuel out at {f}"; return
  match w with
  | .proj _ _ s => stuck s (fuel - 1)
  | _ =>
  match f.constName? with
  | some c =>
    if let some info := (← getMatcherInfo? c) then
      let a := w.getAppArgs
      let d := a[info.getFirstDiscrPos]!
      logInfo m!"match {c} on discriminant head {(← ofExceptKernelException (Kernel.whnf env {} d)).getAppFn}"
      stuck d (fuel - 1)
    else if let some (.recInfo r) := env.find? c then
      stuck w.getAppArgs[r.getMajorIdx]! (fuel - 1)
    else if c.isStr && c.getString! == "casesOn" then
      let some (.inductInfo i) := env.find? c.getPrefix | logInfo m!"stuck at {c}"
      stuck w.getAppArgs[i.numParams + 1 + i.numIndices]! (fuel - 1)
    else logInfo m!"STUCK head: {c} (kind {repr ((env.find? c).map (·.isUnsafe))}, opaque? {(env.find? c) matches some (.opaqueInfo _)}, axiom? {(env.find? c) matches some (.axiomInfo _)})"
  | none => if let .proj _ _ s := f then stuck s (fuel - 1) else logInfo m!"whnf head not a constant: {f.ctorName}: {f}"
