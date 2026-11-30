import H
open Lean
/-- constants in the closure of the roots whose value mentions `Lean.opaqueId`, or that are opaque/axiom -/
partial def scan (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut wf : Array Name := #[]
  let mut opq : Array Name := #[]
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    match ci with
    | .thmInfo t => (if t.value.getUsedConstants.contains ``Lean.opaqueId then wf := wf.push n); continue
    | .opaqueInfo _ => opq := opq.push n; continue
    | .axiomInfo _ => opq := opq.push n; continue
    | _ => pure ()
    let some v := ci.value? | continue
    let used := v.getUsedConstants
    if used.contains ``Lean.opaqueId then wf := wf.push n
    for u in used do
      unless seen.contains u do todo := u :: todo
  IO.println s!"closure {seen.size}"
  IO.println s!"WF(opaqueId): {wf.toList}"
  IO.println s!"opaque/axiom: {opq.toList}"
run_meta scan [``step, ``F, ``ConLeche.PropWhen.ifAllZero]
