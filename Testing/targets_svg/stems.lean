import Lean
import Main
/-! the C name, the name, inline or not, and the number of arguments of each definition of lean-svg -/
open Lean Meta
run_meta do
  let env ← getEnv; let h ← IO.FS.Handle.mk "stems.txt" .write
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    if [`Init,`Std,`Lean,`Lake].contains (env.header.moduleNames[i.toNat]!.getRoot) then continue
    unless ci matches .defnInfo _ | .opaqueInfo _ do continue
    let k ← try forallTelescopeReducing ci.type fun xs _ => return xs.size catch _ => pure 1
    h.putStrLn s!"{getSymbolStem env n}\t{n}\t{if Lean.Compiler.hasInlineAttribute env n || Lean.Compiler.hasMacroInlineAttribute env n then 1 else 0}\t{k}"
