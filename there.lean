-- SPDX-License-Identifier: GPL-2.0-only
import Lean
/-! `lean --run there.lean MODULE ..`: everything that the theorems and definitions in these modules, and in all that they import, are made of is there. Lean takes the first file with a module's name and does not say so if a proof was made with another one, and `#print axioms` skips a constant that is missing. Lean's own modules are only looked up.
Each file is read once. A set of modules is a number: bit `i` is module `i`. -/
open Lean
structure Read where
  number : Std.HashMap Name Nat := {}      -- of each module
  below : Array Nat := #[]                 -- a module and all that it imports
  data : Array (Name × Array ModuleData) := #[]
  owners : Std.HashMap Name Nat := {}      -- the modules that have a constant with this name
def parts (name : Name) : IO (Array System.FilePath) := do
  let f ← findOLean name; assert! ← f.pathExists
  [f.addExtension "server", f.addExtension "private"].foldlM (init := #[f]) fun l g => return if ← g.pathExists then l.push g else l
partial def visit (name : Name) : StateT Read IO Nat := do
  if let some i := (← get).number[name]? then return (← get).below[i]!
  let l := (← readModuleDataParts (← parts name)).map (·.1)
  let mut set := 0
  for d in l do for i in d.imports do set := set ||| (← visit i.module)
  let i := (← get).below.size; set := set ||| (1 <<< i)
  modify fun r => { r with number := r.number.insert name i, below := r.below.push set, data := r.data.push (name, l) }
  for d in l do for c in d.constNames do modify fun r => { r with owners := r.owners.alter c fun o => some (o.getD 0 ||| (1 <<< i)) }
  return set
def main (roots : List String) : IO Unit := do
  assert! !roots.isEmpty
  initSearchPath (← findSysroot)
  let (_, r) ← (roots.forM fun m => discard (visit m.toName)).run {}
  let mut n := 0; let mut k := 0
  for h : i in [0:r.data.size] do
    let (name, l) := r.data[i]
    if [`Init, `Std, `Lean].contains name.getRoot then continue
    k := k + 1
    for d in l do for c in d.constants do
      n := n + 1
      for used in c.getUsedConstantsAsSet do
        unless r.owners.getD used 0 &&& r.below[i]! != 0 do throw (.userError s!"FAIL {name}: {c.name} is made of {used}, which is not there")
  assert! n > 0
  IO.println s!"ok nothing is missing: {n} constants of {k} modules"
