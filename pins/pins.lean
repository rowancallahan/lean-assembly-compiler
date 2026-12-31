-- SPDX-License-Identifier: GPL-2.0-only
import Lean
/-! # What the main theorems say, as text to compare
pins.lean NAMES STATEMENTS DEFINITIONS: NAMES has a line `Module theorem` for each. Writes each statement, and the name and a hash of each definition that it stands on, however far below, but for those of Lean itself. A proof is no part of it. The hash (64 bits) finds mistakes; it is no protection against somebody who looks for two terms with the same one. -/
open Lean
/-- a hash of the whole term: constants by name, no names of variables -/
partial def dig (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 1 (hash i))
    | .sort u => pure (mixHash 2 (hash u))
    | .const n us => pure (mixHash 3 (mixHash (hash n) (hash us)))
    | .app f a => return mixHash 4 (mixHash (← dig f) (← dig a))
    | .lam _ t b i => return mixHash 5 (mixHash (hash i) (mixHash (← dig t) (← dig b)))
    | .forallE _ t b i => return mixHash 6 (mixHash (hash i) (mixHash (← dig t) (← dig b)))
    | .letE _ t v b _ => return mixHash 7 (mixHash (← dig t) (mixHash (← dig v) (← dig b)))
    | .lit (.natVal n) => pure (mixHash 8 (hash (toString n)))
    | .lit (.strVal s) => pure (mixHash 9 (hash s))
    | .mdata _ e => dig e
    | .proj n i e => return mixHash 10 (mixHash (hash n) (mixHash (hash i) (← dig e)))
    | .fvar _ | .mvar _ => panic! "an open term"
  modify (·.insert e h); return h
/-- the terms that make up a constant: of a theorem only what it says -/
def parts (c : ConstantInfo) : Array Expr × Array Name := match c with
  | .thmInfo t => (#[t.type], #[])
  | .inductInfo t => (#[t.type], t.ctors.toArray)
  | c => (match c.value? (allowOpaque := true) with | some e => #[c.type, e] | none => #[c.type], #[])
unsafe def main (args : List String) : IO Unit := do
  let [names, says, defs] := args | throw (.userError "pins.lean NAMES STATEMENTS DEFINITIONS")
  let mut want : Array (Name × Name) := #[]
  for l in ← IO.FS.lines names do
    let [m, n] := l.splitOn " " | throw (.userError s!"not a module and a name: {l}")
    want := want.push (m.toName, n.toName)
  if want.isEmpty then throw (.userError "no names")
  initSearchPath (← findSysroot)
  enableInitializersExecution      -- so that the notation is read, too
  let mods := want.foldl (fun a (m, _) => if a.contains m then a else a.push m) #[]
  let env ← importModules ((#[`Init] ++ mods).map ({ module := · })) {} (loadExts := true)
  let opts := (((({} : Options).set `format.width (200 : Nat)).set `pp.fullNames true).set `pp.maxSteps (1000000 : Nat)).set `pp.deepTerms true
  let home := fun (n : Name) => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let mut text := ""; let mut todo : Array Name := #[]
  for (m, n) in want do
    let some c := env.find? n | throw (.userError s!"there is no {n}")
    let .thmInfo t := c | throw (.userError s!"{n} is no theorem")
    unless home n == some m do throw (.userError s!"{n} is not in {m}")
    let ((f : Format), _) ← (Meta.ppExpr t.type).run'.toIO { fileName := "", fileMap := default, options := opts, maxRecDepth := 100000, maxHeartbeats := 0 } { env }
    text := text ++ s!"{n}\n{f.pretty 200}\n\n"
    todo := todo ++ t.type.getUsedConstants
  let mut seen : NameSet := {}; let mut lines : Array String := #[]; let mut memo : Std.HashMap Expr UInt64 := {}
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some m := home n | throw (.userError s!"{n} has no module")
    if [`Init, `Std, `Lean].contains m.getRoot then continue
    let some c := env.find? n | throw (.userError s!"there is no {n}")
    let (es, more) := parts c; let mut h := hash (more.toList)
    for e in es do
      let (k, memo') := (dig e).run memo; memo := memo'; h := mixHash h k; todo := todo ++ e.getUsedConstants
    todo := todo ++ more; lines := lines.push s!"{n} {h}"
  IO.FS.writeFile says text
  IO.FS.writeFile defs (String.join ((lines.qsort (· < ·)).toList.map (· ++ "\n")))
  IO.println s!"{want.size} statements, {lines.size} definitions below them"
