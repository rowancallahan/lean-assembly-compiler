/- dump_root.lean: prints the first component of every constant name and of every `export` alias of the environment a
Lean file without imports starts from (`import Init`), one per line, sorted.  A top-level `def n` in such a file is
rejected by Lean when `n` is a constant there (`def flip`); when `n` is an alias (`max` for `Max.max`) the def is
accepted but every use of `n` is ambiguous.  Names that are only a namespace prefix (first component of a longer
name) are listed too (a def with such a name could meet an existing `n.…` auxiliary name).  Run by gen_names.sh with
the repo's pinned toolchain. -/
import Lean
open Lean
def root : Name → Option String
  | .str .anonymous s => some s
  | .str p _ => root p
  | .num p _ => root p
  | .anonymous => none
unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := `Init}] {} (loadExts := true)
  let mut out : Std.HashSet String := {}
  for (n, _) in env.constants.toList do
    match root n with
    | some s => out := out.insert s
    | none => pure ()
  for (n, _) in (aliasExtension.getState env).toList do
    match root n with
    | some s => out := out.insert s
    | none => pure ()
  for s in out.toArray.qsort (· < ·) do IO.println s
