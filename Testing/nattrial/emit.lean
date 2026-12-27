import Nano.Expr.ExprSpec
/-- `lean --run emit.lean FILE..`: nano's reference front end on each text -/
def main (as : List String) : IO Unit := do
  for a in as do
    match ExprSpec.emitXs (← IO.FS.readBinFile a).toList with
    | .ok o => IO.println s!"{a}: ok, {o.length} defs"
    | .error e => IO.println s!"{a}: rejected: {e}"
