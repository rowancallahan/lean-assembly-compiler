import Nano.Expr.Chk
/- usage: Testing/scripts/lean_run.sh Testing/nano/expr/chk_test.lean SRC... : for each source nano accepts, its
emitted Expr table e passes `chkD e` (the decoder's text checks back to e: the entry point applies to e). -/
open ExprSpec
def main (args : List String) : IO Unit := do
  let mut ok := 0; let mut bad := 0; let mut rej := 0
  for f in args do
    match emitXs (← IO.FS.readBinFile f).toList with
    | .error _ => rej := rej + 1
    | .ok o => if chkD o then ok := ok + 1 else bad := bad + 1; IO.println s!"{f}: chkD false"
  IO.println s!"chkD: {ok} pass, {bad} fail, {rej} sources rejected by emitXs"
