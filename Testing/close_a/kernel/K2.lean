import ConLeche.Cached.Installed
import ConLeche.Frontend.ExportC
import ConLeche.Frontend.Prepare
open ConLeche
def main' : IO Unit := do
  let s ← IO.FS.readFile "/home/user/lean-assembly-compiler/Testing/close_a/kernel/tinyk.ndjson"
  let .ok r := Frontend.parseExportD s | throw (IO.userError "parse")
  match Cached.checkDecls .verified natOpPinSets r.decls with
  | .ok _ => IO.println "raw ok"
  | .error (e, n) => IO.println s!"raw error at {n}: {repr e}"
  IO.println s!"{repr r.decls}"
#eval main'
