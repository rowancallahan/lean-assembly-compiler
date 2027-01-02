/- semrun_batch: runs nano programs under the proved semantics (the reference of the fuzzers and of the run-time tests).  The stages: `prog`, proved to be `NanoMain.pOf`; then `Sem κC`.
   many: MANIFEST=list.txt RESULTS=res.txt lake env lean Testing/nano/v2self/fuzz/semrun_batch.lean
     manifest line: SRC INP OUT (paths without spaces).  Result line i: OK | REJ lex | REJ desugar | REJ parse | REJ num | REJ layout | REJ own | STOP cap | STOP big (a Nat reached 2^64) | STOP stuck.
   one: SRC=prog.nano INP=input.bin OUT=out.bin lake env lean ..: anything but OK is a Lean error (nonzero exit) that names it.
   (An #eval, not `--run`: the Sail model imported by Main already defines `main`.)  OUT is written only on OK.  Any other exception stops the whole run. -/
import Nano.Main.Sem
import Nano.Main.Compile
import Nano.Expr.Chk
import Nano.Lexer.DsSpec
import Nano.Parser.NumSpec
open ParSpec NanoMain

/-- the program of a text, or the stage that refuses it -/
def prog (x : List UInt8) : Except String (List DefA) :=
  match ExprSpec.lexN x with
  | none => .error "lex"
  | some ws =>
  match DsSpec.ds ws with
  | none => .error "desugar"
  | some ts =>
  match refParse ts with
  | none => .error "parse"
  | some p =>
  if NumSpec.numOkP p = false then .error "num" else
  if LaySpec.layOk x = false then .error "layout" else
  if C.o41 (serialize p) = [] then .error "own" else .ok p

/-- this order of stages is nano's own: a stage added to `NanoMain.pOf` stops this proof -/
theorem prog_pOf {x : List UInt8} {p : List DefA} (h : prog x = .ok p) : pOf x = some p := by
  unfold prog at h
  repeat' (split at h)
  all_goals first | (cases h; done) | skip
  cases h
  exact pOf_eq ⟨_, ExprSpec.lexN_sound ‹_›, ‹_›⟩ ‹_› (by simp_all)

def one (s i o : String) : IO String := do
  let src ← IO.FS.readBinFile s
  let inp ← IO.FS.readBinFile i
  match prog src.toList with
  | .error e => return "REJ " ++ e
  | .ok p =>
  match Sem κC p inp.toList with
  | .ok out => do
      IO.FS.writeBinFile o (ByteArray.mk out.toArray)
      return "OK"
  | .error .cap => return "STOP cap"
  | .error .big => return "STOP big"
  | .error .stuck => return "STOP stuck"

def batch : IO Unit := do
  let some mf ← IO.getEnv "MANIFEST" | throw (IO.userError "batch: set MANIFEST")
  let some rf ← IO.getEnv "RESULTS" | throw (IO.userError "batch: set RESULTS")
  let mut acc : Array String := #[]
  for l in (← IO.FS.lines mf) do
    match l.splitOn " " with
    | [s, i, o] => acc := acc.push (← one s i o)
    | _ => throw (IO.userError s!"batch: bad manifest line: {l}")
  IO.FS.writeFile rf (String.intercalate "\n" acc.toList ++ "\n")

def semrun : IO Unit := do
  if let some s ← IO.getEnv "SRC" then
    let some i ← IO.getEnv "INP" | throw (IO.userError "semrun: set INP")
    let some o ← IO.getEnv "OUT" | throw (IO.userError "semrun: set OUT")
    let r ← one s i o
    unless r == "OK" do throw (IO.userError s!"semrun: {r}")
  else batch

#eval semrun
