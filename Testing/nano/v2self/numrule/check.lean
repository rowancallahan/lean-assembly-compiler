/- Testing/nano/v2self/numrule/check.lean: the number rule (Nano/Parser/NumSpec.lean) in nano's reference front end.  UNPROVEN test glue.
`check LISTFILE`: per file `PATH VERDICT`: `ok`, or the stage that rejects; ` CODE DIFFERS` if the rule's code (Nano/Parser/NumC.lean) says something
else than the rule.  The rest of the front end is `ExprSpec.emitXs`.
`check LISTFILE INPUTS` (one input per line, bytes in decimal): for an accepted program also ` = OUT;OUT;…`, what `Sem` computes.
`check LISTFILE INPUTS own`: the ownership check (`C.o41`) too; a program that it refuses gets the verdict `own`.  Then the verdict is the compiler's, but for its limits. -/
import Nano.Parser.NumC
import Nano.Expr.ExprSpec
import Nano.Main.SemCore
import Nano.Ownership.Drop
open ExprSpec ParSpec
/-- `ExprSpec.emitXs`: does it accept, or which stage refuses -/
def run (src : List UInt8) : Except String (List (String × X × X)) := emitXs src
/-- the rule's code (`C.u10`) says the same as the rule -/
def codeOk (p : List DefA) : Bool := (C.u10 (serialize p) != []) == NumSpec.numOkP p
def parse (src : List UInt8) : Option (List DefA) := do
  let toks ← tokens (← DsSpec.ds (← lexN src))
  (pDefs (8 * toks.length + 8) (toks.length + 1) [] toks).map (·.2)
def sem (src : List UInt8) (inp : List UInt8) : String :=
  match (do let ws ← lexN src; let ts ← DsSpec.ds ws; let toks ← tokens ts; pDefs (8 * toks.length + 8) (toks.length + 1) [] toks) with
  | some (_, as) => match NanoMain.Sem NanoMain.κC as inp with
    | .ok o => " ".intercalate (o.map fun b => toString b.toNat)
    | .error .cap => "cap"
    | .error .big => "big"
    | .error .stuck => "stuck"
  | none => "?"
def main (a : List String) : IO Unit := do
  unless a.length ≤ 2 || a[2]? == some "own" do throw (IO.userError "the third argument is `own`")
  let ins ← match a[1]? with
    | some (f : String) => pure ((← IO.FS.lines f).toList.map fun l => (l.splitOn " ").filterMap fun w => w.toNat?.map (·.toUInt8))
    | none => pure []
  for f in (← IO.FS.lines a[0]!) do
    let b := (← IO.FS.readBinFile f).toList
    let n := match run b with
      | .ok r => if a[2]? == some "own" && ((parse b).map fun p => (C.o41 (serialize p)).isEmpty) != some false then Except.error "own" else Except.ok r
      | e => e
    let s := match n with | .ok _ => "ok" | .error e => e
    let v := match n with | .ok _ => if ins.isEmpty then "" else " = " ++ ";".intercalate (ins.map (sem b)) | _ => ""
    let c := match parse b with | some p => if codeOk p then "" else " CODE DIFFERS" | none => ""
    IO.println s!"{f} {s}{c}{v}"
