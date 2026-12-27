/- Testing/nano/v2self/numrule/check.lean: the number rule (Nano/Parser/NumSpec.lean) in nano's reference front end.  UNPROVEN test glue.
`check LISTFILE`: per file `PATH VERDICT`: `ok`, or the stage that rejects; ` CODE DIFFERS` if the rule's code (Nano/Parser/NumC.lean) says something
else than the rule.  The rest of the front end is `ExprSpec.emitXs`.
`check LISTFILE INPUTS` (one input per line, bytes in decimal): for an accepted program also ` = OUT;OUT;…`, what `Sem` computes. -/
import Nano.Parser.NumC
import Nano.Expr.ExprSpec
import Nano.Main.SemCore
open ExprSpec ParSpec
/-- `emitXs` with the number rule as a parameter: does it accept, and each def's Nat slots -/
def run (src : List UInt8) (rule : List DefA → Option (List (List Nat))) : Except String (List (String × X × X)) := do
  let some ws := lexN src | throw "lex"
  let some ts := DsSpec.ds ws | throw "desugar"
  let some toks := tokens ts | throw "tokens"
  let some (ds, as) := pDefs (8 * toks.length + 8) (toks.length + 1) [] toks | throw "parse"
  unless (match ds.getLast? with | some d => isMain d | none => false) do throw "main"
  let some ns := rule as | throw "num"
  let some o := emitAllL ds 0 ns as (sideLets toks, sideNils toks) | throw "emit"
  let nm := o.map (·.1)
  if nm.eraseDups.length ≠ nm.length ∨ nm.any reserved then throw "names"
  unless namesB o do throw "fragnames"
  unless (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls) do throw "mainsig"
  unless o.all (fun e => ddAllB e.2.2) do throw "dd"
  unless LaySpec.layOk src do throw "layout"
  pure o
def new (p : List DefA) : Option (List (List Nat)) := if !NumSpec.openP (2 ^ 24) p then none else p.mapM (NumSpec.natsD (p.map (·.kind)))
/-- the rule's code (`C.u10`: `C.u11` and `C.u127`) says the same as the rule -/
def codeOk (p : List DefA) : Bool :=
  let (ok, b) := C.u11 (serialize p)
  let ok := if C.u127 (serialize p) == 1 then ok else 0
  match new p with
  | some ns => ok == 1 && b == ns.flatMap fun l => l.map (·.toUInt64) ++ [4294967296]
  | none => ok == 0
def parse (src : List UInt8) : Option (List DefA) := do
  let toks ← tokens (← DsSpec.ds (← lexN src))
  (pDefs (8 * toks.length + 8) (toks.length + 1) [] toks).map (·.2)
def sem (src : List UInt8) (inp : List UInt8) : String :=
  match (do let ws ← lexN src; let ts ← DsSpec.ds ws; let toks ← tokens ts; pDefs (8 * toks.length + 8) (toks.length + 1) [] toks) with
  | some (_, as) => match NanoMain.Sem NanoMain.κC as inp with
    | .ok o => " ".intercalate (o.map fun b => toString b.toNat)
    | .error .cap => "cap"
    | .error .stuck => "stuck"
  | none => "?"
def main (a : List String) : IO Unit := do
  let ins ← match a[1]? with
    | some (f : String) => pure ((← IO.FS.lines f).toList.map fun l => (l.splitOn " ").filterMap fun w => w.toNat?.map (·.toUInt8))
    | none => pure []
  for f in (← IO.FS.lines a[0]!) do
    let b := (← IO.FS.readBinFile f).toList
    let n := run b new
    let s := match n with | .ok _ => "ok" | .error e => e
    let v := match n with | .ok _ => if ins.isEmpty then "" else " = " ++ ";".intercalate (ins.map (sem b)) | _ => ""
    let c := match parse b with | some p => if codeOk p then "" else " CODE DIFFERS" | none => ""
    IO.println s!"{f} {s}{c}{v}"
