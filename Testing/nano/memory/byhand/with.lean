/- with.lean TARGET TABLE FILE OUT ..: compiles FILE with the routines TABLE to OUT, for each three arguments; prints the size or the reason of the refusal -/
import Nano.Tests.ByHand.Swap
import Nano.Tests.ByHand.Own
import Nano.Tests.ByHand.App
import Nano.Run.ArmRA3
open NanoMain
def table : String → List ByHand
  | "none" => []
  | "all" => [ByHandSwap.swap01, ByHandOwn.dot2, ByHandApp.app2]
  | "app" => [ByHandApp.app2]
  | "dot" => [ByHandOwn.dot2]
  | "given" => [ByHandApp.appGiven]
  | "twice" => [ByHandOwn.dot2, ByHandOwn.dot2]
  | t => panic! s!"no table {t}"
def go (enc : List UInt8 → List UInt8) : List String → IO Unit
  | t :: f :: o :: r => do
    match codeWith enc (table t) (← IO.FS.readBinFile f).toList with
    | .error e => IO.println s!"refused: {e}"
    | .ok y => IO.FS.writeBinFile o ⟨y.toArray⟩; IO.println s!"{y.length} bytes"
    go enc r
  | [] => pure ()
  | _ => throw (.userError "arguments")
def main (a : List String) : IO Unit := do
  assert! a[0]! == "rv" || a[0]! == "arm"
  go (if a[0]! == "arm" then ArmRA.rv2arm else id) a.tail
