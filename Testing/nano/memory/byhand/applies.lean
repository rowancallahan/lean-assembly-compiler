/- applies.lean: runs the one assumption of Nano/Tests/ByHand/Applies that is not proved, the parser's result for its text (`hy`).  From Main/: lake env lean --run .. -/
import Nano.Tests.ByHand.Applies
open NanoMain NanoMain.ByHandApplies ParSpec
def main : IO Unit := do
  let a := C.y16 (C.t10 (C.s10 text))
  unless a == serialize p do throw (.userError "the parser gives another program")
  if a == serialize p' then throw (.userError "the comparison does not tell the programs apart")
  IO.println s!"{a.length} words, as assumed"
