/- show.lean FILE: every def of a program as the parser gives it, which is what `ByHand.d` wants, with its types (`ByHand.sig`) and the modes that the compiler finds
(`ByHand.take`, `ByHand.give`; the mode of an argument that is a word does not matter).  From Main/: lake env lean --run ../Testing/nano/memory/byhand/show.lean FILE -/
import Nano.Main.ByHand
open NanoMain ParSpec
def main (a : List String) : IO Unit := do
  let ts := C.t10 (C.s10 (← IO.FS.readBinFile a[0]!).toList)
  let some p := refParse ts | throw (.userError "the parser refuses the text")
  let b := C.u10 (C.y16 ts); let y := C.o41 b
  let some p' := undo y | throw (.userError "the ownership stage refuses the program")
  let Ks := let K := kindsOf b y p.length 1; if kindsOk K p' then K else kindsOf b y p.length 0
  assert! kindsOk Ks p'
  for (d, i) in p.zipIdx do
    let s := (sigsOf ts).getD i ([], [])
    IO.println s!"def {i}: npw {d.npw}, nslots {d.nslots}, kind {d.kind}, nres {d.nres}\n{repr d.body}\nsig {repr s}\ntake {modesOf s.1 (Ks.getD i [])}\ngive {resultsOf Ks p' i}\n"
