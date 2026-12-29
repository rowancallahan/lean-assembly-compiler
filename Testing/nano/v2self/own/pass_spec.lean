import Nano.Main.SemDefs
import Nano.Parser.ParSpec
/-! per file: does SOME assignment of slot kinds (0, 1, 2 per slot) satisfy OwnSpec.progOk?  Exhaustive (backtracking over the defs). -/
open ParSpec OwnSpec
def allK : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allK n).flatMap fun l => [0 :: l, 1 :: l, 2 :: l]
/-- declared parameter types of the text's defs, in order: true = Buf -/
def typs (s : String) : List (List Bool) := (s.splitOn "\ndef ").map fun d =>
  let h := ((d.splitOn " :=").headD "").splitOn "\n" |>.headD ""
  if (h.splitOn " : Nat → ").length > 1 then ((h.splitOn " → ").dropLast).map (·  == "Buf") else (((h.splitOn "(").drop 1).map fun q => (q.splitOn ": Buf)").length > 1)
partial def search (T : List (List Bool)) (ids : List Bool) (ps rs : List (List Nat)) (Ks : List (List Nat)) : List DefA → Option (List (List Nat))
  | [] => some Ks.reverse
  | d :: ds => ((allK d.nslots).filter fun K => ((T.getD ps.length []).zip K).all fun (b, k) => !b || k != 0).findSome? fun K =>
      match defOk ids ps rs K d with
      | some R => search T (ids ++ [isId d]) (ps ++ [K.take d.npw]) (rs ++ [R]) (K :: Ks) ds
      | none => none
def main (a : List String) : IO UInt32 := do
  for p in a do
    let b ← IO.FS.readBinFile p
    let ts := C.t10 (C.s10 b.toList)
    let n := (p.splitOn "/").getLast!
    match refParse ts with
    | none => IO.println s!"{n}: parser refuses"
    | some p => IO.println s!"{n}: slots {p.map (·.nslots)} {match search (typs ("\n" ++ String.fromUTF8! b) |>.drop 1) [] [] [] [] p with | some k => s!"RULES ALLOW {k}" | none => "RULES FORBID"}"
  return 0
