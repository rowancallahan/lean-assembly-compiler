/- occurs.lean FILE..: how often the forms of Testing/notes/OWN_SHARE.md could be used in these programs -/
import Nano.Main.SemDefs
import Nano.Ownership.OwnSpec
open ParSpec
partial def nodes : Nd → List Nd
  | n@(.bin _ a b) => n :: (nodes a ++ nodes b) | n@(.ite _ a b t e) => n :: (nodes a ++ nodes b ++ nodes t ++ nodes e) | n@(.letE _ _ v b) => n :: (nodes v ++ nodes b)
  | n@(.pair cs) | n@(.call _ cs) | n@(.prim _ cs) => n :: cs.flatMap nodes | n@(.loop z s) => n :: (nodes z ++ nodes s) | n@(.cont e) => n :: nodes e | n => [n]
def shB : Sh → List Bool | .p a b => shB a ++ shB b | .bf | .ls => [true] | _ => [false]
def psB : Ps → List Bool | .inp => [] | .fuel => [false] | .sh s => shB s
def main (a : List String) : IO UInt32 := do
  let mut defs := 0; let mut withB := 0; let mut ro := 0; let mut roLoop := 0; let mut cand := 0; let mut prs := 0; let mut lets := 0; let mut progs := 0; let mut inp := 0
  for f in a do
    let b ← IO.FS.readBinFile f; let ts := C.t10 (C.s10 b.toList)
    let some p := refParse ts | throw <| IO.userError s!"refused {f}"
    let some (ds, _) := (tokens ts).bind fun t => pDefs (8 * t.length + 8) (t.length + 1) [] t | unreachable!
    let mut any := false
    for (d, i) in p.zip ds do
      let P := i.params.flatMap psB; let ns := nodes d.body
      defs := defs + 1; if i.params.contains .inp then inp := inp + 1
      let bs := (P.zipIdx).filterMap fun (x, j) => if x then some j else none
      if bs ≠ [] then withB := withB + 1; any := true
      -- a list parameter only used by bsize, bget, or handed on unchanged
      let wr := ns.flatMap fun n => match n with | .prim 4 (.loc s _ :: _) | .prim 8 (.loc s _ :: _) | .prim 9 (.loc s _ :: _) => [s] | _ => []
      let conts := ns.filterMap fun n => match n with | .cont (.pair cs) => some cs | .cont e => some [e] | _ => none
      let fix (j : Nat) : Bool := i.params.head? == some .fuel && j > 0 && conts ≠ [] && conts.all fun cs => match cs[j - 1]? with | some (.loc s 1) => s == j | _ => false
      let rs := bs.filter fun j => !wr.contains j && (i.params.head? != some .fuel || fix j)
      if rs ≠ [] then ro := ro + 1; if i.params.head? == some .fuel then roLoop := roLoop + 1
      if rs ≠ [] && ((List.range P.length).filter fun j => P[j]? == some false && fix j).length ≥ 1 then cand := cand + 1
      if i.params.any fun q => match q with | .sh (.p x y) => (shB (.p x y)).contains true | _ => false then prs := prs + 1
      lets := lets + (ns.filter fun n => match n with | .letE _ _ (.loc s _) _ => bs.contains s | _ => false).length
    if any then progs := progs + 1
  IO.println s!"{a.length} programs, {progs} with a list parameter besides the input; {defs} defs: {inp} take the input, {withB} another list, {ro} only read one ({roLoop} loops), {cand} of these carry unchanged numbers beside it; a list in a pair or structure parameter: {prs}; let that renames a list: {lets}"
  return 0
