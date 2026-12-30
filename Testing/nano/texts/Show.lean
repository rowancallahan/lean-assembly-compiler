/- Test glue, proves nothing.  `Show FILE ..` : what the text stage (`StrSpec.strs`) makes of each program, spelled so that Lean reads it: the hidden names `"x` as `q_x`, the constructor of text k as `c_k`.  equal.py proves the two equal. -/
import Nano.Lexer.DsSpec
import Nano.Lexer.NlSpec
def letters : List UInt64 → List UInt64 | 1 :: b :: r => b :: letters r | _ => []
def spell : List UInt64 → String
  | 5 :: w => toString (w.foldr (fun b a => b.toNat + 256 * a) 0)
  | 14 :: r => match letters r with
    | [34, k] => if k < 128 then s!"q_{Char.ofNat k.toNat}" else s!"c_{k.toNat - 128}"
    | n => String.ofList (n.map fun b => Char.ofNat b.toNat)
  | [55] => "~.~"   -- the `.` of `T.c`: no space on either side
  | [108] => ".~"
  | k => (if k = [1] ∨ k = [107] ∨ k = [105] then "\n" else "") ++ (String.fromUTF8! ⟨(((LexSpec.opTable ++ LexSpec.kwTable).find? fun e => [e.2] == k).get!.1).toArray⟩)
partial def toks (t : List UInt64) : List String := match t with
  | [] => []
  | _ => let (a, r) := (DsSpec.splitTok t).get!; spell a :: toks r
def main (a : List String) : IO Unit := do
  for f in a do
    let x := (← IO.FS.readBinFile f).toList
    let t0 := (LexSpec.lexS x.length (x.length + 2) [] x).get!
    let ts := if LexSpec.bal t0 then t0 else (LexSpec.lexS x.length (x.length + (LaySpec.sites x).length + 2) (LaySpec.sites x) x).get!
    IO.FS.writeFile (f ++ ".shown") (((" ".intercalate (toks (StrSpec.strs ts).get!)).replace " ~" "").replace "~ " "" ++ "\n")
