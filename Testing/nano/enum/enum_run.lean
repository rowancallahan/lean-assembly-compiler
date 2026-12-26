import Nano.Enum.EnumSpec
/- usage: enum_run DIR N : for each DIR/p{i}.txt print `i REJECT reason` or `i ACCEPT` and write DIR/low{i}.txt, the
lowered program as Lean text (test glue for enum_probe.py; UNPROVEN). -/
open EnumSpec

def kwS (k : UInt64) : String :=
  match (LexSpec.kwTable.find? fun e => e.2 == k) with
  | some (b, _) => String.fromUTF8! ⟨b.toArray⟩
  | none =>
    match (LexSpec.opTable.find? fun e => e.2 == k) with
    | some (b, _) => String.fromUTF8! ⟨b.toArray⟩
    | none => s!"?{k}"

def tokS (a : List UInt64) : String :=
  match a with
  | 14 :: _ =>
    let s := String.fromUTF8! ⟨((idBytes a).map (·.toUInt8)).toArray⟩
    if s.contains '$' then "«" ++ s ++ "»" else s
  | 5 :: bs => toString (ParSpec.bytesVal (bs.map (·.toNat)))
  | [k] => kwS k
  | _ => "??"

/-- the lowered words as text: one line per def, scope markers as their lines -/
def render : List (List UInt64) → String
  | [48] :: n :: r => "namespace " ++ tokS n ++ "\n" ++ render r
  | [49] :: n :: r => "\nend " ++ tokS n ++ "\n" ++ render r
  | [50] :: r => "section\n" ++ render r
  | [51] :: r => "\nend\n" ++ render r
  | [1] :: r => "\ndef " ++ render r
  | a :: r => tokS a ++ " " ++ render r
  | [] => "\n"

def main (args : List String) : IO Unit := do
  if args == ["roots"] then IO.println (" ".intercalate leanRoots); return
  let d := args[0]!
  for i in List.range args[1]!.toNat! do
    let src := (← IO.FS.readBinFile s!"{d}/p{i}.txt").toList
    match emitXsE src with
    | .error e => IO.println s!"{i} REJECT {e}"
    | .ok _ =>
      match (lexE src).bind fun (ws, _) => (lower none ws).bind fun (_, o) => toksOf (o.length + 1) o with
      | some ts => IO.FS.writeFile s!"{d}/low{i}.txt" (render ts); IO.println s!"{i} ACCEPT"
      | none => IO.println s!"{i} REJECT internal"
