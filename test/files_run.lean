-- SPDX-License-Identifier: GPL-2.0-only
import Change
/-! files_run: a server for test/crash.py. Each line on stdin: `OP IMAGE PATH ARGUMENT OUT`, OP one of write, append (ARGUMENT: a file), rename (the other path), delete, mkdir, rmdir (-): the orders go to OUT (for a write a 1, the sector in 4 bytes, 512 bytes; for a flush a 0), the answer is `ok` or the reason; or `look IMAGE PATH..`: sound or not, and for each path what the reader of the specification says. UNPROVEN test glue. -/
open Files
def disk (f : String) : IO (Nat × Files.Disk) := do
  let img ← IO.FS.readBinFile f; let n := img.size / 512
  let blank := List.replicate 512 (0 : UInt8)
  let cut (s : Nat) := if s < n then (img.extract (512 * s) (512 * s + 512)).toList else blank
  let V := (Fat.vol (cut 0)).getD ⟨1, 0, 0, 0, 0⟩
  let head : Array (Thunk (List UInt8)) := (Array.range (min n V.data)).map fun s => .mk fun _ => cut s      -- the tables are read often
  return (n, fun s => if h : s < head.size then head[s].get else cut s)
def digit (b : UInt8) : UInt8 := if b < 58 then b - 48 else b - 87
def bytes : List UInt8 → List UInt8
  | a :: b :: t => (digit a * 16 + digit b) :: bytes t
  | _ => []
/-- names as they are typed, or `=` and the 11 bytes in hex -/
def path (p : String) : Option Path := (p.splitOn "/").mapM fun s => if s.startsWith "=" then some (bytes (s.toUTF8.toList.drop 1)) else Volumes.name s.toUTF8.toList
def show' (r : Reason) : String := match r with | .damaged => "damaged" | .twice => "twice" | .illegal => "illegal" | .full => "full" | .crowded => "crowded" | .tooLong => "tooLong"
partial def serve (i o : IO.FS.Stream) : IO Unit := do
  let l ← i.getLine; if l.isEmpty then return
  match l.trimAscii.toString.splitOn " " with
  | "cost" :: f :: [] =>      -- how long the look at the whole tree takes, without reading the image
    let (n, D) ← disk f
    match Fat.vol (D 0) with
    | none => o.putStrLn "no"
    | some V =>
      let a ← IO.monoMsNow; let l := (uses D V V.top [V.root]).getD []; let k ← IO.lazyPure fun _ => l.length
      let b ← IO.monoMsNow; let s ← IO.lazyPure fun _ => sound n D V; let c ← IO.monoMsNow
      let e ← IO.monoMsNow; let w ← IO.lazyPure fun _ => (match change n D (.write [(Volumes.name "NEW.TXT".toUTF8.toList).get!] (List.replicate 100000 65)) with | .ok os => os.length | .error _ => 0); let g ← IO.monoMsNow
      o.putStrLn s!"clusters {k}, sound {s}: {c - b} ms (the walk alone, first reading: {b - a} ms); a write of 100000 bytes: {w} orders, {g - e} ms"
  | "look" :: f :: ps =>
    let (n, D) ← disk f
    match Fat.vol (D 0) with
    | none => o.putStrLn "no"
    | some V =>
      let says := ps.map fun p => match (path p).bind (tree D) with | none => "-" | some .dir => "d" | some (.file b) => s!"{b.length}:{b.foldl (fun (s : Nat) (x : UInt8) => (s * 31 + x.toNat) % 1000003) 7}"
      o.putStrLn (" ".intercalate ((if sound n D V then "sound" else "unsound") :: says))
  | [what, f, p, d, out] =>
    let (n, D) ← disk f
    let op : Option Op ← match what, path p with
      | _, none => pure none
      | "write", some p => do let b ← IO.FS.readBinFile d; pure (some (.write p b.toList))
      | "append", some p => do let b ← IO.FS.readBinFile d; pure (some (.append p b.toList))
      | "delete", some p => pure (.some (.delete p))
      | "rename", some p => pure ((path d).map (.rename p))
      | "mkdir", some p => pure (.some (.mkdir p))
      | "rmdir", some p => pure (.some (.rmdir p))
      | _, _ => throw (.userError s!"what is this? {l}")
    match op with
    | none => o.putStrLn "illegal"
    | some op => match change n D op with
      | .error r => o.putStrLn (show' r)
      | .ok os =>
        let mut b := ByteArray.empty
        for x in os do
          match x with
          | .flush => b := b.push 0
          | .write s c => b := (num 4 s ++ c).foldl ByteArray.push (b.push 1)
        IO.FS.writeBinFile out b; o.putStrLn "ok"
  | _ => throw (.userError s!"what is this? {l}")
  o.flush; serve i o
def main : IO Unit := do serve (← IO.getStdin) (← IO.getStdout)
