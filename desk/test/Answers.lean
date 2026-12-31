-- SPDX-License-Identifier: GPL-2.0-only
-- UNPROVEN test glue: numbers in lines on stdin -> what the specification says. A line: count, w, h, then kind and lines of each file, then the events: 0 key, or 1 and 16 bytes. It begins with the state that desk.lean makes. Gives the bytes of the state after each event, in hex
import Desk
open Desk
def hex (l : List UInt8) : String := String.join (l.map fun b => let d := Nat.toDigits 16 b.toNat; String.ofList (if d.length = 1 then '0' :: d else d))
partial def go (F : Files) (w h : Nat) (s : State) (out : IO.FS.Stream) : List Nat → IO Unit
  | 0 :: k :: r => do let s := next F w h s (.key k); out.putStrLn (hex s.bytes); go F w h s out r
  | 1 :: r => do let s := next F w h s (.tick ((r.take 16).map Nat.toUInt8)); out.putStrLn (hex s.bytes); go F w h s out (r.drop 16)
  | [] => pure ()
  | _ => throw (.userError "a wrong line")
partial def main : IO Unit := do
  let i ← IO.getStdin; let o ← IO.getStdout
  let rec loop : IO Unit := do
    let l ← i.getLine; if l.isEmpty then return
    match (l.trimAscii.toString.splitOn " ").map String.toNat! with
    | c :: w :: h :: r =>
      let f := (r.take (2 * c)).toArray
      go ⟨c, fun i => if i < c then f[2 * i]! else 0, fun i => if i < c then f[2 * i + 1]! else 0⟩ w h ⟨List.replicate 16 0, 0, .beside (.pane ⟨1, 0⟩) (.above (.pane ⟨2, 0⟩) (.pane ⟨3, 0⟩))⟩ o (r.drop (2 * c)); loop
    | _ => throw (.userError "a wrong line")
  loop
