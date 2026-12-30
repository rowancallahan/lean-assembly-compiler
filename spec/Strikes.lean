-- SPDX-License-Identifier: GPL-2.0-only
import Files
/-! # A program that works in rounds: it gets bytes, and answers with bytes: its state, and records for the one who starts it.
This is what files/process/rounds.lean and test/files_host.c do with the output. It is written here from the comment on top of files/nano/change.lean; that rounds.lean does the same is tested, not proved. -/
namespace Files
open Fat
/-- the first `k` bytes of `b`, then zeros -/
def cutTo (k : Nat) (b : List UInt8) : List UInt8 := b.take k ++ List.replicate (k - b.length) 0
/-- one record: the numbers a b c k, 4 bytes each -/
inductive Rec | read (s : Nat) | order (o : Order) | stop (r : Nat) | load (s : Nat) | got (z : Nat)
def record (D : Disk) (data : List UInt8) (b : List UInt8) : Option (Rec × List UInt8) :=
  if b.length < 16 then none else
  let s := le b 0 4; let t := b.drop 16
  match le b 12 4 with
  | 1 => some (.read s, t)
  | 2 => if t.length < 512 then none else some (.order (.write s (t.take 512)), t.drop 512)
  | 3 => some (.order (.write s (cutTo 512 (data.drop (le b 4 4)))), t)
  | 4 => some (.order .flush, t)
  | 5 => some (.stop s, t)
  | 6 => some (.order (.write s (cutTo 512 ((D (le b 4 4)).take (le b 8 4) ++ data))), t)
  | 7 => some (.load s, t)
  | 8 => some (.got s, t)
  | _ => none
/-- all records: what is to be read, the orders, and the end if there is one; nothing may follow it -/
def obey (D : Disk) (data : List UInt8) : Nat → List UInt8 → Option (List Nat × List Order × Option Nat)
  | _, [] => some ([], [], none)
  | 0, _ => none
  | n + 1, b => match record D data b with
    | none => none
    | some (.load _, _) | some (.got _, _) => none
    | some (.stop r, t) => if t = [] then some ([], [], some r) else none
    | some (.read s, t) => (obey D data n t).map fun (l, os, e) => (s :: l, os, e)
    | some (.order o, t) => (obey D data n t).map fun (l, os, e) => (l, o :: os, e)
def reasons' : List Reason := [.damaged, .twice, .illegal, .full, .crowded, .tooLong]
/-- the rounds: at most `n`; none if the program does not come to an end or breaks a rule -/
def rounds (m : List UInt8 → List UInt8) (D : Disk) (data : List UInt8) : Nat → List UInt8 → Option (Except Reason (List Order))
  | 0, _ => none
  | n + 1, x =>
    let o := m x; let s := le o 0 4
    match obey D data o.length (o.drop (4 + s)) with
    | some ([], os, some 0) => some (.ok os)
    | some ([], [], some (r + 1)) => (reasons'[r]?).map .error
    | some (s1 :: l, [], none) => rounds m D data n ((o.drop 4).take s ++ (s1 :: l).flatMap D)
    | _ => none
/-! ## Who starts it does not wait for the end of a round
files/process/rounds.lean carries out each record at once. If nonsense came behind a write, this one would be on the disk already. So a second reading of the same output, which stops where it does, and says what was done until then. -/
/-- after the records of a round: the next one, the end with its number, a record that makes no sense, the whole content of a file that was to be read; or `lost`: a round that ends in the middle of this content -/
inductive After | more | over (r : Nat) | broken | got (x : List UInt8) | lost
  deriving DecidableEq
/-- the records one by one; each is read on the disk as it is then -/
def act (D : Disk) (data : List UInt8) : Nat → List UInt8 → List Nat × List Order × After
  | _, [] => ([], [], .more)
  | 0, _ => ([], [], .broken)
  | n + 1, b => match record D data b with
    | none => ([], [], .broken)
    | some (.stop r, _) => ([], [], .over r)
    | some (.got z, _) => if z ≤ data.length then ([], [], .got (data.take z)) else ([], [], .broken)
    | some (.load s, t) => if data.length + 512 ≤ 2097152 then (let (l, os, e) := act D (data ++ D s) n t; (l, os, if e = .more then .lost else e)) else ([], [], .broken)
    | some (.read s, t) => let (l, os, e) := act D data n t; (s :: l, os, e)
    | some (.order o, t) => let (l, os, e) := act (done D [o]) data n t; (l, o :: os, e)
/-- the first round that writes anything, or that says that all is done: its orders, and what comes after them -/
def strikes (m : List UInt8 → List UInt8) (D : Disk) (data : List UInt8) : Nat → List UInt8 → Option (List Order × After)
  | 0, _ => none
  | n + 1, x =>
    let o := m x; let s := le o 0 4
    match act D data o.length (o.drop (4 + s)) with
    | (l, [], .more) => strikes m D data n ((o.drop 4).take s ++ l.flatMap D)
    | (_, [], .over 0) => some ([], .over 0)
    | (_, [], .got x) => some ([], .got x)
    | (_, [], .lost) => some ([], .lost)
    | (_, [], _) => none
    | (_, os, e) => some (os, e)
/-- the same for the machine code, which may give up in a round (a list or the input gets too long for it): then nothing of this round is done, and it is the end -/
def strikes' (p : List UInt8 → Option (List UInt8)) (D : Disk) (data : List UInt8) : Nat → List UInt8 → Option (List Order × After)
  | 0, _ => none
  | n + 1, x => match p x with
    | none => none
    | some o =>
      let s := le o 0 4
      match act D data o.length (o.drop (4 + s)) with
      | (l, [], .more) => strikes' p D data n ((o.drop 4).take s ++ l.flatMap D)
      | (_, [], .over 0) => some ([], .over 0)
      | (_, [], .got x) => some ([], .got x)
      | (_, [], .lost) => some ([], .lost)
      | (_, [], _) => none
      | (_, os, e) => some (os, e)
/-- the first state: for a workspace of `n` sectors -/
def begin' (n : Nat) (op : Op) : List UInt8 :=
  let (k, z) := match op with | .write _ b => (0, b.length) | .append _ b => (1, b.length) | .delete _ => (2, 0) | .rename _ _ => (3, 0) | .mkdir _ => (4, 0) | .rmdir _ => (5, 0) | .read _ => (6, 0)
  let four (a : Nat) : List UInt8 := [.ofNat a, .ofNat (a / 256), .ofNat (a / 65536), .ofNat (a / 16777216)]
  (List.range 64).flatMap (fun i => four (if i = 1 then n else if i = 2 then z else if i = 3 then op.path.length else if i = 47 then k else 0)) ++ op.path.flatten ++ (match op with | .rename _ q => q.getLastD [] | _ => [])
def Op.data : Op → List UInt8 | .write _ b | .append _ b => b | _ => []
end Files
