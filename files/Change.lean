-- SPDX-License-Identifier: GPL-2.0-only
import Files
/-! # The library that changes files: a disk and an operation, and out come the orders, or a reason. Tested by test/crash.py. Proved: all of `Right`, for `most` and `wide` below (`right` in proofs/Others.lean). -/
namespace Files
open Fat
/-! ## The disk may be changed: `Sound`, computed -/
/-- `true` if no number stands twice in the list and all are below `top` -/
def single (top : Nat) (l : List Nat) : Bool :=
  (l.foldl (fun (a : Option (Array Bool)) c => a.bind fun a => if a.getD c true then none else some (a.setIfInBounds c true)) (some (Array.replicate top false))).isSome
def sound (n : Nat) (D : Disk) (V : Vol) : Bool :=
  let b := D 0
  total D ≤ n && V.table != 0 && le b 16 1 ≤ 2 && le b 40 4 == 0 && (uses D V V.top [V.root]).any (single V.top)
/-! ## Bytes -/
def num : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, a => .ofNat a :: num k (a / 256)
/-- the bytes `new` from place `i` on -/
def patch (b : List UInt8) (i : Nat) (new : List UInt8) : List UInt8 := b.take i ++ new ++ b.drop (i + new.length)
def sectors (data : List UInt8) : Nat → List (List UInt8)
  | 0 => []
  | k + 1 => (data.take 512 ++ List.replicate (512 - data.length) 0) :: sectors (data.drop 512) k
/-! ## Writes, one group between two flushes -/
abbrev Writes := List (Nat × List UInt8)
/-- in the table: cluster, new number. Both copies; the four highest bits of an entry stay -/
def table (D : Disk) (V : Vol) (new : List (Nat × Nat)) : Writes :=
  let long := le (D 0) 36 4
  let touched := (List.range (V.top / 128 + 1)).filter fun t => new.any (·.1 / 128 == t)
  let now := touched.map fun t => (t, (new.filter (·.1 / 128 == t)).foldl (fun b (c, a) => patch b (c % 128 * 4) (num 4 (le b (c % 128 * 4) 4 / 2 ^ 28 * 2 ^ 28 + a))) (D (V.table + t)))
  (List.range (le (D 0) 16 1)).flatMap fun k => now.map fun (t, b) => (V.table + k * long + t, b)
/-- a chain: each cluster points to the next one, the last is the end -/
def links : List Nat → List (Nat × Nat)
  | [] => []
  | [c] => [(c, 0x0FFFFFFF)]
  | c :: d :: t => (c, d) :: links (d :: t)
/-- the count of free clusters becomes unknown, if there is one -/
def unknown (D : Disk) (V : Vol) : Writes :=
  let s := le (D 0) 48 2; let b := D s
  if 0 < s ∧ s < V.table ∧ le b 0 4 = 0x41615252 ∧ le b 484 4 = 0x61417272 ∧ le b 508 4 = 0xAA550000 ∧ le b 488 8 ≠ 2 ^ 64 - 1 then [(s, patch b 488 (List.replicate 8 255))] else []
def content (V : Vol) (cs : List Nat) (data : List UInt8) : Writes :=
  (cs.flatMap fun c => List.range' (first V c) V.per).zip (sectors data (cs.length * V.per))
/-- the groups become orders; a flush behind each. An empty group is left out -/
def orders (gs : List Writes) : List Order := (gs.filter (· ≠ [])).flatMap fun g => g.map (fun (s, b) => .write s b) ++ [.flush]
def carry (D : Disk) (g : Writes) : Disk := done D (g.map fun (s, b) => .write s b)
/-! ## Directories -/
def fineB (a : Name) : Bool :=
  let x := a.take 8; let y := a.drop 8
  let ok (t : List UInt8) := (Dir.trim t).all fun b => letter b
  a.length = 11 ∧ x.head? ≠ some 32 ∧ ok x ∧ ok y
/-- the directory at a path: its cluster -/
def go (D : Disk) (V : Vol) : Path → Nat → Except Reason Nat
  | [], c => .ok c
  | a :: t, c => match Dir.all D V 4096 c with
    | none => .error .damaged
    | some es => match es.filter fun e => Dir.listed e ∧ e.take 11 = a with
      | [] => .error .illegal
      | [e] => if isDir e then go D V t (cluster e) else .error .illegal
      | _ => .error .twice
/-- where in a directory: which sector, which entry in it -/
structure Slot where (sector at' : Nat) (e : List UInt8)
/-- all places of a directory, also behind its end -/
def slots (D : Disk) (V : Vol) (cs : List Nat) : List Slot := cs.flatMap fun c => (List.range' (first V c) V.per).flatMap fun s => (entries (D s)).zipIdx.map fun (e, i) => ⟨s, i, e⟩
/-- A place for a new entry, and the one behind it: a deleted one, or the end. Not one behind a piece of a long name that would fit the new name, as long as there is another. -/
def room (a : Name) (l : List Slot) : Option (Slot × Option Slot) :=
  let live := l.takeWhile (·.e.getD 0 0 != 0)
  let all := l.take (live.length + 1)
  let next := l.drop 1 |>.map some |>.append [none]
  let before := none :: l.map some
  let c := (all.zip (next.zip before)).filter fun (s, _, _) => s.e.getD 0 0 = 0 ∨ s.e.getD 0 0 = 0xE5
  let good := c.filter fun (_, _, p) => match p with | some p => ¬(p.e.getD 0 0 ≠ 0xE5 ∧ Dir.piece p.e ∧ p.e.getD 13 0 = Dir.sumOf a) | none => true
  (good ++ c).head?.map fun (s, q, _) => (s, q)
/-- the first cluster and the size in an entry -/
def points (e : List UInt8) (c size : Nat) : List UInt8 := patch (patch (patch e 20 (num 2 (c / 65536))) 26 (num 2 c)) 28 (num 4 size)
/-- a new entry, of 1980-01-01: there is no clock -/
def fresh (a : Name) (mark : UInt8) (c size : Nat) : List UInt8 := points (a ++ [mark, 0, 0, 0, 0, 0x21, 0, 0x21, 0, 0, 0, 0, 0, 0x21, 0, 0, 0, 0, 0, 0, 0]) c size
/-! ## The operations -/
def most : Nat := 900000
/-- **The one limit of a workspace:** its clusters have numbers below this. 256 MiB with clusters of 4 KiB. nano takes 1 MiB of input, and the table must fit in -/
def wide : Nat := 65536
/-- the clusters that the table calls free, the first `k` of them -/
def spare (D : Disk) (V : Vol) (k : Nat) : List Nat := ((List.range' 2 (V.top - 2)).filter fun c => Fat.after D V c = 0).take k
/-- a new entry `e` for the content in the clusters `new`: the groups of writes -/
def enter (D : Disk) (V : Vol) (dir : List Nat) (a : Name) (e : List UInt8) (new : List Nat) (data : List UInt8) : Except Reason (List Writes) := do
  let l := slots D V dir
  let prepare (cs : List Nat) := content V cs data ++ table D V (links cs) ++ unknown D V
  match room a l with
  | some (s, q) =>
    let b := patch (D s.sector) (32 * s.at') e
    if s.e.getD 0 0 = 0 then match q with
      | some q => if q.sector = s.sector then return [prepare new, [(s.sector, patch b (32 * q.at') [0])]]      -- the end moves by one
                  else return [prepare new ++ (if q.e.getD 0 0 = 0 then [] else [(q.sector, patch (D q.sector) 0 [0])]), [(s.sector, b)]]
      | none => return [prepare new, [(s.sector, b)]]
    else return [prepare new, [(s.sector, b)]]
  | none =>      -- the directory is full: `new` has one cluster more, the first
    if 65536 < l.length + 16 * V.per then throw .crowded
    match new, dir.getLast? with
    | g :: new, some last =>
      let one := (List.range' (first V g) V.per).map (fun s => (s, if s = first V g then patch (List.replicate 512 0) 0 e else List.replicate 512 (0 : UInt8))) ++ content V new data
      let g1 := one ++ table D V (links [g] ++ links new) ++ unknown D V
      let D1 := carry D g1
      return [g1, table D1 V [(last, g)]]      -- the entry is in its cluster already; the link is the switch
    | _, _ => throw .full
/-- an old entry `s` gets new clusters and a new size, in this order: the content, the entry, the old chain -/
def swap (D : Disk) (V : Vol) (s : Slot) (old : List Nat) (data : List UInt8) : Except Reason (List Writes) := do
  let k := clusters V data.length
  let new := spare D V k
  if new.length < k then throw .full
  let g1 := content V new data ++ table D V (links new) ++ unknown D V
  return [g1, [(s.sector, patch (D s.sector) (32 * s.at') (points s.e (new.headD 0) data.length))], table (carry D g1) V (old.map (·, 0))]
/-- a new entry with the mark `mark` and the size `size` in a directory; its content may depend on its first cluster -/
def make (D : Disk) (V : Vol) (dir : List Nat) (a : Name) (mark : UInt8) (size k : Nat) (data : Nat → List UInt8) : Except Reason (List Writes) := do
  let more := (room a (slots D V dir)).isNone
  let k := if more then k + 1 else k
  let new := spare D V k
  if new.length < k then throw .full
  let first := if more then (new.drop 1).headD 0 else new.headD 0
  enter D V dir a (fresh a mark first size) new (data first)
/-- The pieces of the long name in front of place `i`, at most 20, the nearest first: they are deleted with their entry -/
def pieces (a : Name) (l : List Slot) (i : Nat) : List Slot := ((l.take i).reverse.takeWhile fun s => s.e.getD 0 0 ≠ 0xE5 ∧ Dir.piece s.e ∧ s.e.getD 13 0 = Dir.sumOf a).take 20
/-- the sector of the entry `s` with `new` at its place, and without these pieces; and the other sectors without them -/
def without (D : Disk) (s : Slot) (ps : List Slot) (new : List UInt8) : Writes × Writes :=
  let kill (n : Nat) (b : List UInt8) := (ps.filter (·.sector = n)).foldl (fun b p => patch b (32 * p.at') [0xE5]) b
  ([(s.sector, kill s.sector (patch (D s.sector) (32 * s.at') new))], ((ps.map (·.sector)).eraseDups.filter (· ≠ s.sector)).map fun n => (n, kill n (D n)))
/-- an entry goes, and its chain -/
def remove (D : Disk) (V : Vol) (s : Slot) (ps : List Slot) (old : List Nat) : List Writes :=
  let (w, more) := without D s ps [0xE5]
  [unknown D V, w, table D V (old.map (·, 0)) ++ more]
/-- The last name `a` of a path: its directory (first cluster `up`, all clusters `dir`), the places in it, and the entry with this name and its number, if there is one -/
structure Spot where (a : Name) (up : Nat) (dir : List Nat) (found : Option (Slot × Nat))
/-- the entries with a name in a directory -/
def named (D : Disk) (V : Vol) (dir : List Nat) (a : Name) : List (Slot × Nat) := ((slots D V dir).takeWhile (·.e.getD 0 0 != 0)).zipIdx.filter fun (s, _) => Dir.listed s.e ∧ s.e.take 11 = a
def seek (D : Disk) (V : Vol) (p : Path) : Except Reason Spot :=
  if p = [] ∨ p.all fineB = false then .error .illegal else
  match go D V p.dropLast V.root with
  | .error r => .error r
  | .ok c => match run D V 4096 c with
    | none => .error .damaged
    | some dir => match named D V dir (p.getLastD []) with
      | [] => .ok ⟨p.getLastD [], c, dir, none⟩
      | [x] => .ok ⟨p.getLastD [], c, dir, some x⟩
      | _ => .error .twice
/-- an old entry `s` gets the content `more` behind its own -/
def longer (D : Disk) (V : Vol) (s : Slot) (old : List Nat) (more : List UInt8) : Except Reason (List Writes) :=
  let size := le s.e 28 4
  if most < size + more.length then .error .tooLong else
  let data := (old.flatMap (Fat.bytes D V)).take size ++ more
  if clusters V data.length ≠ old.length then swap D V s old data else
    -- it fits into the last cluster: the bytes behind the old end, which nobody reads yet; then the size
    let k := size / 512
    let n := (data.length + 511) / 512 - k
    let g := if more = [] then [] else (List.range' (first V (old.getLastD 0) + (k - (old.length - 1) * V.per)) n).zip (sectors (data.drop (512 * k)) n)
    .ok [g, [(s.sector, patch (D s.sector) (32 * s.at') (points s.e (cluster s.e) data.length))]]
/-- the entry `s` gets the name `b`, which must be free -/
def renamed (D : Disk) (V : Vol) (w : Spot) (s : Slot) (i : Nat) (b : Name) : Except Reason (List Writes) :=
  if fineB b = false then .error .illegal else
  if 2 ≤ (named D V w.dir b).length then .error .twice else
  if (named D V w.dir b).length = 1 then .error .illegal else
  let (x, more) := without D s (pieces w.a (slots D V w.dir) i) b
  .ok [x, more]
/-- the directory `s` goes, if nothing is in it -/
def emptied (D : Disk) (V : Vol) (w : Spot) (s : Slot) (i : Nat) : Except Reason (List Writes) :=
  match Dir.all D V 4096 (cluster s.e), run D V 4096 (cluster s.e) with
  | some es, some old => if es.any fun e => Dir.listed e ∧ e.take 11 ∉ dots then .error .illegal else .ok (remove D V s (pieces w.a (slots D V w.dir) i) old)
  | _, _ => .error .damaged
def writes (D : Disk) (V : Vol) (op : Op) (w : Spot) : Except Reason (List Writes) :=
  match op, w.found with
  | .read _, _ => .error .illegal
  | .write _ data, none => make D V w.dir w.a 0x20 data.length (clusters V data.length) fun _ => data
  | .append _ more, none => if more = [] then make D V w.dir w.a 0x20 ([] : List UInt8).length (clusters V ([] : List UInt8).length) fun _ => [] else .error .illegal      -- as `write` of nothing: so `touch` is one operation, and it never empties an old file
  | .mkdir _, none => make D V w.dir w.a 0x10 0 1 fun f => fresh (dots.getD 0 []) 0x10 f 0 ++ fresh (dots.getD 1 []) 0x10 (if w.up = V.root then 0 else w.up) 0
  | .rename _ q, some (s, i) => renamed D V w s i (q.getLastD [])
  | .rmdir _, some (s, i) => if isDir s.e then emptied D V w s i else .error .illegal
  | .mkdir _, some _ => .error .illegal
  | _, none => .error .illegal
  | op, some (s, i) => if isDir s.e then .error .illegal else match own D V s.e with
    | none => .error .damaged
    | some old => match op with
      | .write _ data => swap D V s old data
      | .append _ more => longer D V s old more
      | _ => .ok (remove D V s (pieces w.a (slots D V w.dir) i) old)
/-- what is refused without a look at the disk -/
def early : Op → Option Reason
  | .write _ data => if most < data.length then some .tooLong else none
  | .rename p q => if p.dropLast ≠ q.dropLast ∨ p = [] ∨ q = [] then some .illegal else none
  | .read _ => some .illegal
  | _ => none
/-- the new name of `rename` is a fine one -/
def Op.typed : Op → Bool | .rename _ q => q.all fineB | _ => true
/-- **The library.** The whole tree is looked at before each operation: somebody may have changed the disk since the last one. -/
def change (n : Nat) (D : Disk) (op : Op) : Except Reason (List Order) :=
  match early op with
  | some r => .error r
  | none => match vol (D 0) with
    | none => .error .damaged
    | some V =>
      if wide < V.top then .error .tooLong else
      if ¬ sound n D V then .error .damaged else
      if ¬ op.typed then .error .illegal else
      match seek D V op.path with
      | .error r => .error r
      | .ok w => match writes D V op w with
        | .error r => .error r
        | .ok gs => .ok (orders gs)
/-- what the user reads -/
def Reason.text : Reason → String
  | .damaged => "nothing changed: this disk is damaged, or its files share space. Its files can still be read; copy them to another disk"
  | .twice => "nothing changed: this name stands twice in its directory"
  | .illegal => "nothing changed: no such file or directory, or not possible with it"
  | .full => "nothing changed: not enough free space. A changed file needs room for the old and the new one"
  | .crowded => "nothing changed: this directory cannot hold more names"
  | .tooLong => "nothing changed: the file has more than 900000 bytes, or the disk more than 65534 clusters (256 MiB, if they have 4 KiB)"
end Files
