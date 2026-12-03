/- KswPort: the nano port `ksw.lean` as Lean definitions, next to lean-align's `MapSpec.bandEnd`, with the reference
   `ref`, a differential test and the proved part of `m x = ref x`. NOT built by this repo's lake targets (it imports
   lean-align). Check: `Testing/nano/align/ksw/ksw_run.sh` (runs `lake env lean` inside a lean-align checkout).
   The block between the BEGIN/END PORT marks must equal the non-comment lines of ksw.lean (ksw_run.sh diffs them).
   No sorry here; the open goals are in KswTodo.lean. -/
import MapperBandProof
namespace KswPort
-- nano prelude (copy of Nano/Main/Prelude.lean)
def rd (xs : List UInt8) (i : UInt64) : UInt64 := (xs.getD i.toNat 0).toUInt64
def len (xs : List UInt8) : UInt64 := xs.length.toUInt64
def put (o : List UInt8) (b : UInt64) : List UInt8 := o ++ [b.toUInt8]
def len' (xs : List UInt8) : Nat := xs.length
abbrev Buf := List UInt64
def bnew : Buf := []
def bsize (b : Buf) : UInt64 := b.length.toUInt64
def bget (b : Buf) (i : UInt64) : UInt64 := b.getD i.toNat 0
def bset (b : Buf) (i v : UInt64) : Buf := b.set i.toNat v
def bpush (b : Buf) (v : UInt64) : Buf := b ++ [v]
-- BEGIN PORT
def x2 (a b : UInt64) : UInt64 := if b + 9223372036854775808 < a + 9223372036854775808 then a else b
def sl (a t : UInt64) : UInt64 := if a + 9223372036854775808 < t + 9223372036854775808 then 1 else 0
def i0 : Nat → Buf → Buf
  | 0, r => r
  | f + 1, r => i0 f (bpush r (0 - 13))
def rw : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → UInt64 → Buf × UInt64
  | 0, x, n, e, i, k, b, a => (b, a)
  | f + 1, x, n, e, i, k, b, a =>
    if 6 < k then (b, a) else
    if e + i + 3 < n + k then rw f x n e i (k + 1) b a else
    if n + k < i + 3 then rw f x n e i (k + 1) b a else
    let p := e + i + 3 - n - k;
    let xx := if k == 0 then 0 - 13 else bget b (6 + k);
    let yy := if k + 1 < 7 then bget b (15 + k) else 0 - 13;
    let d := (if rd x (1 + i) == rd x (1 + n + p) then 0 else 0 - 4) + bget b k;
    let v := if i == n then (if p == e then 0 else xx - 8) else if p == e then yy - 8 else x2 (x2 d (xx - 8)) (yy - 8);
    let w := if i == n then (if p == e then 0 else xx - 2) else if p == e then yy - 8 else x2 (x2 d (xx - 2)) (yy - 8);
    let y := if i == n then (if p == e then 0 else xx - 8) else if p == e then yy - 2 else x2 (x2 d (xx - 8)) (yy - 2);
    let c := if sl v (0 - 12) == 0 then 1 else if sl w (0 - 6) == 0 then 1 else if sl y (0 - 6) == 0 then 1 else a;
    rw f x n e i (k + 1) (bset (bset (bset b k v) (7 + k) w) (14 + k) y) c
def rs : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf × UInt64
  | 0, x, n, e, i, b => (b, 0)
  | f + 1, x, n, e, i, b =>
    let (q, a) := rw 8 x n e i 0 b 0;
    if a == 0 then (q, 0) else if i == 0 then (q, 1) else rs f x n e (i - 1) q
def g : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | f + 1, x, v, o => g f x (v >>> 8) (put o v)
def o7 : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, x, b, k, o => o
  | f + 1, x, b, k, o => if 6 < k then o else o7 f x b (k + 1) (g 8 x (bget b k) o)
def m (x : List UInt8) : List UInt8 :=
  let n := rd x 0;
  let e := len x - 1 - n;
  if len x < n + 1 then [] else
  let (q, a) := rs (len' x) x n e n (i0 21 bnew);
  if a == 0 then g 8 x 0 [] else o7 8 x q 0 (g 8 x 1 [])
-- END PORT

/-! ## Reference: lean-align's `bandEnd` behind the same byte convention -/
open MapSpec AlignmentSpec
def sc0 : Scoring := ⟨0, -4, -6, -2⟩
/-- 8 bytes little-endian. -/
def w8 (v : UInt64) : List UInt8 := (List.range 8).map fun i => (v >>> (8 * i).toUInt64).toUInt8
def enc (v : Int) : UInt64 := UInt64.ofInt v
def ref (x : List UInt8) : List UInt8 :=
  let n := (x.getD 0 0).toNat
  if x.length < n + 1 then [] else
  let rb : ByteArray := ⟨((x.drop 1).take n).toArray⟩
  let gb : ByteArray := ⟨(x.drop (1 + n)).toArray⟩
  match bandEnd sc0 (-12) 3 rb gb gb.size with
  | none => w8 0
  | some A => w8 1 ++ A.toList.flatMap fun v => w8 (enc v)

/-! ## Differential test (`#eval`): `m x = ref x` on pseudo-random inputs; prints `KSWCASE in => out` lines for QEMU -/
def hex (x : List UInt8) : String :=
  " ".intercalate (x.map fun b => String.ofList [Nat.digitChar (b.toNat / 16), Nat.digitChar (b.toNat % 16)])
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def bytesOf : Nat → Nat → Nat → List UInt8
  | 0, _, _ => []
  | f + 1, s, al => (if al = 0 then ((lcg s) >>> 33).toUInt8 else "ACGT".toList[((lcg s) >>> 33) % al]!.toNat.toUInt8) :: bytesOf f (lcg s) al
/-- Case `t`: read length, a genome segment that is the read with a few edits (so that rows stay alive), alphabet. -/
def mkCase (t : Nat) : List UInt8 :=
  let s := lcg (t + 1)
  let la := (s >>> 40) % (if t % 7 = 0 then 256 else 40)
  let al := [2, 4, 4, 0][t % 4]!
  let a := bytesOf la s al
  let kind := (s >>> 20) % 6
  let b := if kind = 0 then bytesOf ((s >>> 50) % 60) (s + 7) al           -- unrelated
    else if kind = 1 then a                                                -- equal
    else if kind = 2 then bytesOf ((s >>> 50) % 5) (s + 9) al ++ a         -- prefix added (free start is not part of bandEnd)
    else if kind = 3 then a.take (la / 2) ++ a.drop (la / 2 + 1 + (s >>> 55) % 3)      -- deletion
    else if kind = 4 then a.take (la / 3) ++ bytesOf (1 + (s >>> 55) % 3) (s + 3) al ++ a.drop (la / 3)  -- insertion
    else a.set (la / 2) 78                                                 -- mismatch
  la.toUInt8 :: (a ++ b)
def fixed : List (List UInt8) := [[], [0], [0, 65, 67, 71], [3, 65, 67, 71], [5, 65], [4, 65, 67, 71, 84, 65, 67, 71, 84]]
def runTest (n : Nat) (emit : Nat) : IO Unit := do
  let mut some_ := 0
  for t in [0:n + fixed.length] do
    let x := if t < fixed.length then fixed[t]! else mkCase t
    let a := m x
    let r := ref x
    if a != r then throw (IO.userError s!"KSW MISMATCH case {t}: in={hex x} port={hex a} ref={hex r}")
    if r.length > 8 then some_ := some_ + 1
    if t < emit then IO.println s!"KSWCASE {hex x} => {hex r}"
  IO.println s!"KSWTEST ok: {n + fixed.length} cases agree, {some_} with result `some`"
#eval runTest 3000 60
end KswPort
