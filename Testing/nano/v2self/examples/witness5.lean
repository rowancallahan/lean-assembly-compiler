-- witness5: byte 0 picks the mode (0 sum, else product), byte 1 is the key. From byte 2 on, (key,val)
-- pairs; the first matching pair sets the running value, later ones combine with it by mode. 255 if none match.
-- example: mode=sum(0), key=5: pairs (5,3)(9,9)(5,4) -> 3+4 = 7
-- input  (hex): 00 05 05 03 09 09 05 04
-- expect (hex): 07
inductive Op where
  | add
  | mul
structure Entry where
  key : UInt64
  val : UInt64
def entry (x : List UInt8) (i : UInt64) : Option Entry :=
  if i + 1 < len x then some ⟨rd x i, rd x (i + 1)⟩ else none
def apply (op : Op) (a v : UInt64) : UInt64 :=
  match op with
  | .add => a + v
  | .mul => a * v
def scan : Nat → List UInt8 → UInt64 → UInt64 → Op → Option UInt64 → Option UInt64
  | 0, x, i, key, op, acc => acc
  | n + 1, x, i, key, op, acc =>
    match entry x i with
    | none => acc
    | some e =>
      if e.key == key then
        match acc with
        | none => scan n x (i + 2) key op (some e.val)
        | some a => scan n x (i + 2) key op (some (apply op a e.val))
      else scan n x (i + 2) key op acc
def m (x : List UInt8) : List UInt8 :=
  match scan (len' x) x 2 (rd x 1) (if rd x 0 == 0 then Op.add else Op.mul) none with
  | none => put [] 255
  | some v => put [] v
