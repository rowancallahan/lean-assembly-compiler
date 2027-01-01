# Where nano's language was the limit

One entry per thing nano refuses (or cannot say) that Lean accepts, with the smallest example.

- `!=` between two `Bool`s: `def m (x : List UInt8) : List UInt8 := if ((rd x 0 == 1) != (rd x 1 == 1)) then put [] 1 else put [] 0` (found in `uniq`; written as `if .. then .. else ..`).
