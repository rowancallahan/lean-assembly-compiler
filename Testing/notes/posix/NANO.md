# Where nano's language was the limit

One entry per thing nano refuses (or cannot say) that Lean accepts, with the smallest example.

- `!=` between two `Bool`s: `def m (x : List UInt8) : List UInt8 := if ((rd x 0 == 1) != (rd x 1 == 1)) then put [] 1 else put [] 0` (found in `uniq`; written as `if .. then .. else ..`).
- A function that has a `List UInt8` parameter but another one first: `def f (v : UInt64) (o : List UInt8) : List UInt8 := put o v` (the same with `(x : List UInt8)` in front is accepted; found in `cmp`).
- A `Buf` parameter that is not the last one: `def f (x : List UInt8) (g : Buf) (c : UInt64) : UInt64 := c` was refused in `sort` together with its call; with `(c : UInt64) (g : Buf)` it is accepted. (The name `given` may have played a part; not narrowed down.)
- Many nested calls: one `let` of 11 `put` inside each other (22 in two lines) was refused; `puts o "text"` is accepted.
