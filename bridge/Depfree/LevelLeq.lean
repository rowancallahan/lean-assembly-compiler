import Depfree.LevelSimp

/-! DEPFREE M1, the G5 pilot: con-leche's `Level.leqCore` (mutual, branching recursion) as an explicit-stack machine.

Pilot scope: every arm of `leqCore`/`rest` except the `imax` ones (`imaxRules`, `byCases` and the `imax`/`imax`
shortcut): an `imax` arm makes the machine stop with `U` (undetermined; partial refinement allows it).

Machine state: mode `m` (0 evaluate the task `(l, r, e, f)`, 1 return the value `v`), the task (level nodes `l`, `r`
of arena `s`, `e` = diff + 2^63, `f` = con-leche's fuel), the stack top `z`. The stack is an append-only list of
6-word frames in `k` (frame at word `z - 1`: kind 0 AND / 1 OR, pending `l`, `r`, `e`, `f`, parent `z`); `z = 0` is
the empty stack. Results: 0/1, or `U`. -/

set_option linter.unusedVariables false

-- nk:begin
def y8 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, s, k, z, m, l, r, e, f, v => 18446744073709551615
  | n + 1, s, k, z, m, l, r, e, f, v =>
    if m == 0 then
      (if f == 0 then 18446744073709551615 else
      let a := bget s (3 * l);
      let b := bget s (3 * r);
      let q := (if a == 0 then (if e < 9223372036854775808 then 0 else 1) else 0);
      let w := (if b == 0 then (if e < 9223372036854775808 then 1 else 0) else 0);
      let g := f - 1;
      if q == 1 then y8 n s k z 1 l r e f 1 else
      if w == 1 then y8 n s k z 1 l r e f 0 else
      if a == 4 then
        (if b == 4 then
          (let t := (if bget s (3 * l + 1) == bget s (3 * r + 1) then (if e < 9223372036854775808 then 0 else 1) else 0);
            y8 n s k z 1 l r e f t)
        else if b == 0 then y8 n s k z 1 l r e f 0
        else if b == 1 then y8 n s k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y8 n s (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) z) (bsize k + 1)
            0 l (bget s (3 * r + 1)) e g v
        else 18446744073709551615)
      else if a == 0 then
        (if b == 4 then (let t := (if e < 9223372036854775808 then 0 else 1); y8 n s k z 1 l r e f t)
        else if b == 1 then y8 n s k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y8 n s (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) z) (bsize k + 1)
            0 l (bget s (3 * r + 1)) e g v
        else 18446744073709551615)
      else if a == 1 then y8 n s k z 0 (bget s (3 * l + 1)) r (e - 1) g v
      else if b == 1 then y8 n s k z 0 l (bget s (3 * r + 1)) (e + 1) g v
      else if a == 2 then
        y8 n s (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) z) (bsize k + 1)
          0 (bget s (3 * l + 1)) r e g v
      else 18446744073709551615)
    else
      (if v == 18446744073709551615 then 18446744073709551615 else
      if z == 0 then v else
      let c := bget k (z - 1);
      if c == 0 then
        (if v == 1 then y8 n s k (bget k (z + 4)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v
        else y8 n s k (bget k (z + 4)) 1 l r e f 0)
      else
        (if v == 1 then y8 n s k (bget k (z + 4)) 1 l r e f 1
        else y8 n s k (bget k (z + 4)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v))
-- nk:end
