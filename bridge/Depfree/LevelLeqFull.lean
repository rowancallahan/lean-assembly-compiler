import Depfree.LevelSS

/-! DEPFREE M1, `imax` arms part 3: `y12` = con-leche's full `Level.leqCore` (all arms, `imax` included) as an
explicit-stack machine over a GROWING arena.

State: arena `s` with `na` nodes (it grows: `byCases` and the distribution rules build new levels), stack `k`, top
`z`, mode `m` (0 task, 1 return), task `(l, r, e, f)` (`e` = diff + 2^63), return value `v`.
Frames: 7 words at `z - 1`: kind (0 AND, 1 OR, 2 BYCASES), `l2`, `r2`, `e2`, `f2`, `p` (BYCASES' param id),
parent `z`.
Arms in con-leche's order (`leqCore`, `rest`, `imaxRules`, `byCases`); a fuel cut, a size guard or an internal `U`
gives `U`. `s13 a na x` = `simplify x` placed into the arena (as `s11`, without the substitution). -/

set_option linter.unusedVariables false

-- nk:begin
def s13 (a : Buf) (na x : UInt64) : Buf × UInt64 × UInt64 :=
  if bsize a < 1099511627776 then
    (let (a1, x1) := e14 a na x;
      if x1 == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 4294967296 a1 bnew bnew 0 0;
      if x1 < bsize q then
        (let y := bget q x1;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 4294967296 a g na 0 na;
              if bsize b == bsize a + bsize g then (b, u, na + y) else (a, na, 18446744073709551615))
          else (a, na, 18446744073709551615))
      else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615)

def y12 : Nat → Buf → UInt64 → Buf → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, s, na, k, z, m, l, r, e, f, v => 18446744073709551615
  | n + 1, s, na, k, z, m, l, r, e, f, v =>
    if m == 0 then
      (if f == 0 then 18446744073709551615 else
      let a := bget s (3 * l);
      let b := bget s (3 * r);
      let q := (if a == 0 then (if e < 9223372036854775808 then 0 else 1) else 0);
      let w := (if b == 0 then (if e < 9223372036854775808 then 1 else 0) else 0);
      let g := f - 1;
      if q == 1 then y12 n s na k z 1 l r e f 1 else
      if w == 1 then y12 n s na k z 1 l r e f 0 else
      if a == 4 then
        (if b == 4 then
          (let t := (if bget s (3 * l + 1) == bget s (3 * r + 1) then (if e < 9223372036854775808 then 0 else 1) else 0);
            y12 n s na k z 1 l r e f t)
        else if b == 0 then y12 n s na k z 1 l r e f 0
        else if b == 1 then y12 n s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y12 n s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z)
            (bsize k + 1) 0 l (bget s (3 * r + 1)) e g v
        else if b == 3 then y12 n s na k z 2 l r e g v
        else 18446744073709551615)
      else if a == 0 then
        (if b == 4 then (let t := (if e < 9223372036854775808 then 0 else 1); y12 n s na k z 1 l r e f t)
        else if b == 1 then y12 n s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
        else if b == 2 then
          y12 n s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 1) l) (bget s (3 * r + 2))) e) g) 0) z)
            (bsize k + 1) 0 l (bget s (3 * r + 1)) e g v
        else if b == 3 then y12 n s na k z 2 l r e g v
        else 18446744073709551615)
      else if a == 1 then y12 n s na k z 0 (bget s (3 * l + 1)) r (e - 1) g v
      else if b == 1 then y12 n s na k z 0 l (bget s (3 * r + 1)) (e + 1) g v
      else if a == 2 then
        y12 n s na (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 0) (bget s (3 * l + 2))) r) e) g) 0) z)
          (bsize k + 1) 0 (bget s (3 * l + 1)) r e g v
      else if a == 3 then
        (if b == 3 then
          (if e < 9223372036854775808 then y12 n s na k z 2 l r e g v else
            let c1 := y9 4294967296 s bnew 0 (bget s (3 * l + 1)) (bget s (3 * r + 1));
            let c2 := y9 4294967296 s bnew 0 (bget s (3 * l + 2)) (bget s (3 * r + 2));
            if c1 == 18446744073709551615 then 18446744073709551615 else
            if c2 == 18446744073709551615 then 18446744073709551615 else
            if c1 == 1 then (if c2 == 1 then y12 n s na k z 1 l r e f 1 else y12 n s na k z 2 l r e g v)
            else y12 n s na k z 2 l r e g v)
        else y12 n s na k z 2 l r e g v)
      else 18446744073709551615)
    else if m == 2 then
      (let a := bget s (3 * l);
      let b := bget s (3 * r);
      let x := bget s (3 * l + 2);
      let y := bget s (3 * r + 2);
      let p := (if a == 3 then (if bget s (3 * x) == 4 then bget s (3 * x + 1) else 18446744073709551615)
        else 18446744073709551615);
      let h := (if p == 18446744073709551615 then
          (if b == 3 then (if bget s (3 * y) == 4 then bget s (3 * y + 1) else 18446744073709551615)
          else 18446744073709551615)
        else p);
      if h == 18446744073709551615 then
        (if bsize s < 1099511627776 then
        (if a == 3 then
          (if bget s (3 * x) == 3 then
            y12 n (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * l + 1)))
              (bget s (3 * x + 2))) 3) (bget s (3 * x + 1))) (bget s (3 * x + 2))) 2) na) (na + 1)) (na + 3)
              k z 0 (na + 2) r e f v
          else if bget s (3 * x) == 2 then
            (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * l + 1))) (bget s (3 * x + 1))) 3) (bget s (3 * l + 1))) (bget s (3 * x + 2))) 2) na)
                (na + 1)) (na + 3) (na + 2);
              let (n1, x0) := q1;
              if x0 == 18446744073709551615 then 18446744073709551615 else y12 n s1 n1 k z 0 x0 r e f v)
          else if b == 3 then
            (if bget s (3 * y) == 3 then
              y12 n (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * r + 1)))
                (bget s (3 * y + 2))) 3) (bget s (3 * y + 1))) (bget s (3 * y + 2))) 2) na) (na + 1)) (na + 3)
                k z 0 l (na + 2) e f v
            else if bget s (3 * y) == 2 then
              (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                  (bget s (3 * r + 1))) (bget s (3 * y + 1))) 3) (bget s (3 * r + 1))) (bget s (3 * y + 2))) 2) na)
                  (na + 1)) (na + 3) (na + 2);
                let (n1, x0) := q1;
                if x0 == 18446744073709551615 then 18446744073709551615 else y12 n s1 n1 k z 0 l x0 e f v)
            else 18446744073709551615)
          else 18446744073709551615)
        else if b == 3 then
          (if bget s (3 * y) == 3 then
            y12 n (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3) (bget s (3 * r + 1)))
              (bget s (3 * y + 2))) 3) (bget s (3 * y + 1))) (bget s (3 * y + 2))) 2) na) (na + 1)) (na + 3)
              k z 0 l (na + 2) e f v
          else if bget s (3 * y) == 2 then
            (let (s1, q1) := s13 (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush s 3)
                (bget s (3 * r + 1))) (bget s (3 * y + 1))) 3) (bget s (3 * r + 1))) (bget s (3 * y + 2))) 2) na)
                (na + 1)) (na + 3) (na + 2);
              let (n1, x0) := q1;
              if x0 == 18446744073709551615 then 18446744073709551615 else y12 n s1 n1 k z 0 l x0 e f v)
          else 18446744073709551615)
        else 18446744073709551615)
      else 18446744073709551615)
      else
        (let (s1, q1) := s11 s na l h 0;
          let (n1, x0) := q1;
          if x0 == 18446744073709551615 then 18446744073709551615 else
          let (s2, q2) := s11 s1 n1 r h 0;
          let (n2, y0) := q2;
          if y0 == 18446744073709551615 then 18446744073709551615 else
          y12 n s2 n2 (bpush (bpush (bpush (bpush (bpush (bpush (bpush k 2) l) r) e) f) h) z) (bsize k + 1)
            0 x0 y0 e f v))
    else
      (if v == 18446744073709551615 then 18446744073709551615 else
      if z == 0 then v else
      let c := bget k (z - 1);
      if c == 0 then
        (if v == 1 then y12 n s na k (bget k (z + 5)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v
        else y12 n s na k (bget k (z + 5)) 1 l r e f 0)
      else if c == 1 then
        (if v == 1 then y12 n s na k (bget k (z + 5)) 1 l r e f 1
        else y12 n s na k (bget k (z + 5)) 0 (bget k z) (bget k (z + 1)) (bget k (z + 2)) (bget k (z + 3)) v)
      else
        (if v == 1 then
          (let (s1, q1) := s11 s na (bget k z) (bget k (z + 4)) 1;
            let (n1, x0) := q1;
            if x0 == 18446744073709551615 then 18446744073709551615 else
            let (s2, q2) := s11 s1 n1 (bget k (z + 1)) (bget k (z + 4)) 1;
            let (n2, y0) := q2;
            if y0 == 18446744073709551615 then 18446744073709551615 else
            y12 n s2 n2 k (bget k (z + 5)) 0 x0 y0 (bget k (z + 2)) (bget k (z + 3)) v)
        else y12 n s na k (bget k (z + 5)) 1 l r e f 0))
-- nk:end
