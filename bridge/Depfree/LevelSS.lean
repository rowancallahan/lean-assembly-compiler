import Depfree.LevelEq

/-! DEPFREE M1, `imax` arms part 2: `ss` = `simplify (subst [p] [v] x)` placed into the SAME (growing) arena, for
`byCases` (v = `zero` or `succ (param p)`).

`s11 a na x p c` (arena `a` with `na` nodes, node `x`, param id `p`, `c` = 0 for `zero` / 1 for `succ (param p)`):
`z3` (subst) and `z6` (simplify) run into scratch arenas; `c10` then appends the whole simplified arena to `a`,
shifting child indices by `na`. Result `(a', na', y)`: `y` is the new node, or `U` (fuel, overflow, or a guard).
Guards: `a` and the simplified arena below 2^40 words, so every index sum is exact. -/

set_option linter.unusedVariables false

-- nk:begin
def c10 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → Buf × UInt64
  | 0, a, d, f, p, u => (a, u)
  | n + 1, a, d, f, p, u =>
    if p < bsize d then
      (let t := bget d p;
        let x := (if t == 4 then bget d (p + 1) else bget d (p + 1) + f);
        c10 n (bpush (bpush (bpush a t) x) (bget d (p + 2) + f)) d f (p + 3) (u + 1))
    else (a, u)

def s11 (a : Buf) (na x p c : UInt64) : Buf × UInt64 × UInt64 :=
  let w := (if c == 0 then bpush (bpush (bpush bnew 0) 0) 0
    else bpush (bpush (bpush (bpush (bpush (bpush bnew 4) p) 0) 1) 0) 0);
  if bsize a < 1099511627776 then
  (let (o, d) := z3 4294967296 a (bpush bnew p) (bpush bnew c) bnew w (c + 1) 0;
  if x < bsize o then
    (let h := bget o x;
      if h == 18446744073709551615 then (a, na, 18446744073709551615) else
      let (q, g) := z6 4294967296 d bnew bnew 0 0;
      if h < bsize q then
        (let y := bget q h;
          if y == 18446744073709551615 then (a, na, 18446744073709551615) else
          if bsize g < 1099511627776 then
            (let (b, u) := c10 4294967296 a g na 0 na;
              if bsize b == bsize a + bsize g then (b, u, na + y) else (a, na, 18446744073709551615))
          else (a, na, 18446744073709551615))
      else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615))
  else (a, na, 18446744073709551615)
-- nk:end
