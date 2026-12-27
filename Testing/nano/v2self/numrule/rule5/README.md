# Rule 5 (blocks): a hole, its fix, and an extension that failed

No compiler change here. `fix.patch` and `extension.patch` are two versions of `Nano/Parser/NumSpec.lean`, for tests only (NumC and NumSound do not follow them).
To test one: apply it, build `../check.lean`, with `NumSpec.kinds p` in place of `p.map (·.kind)`.

## The hole: accepted by today's rule, rejected by Lean

    def g (a b : UInt64) : UInt64 := let v : UInt64 := match b + 1 with | 1 => b | _ => a; if 1 < v then 9 else b

Needed: a let with a written type, directly a `match`, a waiting plain number in the scrutinee, and a `<` later. Lean postpones the match, and `<` finds v's value open
("typeclass instance problem is stuck"). No wrong value was seen.

`fix.patch` refuses such a let when any `<` follows in its scope.

| | today's rule | with the fix |
|---|---|---|
| `blk.py`, seeds 1 and 2 (12,000 programs) | 41 wrong accepts | 0 |
| `blk.py`, seeds 3 and 4 (12,000 more) | not run | 0 |
| `hole_grid.py` (7,007 programs) | 45 wrong accepts | 0 |
| the 3,252 fixed texts | | none lost, none new |
| the 85 old wrong accepts | | all refused |
| `../dense.py` seed 601 (3,600 programs) | not run | 0 wrong accepts, 0 wrong values |

Price: it also refuses valid programs, 54 of the 1,612 valid ones accepted before in seed 1, 61 of 1,595 in seed 2.

## The extension: accept `let u := (match a with | 0 => b | _ => c); u + 1`

Idea: a block counts as UInt64 when its scrutinees and results are certain by themselves. It fails. Each repair was followed by a new kind of wrong accept:

1. a shift after the let (`v >>> 1`)
2. a tuple whose fields are plain numbers
3. a block inside the value of an inner let
4. `match v - 1 with ..` after the let: the plain number makes v a Nat
5. this one, which has no local reason:

       let v := (match b with | 1 => a | _ => b); let (p, q) := (h a, a); if v < 5 then a else b

   Lean accepts it without the unrelated `let (p, q)`. With it, Lean settles v as a Nat before it looks at the match.

With 1 to 3 repaired: 46 wrong accepts in 6,000 programs (`blk.py` seed 1), 30 of them of kind 4, 16 others. So validity depends on Lean's order of work in the text around the block,
and a test of the block alone cannot see that. The strict rule stays.
Upper bound of what was to be won: 14 of 120 programs of fuzz_syntax (seed 5: 59 to 73), 12 of the 3,252 fixed texts.
