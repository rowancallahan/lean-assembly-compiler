# `Bool` in nano: design (nothing built yet)

    def leap (y : UInt64) : Bool := y % 4 == 0 && y % 100 != 0 || y % 400 == 0
    if leap y then 29 else 28          !p a          hb (a < b)          let c : Bool := a < b          match p a with | true => 1 | false => 2

**Recommendation: `Bool` is row 0 of the enum table (`false` = 0, `true` = 1), not a type of the parser.** The condition stage writes a comparison that stands as a value
as an `if`; the types stage checks that a `Bool` is never a number. Parser, number rule, ownership and code generator stay as they are.
Build after structures, together with enums. About 65 lines of rules and 8 KB of nano code, plus 2 KB for `match` if enums are there.

Everything said about Lean here was tried with 4.35.0-rc3: 224 programs, 188 valid (`Testing/nano/boolnative/facts.txt`). The rewriting was tried before building it: 5,400 pairs
of the user's text and the text the parser would get (`grid.py`). nano would accept 2,676 of them: **0 invalid in Lean, 0 wrong values**. Without the two rules below: 241 invalid ones.

## Rewriting

| the user writes | the parser gets | stage |
|---|---|---|
| `a < b && p` as a value: after `:=` `=>` `then` `else` `(` `,` | `if a < b && p then true else false` | conditions |
| the same with a call last: `a == 7 \|\| f k (a + 1)` | `if a == 7 then true else f k (a + 1)`: `&&` and `\|\|` stay lazy, and a loop may call itself there | conditions |
| `p a` as a condition or a part of one | `p a == true`, with a mark: "the left side must be a `Bool`" | conditions |
| `true`, `false`, the type `Bool` | `( @ ( 1 ) )`, `( @ ( 0 ) )`, `UInt64` | types |
| `match p a with \| true => A \| false => B` | the match on an enum | types |

The types stage already refuses two different types in one place. So `hb a`, `h true`, `if a then`, `a && b`, `p + 1` and `p == 1` are refused, as in Lean. New for it: both sides of `==`, `!=` and `=` must have the same type, and
may be `Bool`. `p < q`, `max p q`, `xor`, `p.not`, `cond` and `bif` are valid Lean; I would leave them out.

## Two rules against wrong accepts

**1. `<`, `≤`, `=`, `≠`, `∧`, `∨`, `¬` give a proposition, not a `Bool`.** Lean inserts `decide` only where it already expects a `Bool`: a result, an argument, a field, `let c : Bool :=`, next to `&&` or `!`.
In `let c := a < b` the name `c` is a proposition: `match c with | true => …` is refused, and so is `let (c, d) := (a < b, a); if c …`.
So nano accepts such a comparison as a value only where `Bool` is asked for. An untyped `let` needs `==`, `!=`, `&&`, `||`, `!`, a call or a name. Lost: `let c := a < b; if c then …`, valid in Lean; `let c : Bool := a < b` works.

**2. The scrutinee of a `match` is a name or a call.** In `let k := 3; let v : UInt64 := match k == 5 with …; if 1 < v …` Lean postpones the match, because the type of `k` is still open, and then refuses `1 < v`.
Any other scrutinee is only another way to write an `if`.

The known trap with `match p (b + 1) with …` inside a typed `let` is there for `Bool` too (`let c : Bool := match b + 1 with …; if c …` is refused by Lean). The typed-let rule of the next batch catches all of these in the grid, so it must be in the base.

## Smaller traps

* **A local called `true`.** `def g (true : Bool) … := match true with | true => 1 | false => 2` is refused by Lean: the pattern is now a variable. nano accepts such locals today; it must refuse `true` and `false` as names everywhere.
* `a == b == p` is a syntax error in Lean, `(a == b) == p` is not. The condition stage refuses the first already. The second needs a look past the `)`; at first only `p == (a == b)`.
* `!a == b` means `!(a == b)`, as nano reads it today. `hb !p` is valid Lean; refused at first, `hb (!p)` works.
* `&&` mixed with `∧` stays refused in one condition. The memory for it must also restart at `:=` and `;`.
* `3 - 5 < 1` is true (numbers are Nats), as in a condition today. The number rule sees the same `if`.

## Encoding and proof

`enc c = if c then 1 else 0`; `enc (f x) = f' (enc x)` for each def. Lean proves this with `grind` for all five shapes I tried (`enc.lean`): a chain of `&&` and `||`, a comparison, a loop that ends in `|| f k (a + 1)`,
a loop with a `Bool` as state, `p == q`. `m` has no `Bool` in its type, so the main theorem does not change. `terms.py` cannot compare such a def term by term, because the types differ: it needs `enc` around it, as for enums.
The oracle compares `m` as a whole. I have not run either on `Bool`.

## Shared with enums

One table, one check, one encoding, one `match`: `Bool` is the enum whose constructors are written without a dot and which has `==` from the start. Only the rows of the condition stage and rule 1 are `Bool`'s own.
**What enums need from this page:** rule 2 (a scrutinee is a name or a call) also covers trap 2 of `ENUM_DESIGN.md`.

## Cost (estimates)

| | rules, lines | proof, lines | nano code |
|---|--:|--:|--:|
| condition stage: values, truth test | 35 | 300 to 500 | 5 KB |
| types stage: row 0, `==` on it, `true` / `false` | 25 | 200 to 300 | 3 KB |
| token `Bool`, names `true` / `false` | 5 | 50 | under 1 KB |
| `match`: if enums are there / if not | 5 / 25 | 50 / 300 | 2 / 6 KB |

**The size limit is reached:** structures use 61 of the 75 KB allowed; enums (10 KB) and `Bool` (8 to 10 KB) need about 5 KB more than is left. That is the owner's decision.

**Risks.** (1) The condition stage must find where a value ends before anything is parsed: the most likely place for a mistake; `grid.py` then runs on the real compiler. (2) Its proof: the existing one has 1,184 lines for 190 lines of rules.
(3) Programs lost to the number rule: 2,237 of the 4,913 valid ones in the grid. Half of the grid starts with an open number on purpose: with `let k := 3` nano accepts 552 of 2,700, with `let k : UInt64 := 3` 2,124 of 2,700.

**In the ten natural programs** `Bool` alone frees none: the three that use it also use `Nat`, and one of them `List.any`.
