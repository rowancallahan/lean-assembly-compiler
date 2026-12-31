# `for` and `let mut`

A plan; nothing is built. **M** measured, **C** counted from the text (`Testing/nano/loops/count.py`, `places.py`), **E** estimate, **P** proved (`Loop.lean`).

**In one sentence:** nano does by hand what Lean itself does: a loop becomes a def with fuel, the variables that it changes become its arguments and its result, and `break`, `continue` and `return` decide only whether it calls itself again.
**The fuel is exact and never the reason for another result (P).** For every body, every state and every bound, Lean's `for` equals this loop:

    def loop (f : Nat → σ → ForInStep σ) (step : Nat) : Nat → Nat → σ → σ
      | 0, _, s => s
      | n + 1, i, s => match f i s with | .done s => s | .yield s => loop f step n (i + step) s

    for i in [a:b]      = loop f 1 (b - a) a s                  for_range
    for i in [a:b:c]    = loop f c ((b - a + c - 1) / c) a s    for_step, 0 < c
    for x in v          = loop (fun i => g v[i]!) 1 v.size 0 s  for_array; v as it was before the loop

Lean's standard axioms. What remains to test is that nano reads the text as Lean does.

## 1. What the two programs use (C)
| | lean-svg, no fonts | lean-align | | svg | align |
|---|--:|--:|---|--:|--:|
| loops | 740 | 49 | loops with their own `break` | 181 | 5 |
| `in [a:b]`, `[:b]` | 564 | 32 | with their own `continue` | 51 | 5 |
| .. with a step | **0** | **0** | with `return` inside | 140 | 3 |
| `for x in name` | 129 | 12 | with a loop inside | 158 | 12 |
| `for x in f a` | 47 | 5 | `for (x, y) in` | 33 | 4 |
| `for _ in` | 175 | 3 | `while`, `repeat` (defs) | 2 | 17 |
| `let mut` | 1,152 | 124 | **`if` without `else`** | **1,088** | 113 |
| `x := ..` | 2,460 | 552 | `x := x.push ..` | 438 | 30 |

* **`if` without `else` is the most frequent form of all.** Without it there is nearly no loop.
* 376 of svg's loops change one variable of outside, 144 two, 55 three, 97 more, 68 none that the text shows.
* The index is a number to calculate with: in svg no loop only turns it into a `UInt64`. So **`for` needs `Nat` as a value** (`i + 1`, `i % 2`, `v[i]!`), and 135 bounds are `.size`.
* 125 `let mut x := 0` have no type, 595 have one. nano's number rule wants the type; without one it is a `Nat` or found later.
* 309 of 368 defs with `do` are `Id.run do`. The others are `IO`, `Except` or a state of their own: not in this plan.

## 2. What Lean makes of it, and nano too
| the user writes | after it |
|---|---|
| `let mut x : T := e`, `x := e` | `let x : T := e`, again: a new name that hides the old one |
| `for i in [a:b] do B` | `let s := loop.k (b - a) a s ..`, then the variables again from `s` |
| end of B, `continue` | the def calls itself with the variables as they are |
| `break` | the variables are the result |
| `return e` in a loop | the state gets an `Option` in front: `some e`; behind the loop `match` on it, through all loops around |
| `if c then x := e`, more behind it | `let x := if c then e else x`; several variables: a tuple. No text is written twice |
| `if c then break`, more behind it | the rest goes into the `else` |
| both in one branch | the tuple gets a flag "left or not"; Lean uses a hidden function there |

The state is a product; only what the body changes is in it, everything else that it reads is a parameter.

**Traps, all asked of Lean (M):** the bound is computed once, before the loop, also if the body changes `n`. `for x in v` walks over the old `v` even if the body pushes to `v`. `let c := ..` in the loop is an ERROR if `c` is `mut`; so is `x := ..` for a name without `mut`. `let i := i + 1` is allowed and changes nothing outside. `[5:2]` runs 0 times. A `let mut` in the body starts anew in each round. The last line without `return` is the result.

**Refused at first:** a step (nobody uses it), `for h : i in`, `for x in a, y in b`, `while`, `repeat`, `let x ← ..`, `match` with `return` in some arms, any monad but `Id`.
`while` has no bound that is known before; 17 defs of align have it. It would need Lean's own limit or a measure; a later paper.

## 3. What a big function costs
**Defs.** One per loop, 2,048 in all. svg without fonts: 1,397 + 740 = 2,137 (C), just over; no other program comes near.
**Names of 250** (C, lower bound: one word per variable, parameters only read are not counted). Every assignment binds a new name. But each loop is a def of its own with its own 250:

| | over 250 | largest |
|---|--:|---|
| svg, 341 defs outside of their loops | 0 | `interpretWith` 223, `layout` 142, `shapeRun` 92 |
| svg, 734 loops | 1 | 484; 209 if the arms of an `if` shared their places |
| align, 36 defs and 70 loops | 0 | 68 and 67 |

So the loops relieve the limit. A structure in a variable counts with all its fields (`Style` has 77); that is what will hit it, not the number of assignments. Two ways to save: an assignment to a variable that is not read any more could take the same place (PLAN_LIMITS.md, section 3), and arms could share.
**Speed** (E): one call per round, 10 to 20 instructions with two variables, no stack: every call is the last thing in its def.
**Lists in the state** are given to the loop and come back, so `x := x.push e` writes in place; a list that the body only reads is lent. A list that is changed while `for x in` walks over it needs a copy.
**Hidden names:** `%l0`, `%l1`, .. for the defs, `%s` for the state, `%i` for the index: no text can write them; `%n %x %i %q` belong to LISTS and get other letters here.

## 4. Where in the compiler, and the border to arrays
A new stage behind the scope frame and dotted names, in front of the definition forms: it writes ordinary defs, `if`, `match` and `let`, so parser, ownership and code generator stay as they are. It needs the TYPES of the changed variables for the def's header: from `let mut x : T`, a parameter, or a `let mut x := e` where `e` is a number or a variable; else refused, with a word from `why`.
**The proof tool per program** sees nano's loop, not Lean's `forIn`. With `for_range` the step between the two is one lemma for all programs; whether the certificate can use it or has to contain Lean's own `forIn`: not checked.
**Border with LISTS:** arrays with `size`, `v[i]!`, `push`, `set!`, and lending are theirs. Here: `for x in v` is `for i in [0:v.size]` with `let x := v[i]!`, on `v` as it was before.

## 5. Steps
| | step | proof lines (E) | loops of svg with only such forms, inner ones too (C) |
|--:|---|--:|---|
| 0 | `Nat` as a value, arrays (others) | | |
| 1 | `Id.run do`, `let mut`, `x :=`, `if` with and without `else`, no loop | 1,000 | |
| 2 | `for i in [a:b]`, one inside the other | 1,500 | 287 of 740 |
| 3 | `break`, `continue` | 600 | 455 |
| 4 | `return` in a loop | 600 | 549 |
| 5 | `for x in v`, `for (x, y) in v` | 300 | all |

First the rules outside the compiler, against Lean: all small bodies of up to three statements, two loops deep, every value of the bound from 0 to 4; two thirds of the random ones with a mistake (no `mut`, a hidden `mut`, `break` outside, a changed bound).

## 6. State: trial rules
`Testing/nano/loops/DoTrial.lean`: steps 1 to 5 as a translation from text to text, outside the compiler. `loops.py`: Lean judges both sides, so nothing waits for `Nat` or arrays in nano. Accepted: everything in section 2 but a step; also `unless`, `else if`, `(x, y) := ..`, several statements on a line.
Refused although Lean takes it: a step; lines behind `return`, `break`, `continue`; a value that goes on over an `if` on its own column; `let mut x := e` without a type if a loop changes `x` and `e` is no variable; a loop over an array that it changes.
**Mistakes that the traps found in the first version:** if the body hides the index (`let i := i + 1`) or a name of outside, the next round was called with the hidden value. The loop's own names are different ones now (`i` becomes `i0__`, in nano `%i0`), and only where something is hidden.
**A branch that may both leave and go on** hands back a number (0 went on, 1 `break`, 2 `continue`, 3 `return`) with its variables. So no text is written twice, unlike Lean, which has a hidden function there.

**No `forIn` in the certificate (MEMORY-SHARE, not tried yet).** The proof tool writes one small lemma per loop: hidden def = `loop` with this body, by induction on the fuel; then `for_range`, `for_array` of Loop.lean do Lean's side.
It needs two things from the rules: the changed variables as one tuple in the order in which Lean has them, and the fuel written exactly as in the lemma. Lean's order (seen in what it elaborates): the order of their `let mut` lines, the outermost first, with the `Option` of an early `return` in front. `DoTrial.lean` does the same.
