# Step 1: equations on any types, `match a, b with`, or-patterns, numbers in patterns
Rules only, outside the compiler: `Testing/nano/cases/trial.patch` over 86458bf0c (LISTS). No proofs, no change of nano. **M** measured, **E** estimate.

## What is new
| form | example |
|---|---|
| equations on enums and types with fields, any number of parameters | `def f : C → UInt64 → UInt64`, `\| .red, 0 => 7`, `\| .red, x => x`, `\| .green, _ => 1` |
| several values in one `match`, of any types | `match a, b with \| .n x, .red => ..` |
| several patterns for one arm, with the same names | `\| .add a b \| .sub a b => ..` |
| numbers in patterns | `\| .n 0 => ..`, `\| some 7, _ => ..` |
| patterns in patterns | `\| .q (.n x) _ => ..`, `\| ⟨0, some y⟩ => ..` |

Order: the first row that fits, as in Lean. A row that no value can reach is refused, and so is a missing one, also inside `A | B`. Lean does the same.

## How
A nano value of a type with constructors is flat: the constructor's number and all fields are variables already. So a pattern is a list of tests (`number = 1`, `field = 7`) and a list of `let`s for its names.
- **Which words change:** a program that nano accepts today keeps its words. Only if the old way fails is the new one tried (`ds`). So nothing that works today can change; this was the reason for two passes, the compiler may do it in one.
- **Where:** FunSpec makes equations into a `match` of all parameters; DsSpec leaves each row whole; TypSpec, which knows the types, turns rows into `if` and `let`.
- **One function decides on coverage:** `useful` (TypSpec): "is there a value that this row fits and none before it does". It decides about superfluous rows, missing rows and whether the last row needs a test.
  LISTS's cases on lists get their own kind of pattern in it (`[]`, `b :: t`); that waits for their step 3b.

## Results against Lean (M)
| set | programs | Lean takes | the rules | wrong |
|---|---|---|---|---|
| `deep`: random tables, 1 to 3 values, patterns up to 3 deep, half with mistakes | 53,016 | 14,301 | 14,260 | **0** |
| `pairs`: with every older feature, sample (each 9th) | 424 | 423 | 364 | **0** |
| `nest`, `names`, `muts`, `tables`, all of them | running | | | |

"Wrong" is a program that the rules take and Lean refuses, or another value. Each accepted program is run on every combination of 2 to 8 values per type.
**Planted mistakes:** 13, one at a time (`planted.py`); running. The 4th, the fields of a constructor in reverse order, went unnoticed: no type in the tests had two fields of the same type. The new part `fields` has them
(first 1,107 programs: Lean takes 369, the rules 367, 0 wrong).
A 14th was no mistake: `| .l x | .q _ x => ..` with an `x` of two types is right in Lean (it copies the arm for each pattern); the rules refuse it, a gap. All 588 such programs: Lean 170, the rules 70, 0 wrong.

**Wrong in the trial, repair before building on it:** in an arm behind `|`, `_` is taken as a value (a variable), which Lean refuses: `def f : C → C → UInt64 | .red, c | .green, c => (match _ with | .red => 6 | .green => 7)`.
The trial `check` says ok (6 7); the compilers refuse it (`type_place.py`, `_` as a value). Found 2027-01-01 by `cases.py names` (`match c` -> `match _`).

## Refused although Lean takes it
- in `deep`, 41 of 14,301. Two kinds seen: alternatives of one row that do not have the same names although the arm uses none of them (`| .l .z, _ | .q _ y, .red => 10`); equations with `_, _` as the only row on a type with fields and another type (both parameters become `_`, `def f (_ : B) (_ : C)`)
- `(a, b)` as the value of a `match` with constructor patterns; `(some a : Option A)`; `c@(.n x)`
- a `match` inside the `let` value of equations; a `match` without `( )` in an arm that is not the last (Lean decides by the column)
- a plain number left of a shift, `1 + (h <<< 3)`: the number rule of nano, as before
- of the 59 gaps in `pairs` most are today's refusals: with an old `match`, or with a plain def, nano refuses the same programs (`max`, `|>`, `let c := a < b` together with a second def or a `match`)

## Places (each def has 250)
OPTION's count: a type of w words costs w + (w + .. + 2) places each time a value is bound.

| | places (E, from the words the rules give) | of these for copies of the values matched on |
|---|---|---|
| `match` on a type of 2 words, 2 arms | 9 | 4 |
| two values of 2 words, 4 rows with 2 names | 20 | 8 |
| one value of 4 words, patterns in patterns | 43 | 28 |
| equations on two values of 4 words | 84 | 56 |

**Two thirds are copies** (`let $ := a`). For the compiler: no copy if the value is a variable already. The trap to test then: `match a, b with | .n b, .n a => ..`, where the names of the row hide the values.
A name of a pattern costs 1 place per word of its type, and only in its own row; but the rows of one def add up.

## Order for building it
1. rules with the copies left out where possible, all sets again; 2. `C.*` stages for the four rule files; 3. proofs: `useful` is needed only for refusing, so the meaning of the new words needs no theorem about it (E: the compiler's proofs speak about
the words after `ds`); 4. the proof tool: each row is an `if` and `let`s, both known. `useful` recurses on tables and is the only new function that needs more than one pass; its fuel must be bounded by the size of the text.
