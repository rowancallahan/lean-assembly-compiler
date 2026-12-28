# `Option` in nano: design (nothing built)

Branch `keep_round1_option`, from `keep_round1_enumall` @ 3fadf1b3 (structures, enums, `Bool`), 2026-12-28. Every statement about Lean was tried with 4.35.0-rc3. **M** = measured here, **E** = my estimate.

## Recommendation

**Build enums whose constructors have fields. `Option T` is then such a type, written in front of the program by nano, as `Bool` is today.** One mechanism, no rule that only `Option` has except its names.

    inductive Shape where | circle (r : UInt64) | rect (w h : UInt64)        match s with | .circle r => r * r | .rect w h => w * h
    def safeDiv (a b : UInt64) : Option UInt64 := if b == 0 then none else some (a / b)

* **First step:** both of these, with `match`. It takes 7 of ten natural programs (M). `getD`, `isSome`, `== none`, `if let` are a second, small step: 9 of ten.
* **It does not fit the size limit today.** 133 of 140 KB are used and I expect 15 to 20 KB (E). Decision 1 below.

## The lowering

| the user writes | the parser gets |
|---|---|
| the type `Option UInt64` | `(UInt64 × UInt64)`: the constructor's number, then the value |
| `none` | `(@ (0), @ (0))` |
| `some e` | `(@ (1), @ (e))` |
| `match o with \| none => A \| some x => B` | `if 0 == o.# then A else let x := o.v; B` |
| `Shape` | `(UInt64 × (UInt64 × (UInt64 × UInt64)))`: the number, `r`, `w`, `h` |
| `.rect a b` | `(@ (1), (@ (0), (@ (a), @ (b))))` |

A variable `o` is split where it is bound, like a structure. So a type with fields is a row of the types stage that has constructors and fields; today a row has one or the other.
Parser, number rule, ownership, code generator and the proofs below the types stage stay as they are.

**The words that a constructor does not use are 0.** No program can read them:
* `match` names a field only in the arm of its own constructor;
* `==` must look at the number first, and at the fields only if both numbers say that they are used;
* everything else copies the whole value (argument, result, `if`, loop state, field).

Always 0, and not "anything", because then a value has exactly one encoding: `f (enc x) = enc (f x)` holds as an equation, and the proof tool can check it per program.
Tested (M): all programs of the grids below were run a second time with other numbers in the unused words (99, or all different: 99, 98, 97, …). No result changed. With the planted mistake "`==` compares the fields first", the test finds it.

**The encoding stays `undefined`** in the type record (MUST_FIX_TYPE_ENCODING.md): these pairs are inside nano only, and `m` still takes and gives bytes.

## Two rules against wrong accepts

1. **`none`, `some e`, `.none`, `.circle a` only where the type is known from outside**: an argument, a result, a field, `let q : Option UInt64 :=`, a branch of one of these. It is the rule that `⟨a, b⟩` and `.red` have today.
   `Shape.circle a` may stand anywhere, because its name says the type.
   * `let q := none; a` is refused by Lean.
   * `let q := some (3 - 5); match q with | some x => if x < 1 then 1 else 2 …` is 1 in Lean, because `q` is an `Option Nat`. With nano's pairs it would be 2: **a wrong value**, not only a wrong accept.
   * Lost: `let q := some (a + 3)`, valid in Lean. Way out: `let q : Option UInt64 := some (a + 3)`.
2. **What a `match` looks at is a name or a call**, as for enums. `let v : UInt64 := match (if a < b then some (b + 1) else none) with …; if 1 < v …` is refused by Lean.

| test (M) | combinations | pass the rules | Lean accepts | nano accepts the pairs | wrong accepts | wrong values |
|---|--:|--:|--:|--:|--:|--:|
| `grid.py … 5`: 21 values x 15 places x 23 uses of an `Option`, every 5th | 2,898 | 2,260 | 2,162 | 1,092 | 0 | 0 |
| `grid.py … 7`, unused words all different | 2,070 | 1,572 | 1,479 | 751 | 0 | 0 |
| `sums.py … 7`: the same for `Shape` | 632 | 569 | 525 | 279 | 0 | 0 |
| `sums.py … 11`, constructors share words | 402 | 364 | 338 | 178 | 0 | 0 |
| only what the rules refuse: `Option` (every 7th) | 2,070 | 498 | 454 | 199 | 10 | 0 |

The valid programs that nano refuses are all lost to the number rule; half of the grid starts with `let k := 3` on purpose. Planted mistakes (two fields exchanged, the wrong number tested) are found.
**Five of the 15 places have no accepted program**, so the test says nothing about them: a `let` whose value is a `match` that gives an `Option`. The number rule refuses such a pair, also for
structures today: `let q : P := match b with | 1 => ⟨a, b⟩ | _ => p; …` (M). Users will write this with `Option`. A `match` as the body of a def works, and an `if` in a `let` too. Worth its own fix in the number rule, before or with this step.
**Limit of this test:** the pairs are written by the test, not by a stage. It shows that the lowering and the two rules are right, not that a stage follows them. The stage needs its own rules in Lean, then the same grids on it.

## Which values

| payload or field | first step | why |
|---|---|---|
| `UInt64`, `Bool`, an enum | yes | one word, 0 is a valid value |
| a structure | yes | its fields in place; the unused ones are 0 |
| `Option`, another type with fields | later | the same rows, but the type words nest; no natural program needed it |
| a tuple, `Option (UInt64 × UInt64)` | no | the stage has one code for all types without a name |
| `Buf`, `List UInt8` | no | `none` would need a buffer. A new one costs memory each time and an owner; wait for buffer fields |
| `Nat` | after NAT_STEP3 3c | until then a `Nat` may not enter a field |

The type itself (`B` with a field `B`) is refused: it needs memory, not pairs (MEMORY_DESIGN.md).

## `match`

* Arms in any order, `_` or a name at the end, `_` for a field, every constructor exactly once. Lean refuses a missing constructor, a second arm for one and an arm that can never match; so must nano. The enum stage has these checks.
* The number of names after a constructor must be right, and they must differ.
* Refused at first, though valid: numbers and constructors inside a pattern (`some 7`, `some .red`), `some x | none`, `.rect ..`, two values at once, `.rect (h := a) (w := b)`.
* An inner `match` without parentheses takes the arms that follow. The enum rule for this stays.

## Attack list, with Lean's answers

All 243 programs and answers: `Testing/nano/optionnative/facts.txt` (`facts.py` asks Lean again and compares).

| program | Lean | nano must |
|---|---|---|
| `let q : Option UInt64 := a`, also as a result | **accepts**: `a` becomes `some a` by itself | refuse; the codes differ |
| `o + 1`, `if o then`, `match o with \| 0 => …`, `match a with \| none => …` | refuses | refuse |
| `some (some a)` for an `Option UInt64`, `some`, `some a b`, `none a`, `⟨a⟩` | refuses | refuse |
| `Option C` given an `Option UInt64` | refuses | refuse: one row per payload type |
| `def h … : Option :=`, `Option UInt64 UInt64` | refuses | refuse |
| `let none := a; match o with \| none => …` | refuses: `none` is now a variable | refuse `none` and `some` as names of variables and parameters |
| `let some := a; … some b`, a parameter called `some` | refuses | the same |
| `def some (a : UInt64) : UInt64 := a * 2`, then `let q : Option UInt64 := some a` | **accepts**: the program's own `some`, then the silent step from `a` to `some a`; for a = 3 the value is 6 | refuse the def, as today (a root name) |
| a structure, enum, variable or parameter called `Option` | refuses as soon as the type is used | refuse the name |
| fields `some`, `none` of a structure; constructors `.none`, `.some` of an enum | accepts | may accept: they are always behind a dot. In a pattern without a dot `none` is `Option`'s |
| `if none == none`, `o < p`, `o == 7` | refuses | refuse |
| `o == p`, `o = none`, `o ≠ none` | accepts | second step |
| `\| c (A : UInt64) (q : A)` with a type `A` | refuses: the field hides the type | refuse a field named like a type (`okVar`; the hole that structures had) |
| two fields of one constructor with the same name | accepts | refuse |
| a constructor `rec`; a def `B.c` or `B.c.inj` | refuses | refuse (`badFld`; no dot in a def's name) |
| `S.circle a == S.circle a` without `deriving` | refuses | refuse |
| `s.r`, `s.1` for a type with two constructors | refuses | refuse |

## Does it cover the user's own types?

Yes, and that is why I recommend it. What `Option` adds to `Shape` is small: the names `none` and `some` without a dot, and one declaration per payload type in front of the program (`Option UInt64` is the row `% UInt64`, a name that no text can contain).
Building `Option` alone would need the same three parts (a constructor with arguments, an arm that binds names, a row with a number and fields) and would save only the reading of the declaration: 4 to 5 KB (E).

**Own words for each constructor, not shared ones.** `Shape` is 4 words, 3 if `circle` and `rect` share. Both layouts pass the tests. Own words are simpler: a field is always the same word, whatever the constructor. Sharing saves
nothing for `Option`, and can come later without a change for the user, as the encoding is not visible.
Structures compile up to 12 fields and not with 16 (STRUCT_NATIVE.md). This limit now counts the fields of all constructors together, so a type with ten constructors of two fields does not fit. Such types need sharing.

## Ten natural programs (`natural.py`, M)

Position of a byte, division, parsing a number, smallest byte, a sum that may overflow, an entry of a table, tokens as a type of the user: **first step, 7**. Position or a default (`getD`), `if let`: second step, 2. Two lookups with `do`: 1, not planned here.
For the first nine I wrote the pairs by hand: nano's front end accepts all nine and gives Lean's values.

## Cost

| | rules (trusted) | proof | nano's code |
|---|--:|--:|--:|
| declaration: constructors with fields | 25 | 500 | 5 KB |
| a constructor with arguments | 20 | 300 | 3 KB |
| an arm that binds names (match and types stage) | 30 | 600 | 5 KB |
| `Option`: type, names, declaration in front | 35 | 400 | 4 KB |
| **first step** | **110** | **1,800** | **17 KB** |
| second step: `getD`, `isSome`, `isNone`, `== none`, `if let` | 30 | 400 | 4 KB |

All E. For comparison, measured: enums, `Bool` and `==` changed 370 lines in the rule files and added 4,154 to the proofs. Estimates here were too low before: `Bool` came to 20.5 KB instead of 10, structures to 74 instead of 55. **Expect up to 35 KB.**

**Size now (M):** 731,184 bytes, 133,424 over 8c5ecf9b (597,760). The types stage is 86 KB of it, `(f a).x` 10 KB, comparisons as values 11 KB. 6.6 KB are left, and buffer fields (4 KB, E) come first.
**What would have to shrink first.** No part of the new stages is dead weight that could simply go. Three real ways:
* groups for every run of leaves, not only the first one (CODE_SIZE_2.md, section 4): 14 KB there, one more proof case. The only saving with a measured prototype and small proof work;
* results in a register instead of on the stack (same place): 89 KB, about 2,500 lines of proof;
* leave `(f a).x` out: 10 KB, but users lose it.

**Speed.** A program without such a type is not changed by this stage: it returns a text without its words as it is. With `Option` a loop costs more: the smallest of 10,000 bytes with an `Option` as state takes 830,128 instructions, 550,105 with one number
and 256 for "none" (M, 83 against 55 per byte). Compile time was not measured.

## `do`

Only an outlook. In `Option`, `let x ← e; B` is `match e with | none => none | some x => B` and `return e` is `some e`, so it is one more rewriting before `match`, and the result type is known from the def. Not covered by that: `if` without
`else`, `for`, `let mut`, early `return`. I would decide after the first step is in use.

## Order of the work

1. The rules in Lean (`TypSpec`: rows with fields and constructors; `DotSpec`: the declaration), the two grids and `facts.txt` on them. Stop here if a wrong accept has no simple fix.
2. The code, its size measured **before** any proof. 3. The proofs. 4. `Option` in front of the text. 5. The second step.
In the gate: `facts.py` (a new Lean version may answer differently), `grid.py`, `sums.py`, and CODE-SIZE-2's attack files with `Option` in their lists of types.

## Decisions wanted

1. **Size.** Raise the limit by about 20 KB, or do the "every run of leaves" saving first? I recommend the saving first: it pays for this step and is needed by whatever comes next.
2. **One mechanism**, so the user's own types with fields come in the same step as `Option`. I recommend yes.
3. **Rule 1** loses `let q := some (a + 3)`. A later version could allow it when the value is certainly a `UInt64`; I recommend to start without.
4. **For the owner, with MUST_FIX_TYPE_ENCODING.md:** is "unused words are 0" a rule of the encoding, or only of nano's inside? Until it is decided I treat it as inside only.
5. **`none` and `some` as names of variables**: nano accepts them today (as defs it does not). I recommend to refuse them; a few programs that compile now would no longer.
6. **A `let` whose value is a `match` that gives a structure or an `Option`** is refused by the number rule. Fix it first, or accept the loss at the start? I recommend first: it helps structures too.
