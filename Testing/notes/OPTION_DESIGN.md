# `Option` in nano: design, and what was built (last section)

Branch `keep_round1_option`, from `keep_round1_enumall` @ 3fadf1b3 (structures, enums, `Bool`), 2026-12-28. Every statement about Lean was tried with 4.35.0-rc3. **M** = measured here, **E** = my estimate.

## Recommendation

**Build enums whose constructors have fields. `Option T` is then such a type, written in front of the program by nano, as `Bool` is today.** One mechanism, no rule that only `Option` has except its names.

    inductive Shape where | circle (r : UInt64) | rect (w h : UInt64)        match s with | .circle r => r * r | .rect w h => w * h
    def safeDiv (a b : UInt64) : Option UInt64 := if b == 0 then none else some (a / b)

* **First step:** both of these, with `match`. It takes 7 of ten natural programs (M). `getD`, `isSome`, `== none`, `if let` are a second, small step: 9 of ten.
* **It does not fit the size limit today.** 136 of 140 KB are used and I expect 15 to 20 KB (E). Decision 1 below.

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

**Each of these 0s has the declared type of its field** (since 2026-12-29, `TypSpec.zeroW`). Nobody reads the word when the program runs, but the parser takes the field's type from it when no type is written:
with `structure B where b : Buf, n : UInt64`, the program `let q : Option B := none; match q with | none => 1 | some r => r.b` was accepted as a `UInt64`; Lean says type mismatch.
* Old rule: every number in a default field is `( @ ( 0 ) )`, a `UInt64`, whatever the field's type.
* New rule: the value is built from the type's words: `( @ ( 0 ) )` for `UInt64`, `( & ( 0 ) )` for `Nat`. `Buf` and `List UInt8` have no such value: nothing is written, and the parser refuses the program.
* Lost: a constructor that leaves out a field with a `Buf` or a list in it, where the parser knew no type. Where it knew one, it refused before too.
* Gained: the same with a `Nat` in it, where the parser knows the type.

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
| a structure | yes | its fields in place; the unused ones are 0. With a `Buf` or `List UInt8` in it: `some` only, no `none` |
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

**Size now (M), over the baseline of 601,268 bytes:** this branch 731,184, so 129,916 more; the merged branch acb4da1e 737,332, so 136,064 more. About 3.9 KB are left, and buffer fields (4 KB, E) come first.
In this branch the types stage is 86 KB, `(f a).x` 10 KB, comparisons as values 11 KB.
**What would have to shrink first.** No part of the new stages is dead weight that could simply go. The ways, in the order decided by the coordinating session:
* **share `bpush`**: 21 KB for 0.9 % more time (measured elsewhere; FE-UNARY writes the note);
* groups for every run of leaves, not only the first one (CODE_SIZE_2.md, section 4): 14 KB there, one more proof case;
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

## Decisions (coordinating session, 2026-12-28; the design is the plan, nothing is built now)

1. **Size:** the limit stays. First share `bpush`, then "every run of leaves".
2. **One mechanism:** the user's own types with fields come in the same step as `Option`.
3. **Rule 1 stays strict** at the start; it loses `let q := some (a + 3)`.
4. **Open, for the owner, with MUST_FIX_TYPE_ENCODING.md:** is "unused words are 0" a rule of the encoding? Until then it is inside nano only.
5. **`none` and `some` as names of variables are refused.** nano accepts them today (as defs it does not), so a few programs that compile now no longer will.
6. **A `let` whose value is a `match` that gives a structure or an `Option`** is refused by the number rule today. That is fixed first, as a step of its own.

## State: step 2, the rules (2026-12-28, `keep_round1_optionbuild`)

The rules are in Lean: `TypSpec` (sums: `mkM`, `mkO`, `conA`, `conZ`, `arm`, `named`, `ctrF`), `DotSpec` (`opt`, `cgrp`, `OPT`), `DsSpec` (`Pat.con`, `clets`), and a line or two in `CtrSpec`, `PrjSpec`, `LaySpec`; 177 lines more than before.
They read the user's own text, so nothing in the tests below is lowered by hand.

* **A sum is a structure row** whose first field is the constructor's number and has the type's name. Type, value and split templates come from `mkS`. New is one template, the value whose words are all 0.
* **`Option T` is the row after `T`'s**, made when `T` is declared, only in a program that uses `Option`. No declaration per type is written into the text.
* **A field is called `rect@2`**, which no text can write; the user's name is only checked (it may hide a type).
* **Decision 6 is done without a change of the number rule:** `let q : P := match …` is written `let q := @:P ( match … )`, a call of an identity def on `P`, because an argument's type is known. The def is written only if it is used.
* A structure with a `Buf` may be a payload, but a program that needs its 0 (`none`) is refused.

| test on the rules (`user.py`, `attack.py`), against Lean (M) | programs | Lean accepts | nano accepts | wrong accepts | wrong values |
|---|--:|--:|--:|--:|--:|
| `facts.txt` | 243 | 166 | 50 | 0 | 0 |
| `grid`, every 13th | 1,115 | 1,029 | 337 | 0 | 0 |
| `sums`, every 7th | 632 | 544 | 352 | 0 | 0 |
| `attack.py` | 222 | 122 | 69 | 0 | 0 |
| structures: `grid.py 47`, `fldty.py 61`, `typeplace.py 17`, `names.py 9` | 6,172 | 3,806 | 2,541 | 0 | 0 |

`natural.py`: all 7 programs of the first step compile with Lean's values. Half of the refusals in `grid` are uses of the second step.
**Planted mistakes:** 8 of 9 are found (zeros in the wrong place, numbers exchanged, fields exchanged, `none` without a type, field count not checked, a field that hides a type, a user's field `S`, one row for all payloads).
**Not found: rule 2 for a type of the user.** Without it nano accepts 2 more of the 222 programs, both right. For `Option`, rule 1 already refuses the programs that rule 2 is for. I know no program that needs rule 2 for a sum; it stays because it was decided.

## State: step 3, built and proved (2026-12-28, `keep_round1_optionbuild`)

The compiler has it: `Typ.lean`, `Dsg.lean`, `Lay.lean`. `t10_sound` (the stage's code does what the rules say) and everything above it hold with the three standard axioms; the headlines are unchanged.

| | before (c80d5875) | now | the design's estimate |
|---|--:|--:|--:|
| B2.bin | 711,492 | 739,628 (+28,136); with the merge below 740,316 | 17 KB, "expect up to 35 KB" |
| rules, lines added | | 258 | 110 |
| `Nano/Lexer`, lines added / removed | | 5,282 / 1,470 | 1,800 |
| instructions, 33 programs | | +0.3 %, worst file +2.0 % | |

**What the proof changed in the rules** (each refuses more or says the same in another way): the type of a name is the last row with it (only `%o`, the name of every `Option`, has more than one); a field's key `c@k` has no dot;
`blkAt` is a def of its own. **The declaration of `Option UInt64` is no longer read as a declaration**: `tyDs` takes it off the front of the text and starts with the row. That cost a feature for some hours: `AscSpec.dsA` put
`def @` in front of it, so every program with `Option` and a `let x : UInt64 :=` was refused. Now `def @` comes after it, and `attack.py` has such programs.

**Tests** (gate step `optionnative`, `Testing/nano/optionnative/run.sh`): everything above goes through the rules, the stage's code (`code.lean`) and the binary (`binary.py`). `EVERY=1` runs all 18,910 combinations.
`plant.py` plants 10 mistakes in the rules and 2 in the code, and all are found. The eleventh change is rule 2 for a type of the user: the test says that no wrong answer shows its loss and names the two programs that nano accepts more, both right.
Refused, though valid, because of the page: `Option` at the end of a line with its argument on the next one.
**Type records:** TYPE_REC.md. **Proof tool:** TRIAL_PROOFGEN.md; every accepted program of the tests is proved to compute what Lean's own `m` does.

(744,628 was an allowance of 140 KB for structures, enums and `Option`; no proof needed it. The owner dropped it on 2026-12-29: `selfhost_gate.sh` warns above 900,000 and fails above 1,048,000.)

**Second step: measured, not built.** A prototype without rules and proofs, compiled by nano itself; it gave Lean's values on the 11 programs tried. B2.bin has 740,316 bytes, the limit is 744,628:

| part | bytes | B2.bin | |
|---|--:|--:|---|
| `if let some x := e then a else b` | +3,256 | 743,572 | fits, 1,056 left |
| `o.isSome`, `o.isNone` | +3,876 | 744,192 | fits, 436 left |
| these two and `o.getD d` (`UInt64` only) | +5,020 | 745,336 | 708 over |
| all of it, with `o == none`, `o != none` | +9,260 | 749,576 | 4,948 over |

The design's estimate was 4 KB. The first parts to be built should not be chosen by size alone: every part also needs its rules, its proof and its grid. The prototype has no refusals of its own, so the real code will be larger.

## A RULE WAS CHANGED: `NumSpec.openP` (2026-12-28; for the owner's review)

The full grid (all 14,490 programs) found 37 wrong accepts: Lean refuses the program, nano compiled it. No wrong value was seen. `93cbab04` (`Buf` fields) had the same fault, `7575fd14` and `c134a4c6` did not:

```
structure O where
  buf : Buf
  n : UInt64
def z (u : UInt64) (c : Buf) : O := let q : O := ⟨c, u⟩; q
def g (a b : UInt64) : UInt64 := let w : UInt64 := match b + 1 with | 0 => 3 | _ => b; if 1 < w then 9 else a
```

Lean: `typeclass instance problem is stuck`, for `1 < w`. The rule for open lets refuses such a `let`, which the stages write as `let w := @ (…)`. But it knew `@` as **def 0**. The types stage writes `@b` (a `Buf` field in a `let`) or
`@: UInt64` (a block of type `Option UInt64`) in front of `@`. Then the rule was off for the whole program.

Old text:
```lean
def openN (f : Nat) : Nd → Bool
  | .letE _ _ (.call i [e]) _ => !(i == 0 && waits f e)
  | _ => true
def openP (f : Nat) (p : List DefA) : Bool := match p with
  | [] => true
  | d :: _ => !isId d.body || p.all fun d => (nodes f d.body).all (openN f)
```
New text:
```lean
def isAt (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => isId d.body
def openN (f : Nat) (p : List DefA) : Nd → Bool
  | .letE _ _ (.call i [e]) _ => !(isAt p i && waits f e)
  | _ => true
def openP (f : Nat) (p : List DefA) : Bool := p.all fun d => (nodes f d.body).all (openN f p)
```

`@` is now known by its body, wherever it stands. **The new rule refuses everything the old one refused**: `openP_old`, proven in `Nano/Tests/OpenLets.lean`.
**Known loss, wider than first written here:** a user's own identity function on `UInt64` (`def id1 (a : UInt64) : UInt64 := a`) as the direct value of a `let` without a type, around a `let` block whose number waits:
`let y := id1 (let s := b + 1; s)`, also with `let s : UInt64 := b + 1`. Lean and green accept both; before, this was refused only if `id1` was the first def. Accepted: `let y : UInt64 := id1 (..)`, `id1` around an `if`, `id1` as an operand,
an identity function on pairs, and one written `a + 0` or `let b := a; b`.
* **Who writes it:** the proof tool did, at its level 3 (`typed` in `ProofGen.lean`): 83 of the 250 programs of `intfuzz.py 2000 250` were refused, found by the gate's step "fuzz Int", not by this branch. With `nano_lit` put back into the 250 new texts exactly 83 are refused, so there is no second cause. The tool now writes `let b := a; b` in its helper around a `let` (lemma `ev_typedL`).
* **Why `accept_cmp.py` missed it:** no program in the folders it was given has this form; they are the front end's own tests, not texts of the proof tool. The folder `Testing/scripts/accept_pool` has such programs now and is always read.
* **Repaired on 2026-12-29:** the next section.

**The class, not only the case** (`Testing/scripts/front.py`): six unrelated declarations and two pairs of them are put in front of each program; nano's verdict must stay the same. It is part of `run.sh`, and `attack.py` has 32 programs for this fault.

**Other places that go by position.** The rules and the stages were searched for "def 0", the first declaration and fixed word numbers. No other rule goes by the number of a def, except that `m` is the last def, which is what Lean's program means too.
Three places look at the first words of the text, each for a declaration that nano itself writes there: `DotSpec.OPT` in `AscSpec.dsA` and `TypSpec.tyDs`, and the type `%` or `%o` in `ValSpec`. No user's text can start with these words, and no later stage writes in front of them before they are read.

## A RULE WAS CHANGED: `NumSpec.isAt` and `ParSpec.kindOf` (2026-12-29; for the owner's review)

Nano's own identity functions (`@…` and `&`, written for `let y : T := E`) were known by their body `a`, and a user's own identity function has the same body. So `let y := id1 (let s := b + 1; s)` was refused, although Lean sees an ordinary
call there, whose type it knows at once. Now the parser marks them by their name, which no user can write, in the def's `kind` (the fifth word of the header; 0 a def, 1 a loop, 2 such a function).

Old text:
```lean
def isId : Nd → Bool | .loc 0 1 => true | _ => false                                          -- NumSpec
def isAt (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => isId d.body                 -- NumSpec
  … { id := defs.length, npw, nslots := nx, kind := 0, nres := res.width, body := b }         -- ParSpec.pDef, a def that is no loop
```
New text:
```lean
def isAt (p : List DefA) (i : Nat) : Bool := (p[i]?).any fun d => d.kind == 2 && d.nres == 1  -- NumSpec
def kindOf (name : List Nat) : Nat := if name.headD 0 = 64 ∨ name.headD 0 = 38 then 2 else 0  -- ParSpec
  … { id := defs.length, npw, nslots := nx, kind := kindOf name, nres := res.width, body := b }
```
* `nres = 1`: the functions for a type of several words (`@: …`) were never meant by the rule; Lean's answers in the grids say that nano is right to accept those programs.
* **What else changes:** nothing where only nano's own defs are identity functions on one word (`openP_body` in `Nano/Tests/OpenLets.lean`). `kind = 2` is read by this rule alone; the code generator does not read `kind`.
* **Tests against Lean:** `attack.py` has 126 programs for it: the user's function first, last, twice, before and behind a type with a `Buf` field, on `UInt64` and on `Nat`; around a `let`, a `match` and an `if`; with and without a type; and the same without the function,
  where an open `match` must be refused. `front.py` puts such functions in front of every program. Two planted mistakes: `body` (the old rule) and `mark` (`&` has no mark).

## Programs that only the older compiler accepts

**Larger comparison** (programs of `stages`, `structnative`, `enumnative`, for the second line also `crossnative`); each lost program is accepted by both compilers once `none` and `some` have other names, which `accept_cmp.py` now checks itself:

| older compiler | programs | it accepts | this branch accepts | refused only here | other cause than `none`/`some` |
|---|--:|--:|--:|--:|--:|
| `7575fd14` | 48,210 | 17,792 | 18,432 | 223 | 0 |
| `93cbab04` | 48,360 | 18,144 | 18,521 | 223 | 0 |

`Testing/scripts/accept_cmp.py` compares two compilers over all programs of a folder. `7575fd14` against this branch, 6,354 programs of the stages test: five are refused only here, all because a local has the name `none` or `some` (decision 5):
`let none := …`, `let some := …`, `def k (none : UInt64)`, `def k (some : UInt64)`, `fun none b c => none - b`.

## A second wrong accept: `deriving` on a type with fields (2026-12-28)

`structure P …` without an instance, then `inductive E where | a (p : P) | b deriving DecidableEq`: Lean refuses it, `401f5d52` compiled it; the same with `BEq` and `Repr`, and with an enum as the field's type.
Found by `structnative/leanrec.py` on the runner. `DotSpec.go` read the classes and dropped them, and nobody looked at the types of the fields.

**The rule now** (`DotSpec.drops`): a type whose constructors have fields may have no `deriving` at all. Nano knows no `==` on such a type, so a class was of no use to its programs. **Known loss:** valid programs with `deriving Repr`, or `Inhabited`, on such a type are refused. 352 bytes.

**Why the tests missed it.** No grid had `deriving` on a type with fields. The one program in `attack.py` that had it also compared two values, so another rule refused it; and `typerec.py` had such a program with the hand-written expectation "accepted", without asking Lean.

**Expectations written by hand.** `typerec.py` was the only test that expects nano to accept a program without asking Lean; it asks now. `enumeq/clash.py` and the must-refuse list in `stages.txt` also hold expectations by hand, but only that nano refuses, which cannot hide a wrong accept.

**Every word that nano reads and drops**, tested by `derive.py` (3,659 programs, 0 wrong accepts) at every place of a program with a structure, an enum, a type with fields, a def and a loop:

| what | can Lean refuse because of it? | does nano look? |
|---|---|---|
| `deriving` on an enum | only for an unknown class, or a name that it makes (`instBEqC`) | yes: four classes only, `NameC.j4` for the names |
| `deriving` on a type with fields | yes, the types of the fields | yes, since this fix: refused |
| `deriving` on a structure | yes | refused |
| `private`, `@[inline]`, `@[noinline]`, `@[specialize]`, doc comments | only at a wrong place | yes: what follows is checked (`LexSpec.declNext`) |
| other attributes, `protected`, `partial`, `unsafe`, `noncomputable`, `open`, `local`, `variable`, `set_option`, `mutual` | yes | refused |
| comments | no; a module doc only at a wrong place | yes (`cmdNext`) |
| `section`, `namespace`, `end` | yes, if they do not match | yes (`DsSpec.frame`) |
| `:=` defaults of a field, `extends`, `: Type`, `termination_by` | yes | refused |
| `where` after an inductive's name | no | it may be left out, as in Lean |
| a type with nothing that uses it | yes, its own errors | the declaration is checked like every other |
