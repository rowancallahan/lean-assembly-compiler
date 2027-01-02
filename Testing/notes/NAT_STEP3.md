# `Nat` as a type (step 3 of NAT_PLAN.md): the rule and what must be trusted

**State 2026-12-28: parts 3a and 3b are built and proved** (3a: branch `keep_round1_nat2`, merged in 93cbab04; 3b: branch `keep_round1_nat3`, on 93cbab04). 3c and 3d are built and proved as well, on 3b merged with `Option` (test gate 2026-12-29: see "The gate" at the end); see "3c and 3d" at the end.
Rule 3 and the order 3a to 3d are approved by the coordinating session (2026-12-28), with the conditions in rule 3, a to e. The owner released steps 3 and 4 on 2026-12-28.

## What a user can write

`Nat` may be the type of a parameter, a result, a tuple field and a structure's field, and of a `let` (`let k : Nat := e`). `let k := 3` is a `Nat` already today; it may now also be passed on, returned and stored.
`<`, `>`, `<=`, `==`, `=`, `≤` … work on two `Nat`s, and so does `match k with | 0 => … | 5 => … | _ => …`.
The `n` of `| n + 1 => …` may be used as a value (part 3b). **No arithmetic**: `n + 1` as an expression stays refused until step 4.

    def pick (n : Nat) (a b : UInt64) : UInt64 := if n < 10 then a else b
    def f : Nat → Nat → UInt64 → UInt64
      | 0, lim, a => a
      | n + 1, lim, a => if n == lim then a else f n lim (a + 1)

## No program stops because of this step

The owner allows a stop when a value reaches 2^64, but step 3 does not need it: every `Nat` is a number in the text (refused from 2^64 on), a length (`len'`, below 2^64), or the counter of a loop, which only gets smaller.
So **`NoCap` does not change in step 3**. It grows by "no number reached 2^64" in step 4, with the checked operators; the entry in OWNER_REVIEW.md belongs there.

## The rule

1. **The parser keeps `Nat` and `UInt64` apart.** It already has a type `Nat` for expressions (`len' x`). New: it is the type of parameters and results too, and **`let k := 3` gives `k` the type `Nat`
   in the parser**; until now the parser called it a word and the number rule corrected that later. Two sides of a comparison, two branches of an `if` and an argument must have equal types; a plain number fits both.
2. **The number rule (`NumSpec`) no longer knows `Nat`.** What stays is its real subject: when a plain number may still wait for its type. The list of `Nat` variables per def goes away, in the rule, its code,
   the emitter and the proofs. (The first draft had it the other way round, the parser blind and the number rule with all types, as in the prototype NAT1. That needed more trusted text.)
3. **Which `Nat` is the counter.** Today: the one `Nat` in the type. Now there can be several. The counter is the parameter at the place where the clauses have `0` and `k + 1`; both clauses must have it at the same place.
   * a. Exactly one place has `0` in one clause and `k + 1` in the other. Refused: two such places (`| 0, 0` with `| n + 1, m + 1`), a number at any other place, a second `Nat` bound by `_ + 1`.
   * b. In every recursive call the argument at the counter's place is exactly the clause's predecessor, by its slot and not only by its name. Refused: `f lim n a` (swapped), `lim` at the
     counter's place, a number there, and a name that a `let` or a `fun` has bound again.
   * c. `match n with | 0 => … | k + 1 => …` as the def's body: `n` must be the counter's parameter. A match on another `Nat` is only the plain match on a value (numbers and `_`).
   * d. The types stage has one code for every plain type, so **only the parser's types keep a `Nat` out of a `UInt64` field**. Before part 3c a pair with a `Nat` in it is refused, also if it comes from a structure.
   * e. For every program without a second `Nat` the machine code is the same byte for byte, the compiler's own source included.
4. The counter's argument in a call, if the counter is not the first parameter: a number, `len' x`, or (new) a variable. Still no `if` or `let` there. (`cntOk`; a call from another def, not the recursive one.)
5. Refused as before: operators and shifts on `Nat`, `Nat` mixed with `UInt64`.

## Trusted definitions that change

Done in 3a: all rows but the last two.  What 3c and 3d change is in their own section.  3b adds two lines: `ParSpec.pAtom` (a loop's counter as a variable: slot 0, type `Nat`; before: refused) and `ExprSpec.findSlot` (the same binder in the Lean term). `FunSpec`, `CtrSpec`, `DsSpec` and `bridge/…/Prog.lean` needed **no** change: they already took the first clause's `0` or `k + 1` as the counter's place.
Lines added and removed: `ParSpec` 31 / 18, `NumSpec` 44 / 57, `ExprSpec` 17 / 32, `Entry` and `Chk` one each (`emitAll` lost an argument).

| file | definition | change |
|---|---|---|
| `ParSpec` | `Ty.join`, `tyMatch`, `tyOk` | a plain number fits `Nat` as it fits `UInt64` |
| | `tyLet` (new) | the type a `let` gives its variable: a plain number is a `Nat`; `tyShape` stays for tuples |
| | `pExpr` (`if`) | the two sides of a comparison: both `UInt64` or both `Nat` |
| | `cntOk` | rule 4 |
| | `pDef` | no refusal of a plain `Nat` (of a tuple with one: until 3c); the counter's place from the first clause (rule 3) |
| `NumSpec` | `T`, `fit`, `join`, `opT`, `ty`, `tys`, `numOkD`, `numOkP` | **shorter**: `Nat` and the slot lists leave |
| `ExprSpec` | `natE`, `emit`, `emitDef`, `emitAll` | the type of a variable and a call comes from the parser's types; `natList` leaves |
| `FunSpec`, `CtrSpec`, `DsSpec` | `hasNat`, `plusP`, the clause forms | with several `Nat`s: which def is a loop, which clause is the step clause |
| `bridge/…/Gen/Prog.lean` | `genDef`, `loopShape` | parameter types; the counter's variable in the step clause |

Not touched: `Spec/`, `Sem` (`SemCore`: slot 0 already holds `n` in the step clause), the code generator's output for today's programs, the headline statements, `NoCap`, and in 3a and 3b `TypSpec` (a plain type has one code; 3c gives `Nat` its own).

## In parts that merge alone

| part | content |
|---|---|
| 3a | `Nat` parameters and results, comparisons, number patterns; the counter found by its clauses |
| 3b | the `n` of `\| n + 1` as a value |
| 3c | tuple fields, structure fields |
| 3d | `let k : Nat := e` (`AscSpec`, an identity function for `Nat` next to `@`) |

## How the code holds a `Nat` (for whoever changes it)

* `ParSpec`: type `.s .nt`, parameter `.sh .nt`; the counter itself is `.fuel` and always parameter 0 inside nano (`DefI.cj` = its place in the source, `mv` / `fr` move it).
* `Par1` (the parser's code): shape codes 0 a plain number (type still open), 1 `UInt64`, 2 `Buf`, 3 `List UInt8`, 4 `Nat`, from 5 on pairs. A loop's header pushes the types in the order of the source;
  at the first clause the number of names before the first `0` or `k + 1` is the counter's place (`v217` = `ParSpec.cntAt`), and `v206` moves its code to the front. The kind of a def is that place + 1, 0 for a plain def.
  In the step clause the name of the predecessor has code 0 in the list of names. As a value (`v104b`, `v120`) code 0 is read as 4, `Nat`; at the counter's place of the recursive call
  (`v207`) only a name with code 0 is accepted, so a copy (`let q := n`) is refused there. (`v215` checks the counter's argument of a call from another def, `ParSpec.cntOk`.)
* `NumC`: types 0 num, 1 ar, 3 known, 4 known with a plain number in it, 5 refused. Code 2 (`Nat`) is gone.
* `ExprSpec.natE`: is a value a `Nat` in the Lean term? Read from the types of variables and calls. The number rule refuses a `let` or `match` as the value of a `let` with open numbers, so `natE` need not look into one.
* Machine code: a `Nat` is a word, like a `UInt64`. The code generator does not know the difference.

Proofs: `ParInv*` (memory of the parser's code = its state), `ParRun*` (state machine = `ParSpec`), `NumSound`, `ShapeP` + `EmitSome` (every accepted program has a Lean term), `Correct`, `bridge/`.
New invariant: `ParInvState.DefTab.below` (the finished defs' parameter lists end before the current def's), needed because the counter's code is moved.

## Tests, against Lean

* `Testing/nano/nat3/rows3a.py`: 92 hand-made rows, each with the stage that must refuse it. Conditions a to d, numbers whose type comes late, a `Nat` into a `UInt64` field in every way to build a structure, inside and outside a `let`.
* `Testing/nano/nat3/fuzz3a.py CHECK DIR SEED N`: random programs with several `Nat` parameters, loops with the counter at every place, planted type mistakes.
* Both run in `numrule/run.sh` (step `numrule` of `main_checks.sh`), also with two planted mistakes in the parser's types (`mix`, `late`), which both must find.
* Results: no wrong accept and no wrong value in 20,000 random programs (seeds 21 and 77; Lean accepts 16,159, nano 14,841), nor in the 92 rows. The step `terms` has 300 such programs:
  for the 228 accepted ones nano's term is Lean's own in all 2,126 defs (1,609 the same, the others equal by a proof the kernel checks).
* All 30,725 older test texts, old rule against new: no accepted program lost, the lowered text, the IR and the Lean term of the 7,125 accepted ones identical, nano's own source included.

## Measured, 3a against 56ce2e1f

| | before | after |
|---|---|---|
| the compiler itself (`B2.bin`, RISC-V) | 686,788 bytes | 679,816 bytes |
| code of the programs that were accepted before | | the same bytes (6,936 programs) |
| build of `Nano/Parser` and the five term modules, 4 cores | 107 s | 97 s |
| `Nano/Parser`, lines | 28,136 | 27,529 |
| trusted: `ParSpec`, `NumSpec`, `ExprSpec`, lines | | +92 / -107 |

## Known gaps: still refused after 3d, although Lean accepts it

* a `Nat` field in a constructor of a type with several constructors (`| some3 (n : Nat)`), and `Option Nat`;
* a plain number at a `Nat`'s place in a tuple, `tb (3, a)` or `let (p, q) := (3, a)`; a variable or a call there is fine;
* a block (`let …; e` or `match`) as the value of a `Nat` field;
* `let k := match … with | 0 => 3 | _ => 4` without a type (the number rule: the block's type comes late); with `: Nat` it is accepted;
* `let q := (3 : UInt64)` (no typed expressions in nano; write `let q : UInt64 := 3`); an `if` or `let` as the counter's argument of a call when the counter is not the first parameter; every operator on `Nat` (step 4).

## 3b: what was needed

* `ParSpec`, `ExprSpec`: one line each. `NumSpec`, `Sem`, the code generator, the desugaring: nothing.
* The slot of the counter holds `n` during the whole step clause (`Correct.FuelSl`, `FuelAt.head`); before, the correctness proof did not need to know what the counter's binder holds there.
  In a step clause two binders have slot 0, the parameter and its predecessor: a read finds the nearer one.
* `bridge`: the zero clause never reads slot 0 (`NoContZ.no0`, proven from the parser: its names have slots from 1 on). So the parameter itself occurs in neither clause, which the translation to `Nat.rec` needs.
* The code of the programs that were accepted before: the same bytes (4,686 programs; 13 more are accepted). The compiler: 733,368 bytes, 40 fewer.
* Tests: 85 more rows in `rows3a.py` (`pred`); `n` as a value in the random programs of `fuzz3a.py` and of `crossnative` (which runs the compiled code); two more planted mistakes, `pred` (the type of `n` is `UInt64`) and
  `cnt` (any `Nat` may stand at the counter's place), both found by the rows and the random programs. Every row is also run with 7 kinds of unused declarations in front: no verdict may change.
* Three old must-reject texts are accepted now, as they should be (`fun_probe/p212`, `op_probe/p860`, `prop_probe/p266`: `j == 1`, `max n 1 == 1`, `n = 2`).

## 3c and 3d: what was needed

**3d, `let k : Nat := e`** becomes `let k := & (e)`, where `&` is an identity def for `Nat`, `def & (a : Nat) : Nat := a`, next to `@` for `UInt64` (`AscSpec`). No text can write the name `&` (`%` is taken: `Bool`).
If a text has both kinds of `let`, `@` comes first, then `&`. The parser needs no change. The number rule needs none either, since `openN` treats `@` and `&` alike, at any place (since 2026-12-29 by their kind, `ParSpec.kindOf`):
Lean refuses `let r : UInt64 := a; let q : Nat := match r + 1 with | 0 => 3 | _ => 4; if q < 5 then 1 else 2` ("typeclass instance problem is stuck"), and so does nano, with one kind of `let` in the text or both.

**3c, tuples.** `ParSpec` only loses text: the two refusals of a tuple with a `Nat` go (`Sh.hasN`, `Sh.pairN`). `ExprSpec.expP` is new: in `(if c then 3 else k, a)` the Lean term needs the type of the first field, `Nat`.

**3c, structures.** The types stage writes a structure as a nested tuple. It had one code for all plain types, so nothing would stop a `UInt64` in a `Nat` field before the parser. Now `Nat` has its own code, 4 (declared types: `k + 5`, before `k + 4`).
**Every value of a `Nat` field is written as an argument of `&`**: `P.mk e` with a field `n : Nat` becomes `( & ( e ) , … )`. For a `UInt64` field `@` is written only where a number could be read wrongly; for `Nat` it is needed always, because a plain number
in a tuple is a `UInt64`. So the parser checks the type, and a `UInt64` there is refused. A variable that is only passed on (a field of another structure, a `let`) needs no `&`.
`TypeRec.FieldTy` has a new case `nat` (the type declarations that the theorem speaks about), `TypeRec.Helpers` one more identity def.

| file | what a reviewer should compare with Lean |
|---|---|
| `AscSpec` | `IDK`, `IDDEFK` (the words of the def), `ascHead` (which identity for which type), `dsA` (which defs come in front) |
| `ParSpec` | `tyShape`, `tyLet`: a plain number in a tuple is a `UInt64` until the tuple's type says something else |
| `ExprSpec` | `expP` |
| `TypSpec` | `NID`, `wrap`, `opn`, `shut` (where `( & (` opens and closes), `fldTy` (word 35 is code 4), the condition of `if` (`s.c = 4`), `cflds` (refuses a `Nat` in a constructor), `tyDs` (when `IDDEFK` is written) |
| `TypeRec` | `FieldTy.nat`, its words, `fieldSh`, `fieldTy`, `Helpers` |

Tests: `rows3a.py` has 480 rows now (`ann`, `tup`, `str`, `word` and others), each also with 9 kinds of declarations in front; `fuzz3a.py` writes typed `let`s, blocks and tuples; `crossnative/cross.py` has structures with `Nat` fields and runs the compiled code.

| size of `B2.bin` | bytes | change |
|---|---|---|
| 3b, merged with `Option` | 740,276 | |
| with 3d | 740,896 | +620 |
| with the tuples of 3c | 740,656 | -240 |
| with the structures of 3c | 741,656 | +1,000 |
| merged with `Option`'s `deriving` fix (194af0e4) | 742,008 | +352, not from this step |

## Largest risks

* Rule 3 changed how a loop is recognised for **every** loop. For programs without a second `Nat` the result is the same: 6,936 test programs give the same machine code, byte for byte, none a different one.
* The number rule describes Lean as tested, not as proved. A wrong type means a wrong value from step 4 on, not before, because step 3 has no arithmetic.

## With every part

A line in OWNER_REVIEW.md: which trusted definitions changed, how many lines, what a reviewer should look for. After 3a: the measured build time and code size.

## The gate on 3c and 3d (2026-12-29, compiler of 742,008 bytes)

* **One wrong accept, not found by these tests but by the coordinator's fuzzer:** in an arm that never runs (`let q : Option B := none; match q with | some r => r.b ..`) a field of type `Nat`, `Buf` or `List UInt8` passes as a `UInt64`. The zeros that nano writes for a payload that is not there are all typed as `UInt64` (`TypSpec.zeroW`). It is older than `Nat` fields (`Buf` fields have it, too), and sums of the user have it like `Option`. No wrong value is known. Test: gate step `deadarm`; it fails until the repair on `keep_round1_optionbuild` is in.
* Compared with the compiler before (5eb40a7c): 204,617 programs, 98,789 accepted before, 104,253 now, none lost.
* Unrelated declarations in front (`front.py`) change no verdict: all 2,979 programs of `crossnative` and every 12th of `numrule` (11,995 of 143,929), 8 declarations each. A sample, not all.
* The test scripts had mistakes, too: planted mistakes that tested nothing or something else (`anytype` and `onerow` in `optionnative`: the type code of `Option UInt64` moved from 4 to 5 with 766b5c8a; `late` and `ann` in `numrule`), a sample without an accepted program (`design`), a probe marked `-` that is right since 3b (`fun_probe`), too few programs in `terms`.
* A planted mistake must make nano accept something wrong. The first `ann` only refused right programs; the random programs cannot report that.
