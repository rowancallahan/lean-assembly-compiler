# STRUCT_NATIVE: structures in nano's own front end (phase 1, design)

Branch `keep_round1_structnative`, base dcf2e6f8, 2026-12-27, Lean 4.35.0-rc3. The compiler is unchanged. **M** = measured here, **E** = my estimate.

## Recommendation

**Add one new stage, "types", as the last rewriting stage before the parser. It knows the type of every name and splits each structure
variable into its fields. The parser and its proofs stay as they are.**

| user writes | the parser gets |
|---|---|
| `def f (p : P) : P := …` | `def f (p : (UInt64 × UInt64)) : (UInt64 × UInt64) := let (p.x, p.y) := p; …` |
| `p.x + 1` | `p.x + 1`, unchanged: `p.x` is one name, and the parser does not mind a dot in a name |
| `{ p with y := e }`, `⟨a, b⟩`, `P.mk a b` | `(p.x, e)`, `(a, b)`, `(a, b)` |
| `let q := f p; …` | `let q := f (p.x, p.y); let (q.x, q.y) := q; …` |

So the stage writes its output from left to right and needs no getter functions. That makes it much smaller than the earlier prototype's
lowering, and faster: a loop over a 3-field structure takes 74 instructions per step, 355 with getter functions, 39 if the user passes three
separate numbers by hand (M).

I wrote this stage as a test program (`Testing/nano/structnative/`, about 290 lines) and compared it with Lean, using the stricter number rule of
`keep_round1_strictgaps`. **No accepted program was invalid in Lean, and no output differed** (M):

| test | programs | accepted by nano | wrong |
|---|--:|--:|--:|
| the earlier prototype's cases, and 26 named traps | 144 | 44 | 0 |
| those cases with random edits | 1,500 | 288 | 0 |
| random programs with many plain numbers | 1,800 | 609 | 0 |

Of the 609, 576 also ran as RISC-V code from the checked-in compiler and equalled Lean on 6 inputs. The other 33: 19 refused by the ownership stage, 1 ran out
of memory, 13 where Lean's own run did not end (the 4 I opened contain a loop of 2^64−1 steps).

## Where the type information lives

| | (a) a stage with a table of names | (b) named types in the parser | (c) a check after the parser |
|---|---|---|---|
| parser and its proofs (about 19,000 lines, `ParInv*` and `ParRun*`) | unchanged | new rules for `{ } ⟨ ⟩ . with`, new kind of type | must keep names it drops today, so changed too |
| number rule, ownership, code generation, bridge | unchanged | `Sh` occurs in 167 files (M) | mostly unchanged |
| next type feature | new row in the table, new rules in one stage | parser rules again | both |

(c) fails on its own: after parsing, names and types are gone. (b) is cleaner on paper but pays the parser's proof cost for every feature.
In (a) a type is one number: 0 = "plain, the parser checks it", k = structure k. The stage only compares these numbers.

What the same stage makes cheap later: enums, `Option`, `do` in `Option`/`Id`, and `let x : T :=`. **It does not make narrow integers cheap:** `UInt32` needs a mask
after an operator, and only the parser knows where an operator's operands end. They should stay with the proof tool.

## Trust

* **New trusted text: about 400 lines (E):** the stage 300, layout (braces, field columns) 50, lexer 30, new words 20. The old prototype had 666.
* **What nano says the program means:** the program with pairs, as today's `emitXs` gives it. The headline's text and con-leche do not change. `m` has type
  `List UInt8 → List UInt8`, with no structure in it, so the theorem still speaks about a function of the same type. The reader must believe that
  replacing structures by pairs does not change `m`. Real structure terms would need con-leche to know user types: 6–10 weeks by the older estimate (DECISIONS_TYPES A2).
* **Prove instead of trust?** A theorem "the lowering keeps the meaning" needs a second definition: what a structure program means, with its own typing rules.
  That is about 250 trusted lines (E) to save about 90; the other 200 (which name has which type) stay trusted. Not worth it now.
* **What I would prove:** the code does what the stage's rules say (as for every stage), and a text without structures is unchanged.
* **What I would test per program:** the proof tool has Lean's kernel check its pairs against Lean's own `m`. Compare nano's result with that.

## What must be rejected

Pairs alone would accept all of these. Lean rejects them (M), and so does the prototype. `P` and `Q` both have fields `x y : UInt64`, `W` has one field:

* `def f (p : P) : Q := p`, also as an argument, a loop state, or the two branches of an `if`
* `def f (p : P) : UInt64 × UInt64 := p`, `def f (a : UInt64) : P := (a, a)`, `let (a, b) := p`
* `w + 1` and `if w < 3` for `w : W`
* `let p := ⟨a, a⟩; a` (no type known)

**Plain numbers.** A field gives a number its type; a pair does not. `let p := P.mk 5 7; if p.x - p.y < 3 then 1 else 2` is 2, but with the pair `(5, 7)` Lean computes
with `Nat` and gives 1 (M). So the stage must not lose the field's type: inside a `let` value it writes a number as a call of a small helper, `$u 5`, where
`$u (a : UInt64) : UInt64 := a` (the same for `[]` and `bnew`). The number rule then sees a `UInt64`. No rule of `NumSpec` changes.

## Limits found

1. **Valid programs lost.** Of 54 valid random programs, 36 were accepted; 17 were lost to the number rule and 1 to the stage (M). These programs are full of
   plain numbers on purpose, and part of the loss exists today without structures (`if 2 > 2`).
2. **Buffer fields need a fix in the ownership stage.** Today nano refuses to call `def f (b : Buf) : Buf := b` with a new buffer (M), so `{ r with n := 3 }` with an
   unchanged buffer field fails. The ownership rules seem to allow it and only the code that searches is too weak; I have not confirmed that.
   Using a buffer field after `{ p with b := bpush p.b p.a }` works, which the getter version refused.
3. **Width.** 12 fields compile; 16 do not (M). Splitting copies the rest of the structure once per field. A pattern with many names,
   `let (a, b, c) := e`, would fix it, but is a parser rule.
4. **Not in the first milestone:** `(f a).x` (write `let p := f a` first), fields in another order, a structure inside a tuple, `match p with | ⟨a, b⟩`, `deriving`, default values,
   type parameters. None is hard to add to the stage except the last two.

## Stages (all E)

| | content | spec | code | proof | nano's code |
|---|---|--:|--:|--:|--:|
| **1** | `structure` with `UInt64` and structure fields; `⟨⟩`, `{ := }`, `with`, `P.mk`, `p.x`, `p.1`; as parameter, result, `let` (also `let p : P :=`), loop state | 400 | 900 | 3,500–4,500 | +55 KB |
| 2 | buffer and list fields, any field order, `match p with \| ⟨a, b⟩`, `(f a).x` | 80 | 250 | 1,000 | +15 KB |
| 3 | enums with `match`, all constructors or `_` | 100 | 300 | 1,200 | +30 KB |
| 4 | `Option`, `do` in `Option` / `Id` | 150 | 400 | 1,800 | +35 KB |
| – | narrow integers: not by this route | | | | |

* The proof estimate for 1 uses the last two stages: conditions 190 lines of spec and 1,184 of proof, `fun` 156 and 1,144. Layout and lexer proofs are extra.
* **Code size is the tightest limit.** self_X is at about 776 KB of 1,048 KB. With the 100 KB already queued and stages 1 to 4 it reaches about 1,010 KB (96 %).
  The far-jump work (CODE_LIMIT.md) should be finished before stage 4.
* Build memory: new proofs go into their own files. I expect no file above today's largest (12 GB), but have not tested it.
* My time for stage 1: about 10–15 hours, most of it builds and checks.

## First milestone, in order

1. The stage's rules in Lean, tested as above in `terms` and the fuzzers. Nothing in the compiler yet. I stop here if a wrong accept has no simple fix.
2. Lexer and layout with proofs. 3. The stage's code with its proof. 4. Self-compile on RISC-V, ARM and x86.
5. The test against the proof tool: for each random structure program, both agree with Lean, or refuse.

It can be merged on its own, after `strictgaps` and `fefun`, because it relies on the new number rule.

**I would abandon this design if**
* a wrong accept needs operator precedence or a tree in the stage (then the types belong in the parser, option b);
* the stage's proof passes 6,000 lines or its code 80 KB;
* structure programs written by people, not by the fuzzer, are often lost to the number rule.

## Questions for the owner

1. May a structure program mean its version with pairs (D2, D3 in DECISIONS_TYPES.md)? I recommend yes. Without it this design does not work.
2. May the output list contain the small helper `$u`? The alternative is a "number with a type" in `NumSpec`, which other sessions are changing now. I recommend the helper.
3. Is stage 1 without buffer fields useful enough to merge alone? I recommend yes.

## Phase 2, step 1: the rules in Lean (2026-12-27)

The rules are `Nano/Lexer/TypSpec.lean` (435 lines, trusted once the compiler uses it; nothing uses it yet). They run on token words, after the real rewriting
stages, on green b05e1272. Each structure has three word templates (its type, its value, the `let`s that split it) with a hole for the variable's name, so the
whole lowering is one substitution. Scope: milestone 1, fields `UInt64` or an earlier structure. `p.1` moved to stage 2.

| test (M) | programs | accepted | wrong |
|---|--:|--:|--:|
| named cases and traps | 144 | 40 | 0 |
| random edits of tokens and layout | 2,000 | 338 | 0 |
| random programs, also run as RISC-V code | 700 | 198 | 0 |
| the same with one targeted error: fields swapped, `with` on another field, nested structures or types exchanged | 900 | 72 | 0 |

The 72 are changes that Lean accepts too. Self-test: with the type check removed, 4 of 13 accepted programs are reported; with one field of `with` taken from the
wrong place, 6 of 46. Lexer and layout are still test code here (`Testing/nano/structnative/`).

## Separate task for stage 2: a def that returns its buffer unchanged

`def f (b : Buf) : Buf := b` is accepted alone, but a program that calls `f` with a new buffer (`f bnew`, `f (bpush bnew 1)`, or `let c := bnew; f c`) is
rejected by the checked-in compiler (dcf2e6f8). With `bpush b 1` as the body, or `if a == 0 then b else bpush b a`, it is accepted. The same happens for a pair:
`let (b, n) := r; (b, 3)`.
* Where: I think the ownership stage (`Nano/Ownership/Own.lean`), not confirmed. It seems to mark a parameter as read-only when nothing in the def changes it.
* Why it may be small: `OwnSpec.progOk` asks only that some assignment of kinds exists, and "owned" looks valid here. Then only the search changes, not the rules.
* First step: run the stages one by one on `f bnew` and see which one returns the empty buffer.

## Phase 2, step 2: the code, two wrong accepts, and a size problem (2026-12-27)

**Correction.** The rules of step 1 (a7c18fc2) and the prototype accepted programs that Lean rejects. My tests had not found them; both are fixed now:

| program (`p : P`) | cause | rule now |
|---|---|---|
| `let q : P := ⟨7 + (a <<< 3), 1⟩; …`, also `5 <<< 3` as a field | the number was wrapped in `$u`, which hid Lean's rule for a number left of a shift | only a number that is the whole field is wrapped |
| `let q := { p with x := a }; match 64 + q.y with …`, also `q.y >>> 1`, and `q.y < 5` in a match arm | Lean finds the type of `q` too late; the 64 is then a `Nat` | `{ p with … }` needs a known type: `let q : P := { p with … }`. The same after a `match` or `let` inside such a value |

The first came from following up a review question on numbers in parentheses, the second from a new fuzz mode: one short def, dense in numbers, shifts and `match`. The second rule
also costs valid programs: `let q := { p with x := 1 }` without the type is common Lean, and is now refused.

**Code.** `Nano/Lexer/Typ.lean`, 58 defs, no proof yet. Today's compiler accepts it. It gave the same result as the rules on every program tried (4,500, half of them mutants). A compiler
with the stage in it gives the checked-in `B2.bin` on the compiler's old source.

| test of the present rules and code against Lean (M) | programs | accepted | wrong |
|---|--:|--:|--:|
| dense small programs, three versions of the generator | 4,100 | 1,409 | 0 |
| large random programs / with one targeted error | 1,300 | 206 | 0 |
| random edits | 1,500 | 275 | 0 |

`fldnames.py` compares `badFld` with the names Lean itself defines for a structure.

**Problem: the stage adds 100,848 bytes** (760,436 to 861,284). The estimate was 55 KB, the agreed stop limit is 65 KB. The two loops take 25 KB; the rest is spread over 56 small defs.
A `bget` costs 100 bytes, a test in an `if` 64, opening an 8-part result 1,276. No proof is started until this is settled.

## Phase 2, step 3: the code in a smaller shape (2026-12-27)

Decision of the coordinating session: smaller code first, limit 75 KB, measured against b05e1272. **Now +74,204 bytes** (760,436 to 834,640), down from 100,848.

* All data of the stage is in ONE buffer `u` that is only appended to: names (a linked list), structures, defs, templates, open parts. The last row of `u` is the state.
  A step takes `(t, u, o)` and returns `(u, o)`; before, it returned 8 values and wrote into stacks.
* The plain type has a row like a structure, so most "structure or not" tests are gone.
* A rejected step writes position 0. There were about 40 separate reject branches.
* Cost: `u` grows by 10 words per step, only for texts that use structures. A text without them is returned as it is.

The rules (TypSpec.lean) did not change. Checked for the new code: same result as the rules on 5,000 programs, 825 accepted (`code.py`); the compiler with the stage gives the checked-in
`B2.bin` on the old source; 300 dense programs, 98 accepted, against Lean and on RISC-V: 97 right, 1 wrong accept that is a gap of nano without structures
(FUZZ_FEATURES.md on `keep_round1_fuzzdense`, number 5).

**Proof estimate.** A sample (in commit 1dbb3005, since replaced by the files below) proves one step completely, the end of a `let` value; it pops a part, extends the names, changes the expected type and writes a template.
49 lines for the step, about 180 for the relations and shared lemmas, no `sorry`, checked in 2 s. Because `u` only grows, every relation survives a step by one short lemma each.
From this I estimate 2,000 to 2,700 lines for the stage (guess: about 25 steps at 30 to 50 lines, 600 for the declarations, 300 for the templates, the rest shared). I have not written the
same step for the old shape, so there is no measured comparison.

**For a later version: `let q := V` without a type.** Observed on Lean 4.35.0-rc3 with hand-made programs, not derived from Lean's source.

* Lean knows the type of `q` too late when `V` is `{ p with … }` (also in parentheses), `let …; { p with … }`, a `match` whose arms are structures, or `{ p with x := (let …) }`.
* It knows it in time for `P.mk …`, a call, a variable, `if … then { p with … } else p`, `(let z := a; P.mk z z)`, `(let z := a; p)`.
* A late type fails only in these uses of a field: `match 64 + q.y with`, `q.y >>> 1` (left of a shift), and `q.y < 5` inside a `match` arm.
  Fine: `64 + q.y`, `q.y + 64`, `if q.y < 3`, `if 3 < q.y`, `match q.y with`, a later `let`.
* So a later version could mark `q` as late and refuse only those three uses. With `let q : P := …` every combination tried was accepted.

**Standing test (2026-12-27): `Testing/nano/structnative/prove.py`.** It sends the lowered text of every accepted program to `oracle.py` (`keep_round1_trialexport` @ 0fc6cda0), which has
Lean's kernel prove that the text computes Lean's own `m`. For the rewritten code: 1,260 random programs, 361 accepted, 360 proved, 0 different, 0 wrong accepts, plus the 5 accepted named cases.
One was refused by the tool: it could not show that Lean's `match v1.p.x with | 3 => …` (an `if` with a cast) equals nano's `if`; no difference on 48 inputs.
The lowered text is read by nano's specification here, not by its machine code.

**Order of the proof.** The number rule in NumSpec is being replaced by a simpler, stricter one (`keep_round1_numfix`), which may make `$u` unnecessary where a type is written.
So the parts that do not touch `$u` come first, and `$u` stays in one lemma.

**Wider test of the new code before the proof.** Random, targeted and mutant modes against Lean and RISC-V: 1,500 programs, 215 accepted, 0 wrong.
`prove.py`, all runs together: 3,660 random programs, 1,046 accepted, 1,042 proved, 3 refused by the tool (`match` on a value: the `if` with a cast, as above), 1 timeout, 0 different.

**State of the proof** (no `sorry`, checks in seconds; nothing uses it yet):

| file | content |
|---|---|
| `TypName.lean` | comparing names, dots: `t200`, `t201` |
| `TypRep.lean` | how `u` represents types, structures, defs and the scope; `scope_ok`: what a name means |
| `TypFld.lean` | fields, paths, `okVar`, writing names and templates: `t203`, `t206` to `t208`, `t211`, `t216`, `t244` |
| `TypPart.lean` | the open parts; field values `t214`; `t209`, `t210` |
| `TypDone.lean` | `t212_ok`: a complete operand is what `done` says |
| `TypRead.lean` | words and names of the text; `t213_ok`: `x :=` is `fldEq` |
| `TypOpnd.lean` | `StepOk` (a step does what the rules say, or rejects); rejection for any arguments; what the innermost row says; `t218` |
| `TypNam.lean` | `t220_ok`: a name where an operand must come |
| `TypPar.lean` | `t217_ok`: `(`, `⟨`, `{`, `{ p with` |
| `TypLet.lean` | `t231_ok`, `t232_ok`: types; `t215_ok`: `let` |
| `TypStep.lean` | `t222_ok`: the number in `$u` (the only lemma that knows it); `t224_ok`: every step where an operand must come |
| `TypWf.lean` | an invariant of the rules: no argument list directly in another one, a condition expects a plain type |
| `TypOper.lean` | `t226`, `t228_ok`: every step after an operand |
| `TypLoop.lean` | `t230_ok`: **the loop is `expr`, or it rejects** |
| `TypBody.lean` | `t239_ok`: a body with its parameters |
| `TypDecl.lean` | names, groups of parameters, arrows, patterns: `t234` to `t238` |
| `TypClause.lean` | `t241_ok`: a clause of a fuel loop |
| `TypTmpl.lean` | the templates of a new structure (`t243`, `t247` to `t250`) against `mkS` |
| `TypFlds.lean` | `t246_ok`: the fields of a declaration |
| `TypTab.lean` | a new structure or def in the tables; `t252_ok` |
| `TypTop.lean` | the three kinds of declarations: `strC_ok`, `fuelC_ok`, `defC_ok` |
| `TypSize.lean` | the rules write at most 2^25 words per word read (needed because a size is taken modulo 2^64) |
| `TypAll.lean` | `t253_ok`: the declarations are `top`, or nothing is written |
| `TypStage.lean` | **`t255_ok`: the stage is `tyDs`, or gives nothing** |

**The stage is proved**: `t255_ok : t.length < 2^24 → (∀ w ∈ t, w.toNat < 256) → t255 t = [] ∨ tyDs t = some (t255 t)`, no `sorry`, standard axioms. No theorem of nano uses it yet.
For it `t255` got one more check: the input must leave room for the 0 in front (< 2^24 - 1 words). Size now +74,408 bytes. Tests of the changed code: `code.py` 1,500 programs, 252 accepted, 0 disagreements; `prove.py` 413 programs, 135 accepted, 133 proved, 0 different, 1 refused by the tool, 1 timeout.
A trap in these proofs: the kernel counts a literal fuel (16777216) down if it must compare two calls whose arguments differ only by unfolding. Make the fuel a variable (`defC F`) and take pairs apart before unfolding `let`s.
`StepOk` is one direction only: where the rules accept, the code does the same or rejects; where the rules reject, the code rejects. That is what soundness needs. That the code accepts as much as the rules is only tested (`code.py`), not proved.
The two hypotheses must come from the stages before: the size from their own checks, the bytes from the lexer (name characters and number bytes are bytes, tags are below 89; since step 7 the structures' tags are 100 to 106). They must not reach a top-level theorem.

## Phase 2, step 4: in the compiler (2026-12-27)

nano now reads and compiles structures itself. Base: keep_round1_feunary @ 4ae8e5c8.

* **Order of the stages:** lexer, layout, frame, **names with dots (`DotSpec`)**, operators, `fun`, pipes, conditions, `match`, fuel loops, `_`, def names, **types (`TypSpec`)**.
  `t10` in `Typ.lean` is `t92`, `j10`, `t255`; a stage before the types is one more call there and one more `bind` in `DsSpec.ds`.
* **New trusted text:** `DotSpec.lean`; in the lexer six tokens (`{ } ⟨ ⟩ structure where`) and "a doc comment may come before `structure`"; in the layout rules the column rules for fields.
* **Both hypotheses of `t255_ok` are proved** from the lexer and the stages before (`DsTop.t10_sound`); no theorem above has a new one.
* **Layout is stricter than Lean on purpose:** the fields of a declaration stand right of the column of `structure`, all in one column; in braces, a new line does not replace the `,`.
* **Refused, although Lean accepts:** `(f a).x`, `x.1`, `{}`, a `,` after the last field, a field called like a nano keyword (`len`), a doc comment on a field.

**Size (M): +73,792 bytes** (816,792 to 890,584) for everything here. Keywords are now compared eight bytes at a time, which saved about 14 KB. The largest self-compiled program, self_X (the compiler with the x86
translator), is at 1,846,683 of 2,097,152 bytes: 88 %, and the gate warns at 90 %.

**Found by the tests of this step, all fixed:**
* Each operand allocated a new 16 MB buffer (`t210`); a 37-line program needed more than 2 GB. Now it needs as much as its lowered text.
* `t253` was so large that Lean needed more than 8 minutes for its certificate; it is three defs now.
* `fun` was recognised by a tag above 70, so the new tokens would have been read as `fun`.

The test glue has no lexer of its own any more. `chk.py` checks for each program: rules, code (in Lean) and the compiler itself (`B2.bin`) agree on accept or refuse; if accepted, Lean accepts,
and Lean's `m` on the program, Lean's `m` on the lowered text and the run of nano's RISC-V code agree on 6 inputs.

| test (M) | programs | accepted by nano | wrong |
|---|--:|--:|--:|
| named cases / traps | 118 / 58 | 35 / 13 | 0 |
| random edits of tokens and layout (`mut.py 51 1500`) | 1,500 | 240 | 0 |
| random programs (`fuzz.py 710000 400`) | 400 | 99 | 0 |
| rules, code and compiler, no Lean (`code.py`) | 1,800 | 284 | 0 |
| Lean's kernel proves the lowered text (`prove.py 82000 160`) | 173 | 43, all proved | 0 |

The code never refused a program that the rules accept.

More random modes on the same code: `fuzz.py 730000 400 small` 109 accepted, `fuzz.py 740000 400 mut` 28 accepted, 0 wrong.

**Gap: compiled, but outside the headline theorem.** The theorem assumes `emitXs src = .ok o`. The compiler does not check that, and for some programs `emitXs` refuses: a plain
number in a part of a pair that nobody reads as a `UInt64`. It exists without structures: `let (x, y) := (a, 7); 1`. Structures make it a little more frequent, because a field
written `(7)` gets no `$u`: `let q : P := ⟨a, (7)⟩; q.y`. In 1,200 random programs 236 were accepted and 10 more fell in this gap (`uncovered.py`: these 10 and 6 hand-made ones all give Lean's result).
Fix, if wanted: refuse such a pair in the number rule (numfix), or wrap every field that is only a number expression.

**Checks run** (container without the Sail RISC-V, ARM and Kraken models and without con-leche): the 714 modules of `Nano/` and `Spec/` that need none of them build, no `sorry`; `compiler_correctG`,
`t10_sound`, `SrcFacts.noTy` have the three standard axioms. main_checks steps `generated`, `spec`, `selfhost`, `fuzz_lean`, `fuzz_qemu`, `varshift`, `fuzz_j`, `fuzz_feat`, `kernels`, `cleanstop`, `leanc`,
`terms` pass; `native_x86/test_jx86.sh` passes. `terms` leaves out programs with a `structure` (its two sides have different types); `prove.py` checks those.
**Not run here:** `joint`, `bridge`, `rv`, `arm`, `x86` proofs, `root`, `leanchecker`, `review_axioms`. `Nano/Main/SelfC.lean` was changed (one more argument) but could not be built.
`SrcFacts` takes 620 s and 7.8 GB with other jobs beside it; the new fact `noTy` alone 50 s.

## Phase 2, step 5: on the new base (2026-12-27)

Merged: `keep_round1_wave1` @ 4742ef34 (new number rule, typed `let`, smaller code) and `keep_round1_accept2` @ 531439dc (the coverage theorem).

* **The gap of step 4 is closed, by a theorem.** `emitXs_of_compile` (NUMFIX) is proved again with my two stages in the compiler: every program nano compiles has a Lean term.
  New for it: `DsTop.ds_tokDefs`. Variables may have names with dots (`p.x`); every def the types stage writes has a proper name (`TypSound.DefsOk`): bytes, no dot, no prelude word, no root name.
* **One helper instead of two:** a number that is a whole field is written `(@ 5)` with the `@` of `AscSpec`; `$u` is gone. The types stage puts the def of `@` first only if the typed `let` has not done so.
* **The order of the last stages:** `t92`, typed `let` (`t137`), def names (`j10`), types (`t255`).
* **Size: +58,968 bytes** (576,304 to 635,272). self_X: 1,280,531 of 2,097,152 bytes, 61 %.
* **The tests are stricter:** `Flat.lean` runs the whole `emitXs`, and `chk.py` fails unless the compiler accepts exactly the programs that have a term. `uncovered.py` is gone.

The new number rule refuses more: of 284 structure programs accepted in step 4, it keeps 223 (79 %; the tests are dense in plain numbers on purpose). `let p := P.mk 5 7; …` and
`let p : P := ⟨a, 2 + 3⟩` still work: the last number of an operator chain gets the `@`. Refused, although Lean accepts: `⟨a, (7)⟩`, `⟨a, if a < 3 then 5 else 7⟩`, and
`let k := 5; let p := P.mk k a`. `@` around such a field would win some back; not done.

**Then merged:** `keep_round1_batch_next3` @ a2e0c40e (a candidate, not gated when merged). No conflict; C's code and every generated file stay the same.

* **Standing test:** step `structnative` of `main_checks.sh` (`Testing/nano/structnative/run.sh`, about 5 min). The scripts now exit 1 on every finding and when too few programs are accepted. `prove.py` stays by hand.
* **`accept.py` on 6,176 structure programs and mutants:** the compiler accepts 1,065, `emitXs` accepts 1,065, the same ones.
* **`prove.py`, 313 programs:** 66 accepted, 65 proved. The oracle refuses one (f185): it cannot show that `x <<< 7 = 0` and `0 = x <<< 7` choose the same branch. No wrong accept.
* **Built here:** the 683 modules that need only this repository, no failure.
* **Not built here:** everything that needs the Sail RISC-V, ARM or x86 models or con-leche: joint, bridge, rv, arm, x86, root, leanchecker, `Nano/Main/SelfC.lean`. Build `SelfC` first: I changed the arguments of its `ds_id` without a check.

**Buffer fields, next (reported by CODE-SIZE-2 on 2026-12-27, not checked here):** the ownership search is fixed on `keep_round1_own` @ 4f617e2a (gate still running, not merged; `OWN_PASS.md` there).
Tried only with the first prototype (e95562a7), not with `Typ.lean`, which has no buffer fields: `{ r with n := k }` on a structure with a `Buf` field then compiles, with Lean's output.
A limit that stays: `let v := r` hands over all buffers of `r`, so `r`'s buffers cannot be used afterwards, although Lean accepts that.

## Phase 2, step 6: a field's whole value (2026-12-27)

nano now writes a field's value that starts with a number, a `(` or an `if` as `( @ ( … ) )`, the whole value and not one number in it. New:
`⟨a, (7)⟩`, `⟨a, if a < 3 then 5 else 7⟩`, `P.mk a ((2 + 3) * 4)`. Still refused: `let k := 5; P.mk k a`, as `k` is a Nat for nano.

* **The first version was wrong.** With a `match` on `b + 1` as the value and `if p.x < p.y` later, nano accepted and Lean refuses ("typeclass instance problem is stuck"):
  Lean postpones a block. 700 random programs did not show it, the grid did at once. A `let` or `match` in such a value is refused now, except in a call's argument.
  The same hole is open in wave1 for `let v : UInt64 := match b + 1 with …` (rule 5 in `NUM_RULE.md`); structures do not close it.
* **`grid.py`:** 102 values x 11 ways to build x 9 places x 3 uses = 30,294 programs. In the full run one value came twice: of 30,591 Lean accepts 24,558, nano 16,086; 0 wrong accepts, 0 wrong values.
  Sample of 1,331: accepted before 518, now 699. Largest group still refused: a block that ends in a structure, `let p : P := (let q : P := …; q)`.
* **A gap in my tests, closed:** `Flat.lean` left out the typed-`let` stage, so `let x : UInt64 := …` was not tested together with structures. The grid has it now.
* **Size:** +2,088 bytes, 61,056 in all over wave1 (limit 75,000).
* The plan for stage 2 is in `STRUCT_STAGE2.md`, the list for the owner's review in `STRUCT_REVIEW.md`.

## Phase 2, step 7: on the second batch (2026-12-27)

Branch `keep_round1_struct1b`: b07d376e merged with `keep_round1_batch_next5` (10bdb90f). `B2.bin` is 663,932 bytes; the batch alone is 601,268, so structures cost 62,664.

* **Tags.** The structures' token tags are 100 to 106 (were 82 to 88), because the propositional spellings use 77 to 84.
* **Conditions.** `=`, `≠`, `≤`, `≥`, `∧`, `∨`, `¬` work on fields, also inside a field's value. This needed no change.
* **Counter loops.** `match n with | 0 => … | k + 1 => …` refused every structure parameter and result: the stage only knew the words of the built-in types.
  Now a binder's type and the result may be a name (`CtrSpec.tyG`, `tyR`; code `t154`, `t155`). Whether the name is a structure is checked later, by the types stage.
  Not accepted: `Nat → P → UInt64 := fun n p => match n with …` with a structure. The counter may now stand at any place (next section but one).
* **Buffers.** Handing a buffer on in a function that also has structures works, in loops too. A structure in a tuple (`P × Buf`) is still refused.
* **`wrap` and rule 6 of NUM_RULE.md (`openP`).** `wrap` stays as it is. `openP` looks at `let y : UInt64 := …`; `wrap` is about a field's value, which sits inside a pair,
  where `openP` does not look. Neither covers the other's case.

| test | result |
|---|---|
| `combo.py` (new): 41 hand texts for these combinations | 33 accepted, 6 valid ones refused (marked `-` in the file), 2 that Lean refuses too, 0 wrong |
| `grid.py 31`, with new rows for conditions, loops and uses | 1,505 programs: Lean accepts 1,229, nano 825, 0 wrong |
| `prove.py 7 300` with the newest oracle (4a1d60f6), now also on `combo.py` | 354 programs, 97 accepted, for all 97 Lean's kernel proves: nano's text computes the same `m` |

### A wrong accept in this step, found in review and fixed

    def f (P : Nat) (q : P) : UInt64 := match P with | 0 => q.x | k + 1 => f k q

Lean refuses this: `P` is the local there, not the structure. nano accepted it, because the counter stage drops the name `P` from the text before the types stage can check it.
The same happened with `P` as the result type and with `P.mk` in a body. Now the counter may not be named like any declared structure (`CtrSpec.isStr`, code `t156`), even where Lean would accept it.
**Rule for new stages:** a stage that drops a name from the text must apply this test itself. No other stage drops one.
`names.py` (new) binds 13 names in 27 places, with 8 uses after each: 2,535 programs, Lean accepts 1,982, nano 1,208, 0 wrong. It finds the hole when the fix is taken out.

### On the third batch (`keep_round1_struct1c`, merged with keep_round1_batch_next7 @ 8c5ecf9b)

* That batch gives `>` a word of its own (60) after the condition stage. The types stage runs later, so it now takes 60 like `<` and `==` (`TypSpec.oper`). Without this every
  program with a structure and a `>` would be refused.
* `cmp.py` (new): ten ways to write a comparison, eight operands, ten places. Step 5: 1,260 programs, 700 accepted, 0 wrong. The refusals are the number rule's.
* `names.py`, `grid.py 31` and `combo.py` give the same counts as before the merge, 0 wrong.
* `B2.bin` is 660,488 bytes; the batch alone is 597,760, so structures cost 62,728.

### The counter at any place (`keep_round1_ctrstruct`: struct1c + `keep_round1_ctrany`)

The types stage read a loop only as `Nat → …` with `| 0 , …` and `| n + 1 , …`. Now, in `TypSpec`:

* A def is a loop if `: T →` follows its name, whatever `T` is (`isLp`; before: the words `: Nat →`). `Nat` is one of the parameter types, with the code 1 like the other plain types.
* `pre` reads the names `a , b ,` before the counter's pattern. The counter's place is their number; `clause` pairs the names before and after it with the types without that place.
* The counter's place needs no check here: the stage hands the text on, and `ParSpec` refuses a loop whose counter is not a `Nat` or stands at different places in the two clauses.

Code: `t159` (the names of `pre`), `t241`, `t261`, `t253`. Proofs: `t159_ok`, `t241_ok`, `fuelC_ok`, `isLp_ok`. No hypothesis was added to a theorem.

| test | result |
|---|---|
| `names.py`, with ten places for a counter that is not first | 3,476 programs, Lean accepts 2,637, nano 1,617, 0 wrong; before this change 1,208 |
| each such place against the same loop with the counter first | as many accepted |
| `combo.py`, five new loops | accepted, right values |
| `fuzz.py 5 300`: its loop now has the counter at the first, second or third place | 300 programs, 79 accepted, 0 wrong (values from the machine code) |
| `fuzz.py 1005 200 mut` | 200 damaged programs, 17 accepted, 0 wrong |

`names.py` leaves out four names at one place: a state called `true`, `none`, `some` or `rfl`. Lean and nano accept the source, but in the text without structures the clause is `| none , 0`, which Lean reads as a constructor.
That text is only a tool of the test; the proof is about the source.

# Stage 2 (branch `keep_round1_struct2`, from b07d376e; limit for structures, stage 2 and enums together: 110,000 bytes)

## `p.1`: a field by its number

* `p.1` is the first field, also in paths: `r.1.y`, `r.p.2`. One digit, 1 to 9. As in Lean `p.0`, `p.01`, `p. 1` and `p .1` are errors; so is a number above the last field.
* The layout rules let a digit follow the `.` (`LaySpec.afterDot`), the dots stage makes it a one-digit name (`DotSpec.dig`), the types stage finds the field (`TypSpec.proj`) and writes the field's name.
* Stricter than Lean: `p.10`, and a digit for a field whose name has more than 126 characters (the bound on the length of the output needs a limit).
* **Tests:** 13 hand-made forms agree with Lean. `grid.py` has `s.1`, `s.2 - 3` as values, a use and a place with digits: 1,138 programs, 541 accepted, 0 wrong.
* **Size:** +6,280 bytes (637,360 to 643,640); 67,336 in all.

## `(f a).x`: a field of a result

* A stage of its own, right after the names with dots (`PrjSpec`; code `t164`–`t169`, `t270`–`t273`): `( E ) . x` becomes `( @T@x ( E ) )`, and after `structure T where … x : U` comes
  `def @T@x ( $ : T ) : U := $.x`. No Lean name contains `@`.
* `T` is only guessed, from the def that `E` starts with (its result type, or `T.mk`). A wrong guess is harmless: the types stage checks the call like any other.
* Refused although Lean accepts: `(f a).1`, `(f a).p.y`, `(p).x`, `((f a)).x`.
* **Tests:** `proj.py`, 87 hand texts: 52 accepted, 17 valid ones refused, 0 wrong.
* **Size:** +10,148 bytes. Every field costs a def only in programs that use the form.

## `match p with | ⟨a, b⟩ => …`

* `DotSpec.dig` writes the arm as `| @$ => let a := @$.1; let b := @$.2$; …`. `2$` is field 2 and must be the last one (`TypSpec.lastd`), so a pattern with too few names is refused.
* At most 9 fields, names all different or `_`. The names may not be constructors that Lean knows (`true`, `none`, …; `FunSpec.ctors`): `| ⟨true, z⟩` is an error in Lean and was accepted
  here at first; `names.py` found it. Refused although Lean accepts: nested patterns, numbers in the pattern, two structures at once (`match p, q with`), the pattern in an equation def.
* **Tests:** `pat.py`, 73 hand texts: 34 accepted, 25 valid ones refused, 0 wrong.
* **Size:** +3,760 bytes.

## All three together, on the second batch

`B2.bin` is 683,328 bytes, 82,060 over the batch without structures (601,268); the limit with enums is 110,000.
`grid.py 61` with the new values, places and uses: 2,086 programs, Lean accepts 1,704, nano 1,025, 0 wrong. Many of the refusals are the number rule's (401).

On the third batch (merged with struct1c): `B2.bin` is 680,728 bytes, 82,968 over that batch (597,760).
`names.py 5` 1,112 programs, `cmp.py 5` 1,260, `grid.py 121` 1,052, `pat.py`, `proj.py`, `combo.py`: 0 wrong.

## A wrong accept in every version up to b9dfe8fa: a field's type was not checked inside a `let` (2026-12-28)

    let b := bpush bnew a; let q : P := ⟨b, a⟩; q.y          -- `P.x` is a UInt64, `b` a Buf

nano accepted this and Lean refuses it; the same with `P.mk`, `{ x := … }`, `with`, a list, a pair. The stage has one code for all types without a structure and leaves them to the
parser. At a parameter or a result the parser sees the type. The value of a `let` has none, so a pair with a wrong part passed. No valid program was compiled wrongly.

* **Rule now:** inside a `let` value, every value of a `UInt64` field is written as `( @ ( … ) )`, not only one that starts with a number, `(` or `if`. The parser then checks its type
  against the parameter of `@`. So a value whose type the stage does not know is never taken on trust. `TypSpec.wrap` became shorter: it no longer looks at the value.
* **Cost:** +260 bytes in `B2.bin` (680,988); 17 instructions per such field at run time. Exact codes for `Buf`, lists and the rest would save the call; they come with buffer fields.
* **Refused more:** only a `let` as a field's value without parentheses (`⟨let z := b; z, a⟩`).
* **Why the tests missed it:** all field values in them were `UInt64`. New: `fldty.py` (values of every type in every way to build x place x use) and `typeplace.py`
  (every type a value can have in every place that expects each type; `plain`: without structures).

| test | programs | Lean accepts | nano accepts | wrong |
|---|--:|--:|--:|--:|
| `fldty.py 11` | 4,680 | 976 | 725 | 0 |
| `typeplace.py 3` | 2,467 | 323 | 215 | 0 (41 with the old compiler) |
| `typeplace.py plain` | 2,262 | 394 | 243 | 0 |

`keep_round1_batch_next9` (no structures) accepts the same 243 of the last row: the hole was only in the structures.

## A second one, found by CODE-SIZE-2: a field may hide a type (2026-12-28)

    structure A where v : UInt64
    structure B where A : UInt64  q : A          -- Lean: `A` is the field here, not the structure

A field's name is a local in the types of the fields after it. nano accepted `B`. Now a field may not have the name of a structure declared before (`TypSpec.decls` uses `okVar`, as every other place
that binds a name; code `t246`). Valid programs lost: a field named like an earlier structure that no later field needs. `names.py` has eight new rows for fields; without the fix it reports 5 of
540 programs, with it 0. This is the rule of the section "A wrong accept in this step" again: **every place that binds a name needs `okVar`.** With this one, all places in `TypSpec` have it.

### Everything together (`keep_round1_ctrstruct`, 2026-12-28)

Green 0fdf1c30, the counter at any place, stages 1 and 2 of the structures with both repairs (a `Buf` in a `UInt64` field; a field named like a structure), the type records, the names of
`keep_round1_mainname`, the proof tool. `B2.bin` 686,788 bytes, fixpoints on RISC-V, ARM (native and translated) and x86-64; `stages.txt`: the only new lines are the names refused now.
