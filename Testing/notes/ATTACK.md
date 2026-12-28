# Attack on structures, enums, `Bool` and `==` (2026-12-28)

**State:** enums and `Bool`: first pass finished, nothing found (below). Structures alone: `run_struct.sh` on 1f62dd88 is run by CONSOL-A; its result is not in this file.

By someone who wrote none of the rules: read each rule, ask which check of Lean it stands for, write programs where they could differ. Every program alone, at the root namespace, against
real Lean 4.35.0-rc3, values on 5 inputs. **Wrong** = nano accepts and Lean refuses, or another value. Only the RISC-V code is run.

    Testing/nano/attack/run_struct.sh WORKDIR B2.bin              # structures, short forms, names, green's features: about 60,000 programs
    Testing/nano/attack/attack.py DIR IDEAS.py [IDEA ..]          # one file; NANORUN, BINS, NOENUM, SAMPLE, ALL: see its header

## Found

| | example | fixed |
|---|---|---|
| a field hides a type | `structure B where A : UInt64  q : A` | struct2 23c8399c, ctrstruct 2e6e23df, enumall b3ffaba4 |
| a value of any type in a `UInt64` field, inside a `let` | a `Buf` or a tuple in the field | struct2 899df99c, ctrstruct 9d25d883 |
| eleven names Lean checks (on green too) | `def main`, `let rec := ..`, a parameter `given` | keep_round1_mainname, in 1f62dd88 |

## Enums, `Bool`, `==` on keep_round1_enumall2 @ 1ad8177b (B2 c8facbc8): 36,090 programs, 0 findings

Valid in Lean 20,100, accepted by nano 12,805, each with Lean's values. Every program has an enum or `Bool`, except those of scans13.

| file | ideas | programs | Lean ok | nano ok |
|---|---|--:|--:|--:|
| scans13 | the two scans that skip stages: one new thing after up to 120 ordinary defs, comparisons in 21 places, up to 100 parentheses | 3,354 | 2,394 | 1,278 |
| new9 | fields by number and of calls, patterns, counter places, `_`, with enum and `Bool` fields | 6,850 | 1,673 | 1,079 |
| mix6 | in pipes, operators, scrutinees, conditions, nested values | 5,325 | 2,640 | 1,687 |
| kinds4 | a value of every type in every place; late types in 11 contexts | 4,972 | 2,599 | 1,266 |
| names1 | names of constructors, types, instances; deriving; order | 722 | 570 | 496 |
| binders2, ns10, green5 | what a binder hides; headers; namespaces; nano's own words | 664 | 412 | 61 |
| layout1 | every gap between tokens | 5,940 | 2,987 | 2,867 |
| elab3 | types Lean finds late; numbers on the left; `Bool` expressions | 8,011 | 6,590 | 3,840 |
| checked7 | names Lean checks, as enum and constructor | 252 | 235 | 231 |

* The run prints two `BAD` lines, enums named `_eval` and `_example`. Both are valid Lean: they clash only with the `#eval` and `example` lines this harness adds (checked without them).
* **Groups that test nothing, as nano accepts none:** a structure's pattern in a `let` value (1,020 programs, 174 valid) and the late types inside a `let` value (348, 229 valid). Stricter than Lean, but these places are
  untested. Weak: a field of a call (21 accepted of 1,520), namespaces (22 of 577).

## Structures alone: before the merge, and what is to run on 1f62dd88

| file | ideas | programs | older trees | 1f62dd88 here |
|---|---|--:|---|---|
| struct11 | mix6, new9 and ns10 without enums; two structures of one shape; headers; limits | 21,727 | – | 1 in 40, limits all (703): clean |
| struct12 | `private` and attributes, `(E).x` with 18 kinds of defs, `Buf` and `List UInt8` beside a structure | 8,397 | – | – |
| names1, kinds4 | names; a value of every type in every place | 5,630 | found holes 1 and 2, clean after the fixes | – |
| binders2, layout1, elab3 | binders, gaps, late types | 14,437 | clean (short forms in layout1 are new) | – |
| checked7, dotted8, green5 | names Lean checks, green's features | 10,462 | found hole 3 | – |

**Clean stop** with a structure as loop state (`cleanstop_str.lean`, RISC-V, on 1f62dd88 and enumall2): 2^21 pushes give the right output, one more gives status -2, 1 MB of work memory gives status -1, both with
length 0. Not checked: bytes outside the blocks, least work memory, ARM, x86-64 (`Testing/programs/cleanstop/run_cleanstop.py` does that for its own programs).

## Rules, and the check of Lean they stand for

| rule | Lean | attacked by |
|---|---|---|
| `TypSpec.decls`: field names, types | names of generated constants; a field is a local in later types | names1, checked7, struct11 headers |
| `top`: declared names | "already declared", root names | names1, green5, dotted8 |
| `opnd`, `done`, `want`: equal codes | type mismatch; nominal structures | kinds4, struct11 same shape |
| `wrap`, `after`, "no `let` in a field's value" | a `let` value without a type is elaborated early or postponed | elab3, kinds4, struct11 nested |
| `proj`, `path`, `lastd` | field by number, number of fields | binders2, struct11 numbers, limits |
| `fldEq`, `keep`, `tail` | structure instance: missing, double, unknown fields, order | struct11 same shape |
| `okVar`, `local?` | locals hide constants | binders2, green5 hidden defs |
| `DotSpec.pat`, `dig` | anonymous constructor pattern: count, double names, constructor names | binders2, struct11 destructuring |
| `PrjSpec.guess` | the type of `(E).x` | struct11, struct12 fields of calls: nano accepts about one in twelve |
| `CtrSpec` (counter anywhere) | structural recursion on the `Nat` | struct11 counter places |
| `LaySpec` | columns, `whitespace` checks, end of a command | layout1 |
| `ValSpec`, `DotSpec.derive`, enum parts of `TypSpec` | `Decidable`, `BEq`, coercion of a `Prop` | elab3, new9, mix6, names1 |

## Not covered
* **ARM and x86-64 code** of these programs: only by the gate's own steps.
* **Random whole programs** that combine many features: here a program has one or two ideas. STRUCT-NATIVE's `fuzz.py` makes some, by the author of the rules.
* **Least stack and work memory** of a program with structures against its lowered form. The clean stop: one program by hand.
* **`List UInt8` first in a def's parameters** is the program's input for nano (LIST_PARAM.md): with a structure before it only a few programs.
* **Size limits** of the stages (2^24 words, 255 bytes and more of a name after `.1`): only up to 40 fields, names of 260 characters, 13 levels.
