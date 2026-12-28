# Attack on structures, enums, `Bool` and `==` (2026-12-28, first pass NOT finished)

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

## What has run

"Structures" = without enums and `Bool`. **Old**: on the trees before 1f62dd88. **Merged**: 1f62dd88 for structures, enumall b3ffaba4 for the rest.

| file | ideas | programs (structures / all) | old | merged |
|---|---|--:|---|---|
| struct11 | pipes, operators, scrutinees, conditions, numbers inside structure values, fields by number, `(f a).x`, `⟨a, b⟩` patterns, two structures of one shape, counter places, `_`, namespaces, headers, tuples, limits | 21,727 / 21,727 | – | 1 in 40; limits all (703) |
| struct12 | `private` and attributes, `(E).x` with 18 kinds of defs, `Buf` and `List UInt8` beside a structure: parameters, order of reads and writes, loop states, results, inside a field's value | 8,397 / 8,397 | – | – |
| names1 | field, constructor, instance names, order | 151 / 873 | found hole 1 | – |
| kinds4 | a value of every type in every place, late types in 11 contexts | 5,479 / 10,451 | found hole 2, clean after the fix | – |
| binders2 | what a pattern or a parameter hides, fields by number, patterns, headers | 1,376 / 1,443 | clean | – |
| layout1 | every gap between tokens, 21 kinds | 9,785 / 15,725 | clean (without the short forms, which are new) | – |
| elab3 | types Lean finds late, numbers left of an operator, `Bool` expressions | 3,276 / 11,287 | clean | – |
| checked7, dotted8, brute_names | names Lean checks | 6,246 / 6,498 | found hole 3 | dotted8: clean but for hole 3 |
| green5 | green's features: root names, hidden defs, scopes, nano's own words | 4,216 / 4,236 | only `main` | – |
| new9 | struct11's ideas with enums and `Bool` | 0 / 6,850 | – | 3,382, clean |
| mix6 | new constructs in the older short forms | 0 / 5,325 | – | – |
| ns10 | types in a namespace of their name | 315 / 6,297 | – | – |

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
* **Least stack and work memory** of a program with structures against its lowered form. The clean stop: one program by hand, still to be run.
* **`List UInt8` first in a def's parameters** is the program's input for nano (LIST_PARAM.md): with a structure before it only a few programs.
* **Size limits** of the stages (2^24 words, 255 bytes and more of a name after `.1`): only up to 40 fields, names of 260 characters, 13 levels.
