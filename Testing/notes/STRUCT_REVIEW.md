# Structures: what the owner has to review

Branch `keep_round1_typerec` (structures with `p.1`, `(f a).x`, `match p with | ⟨a, b⟩`, and the type records), compared with `keep_round1_batch_next7` @ 8c5ecf9b. **No file in `Spec/` and no headline statement changes.**
What changes is the meaning of "nano's reading of the source" (`DsSpec.ds`), which the headline uses. An error there would make nano compile
another program than the one Lean reads. It is tested against Lean, not proved: nano has no formal model of Lean's own elaborator.

## What to read

Lines of code without comments and blank lines, counted on `keep_round1_typerec` against batch_next7 (8c5ecf9b); "changed" counts the added ones. The first column is the order I would read in.
**silent**: nano would accept the program and nothing afterwards would notice. **loud**: the parser, the ownership check or the code's own proof would refuse the program, or the build would fail.

| | file, definitions | lines | what they decide | what goes wrong if they are wrong |
|--:|---|--:|---|---|
| 1 | `TypSpec`: `mkS`, `splits`, `tyW`, `valW`, `splitW` | 27 | a structure is the nested pair of its fields; `p` is split into `p.x`, `p.y` | fields exchanged: **silent wrong value** |
| 2 | `TypSpec`: `K`, `St`, `push`, `back`, `after`, `done`, `close` | 42 | the type check: an operand has the type its place expects | a structure taken for another one with the same fields: silent, Lean refuses the program |
| 3 | `TypSpec`: `wrap`, `opn`, `shut`, `keep`, `tail`, `fldEq` | 14 | a field's value in a `let` goes through a def on the field's type (`UInt64`; `Buf`, `List UInt8`: next section); `with` keeps the other fields | a number computed as `Nat` instead of `UInt64`: **silent wrong value**; a `Buf` in a `UInt64` field: silent, Lean refuses. **Wrong three times so far** (`7 + (a <<< 3)`, a `match`, a `Buf`); a test found one, reading the rules the other two |
| 4 | `TypSpec`: `opnd` | 54 | one case for each form that can start an operand | silent, mostly an invalid program accepted |
| 5 | `TypSpec`: `oper`, `expr` | 45 | what may follow an operand; the end of a body | the same |
| 6 | `TypSpec`: `codeOf`, `okVar`, `fld`, `proj`, `path`, `local?` | 16 | what a name means: a variable, a field, a structure | a name read as something else than in Lean. **Wrong three times so far**: a loop's counter, a pattern's `true`, a field that hides a type |
| 7 | `TypSpec`: `decls`, `badFld` | 19 | which declarations are allowed | silent, an invalid declaration accepted |
| 8 | `TypSpec`: `ty`, `names`, `binders`, `arrows`, `pats`, `pre`, `clause`, `body` | 56 | headers of defs and the clauses of loops | mostly loud: the parser reads the result again |
| 9 | `TypSpec`: `isLp`, `top`, `noTy`, `occurs`, `tyDs` | 43 | the order of declarations; a text without structures stays as it is | mostly loud |
| 10 | `TypSpec`: names of words, templates (`pieces`, `sub`, `dot`, `rest`) | 11 | notation for the rest of the file | loud |
| 11 | `DotSpec`: all | 48 | `p . x` is one name; `p.1`; `⟨a, b⟩` as a pattern | wrong field read: **silent wrong value** |
| 12 | `PrjSpec`: all | 54 | `(f a).x` calls a def that nano adds. The type of `f a` is guessed here and checked by row 2 | loud: a wrong guess is refused |
| 13 | `CtrSpec`: `tyG`, `tyR`, `isStr` and their uses | 17 changed | structures in loops written with `match n with` | silent, an invalid program accepted (`isStr` is there because that happened) |
| 14 | `LaySpec`: `popFld`, `comma`, `topFld`, `withTok`, `fldTok`, `nameTok`, `openW`, `closeW`, `afterDot` | 47 changed | where fields may stand on the page | silent, a text accepted that Lean reads differently or refuses |
| 15 | `Lex2Spec`, `PropSpec`: tokens | 9 changed | `{ } ⟨ ⟩ structure where` | loud |
| 16 | `DsSpec`: `dsN`, `ds` | 16 changed | the order of the stages | loud: the proofs of the stages would not fit |
| 17 | `FunSpec` | 6 changed | the new tokens are not `fun` arrows | loud |
| | **total, for the program's meaning** | **524** | | |
| 18 | `Nano/Expr/TypeRec`: `Encoding`, `FieldTy`, `Decl`, `Rec`, `Rec.src`, `declared`, `Header`, `Lowered`, `Reads`, `Describes` | about 45 | what the type records say about a program | the theorem about the records would say less than it seems to. **The program and its compiled code do not change** |
| 19 | `Main/JointTypes`: `nano_theorem_types` | 19 | the proposal: records beside the headline | the same |

* Rows 8, 9 and 16 also contain the loop counter at any place (`pre`, `isLp`, part of `clause` and of `DsSpec`), which has its own section in `OWNER_REVIEW.md`.
* Row 18: the functions that compute the records (`recOf`, `recs`, `pairs`, `typeRecs`) need no reading. `typeRecs_ok` ties what they return to the program's own words.
* Which rows are silent is my judgement from reading the stages after them, not a proof.

Not to review, because proved: `Typ.lean` (the code) does what these rules say (`t10_sound`), and every accepted program has a term
(`emitXs_of_compile`). Both use only the three standard axioms.

## Fields of type `Buf` and `List UInt8` (branch `keep_round1_structbuf`)

On top of the table: 33 changed lines in `TypSpec`, 1 in `LaySpec`, 9 in `TypeRec`, compared with the version with enums.

| file, definitions | what they decide | what goes wrong if they are wrong |
|---|---|---|
| `TypSpec`: `norm`, `row`, `tyW`, `codeOf` | codes 1 `UInt64`, 2 `Buf`, 3 `List UInt8`, from 4 structures and enums; the first three agree with each other here | a `Buf` for a `UInt64`: loud in a call or result (the parser), and in a `let` by the next row |
| `TypSpec`: `wrap`, `opn`, `BDEF`, `LDEF` | a field's value in a `let` goes through a def with the field's type | silent: a value of another type accepted, Lean refuses the program |
| `TypSpec`: `fldTy`, and in `top` the refusal of a single `List UInt8` field | which field types exist | silent: `m` could return a structure (found in the first version of these rules and closed, 2026-12-28) |
| `LaySpec.word`: `UInt8` | in `o : List UInt8` the `UInt8` is no new field | loud |

A wrong VALUE through a write in place is not a matter of these rules: the ownership check sees every field as a variable, and `compiler_correctG` covers it.

## Where Lean and nano could differ

* **Plain numbers.** A field gives a number its type, a pair does not. `wrap` puts the type back. A first version of it (2026-12-27) accepted
  programs that Lean refuses: with a `match` as a field's value, `if p.x < p.y` had an open type in Lean. The grid test found it; a `let` or `match`
  there is refused now.
* **Type names.** Typing is nominal in `done`. Nothing in the pairs shows a mix-up later, so an error here would be silent.
* **Field order.** nano wants the fields in the order of the declaration.

## Decision needed

`OWNER_REVIEW.md` section 4, number 1: may the theorem describe a structure program by its version with pairs?

## Type records (`TYPE_REC.md`)

Which pair is which structure is computed (`TypeRec.typeRecs`) and proved from the types stage's input words on; that the lexer and the earlier stages leave declarations alone is tested against
Lean's own view of them, not proved.
