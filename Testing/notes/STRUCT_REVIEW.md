# Structures: what the owner has to review

Branch `keep_round1_struct2` (stage 1 on the second batch, and `p.1`, `(f a).x`, `match p with | ⟨a, b⟩`), compared with `keep_round1_batch_next5` @ 10bdb90f. **No file in `Spec/` and no headline statement changes.**
What changes is the meaning of "nano's reading of the source" (`DsSpec.ds`), which the headline uses. An error there would make nano compile
another program than the one Lean reads. It is tested against Lean, not proved: nano has no formal model of Lean's own elaborator.

## The trusted lines

Lines of code, without comments and blank lines; "changed" counts the added ones.

| file (`Nano/Lexer/`) | lines | what they decide |
|---|---|---|
| `TypSpec.lean` | 331, new | which structure programs are accepted, and how fields become nested pairs |
| `DotSpec.lean` | 48, new | `p . x` becomes one name; brackets `{ }`, `⟨ ⟩`; `p.1`; the pattern `⟨a, b⟩` |
| `PrjSpec.lean` | 54, new | `( f a ) . x` becomes the call of a projection |
| `LaySpec.lean` | 47 changed | Lean's layout rules for `structure … where` and its fields |
| `DsSpec.lean` | 10 changed | the order of the stages |
| `Lex2Spec.lean` | 8 changed | the tokens `{ } ⟨ ⟩ structure where`; a doc comment before `structure` |
| `FunSpec.lean` | 2 changed | the new tokens are not `fun` arrows |
| `CtrSpec.lean` | 17 changed | a loop's binder and result types may be a structure's name; its counter may not be called like one |
| `PropSpec.lean` | 1 changed | the structures' tokens pass through |
| **total** | **518** | |

Not to review, because proved: `Typ.lean` (the code) does what these rules say (`t10_sound`), and every accepted program has a term
(`emitXs_of_compile`). Both use only the three standard axioms.

## Reading order for `TypSpec.lean`

1. `mkS`, `splits`: a structure is the nested pair of its fields; a variable `p` is split into `p.x`, `p.y` where it is bound.
2. `done`: the type check. A structure's code must be equal to the expected one, so two structures with the same fields stay different.
3. `wrap`, `opn`, `shut`: when a field's value is written as `( @ ( … ) )`. **The part most likely to be wrong**, see below.
4. `opnd`, `oper`: one case per syntax form.
5. `top`, `decls`: declarations; field names that Lean refuses (`badFld`).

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
