# Enums, `Bool` and `==` on enums: what the owner has to review

Branch `keep_round1_enumall`, compared with `keep_round1_ctrstruct` @ 2e6e23df (structures, their short forms, loop counter at any place). Read `STRUCT_REVIEW.md` first: this builds on it. No file in `Spec/` and no headline statement changes.
What changes is nano's reading of the source (`DsSpec.ds`), which the headline uses. An error there would make nano compile another program than the one Lean reads.
It is tested against Lean, not proved: nano has no formal model of Lean's own elaborator.

## The trusted lines

Lines of code, without comments and blank lines, that were added or changed. In reading order:

| file (`Nano/Lexer/`) | lines | what they decide |
|---|---|---|
| `Lex2Spec.lean` | 16 | the new words: `inductive` `deriving` `true` `false` `Bool`, the four classes, a dot after a space |
| `LaySpec.lean` | 5 | Lean's layout rules for `inductive` and `deriving` |
| `DotSpec.lean` | 36 | the constructor list; what `deriving` gives; `Bool` as an enum put before the text |
| `CtrSpec.lean`, `PropSpec.lean` | 3 | a loop's counter is not named like an enum; the new words pass through |
| `ValSpec.lean` | 75, new | which comparison is a value, and where that value ends |
| `DsSpec.lean` | 38 | the order of the stages; a condition that is a `Bool` |
| `TypSpec.lean` | 93 | the types: an enum's value is its number, in the order of declaration |
| **total** | **266** | |

Not to review, because proved: the nano code does what these rules say (`t10_sound`), and every accepted program has a term (`emitXs_of_compile`). Both use only the three standard axioms.

## The two rules against wrong accepts

1. **A comparison with `<` `≤` `=` `≠` `∧` `∨` `¬` is a value only where a `Bool` is expected** (`PRP` in `TypSpec.opnd`). Elsewhere Lean gives the name the type `Prop`: after `let c := a < b`, `match c with | true => …` is an error in Lean.
2. **What a `match` looks at is a name or a call**, also in parentheses. For anything else Lean may postpone the match, and then refuse a later line that nano would accept.

## Where Lean and nano could differ

* **Where a value ends** (`ValSpec.look`, `go`). The part most likely to be wrong. It is written to refuse when it is not sure.
* **Two enums, or an enum and a number.** After the types stage both are numbers, and nothing shows a mix-up. `TypSpec.done` compares the types by name.
* **`==` without the class.** `isQ` allows it only on an enum with `deriving BEq` or `DecidableEq`. `=` needs `DecidableEq`; with only `BEq` in the program, `=` is refused everywhere.
* **Names that Lean makes.** Constructors: `badFld`. Instances such as `instBEqC`: the compiler refuses every declared name `inst` + capital letter; the rules do not say so.

## A condition on the caller

The number of an enum or `Bool` that comes from outside the program must be a valid one: 0 to n - 1 for n constructors, 0 or 1 for `Bool`. The last arm of a `match` is not tested, so an invalid number would take it.
It does not arise through `m : List UInt8 → List UInt8`, the only entry point of the theorem: every enum value is made by the program itself. It matters as soon as another def is called from outside.

## Wrong accepts found and fixed

Both came from structures, and both could not be seen in the values: Lean refused the program, nano compiled it.

* A `Buf`, `List` or pair as the value of a `UInt64` field that is never read. Now every value of a `UInt64` or enum field in a `let` goes through the identity function on `UInt64` (`wrap`), so the parser checks its type. Test: `enumnative/values.py`.
* A field named like a type hides that type for the later fields: `C : UInt64`, then `q : C`. Such a field name is refused (`okVar` in `TypSpec.decls`).

## Open

* Programs with enums or `Bool` are compared with Lean by value on test inputs; `terms.py` does not compare their terms.

## Decision needed

The same as for structures (`OWNER_REVIEW.md` section 4, number 1): may the theorem describe such a program by its version with numbers?
