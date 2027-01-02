# TYPE_REC: which pair is which structure

Branch `keep_round1_typerec`, base `keep_round1_ctrstruct` @ 2e6e23df, 2026-12-28; enums and `Bool`: branch `keep_round1_enumrec`, base `keep_round1_enumall`. The owner's decision behind it: `MUST_FIX_TYPE_ENCODING.md` (branch `keep_round1_ownerreview7`).
**Nothing in nano's own code changes**; no generated file changes.

nano's theorem speaks about a program in which each structure is a nested pair of its fields. The type records say which pair is which structure:

    structure P where x : UInt64  y : UInt64          P | x:UInt64 y:UInt64  | (UInt64 × UInt64)              | undefined
    structure R where p : P  z : UInt64               R | p:P z:UInt64       | ((UInt64 × UInt64) × UInt64)   | undefined

| file | content |
|---|---|
| `Nano/Expr/TypeRec.lean` (about 250 lines) | what a record is, `typeRecs : text → Option (List Rec)`, and what the records say (`Describes`). It reads the fields with the types stage's own `TypSpec.decls` |
| `Nano/Expr/TypeRecP.lean` (1,240) | the proofs, standard axioms only |
| `Main/JointTypes.lean` | proposal: `nano_theorem_types`, the headline from the compiler's answer with the records beside it |

## Proved

* **`typeRecs_ok`**: every program that `emitXs` accepts (so every one nano compiles, `emitXs_of_compile`) has its records `rs`, and `Describes rs src`:
  1. one record per `structure` and `inductive`, in the same order (`declared` finds the names on its own, token by token);
  2. the program after the types stage is the one before it, with each declaration taken out, whose words are exactly the record's name, fields and field types, and in every def's
     header the record's type in place of the type's name (`Lowered`, `Header`);
  3. nano's parser reads those words as the nested pair in the record (`Reads`);
  4. the encoding is `undefined`.
* **`main_bytes`**: `m` has the type `List UInt8 → List UInt8` in every accepted program. So a value of a user's type is never a program's input or output, and nothing needs an encoding.

## Not proved

* **From the text to the types stage.** 1 and 2 speak about the words the types stage reads. That lexer and earlier stages leave declarations alone is tested in two ways:
  `leanrec.py` compares names, fields, their order and types with real Lean's environment (sampled over all scripts of `Testing/nano/structnative`; `leanrec.py 0`: all of them), and
  `chk.nano` compares the records with the text for every accepted program. A proof over the earlier stages is open.
* **Bodies.** `Lowered` says nothing about how a def's body changes, only its header.
* **`Main/JointTypes.lean` was not built here** (no con-leche in this container). Its last step was checked against a stub with the same statement. It is a root of `JointRV` in `lakefile.toml`.
* That the pair keeps the program's meaning is tested, not proved, as before (`STRUCT_NATIVE.md`).

## Encoding

`Encoding.undefined` is a value in Lean, not a byte; nothing writes it. A later feature that needs an encoding (a structure as output, in shared memory) must refuse the program until the
owner has decided, or add a constructor to `Encoding`. `typerec.py` has 25 programs whose `m` takes or gives a structure, an enum or a `Bool`: all refused.

## Enums and `Bool`

    inductive C where | red | green deriving DecidableEq     C    | red green deriving DecidableEq | UInt64 | undefined
    a program that uses `Bool`                               Bool | false true                     | UInt64 | undefined

* An enum's record (`Decl.enum`) has its constructors in the order of the text and which `==` it has. Constructor `i` is the number `i`: that is `TypSpec.ctrW`, not a statement of `Describes`.
  `Repr` and `Inhabited` after `deriving` are gone before the types stage, so the record does not have them.
* `Bool` is not declared in the text. A program that uses it (or a comparison as a value) gets the enum `%` in front (`DotSpec.BOOL`), and `Decl.bool` is its record, always the first one.
* `typeRecs_ok`, `Describes` and `main_bytes` are the same statements; `declared` counts `inductive` too.
* Tests: `enumrec.py` (every program in the case files of enums, `Bool`, `==`, against the text) and `leanrec.py` (names, constructors, their order and `==` against Lean's environment).

## Types whose constructors have fields, and `Option` (2026-12-28, `keep_round1_optionbuild`)

    inductive S where | circle (r : UInt64) | rect (w h : UInt64)     S         | circle(r:UInt64) rect(w:UInt64, h:UInt64) | (UInt64 × (UInt64 × (UInt64 × UInt64))) | undefined
    a program that uses `Option`                                      Option S  | none some(val:S)                          | (UInt64 × …)                             | undefined

* `Decl.sum`: the constructors with their fields in the groups of the text, each field with its name and its key `c@k` (field `k` of constructor `c`), and which `==` is derived.
  A value is the constructor's number and the fields of **all** constructors; those of the others are 0. That is `TypSpec.mkM` and `conA`, not a statement of `Describes`.
* `Decl.option`: a program that uses `Option` has `Option UInt64` as its first record and after every record `T` the record `Option T`. No text declares them, so `declared` counts the others only.
* `Describes.program` now also says where the declaration of `Option UInt64` stands (`pre`) and that the only new defs are identities on the types (`Idents`: `def @:T (a : T) : T := a`,
  written for `let x : T := match …`). `Header`: `Option T` in a header is replaced by the words of its record, and no `Option` stays.
* `typeRecs_ok`, `with_types` and `main_bytes` have the same wording. The encoding stays `undefined` for all of them; `typerec.py` has 11 more programs whose `m` takes or gives such a value: all refused.
* Tests: `chk.records` reads the records off the text (sums, groups, `Option`), `leanrec.py` compares them with Lean's environment: 602 types of 647 programs, no difference.
