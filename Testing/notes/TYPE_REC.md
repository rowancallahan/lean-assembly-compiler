# TYPE_REC: which pair is which structure

Branch `keep_round1_typerec`, base `keep_round1_ctrstruct` @ 2e6e23df, 2026-12-28. The owner's decision behind it: `MUST_FIX_TYPE_ENCODING.md` (branch `keep_round1_ownerreview7`).
**Nothing in nano's own code changes**; no generated file changes.

nano's theorem speaks about a program in which each structure is a nested pair of its fields. The type records say which pair is which structure:

    structure P where x : UInt64  y : UInt64          P | x:UInt64 y:UInt64  | (UInt64 × UInt64)              | undefined
    structure R where p : P  z : UInt64               R | p:P z:UInt64       | ((UInt64 × UInt64) × UInt64)   | undefined

| file | content |
|---|---|
| `Nano/Expr/TypeRec.lean` (123 lines) | what a record is, `typeRecs : text → Option (List Rec)`, and what the records say (`Describes`). It reads the fields with the types stage's own `TypSpec.decls` |
| `Nano/Expr/TypeRecP.lean` (770) | the proofs, standard axioms only |
| `Main/JointTypes.lean` | proposal: `nano_theorem_types`, the headline from the compiler's answer with the records beside it |

## Proved

* **`typeRecs_ok`**: every program that `emitXs` accepts (so every one nano compiles, `emitXs_of_compile`) has its records `rs`, and `Describes rs src`:
  1. one record per `structure`, in the same order (`declared` finds the names on its own, token by token);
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
owner has decided, or add a constructor to `Encoding`. `typerec.py` has 14 programs whose `m` takes or gives a structure: all refused.

## Enums (FE-UNARY)

Add a constructor `enum (ctors : List (List UInt64))` to `Decl`, its line in `Rec.src`, and its case in `recs`, `recOf` (stands for `.uw`, words `[3]`) and `decls_src`/`top_recs`. `Header`, `Lowered`,
`Reads` and the text-level theorems need no new idea: an enum's name is replaced by its words like a structure's. `declared` must also count `inductive`.
