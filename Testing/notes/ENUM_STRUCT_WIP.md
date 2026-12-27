# Enums as structures with one field: work in progress, stopped on 2026-12-27

FE-UNARY builds enums and `Bool` on `keep_round1_enumbool`. This branch is only for comparison; do not merge it.

* **Rules** `Nano/Lexer/EnumSpec.lean`: a stage after the names with dots. `inductive C where | red | blu` becomes `structure C where @e : UInt64` and defs `@C@`
  (the number of a value), `@C@red`, `@C@blu`. `match E with | .red => a | _ => b` becomes `let @m := E; match @C@ @m with | 0 => a | _ => b`.
* **Types stage** needs only three edits: `.red` takes the expected type; no `⟨3⟩` and no `c.1` on an enum. A row in `u` is the row of a structure with one field;
  constructors have no rows.
* **Enum of a `match`:** the last declared one whose constructors fit all arms (`guess`). It accepts more than taking it from the first pattern. A wrong guess is refused by the types stage.
* **Code** `t277`–`t301` in `Dsg.lean`: written; the compiler reproduces itself.
* **Proved:** the lexer, the dots stage. **In part:** layout. **Not proved:** the enum stage itself, the types stage, `DsTok`. Certificates are not regenerated.
* **Tests, 0 wrong accepts:** `egrid.py 11` (3,417 programs), `ehand.py` (95 texts), `emut.py 1 100` (400 programs, two enums that share constructor names). `eplant.sh`: `emut.py` finds a planted mistake.
* **Missing:** `==`, `deriving`, constructors with a doc comment. The counter-name hole (a loop counter named like a type) is in this branch too.
