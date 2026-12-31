# `UInt8` as a type (step 3a of the lists)
**State:** in the compiler, 865,788 bytes (with the check of the output block); it compiles itself. Built: certificates, source link, bridge, `Joint`, `JointLean`, `JointAccept`, `CleanStop`. Not built here: the RISC-V, ARM and x86-64 packages. The gate has not run. **Tested, not proved per program:** the proof tool has no rule for `UInt8` yet, and the step `terms` lists such programs as not compared. The step does not count as finished before the proof tool gives a theorem about the user's own def.

## What `UInt8` means in Lean (checked for all 65,536 pairs, `facts.lean`)
| | as `UInt64` |
|---|---|
| `+ - *` | the same, then `&&& 255` |
| `/ % &&& \|\|\| ^^^`, `<`, `≤`, `==` | the same |
| `a <<< b` | `(a <<< (b &&& 7)) &&& 255`: the amount counts mod 8 |
| `a >>> b` | `a >>> (b &&& 7)` |
| a number | mod 256: `(300 : UInt8)` is 44 |
| `.toUInt64`; `(w).toUInt8` | the value; `w &&& 255` |

## How it works
* **The parser learns the type.** A byte is one more kind of word: `Sh.b8`. `Sh.big` is a plain number from 256 on. `+ - * <<<` on two bytes write `&&& 255` at once (`ParSpec.byteOp`); a mix of `UInt8` and `UInt64` is refused.
  The layout of values and `Spec/` do not change.
* **Conversions** are three words that no text can write: 129 (`w`, known to be a byte), 130 (`w.toUInt8`), 131 (`b.toUInt64`). The parser makes a tuple of one from them (`ParSpec.mark`), three deep: it costs no machine code and hides the type outside, as Lean does.
* **List elements:** a pass in front of the list rules (`BldSpec.elms`) writes a general element `E` as `(E.toUInt64).toUInt8`, a form that the list rules already read. So their proofs stay as they were.
* `BldSpec.dot8`, right before the types stage, turns `y.toUInt8` and `y.toUInt64` into the words. nano's own words (`rd.toUInt8`) stay whole and are refused.
* **In the Lean term a byte is the `UInt64` that holds it** (`ExprSpec.wSh`, `DefI.words`, the node `Na.con`). The bridge gives the shape of a byte the type and the stored equations of a word.

## What the main theorem says about a program with `UInt8`
`nano_theorem` says: the machine code computes what the program means **as nano's rules read it**. In that reading a `UInt8` is a `UInt64` below 256, and each operation cuts its result back to 8 bits.
So the theorem does not say that this is the `UInt8` that the user wrote. For that we have:
* the rules, short enough to read: `ParSpec.byteOp`, `binTy`, `mark`; `BldSpec.elms`, `dot8`;
* tests against Lean itself (table below), and `facts.lean`: each operation on all pairs of bytes;
* the proof tool (`Testing/trialexport`), once it has its rule for `UInt8`: then one theorem in Lean for each program, about the user's own text. **It does not have it yet, so this step is not finished.**

It is the same gap as for `::` and `++`: there, too, the rules and not the theorem say what the user's text means.

## Refused, valid in Lean
* a number from 256 on as a byte (`b + 300`, `def k : UInt8 := 300`); `3 <<< b`; `(3).toUInt8`; a shift behind a number in a `++`;
* `let y := 3; y + b`: a `let` with a number alone is a `Nat` for good, for `UInt64` too;
* a byte in an `Option`;
* `b.toNat`, `min`, `max`, `~~~`: left out.

## Types that Lean finds late
This is where wrong accepts came from before. `(3 + (c >>> 1)).toUInt8` is refused by Lean, since nothing says from outside what the 3 is. The number rule (`NumSpec`) never passes a type from outside into an operand,
so writing `( E ) &&& 255` for `(E).toUInt8` and `(E).toUInt64` makes it look at E as Lean does. A list element is written as `(E).toUInt64` too, because Lean reads the parts of a `++` without a type.
`(5 - 7).toUInt8` is 0 in Lean (a `Nat`): both versions refuse a conversion of numbers alone.

## Tests
| | |
|---|---|
| `fuzz.py`, `../building/rules.py` | rules against Lean |
| `machine.py` | machine code against Lean, and code against rules: **the proofs allow the compiler to refuse what its rules take.** It found one such case: the types stage refused `( 131 y )` behind a parenthesis, and with it nearly every program with a byte |
| `small.py`, `facts.lean` | all small programs; what the operators mean, all pairs of bytes |
| `plant.py` | 10 planted mistakes, all found by `fuzz.py`. One of them (an element that is a `UInt64` taken without `.toUInt8`) was not found at first: `fuzz.py` had no such program |

## Another way, not taken
A stage of its own in front of the parser that knows the type of every name and writes `UInt64`: about 45 KB of compiler instead of 4, and `a * b / c` would need parentheses. Its rules and tests: `Testing/nano/lists/uint8/A.patch` in commit 1a17e76d2.

## A byte as a field
* In the compiler; the front stages are proved again. Full build and gate: see the commit messages, not run when this was written.
* The types stage has one more type code (5; structures count from 6 on; in the compiler's table the row 60). A value of a byte field is written as `( @8 ( e ) )`, like the value of a `Nat` field, so that a plain number in it is a byte at once.
* For structures, `{ p with .. }`, `⟨ .. ⟩`, `P.mk`, and constructors with fields. In memory such a field is a word below 256.
* Not yet: `Option UInt8`.
* Tests against Lean: `fields.py` (rules), `FIELDS=1 machine.py` (machine code). No wrong result.
* **The proof found a mistake that no test had shown:** a byte variable as an argument of a constructor was written without its type.

### State of the byte fields (2026-12-31, resting)
* Done: rules, compiler code, proofs of the front stages, everything generated anew, fixed point (869,028 bytes), and the ARM compiler reproduces itself. The scans of the building stage are one pass (LISTS.md).
* The Main package builds: certificates, source link, bridge, `Joint`, `JointLean`, `JointAccept`, `JointTypes`, `CleanStop`. `Tests/SelfInWitness` belongs to the RISC-V package and was not built. `structnative/Flat.lean` was changed (the name of a `UInt8` field) and not run.
* Not run on this version: `selfhost_gate`, `stages`, `lists`, `readbuilt`, `why`, `own`, `terms`, `regress`, and the x86-64, ARM and RISC-V packages.
* `FIELDS=1 machine.py` ran (1,200 random programs, 0 wrong) before the repair in `t220` (a byte variable as an argument of a constructor): run it again.
* `fields.py` and `FIELDS=1 machine.py` are in no gate step: put them into `lists/run.sh`. No planted mistake for the fields yet. `speed.txt` has no entry for this version.
* A value of a byte field costs one call of `@8`, also where it is no plain number. A mark of the parser would cost nothing: not tried.
* After that: `Option UInt8`; the same for `UInt32`, with the small forms.
