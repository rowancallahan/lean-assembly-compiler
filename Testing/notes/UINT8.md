# `UInt8` as a type (step 3a of the lists): plan and prototype
**State:** the rules run as a prototype against Lean. No compiler code, no proof. The files are in `Testing/nano/lists/uint8/`: the stage (`U8Spec.lean.txt`), the changes to earlier stages (`hooks.patch`), the tests.

## What `UInt8` means in Lean (checked for all 65,536 pairs, `facts.lean`)
| | as `UInt64` |
|---|---|
| `+ - *` | the same, then `&&& 255` |
| `/ % &&& \|\|\| ^^^`, `<`, `≤`, `==` | the same |
| `a <<< b` | `(a <<< (b &&& 7)) &&& 255`: the amount counts mod 8 |
| `a >>> b` | `a >>> (b &&& 7)` |
| a number | mod 256: `(300 : UInt8)` is 44 |
| `.toUInt64`; `(w).toUInt8` | the value; `w &&& 255` |

## Two ways to build it
**A, the prototype: one more stage, right in front of the parser.** A byte is a `UInt64` below 256. The stage knows the type of every name, refuses a mix of `UInt8` and `UInt64`, and writes `UInt64`.
It cuts late: the low 8 bits of `+ - * <<< &&& ||| ^^^` depend on the low 8 bits of the operands alone, so one `&&& 255` at the end of an expression is enough.
`/ % >>>` need operands below 256, so `a * b / c` is refused until the user writes `(a * b) / c`.

**B, the parser learns the type.** It already gives every expression a type and refuses mixes of `UInt64`, `Nat` and `Buf`. A byte would be one more kind of word, and `+ - * <<<` on bytes would write the cut.

| | A | B |
|---|---|---|
| compiler code (estimate) | **about 50 KB**, twice the 25 KB asked for | about 5 to 10 KB, a guess: not prototyped |
| proof | new files, nothing old changes but the hooks in 4 stages | the parser's rules and their proof change (about 60 files) |
| type encoding | untouched | a new kind; whether it may be a field is the owner's decision |

The estimate for A: the list stage and the building stage cost 9.5 and 8.3 bytes for each token of their rules; the byte stage has 5,008 tokens and the hooks 954. A would bring the compiler to about 902,000 bytes, above the mark of 900,000 at which the owner is told.
What can shrink A: a third of it finds the type of an expression, which the parser and the types stage each do again.

## Types that Lean finds late
This is where wrong accepts came from before. `(3 + (c >>> 1)).toUInt8` is refused by Lean, since nothing says from outside what the 3 is. The number rule (`NumSpec`) never passes a type from outside into an operand,
so writing `( E ) &&& 255` for `(E).toUInt8` and `(E).toUInt64` makes it look at E as Lean does. A list element is written as `(E).toUInt64` too, because Lean reads the parts of a `++` without a type.

## Results
| | |
|---|---|
| the 60 ordinary programs (`building/people.py`) | 22, before 16 |
| 3,141 older programs, one by one, old rules against new | 1,101 accepted before: the same values; 2 more are accepted, both as in Lean |
| complete set `one`: one operator, 4 operands, 23 places | 3,848 programs, 1,346 accepted, **0 wrong** |
| complete set `two`: two operators of 6, 4 operands, 5 places | 11,520 programs, 2,109 accepted, **0 wrong** |
| complete set `conv`: conversions, ascriptions, `if`, `let`, 9 places | 4,950 programs, 1,336 accepted, **0 wrong** |

Not tested: spoiled programs, planted mistakes, structures and `Option` next to bytes, machine code (there is none).

Refused, valid in Lean: `a * b / c`, `a <<< b >>> c`, `a / b <<< c` without parentheses; `3 <<< b`; an expression of numbers alone where its type comes later (`let y := 3; y + b`); a shift behind a number in a `++`; `let` inside parentheses.
Left out: `b.toNat`, `UInt8` in a structure or an enum, `min`, `max`, `~~~`.
