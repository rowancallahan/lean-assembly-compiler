# `UInt8` as a type (step 3a of the lists): plan and prototype
**State:** two versions of the rules run as prototypes against Lean. Nothing of it is in the compiler, nothing is proved. `Testing/nano/lists/uint8/` has both as patches (`A.patch`, `B.patch`) and the tests.

## What `UInt8` means in Lean (checked for all 65,536 pairs, `facts.lean`)
| | as `UInt64` |
|---|---|
| `+ - *` | the same, then `&&& 255` |
| `/ % &&& \|\|\| ^^^`, `<`, `≤`, `==` | the same |
| `a <<< b` | `(a <<< (b &&& 7)) &&& 255`: the amount counts mod 8 |
| `a >>> b` | `a >>> (b &&& 7)` |
| a number | mod 256: `(300 : UInt8)` is 44 |
| `.toUInt64`; `(w).toUInt8` | the value; `w &&& 255` |

## Two versions
**A: one more stage, right in front of the parser.** It knows the type of every name, refuses a mix of `UInt8` and `UInt64`, and writes `UInt64`. It cuts late: one `&&& 255` at the end of an expression.
**B: the parser learns the type.** It already gives every expression a type and refuses mixes. A byte is one more kind of word, and `+ - * <<<` on two bytes write the cut at once.

In both a byte is a number below 256 in one place. Its kind stands only in the parser's own table (B: the shape 16384; also 16385, a number from 256 on, and 16386, an operator on numbers alone). What the parser gives to the next stage, the layout of values and `Spec/` do not change.
Both need the same small changes in earlier stages: any byte expression as an element, `.toUInt8`, `.toUInt64`, `let y : UInt8`, `(5 : UInt8)`.

| | A | B |
|---|---|---|
| compiler code, the type itself | about 45 KB (estimated: 9 bytes for each token of the rules) | **3,700 bytes, measured**: written, and the compiler compiles itself (855,552 bytes) |
| compiler code, earlier stages | about 9 KB (estimated the same way) | the same |
| the compiler then has | about 906,000 bytes | about 865,000 bytes |
| code against rules | no code | 3,255 programs, word for word the same |
| machine code against Lean | no code | 975 accepted programs, 0 wrong |
| the 60 ordinary programs | 22 | 22 |
| 3,141 older programs | 1,101 accepted before keep their values, 2 more | the same |
| set `one` (3,848 programs) | 1,346 accepted, 0 wrong | 768 accepted, 0 wrong |
| set `two` (11,520) | 2,109 accepted, 0 wrong | 736 accepted, 0 wrong |
| set `conv` (4,950) | 1,336 accepted, 0 wrong | 1,218 accepted, 0 wrong |
| 67 programs by hand, next to every older feature | 0 wrong | 0 wrong |
| 3,000 random programs, two thirds spoiled | 777 accepted, 0 wrong | 715 accepted, 0 wrong |
| planted mistakes | 8, each found | 9, each found |
| proof | new files for the stage; the stages in front get new cases | the parser's rules and code change: see below |

**Refused, valid in Lean**
| | A | B |
|---|---|---|
| `a * b / c`, `a <<< b >>> c` | refused (write parentheses) | taken |
| a number from 256 on as a byte: `b + 300`, `def k : UInt8 := 300` | taken (mod 256) | refused; this is most of B's extra refusals in the sets |
| `let y := 3; y + b` | refused | refused: a `let` with a number alone is a `Nat` for good in the number rule, for `UInt64` too |
| `3 <<< b`; `(3).toUInt8`; a shift behind a number in a `++` | refused | refused |
| a byte as a field of a structure, an enum or an `Option` | refused | refused: the owner's decision |
| `b.toNat`, `min`, `max`, `~~~` | left out | left out |

## The proof for B
At most 224 files (without the generated ones) name something that B changes: 65 in `Nano/Parser`, 80 in `bridge/`, 32 in `Nano/Lexer`. That is a text search and an upper bound; many name only a type that stays. Building the parser's proofs with B stops first in `ParInduct`, `ParInvRep` and `EmitInduct`. The kinds of change:
* one more case where a proof goes through all types or all heads of a call (three conversions, one type);
* an operator's result is computed (`binTy`) and no longer always a `UInt64`;
* a number's type depends on its value (below 256 or not);
* the code writes up to three nodes for one operator, so the invariant of the node table takes three steps there.
`ParSpec` is part of what the headlines rest on, so the reviewer has to read B's 50 changed lines of rules; for A it would be a new file of 250 lines.

## Types that Lean finds late
This is where wrong accepts came from before. `(3 + (c >>> 1)).toUInt8` is refused by Lean, since nothing says from outside what the 3 is. The number rule (`NumSpec`) never passes a type from outside into an operand,
so writing `( E ) &&& 255` for `(E).toUInt8` and `(E).toUInt64` makes it look at E as Lean does. A list element is written as `(E).toUInt64` too, because Lean reads the parts of a `++` without a type.
`(5 - 7).toUInt8` is 0 in Lean (a `Nat`): both versions refuse a conversion of numbers alone.

## Recommendation
B: a twelfth of the code for the type, the check stands where the types are, and `a * b / c` works. The price is the parser's proof.

## B, simplified before the proofs (2026-12-30; rules and code, nothing proved)
The coordinator chose B. Two changes, the same programs accepted (768 / 368 of a half of set two / 1,218 / 28 by hand), 0 wrong:
* A number from 256 on is a pseudo-shape `Sh.big` instead of a new kind of type: `Ty` stays as it is. The kind for arithmetic on numbers alone (`.ar`) is gone.
* A conversion is a tuple of one, three deep (`ParSpec.hide`), and `&&& 255` around it only for `.toUInt8`. It costs no machine code, hides the type outside (the number rule asks the field of a tuple of one for a type of its own),
  and no finished node changes its shape. One deep would be the same node as `len` of a built list (`bltNd`).
Without either, `(3 - 300).toUInt8 + b` got a wrong value; the small sets found it.
Older programs: 1,767, of them 2 more accepted, 0 wrong.
