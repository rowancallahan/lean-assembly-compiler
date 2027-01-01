# What lean-svg and lean-align need that nano cannot do yet

**M** measured, **C** computed from measured data, **E** estimate. nano: `origin/keep_round1_lists`, B2.bin of 851,852 bytes.
Method: Lean itself reads each definition as the compiler does (proofs and types erased, `@[csimp]` replacements followed), starting at `main`. Scripts: `dump.lean`, `classify.py`, `pieces.py` in Testing/targets (paths inside point to a scratch folder). A structure counts with everything in its fields.
**"Available"** = as you asked: structures, enums, `Option`, `Nat` and `Int` up to 64 bits, UInt8 to UInt64, byte lists. Most of the numbers below rest on this. Today `Nat`, `Int` and `UInt8` as values are missing.

## 1. How much could run
| | lean-svg | lean-align |
|---|--:|--:|
| definitions reached from `main` (M) | 1,479, and 141 of font data | 945 (247 of them in `Proofs/`, which the README does not call running code) |
| accepted by nano today, unchanged (M: compiled) | **0** (3 have fitting types) | **20** (27 have fitting types): six `Bool` and five `UInt64` constants, nine bit formulas |
| only "available" things in their own text (C) | 507 | 156 |
| the same with all callees (C) | 425 | 156 |

The ten refused: nine are equations on an enum (`\| .fwd => ..`); `laneZ` has a line that starts with `~~~` after a `let` (a `;` cures it).

## 2. Features
Definitions that need it (C). One definition can need several.

| | svg | align | | svg | align |
|---|--:|--:|---|--:|--:|
| `ByteArray` | 571 | 556 | function parameters | 75 | 108 |
| arrays of numbers | 454 | 377 | type parameters | 5 | 154 |
| `for`, `let mut` | 370 | 25 | type classes | 0 | 125 |
| `String` (9 in 10 only constant texts) | 369 | 113 | `USize`, `Int64`, `Int32` | 11 | 114 |
| arrays of structures or pairs | 363 | 101 | `Except`, state, own monads | 83 | 12 |
| arrays of arrays or strings | 266 | 137 | `termination_by` | 0 | 81 |
| `fun` given to `map`, `foldl`, .. | 178 | 166 | function fields | 32 | 37 |
| lists of other things | 76 | 271 | `match` on two values | 35 | 27 |
| `let f := fun ..` inside | 126 | 12 | recursive types | 46 | 0 |

Rare: proofs as arguments or `Fin` 26, `HashMap` 22, `Task`/`Thunk` 17, `IO` 9. **No `Float` at all.**

**Order that frees the most** (C; whole = with all callees):

| step | svg | whole | step | align | whole | step | together | whole |
|---|--:|--:|---|--:|--:|---|--:|--:|
| start | 507 | 425 | start | 156 | 156 | start | 663 | 581 |
| `ByteArray` | 609 | 484 | `ByteArray` | 217 | 189 | `ByteArray` | 826 | 673 |
| `for` | 650 | 533 | arrays of numbers | 313 | 237 | arrays of numbers | 984 | 756 |
| arrays of numbers | 761 | 608 | `USize`, `Int64` | 376 | 284 | `for` | 1,081 | 853 |
| `fun` to `map`.. | 781 | 676 | `termination_by` | 423 | 351 | `fun` to `map`.. | 1,116 | 928 |
| arrays of structures | 883 | 746 | proofs, `Fin` | 442 | 392 | arrays of structures | 1,232 | 1,009 |
| `String` | 990 | 829 | other lists | 478 | 417 | `String` | 1,349 | 1,100 |
| function parameters | 1,017 | 889 | `fun` to `map`.. | 531 | 480 | other lists | 1,508 | 1,232 |
| arrays of arrays | 1,138 | 973 | function parameters | 563 | 509 | function parameters | 1,573 | 1,318 |

All four kinds of arrays alone give 1,055 (796 whole). In align, type parameters and type classes together free 213 near the end (655 to 868 whole).
The programs themselves cannot become whole: `main` needs files, and nano takes 1 MiB of input. An align index had 269 MB for a genome of 400,000 letters (M).

**Numbers above 64 bits** (M: both programs built again with counters at `+ - *`, shift and power).
* **lean-svg: yes, in every picture.** All 470 SVGs I ran. `opacityToU8` (Svg.lean:1040) multiplies two opacities scaled by 10^18, so a stop at 64 bits stops **every** render. In all 33 definitions: also `F32.sqrt`, `Fx.hypot`, `Grad.Aff.invert`, `TextPath.Cub.eval`, `Turbulence.axis`, `Filter.lnBig`. 14 of the 425 above are among them.
* **lean-align: none** in one index build and 12,000 read pairs. Only `fuel := 2 ^ 64` in Main.lean is too large.

## 3. First pieces
| piece | where | defs, lines | missing |
|---|---|--:|---|
| **Adler-32** `adler32Rows` | svg `Png.lean`:113 to 152 | 3, 54 | `ByteArray`, `for` |
| CRC-32 `crc32Range` | svg `Png.lean`:28 to 93 | 8, 61 | `ByteArray`, arrays of numbers, `fun`, `Fin`, one `List.range` |
| **PNG writer** `encode` | svg `Png.lean`, whole file | 21, 192 | these, `for`, constant texts |
| inflate `zlib` | svg `Inflate.lean`, whole file | 19, 186 | `ByteArray`, arrays of numbers, `for`, `fun`, `Fin` |
| **one band step** `bandCellsJ` | align `TierHeur.lean`:451 to 502 | 2, 52 | **only `ByteArray` and arrays of numbers** |
| 25-mer counter `pass1` | align `Proofs/HeavyBuild.lean`:18 to 45 | 5, 19 | `ByteArray`, `termination_by` |

**Two compile today after rewriting by hand; I did it (M).**
* PNG writer: `Testing/targets/png.nano`, 62 lines for 131. Same bytes as Lean's `Png.encode` for 3 pictures up to 500 x 500. More than a few lines change: `ByteArray` becomes byte lists, each `for` a def with fuel, the CRC table a `Buf`.
* Band step: `Testing/targets/band.nano`, 37 lines for 44. Same result as Lean on 40 random cases. Changed: the head (line 463: both strings lie in the input, the arrays are `Buf`, fuel first), the `UInt32` types (to `UInt64`), the array reads and writes (`H[..]!` to `bget`, `set!` to `bset`); 11 lines stay as they are.

So the band step is the best first target: with the two array features it should compile nearly as it stands.
Found on the way: nano refuses `let (a, b, c) := f x`; two steps work.

## 4. Sizes against the limits
| | text without comments (M) | code | defs | limit hit |
|---|--:|--:|--:|---|
| PNG writer / band step, rewritten | 3.2 / 2.9 KB | 9.1 / 9.5 KB (M) | 16 / 7 | none |
| Adler, CRC, inflate | 1.4 / 1.7 / 6.9 KB | 4 / 5 / 21 KB (E) | 3 to 19, and one per loop | none |
| all of align | 305 KB | 0.9 to 1 MB (E) | 945, 51 loops, copies per type | code: just at 1 MiB |
| all of svg, no fonts | 1,058 KB (252 KB are tables) | 3 MB (E) | 1,479, 797 loops: about 2,280 | text, code and defs |

E: 2.8 to 3.2 bytes of code per byte of text, from the two rewritten pieces. The text leaves out type declarations.
**250 words:** 7 svg definitions and 1 of align bind more than 250 names (M): `interpretWith` 1,350, `Text.layout` 1,121, `renderNodes` 522. This is a lower bound: the structure `Style` alone has 77 fields.

## 5. Arrays changed in place
* 264 svg and 73 align definitions write single elements (C): 18 % and 8 % of all. Many more only read: 418 and 480.
* When the programs run (M): svg made 1,122 million writes in 470 pictures, **99.93 % in place**. align: 1,077 million for the index (9 copies) and 21 million for the reads, 99.4 % in place. Appending whole pieces (`copySlice`): svg nearly never copies, align 54,000 times of 380,000.
* So nano must do it in place. A copy per write would make the band step cost its whole table for each cell. `Buf` with one owner already does this.
* Copies are part of a few programs: `Css.matches` copies nearly always, align's reverse complement once per read. nano needs a copy there, not a refusal.

## 6. Checked, not checked, estimated
* 28 random rows read by hand against the source: 27 right. The wrong one (a state monad counted as a function parameter) led to a corrected rule; the last 12 rows were taken after that.
* Font data was replaced by stubs to read the terms; for the runs, all fonts but the three largest were real. All of lean-align was built, with its proofs.
* "Available" is about types and forms. **Not checked:** that nano's `Nat` and `Int` will have `Nat.sqrt`, `Int.ediv`, `natAbs`, `log2`; enum equations, which nano refuses today; the number rule and layout; ownership. So the counts are upper bounds.
* Align's read run used made-up reads and one genome: rare paths may exceed 64 bits. Division was not counted.
* The greedy order takes one feature at a time and may miss pairs that only help together.
