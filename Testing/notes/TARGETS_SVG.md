# Which feature brings nano nearest to an SVG viewer

**Answer: build numbers first (`Nat` with `+ - * /`, then `Int`), then byte arrays, arrays of numbers and `for`.** After these five, 100 of the 200 functions on lean-svg's main path fit (today 10), and nearly all of the drawing: curves, filling, pixels, PNG.
The other half reads the file and its styles. It needs nearly everything else too. For a viewer that is the part to write anew, small, by hand.

Recount of TARGETS.md (branch keep_round1_targets) with the compiler of 197694670, lean-svg df8e6638b: the same 1,479 definitions, and the same feature counts and order for lean-svg. `Testing/targets_svg/run.sh` does everything here in about 6 minutes.

## Today
**122 of 1,479 definitions compile unchanged (tried; December: 0): 103 constants and 19 small functions**, such as `isDigit`. They fit because of `Nat` constants, comparisons and `UInt8`; none of them uses `Option` or a type with fields. Where lean-svg has an `Option`, something else is missing as well.

## The main path
What runs when lean-svg draws eight plain pictures (filled paths, rectangles, circles, transforms; no text, lines or gradients): 200 functions (those that ran, and the inline ones inside them) and 74 constants. All are listed in `Testing/targets_svg/svg_path.txt`.

| part | functions | the first thing that stops them, in reading order | fit after the five |
|---|--:|---|--:|
| reading the file and its XML | 25 | byte arrays 15, nothing 5, arrays of structures 2, other 3 | 9 |
| what the elements say: styles, groups, colours | 57 | arrays of arrays 16, byte arrays 13, `Int` 12, trees 5, `String` 5, other 6 | 12 |
| **paths, transforms, curves** | 39 | `Int` 32, byte arrays 6, `for` 1 | **34** |
| **filling** | 6 | `Int` 2, arrays of numbers 2, arrays of arrays 2 | **4** |
| **pixels** | 25 | `Nat` arithmetic 16, arrays of numbers 6, other 3 | **23** |
| the whole picture (`Render`) | 14 | `Int` 10, `Nat` arithmetic 2, other 2 | 4 |
| **writing PNG** | 15 | byte arrays 13, `Nat` arithmetic 1, `String` 1 | **10** |
| others that run in every picture | 19 | arrays of arrays 10, `Nat` arithmetic 3, other 6 | 4 |

## What each feature would free
"Alone": functions that miss only this. "Together": with all lines above it. "Whole": the same with everything that they call on the path.

| feature | needed by | alone | together | whole |
|---|--:|--:|--:|--:|
| (today, by types) | | | 10 | 8 |
| `Nat` arithmetic and conversions, up to 64 bits | 103 | 21 | 31 | 27 |
| `Int`, up to 64 bits | 97 | 27 | 66 | 59 |
| byte arrays | 96 | 2 | 81 | 66 |
| arrays of numbers | 53 | 2 | 87 | 70 |
| `for`, `let mut` | 57 | 0 | **100** | **83** |
| `UInt32`, `UInt16`, `USize` (the PNG check sum) | 5 | 0 | 103 | 86 |
| functions as values (also local ones, and given to `map`) | 44 | 0 | 110 | 98 |
| arrays of structures | 50 | 0 | 116 | 104 |
| arrays of arrays or texts | 59 | 0 | 123 | 111 |
| lists of other things | 6 | 0 | 123 | 111 |
| trees | 19 | 0 | 123 | 111 |
| `do` with `Except` or `Option` | 13 | 0 | 123 | 111 |
| `String` (mostly a constant text handed to a function) | 72 | 3 | 181 | 165 |
| numbers above 64 bits | 2 | 0 | 183 | 167 |
| the rest (`HashMap`, `match` on two values, files, ..) | 17 | 0 | 200 | 200 |
| floating point | **0** | | | |

* **The numbers are the best step:** 56 more functions. Of the 70 that compute curves, fill and mix pixels, 4 fit without `Nat` and `Int`, even with every other feature built. `Nat` and `Int` stop when a result leaves 64 bits.
* **Above 64 bits:** two functions on the path, `opacityToU8` in all eight pictures and `opacityQ` in one. Both multiply opacities scaled by 10^18; a viewer can use a smaller scale. All other sums and products in these pictures fit.
* **Constant texts as arguments** are worth a look early: behind numbers and byte arrays they free 8 functions and need no real `String`.

## How far is a viewer
* lean-svg unchanged: **far.** All lines of the table are needed, and nano's 250 names per function too: `interpretWith` binds 1,350, `renderNodes` 522 (TARGETS.md).
* A small viewer (filled paths, one colour each): the five features, lean-svg's drawing functions nearly as they stand, and our own short reader for the file. I expect that it can also be written today with `UInt64` and `Buf`, as `png.nano` was, with signed numbers by hand; not tried.

## What the counts do not say
* They are upper bounds: types and forms only. Layout, the number rule, ownership and the size limits can still refuse. Today 10 functions fit by types and 5 of them compile.
* A function counts with everything in the types that it takes: a small function that takes lean-svg's `Style` (77 fields) "needs" trees and texts.
* Fonts were cut out, and other pictures take other paths. 14 random rows of the list were read against the source: all right.
