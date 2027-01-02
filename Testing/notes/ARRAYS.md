# Arrays, as Lean writes them: the plan

The owner decided on 2026-12-31: arrays before trees. **Built so far: trial rules for steps 1, 1b, 2 and most of 3 (sections 7 to 10); no compiler code, no proof of the rules.** **P** proved in `Testing/nano/arrays/facts.lean`, **M** measured, **E** estimate.

**In short:** nano's `Buf` already is an array: in place, one owner, any length, reads outside give 0. So no new machine code is needed for the first version, and no change in `Spec/`. New are the types, the notation, `UInt32`, and a copy where a program keeps the old array.

## 1. What the user writes, and what nano has
`L a` is the list that stands for the array `a`. Each line is proved for all arguments, inside and outside the bounds.

| Lean | outside the bounds, in Lean | nano | |
|---|---|---|---|
| `a[i.toNat]!` | the default, 0; also writes a message to stderr | `bget a i` | equal (P); nano writes no message. With `LEAN_ABORT_ON_PANIC` set, Lean's program ends there; nano gives the default, as Lean's logic does |
| `a.getD i.toNat 0` | 0 | `bget a i` | equal (P) |
| `a.getD i.toNat d` | `d` | `if i < bsize a then bget a i else d` | equal below 2^64 elements (P) |
| `a[i.toNat]` with a proof | does not occur | `bget a i` | equal (P); see below |
| `a.set! i.toNat v`, `setIfInBounds` | unchanged; `set!` also writes a message | `bset a i v` | equal (P) |
| `a.push v`, `#[]`, `#[v, w]` | | `bpush`, `bnew` | equal (P) |
| `a.size.toUInt64` | | `bsize a` | equal (P) |
| `Array.replicate n v` | | a loop of `bpush` | equal (P) |
| `ByteArray`: `get!`, `push`, `size`, `++`, `extract`, `l.toByteArray` | 0 for `get!` | `rd`, `put`, `len`, copies | equal (P) |
| `ByteArray.set!` | unchanged | new for byte lists; the machine code is `bset`'s | equal (P) |

* **The trap: an index in `Nat` does not wrap round.** `a[i.toNat + 1]!` is not `bget a (i + 1)`: for `i = 2^64 - 1` Lean gives 0 and the word sum gives element 0 (P: `trap`). So an index is one word with `.toNat` behind it, or a `Nat` variable that nano has already. Sums of `Nat` in an index are refused at first.
* **Later: `Nat` in an index (before `for x in a`; lean-svg writes most of its indices so).** Two cases. (a) The index is a sum or product of `Nat`s: a result above 64 bits is outside every array, so it is **held at the largest word**, and the read gives Lean's default; no stop is needed (P: `satGet`; for `+` one comparison, `satAdd`).
  (b) The `Nat` is used elsewhere too, or a `-`, `/`, `%` stands behind the sum: then the sum is right or **the program stops**, as the owner decided for `Nat`. That needs a stop of its own in nano; today there is none (MUST_FIX_NAT_64BIT.md). It never wraps in either case. So (a) can come first, with step 3 or right after.
* **`a[i]` with a proof.** The read itself is safe. But nano must not accept a text that Lean refuses, so it must see that Lean finds the proof. First form: directly under `if h : i.toNat < a.size then`, with the same `a` and `i`. Not in the first version.
* **`a[i]` with `i : UInt64`** is refused by Lean itself (M).
* `Array Int` waits for `Int`; `Array Nat` waits for `Nat` as a value.

## 2. Spelling or new?
**Types are new, everything behind them is not.** `Array UInt64`, `Buf` (a `List UInt64`) and `ByteArray` are three types for Lean; `bget a 0` on an `Array` is an error there. So nano must keep them apart, although all are the same words in memory. That is what UInt8 did: a new kind in the parser, and in nano's Lean term the old one.

* `Sh.arr e` with the element kind `e` (`UInt64`, `UInt32`, `UInt8`) and `Sh.ba` for `ByteArray`. The operations become `bget`, `bset`, `bpush`, `bsize` nodes, hidden in a tuple of one, as `rd` on a built list is today.
* **`UInt32`** is needed by the first target. It is UInt8 once more: `&&& 4294967295` after `+ - * <<<`, shift amounts mod 32.
* **Memory: 8 bytes per element, for `ByteArray` too** (M: byte list and `Buf` with 10^6 elements need the same memory, between 16 and 20 MB while growing). Lean takes 1 byte. Packing needs new load and store routines on three targets and their proofs: **later**, and only if a program needs it. With `Bytes` as the form, input and output work at once.
* **The Lean term** has `List UInt64` where the user has `Array`. So `nano_theorem` speaks of the lists. That they are the user's arrays rests on rules and tests, **until the proof tool gives its theorem per program**: it keeps `a.toList` for `a` and moves it inwards with the lemmas of `facts.lean`. That rule belongs to every step.

## 3. In place, and a copy when the old array is kept
Lean writes in place if nobody else has the array. nano's ownership check proves that at compile time, and today refuses the rest. **Decided: a copy, never a refusal for sharing.**

* Where: exactly where the check says "was given away and is used again". The value that is given away first becomes `copy a`; the later use keeps `a`. The copying loop exists (`%k`, step 2 of the lists) and is proved once.
* Cost (M): about 40 instructions per element for the loop. Lean copies there too, faster.
* This is a pass in front of ownership. **It needs a theorem of its own** (MEMORY-SHARE): the check behind it guards places, not values, so a pass that put another value there would go through. The theorem: the program with copies means the same as without, stops included.
* Only on the paths where the old value really is used later (one arm of an `if`), and never for a parameter that is only read.
* **Memory:** a copy in a loop is one more block in each round until it is freed. So the tests also look at the least memory of such a loop, not only at its value.
* First attacks: the copy and the original written differently afterwards, both in the output, through `if`, calls, pairs and loops.
* **`why` says line and name of each copy.** In a loop a copy makes a linear program quadratic. The target must run without any: a test for that.
* It helps `Buf`, lists and arrays in structures at once. I build it; the ownership check itself does not change. If it must, first agree with MEMORY-SHARE.

## 4. Arrays inside other things (M, with `Buf` on the UInt8 compiler)
| works today | refused today |
|---|---|
| field of a structure, `{ p with a := .. }` | `Bool` in a pair or triple |
| a pair of arrays; array, byte list and number together | `let (a, b, c) := f x` (two steps work) |
| two arrays carried and written in a loop, unchanged in one arm | `none` for an `Option` that holds an array |
| several read-only byte lists beside the input | arrays of arrays, arrays of structures: not in this plan |

## 5. First target: `bandCellsJ` of lean-align (624064e, `TierHeur.lean`:463 to 502)
**What stops it today** (M: each form tried alone). Only the first line is arrays.

| form in the text | step |
|---|---|
| `ByteArray`, `Array UInt32`, `H[e.toNat]!`, `X.get! e.toNat`, `H.set! jc h` with `let jc := (j + K).toNat` | 3 |
| `UInt32` | 2 |
| `let fx := fb < fa`, then `if fx then` (only `let fx : Bool :=` works) | 1 |
| result `Array UInt32 × ByteArray × Bool`, value `(H, tb, true)`: **today no enum, structure or `Bool` may stand in a tuple type** | 1b |
| head `(fuel : Nat) → (i k .. : UInt32) → (H F : Array UInt32) → ..` | 1 |
| parameters in front of the `:` together with equations, `bandCellsJ X W K .. f (i + 1)` | 1 |
| `(X W : @& ByteArray)`; `@[inline]` works already | 1 |
| `min K (max a b)`: a method inside another one | 1 |

**Goal: no changed line in these 40 and in `rowStart`.** Test: Lean's result on random cases, and `Testing/targets/band.nano` as the version to compare the cost with.
**Second target: `encrypt` and `decrypt` of lean-aes, unchanged** (AES_GAPS.md on keep_round1_aes names what stops them). Then Adler-32 and CRC-32 of lean-svg, when `for` is there.

## 6. Steps
| | | compiler bytes (E) |
|---|---|--:|
| 1 | the small forms marked 1 above; useful without arrays | 6,000 |
| 1b | enums, `Bool` and structures inside a tuple type (types stage) | 4,000 |
| 2 | `UInt32`; rules and proofs of UInt8 with a second width | 4,000 |
| 3 | `Array` of `UInt64`, `UInt32`, `UInt8` and `ByteArray`: `#[..]`, `size`, `[ ]!`, `getD`, `get!`, `set!`, `setIfInBounds`, `push`, `replicate`, `toByteArray`, `toList`. **Then the target runs** | 10,000 |
| 3b | constant tables in the code | 3,000 |
| 3c | **lists and arrays of structures**: elements side by side, a fixed number of words each; `getD`, `[ ]!`, `push`, `set!`, `match` on such a list. Section 11 | 8,000 |
| 4 | a copy instead of a refusal | 4,000 |
| 5 | `extract`, `append`, `++` | 3,000 |
| 6 | `a[i]` with a proof, `a[i]?`; `for x in a` together with ATTACKS | 6,000 |

* **Size:** 865,080 bytes now, about 905,000 after these steps, without 3c (E). MEMORY-SHARE's room check gives about 138,000 back, and comes first. The limit is 1,048,576.
* **Each step:** rules, then random programs against Lean, planted mistakes, then compiler and proofs, and the proof tool's rule with it.
* **Planted mistakes to begin with:** a read outside gives the last element; `set!` outside appends; `push` on an old name; a `Nat` index that wraps round; `Array UInt32` without the cut; `bget` accepted on an `Array`.
* **Border with ATTACKS (`for`, `let mut`):** I give the type, the size and the read; `for x in a` is their loop over `0 .. a.size` with `let x := a[i]`. Lean runs over the array as it was at the start, so if the body writes to `a`, the loop needs a copy (step 4) or is refused before.

## Constant tables
`def sbox : Array UInt8 := #[99, 124, ..]`, 256 numbers, read as `sbox.getD b.toNat 0` (lean-aes). As a def it would be made anew at every use. Measured with 256 bytes, on RISC-V, without the loop around it:

| | instructions per read | once | code |
|---|--:|--:|--:|
| made anew for every read | 12,600 | | 3.2 KB |
| `match` with 256 cases | 1,050 | | 15.5 KB |
| **in the code:** 32 words of 8 bytes, found by five `if`s, then a shift | 111 | | 3.4 KB |
| **a list made once** and lent to everybody who reads it | 20 | 12,800 | 3.3 KB |

* **First: in the code.** `T.getD e d` and `T[e]!`, with `T` a def that is only a written-out table, become a call of a hidden def that nano writes from the numbers. It changes no other def. Outside the table it gives the default.
* **Then: made once.** Every def that reads the table, and every def that calls such a one, gets one more parameter. Five times faster, but it changes many heads, so it is a step of its own.
* A table that is used otherwise (`sbox.size`, handed to a def) is an ordinary value and is made there.
* Sizes: a table of 8,192 numbers as a tree costs 30 KB and more; for such ones only the list made once makes sense.

## 7. Step 1: the rules
`Testing/nano/arrays/small.patch` (on the UInt8 state): one new stage, `Nano/Lexer/SmlSpec.lean`, right behind the frame. It writes each small form as one that nano reads already.

| Lean | becomes |
|---|---|
| `(x : @& T)` | `(x : T)` |
| `def f (a : A) : (n : Nat) → (b c : B) → R \| 0, b, c => ..` | `def f : A → Nat → B → B → R \| a, 0, b, c => ..` |
| `let (a, b, c) := E; ..` | `let (a, %u) := E; let (b, c) := %u; ..` |
| `let c := a < b; .. if c then ..` | `let c : Bool := a < b; ..` |
| `min k (max a b)` | `(let %h := max a b; min k %h)` |

* **`let c := a < b` is a proposition in Lean, not a `Bool`.** `match c with | true => ..` is an error there, also behind `let d := c`. `c && b`, `c == true` and `f c` are right: Lean puts a `decide` there. The rule is stricter than Lean: `c` may stand in `if c then`, `c && b`, `c || b` and `!c`, everything else is refused. With `&&` or `||` around it (`let c := a < b && b < d`) it is a `Bool` in Lean, and nano reads it as before.
* **Tests (M):** `small.py`, 1,000 random programs and 319 by hand against Lean: 0 wrong. Four fifths of the right programs are taken.
* **The band step** with every line in its place, only types and array notation replaced (`band_step1.lean`): taken, and equal to Lean on 14 inputs, by the rules. Its result has its `Bool` (step 1b).
* **Still refused:** `min d (c + 1)` inside a larger sum or a condition: the number rule distrusts the `let` that stands there now. Way out: bind it with `let` first. Also a pattern name that hides a parameter in front of the `:`.
* **Older programs:** 8,622 under the rules before and after: none refused that was taken, 2,848 with the same words, 4 newly taken and equal to Lean.
* **Planted mistakes** (`smallplant.py`, steps 1 and 1b): 15, each noticed.
* Done since: compiler code, proof, bridge. `why` says that the stage refuses, not where.

## 8. Step 1b: `Bool`, enums, `Option` and structures in a tuple type
* A text with such a tuple type gets a hidden structure for each of its tuple types: `UInt64 × Bool` is `structure %p where %y : UInt64  %z : Bool`. `A × B × C` is `A × (B × C)`, and `(A × B) × C` is another type, as in Lean. No new row in the parser: it sees the pairs that it sees for any structure.
* The types stage then reads `(x, y, z)` and `let (x, y) := t` for these structures. A structure of the user is not a tuple: `let (x, y) := p` and `(1, true)` for it are refused, as in Lean.
* A text without such a type is not touched.
* **Tests (M):** `tuples.py`, 2,000 random programs, as many spoiled ones and 40 by hand: 0 wrong, 99 of 100 right ones taken.
* **Still refused, as before this step:** a tuple with both `Buf` and `List UInt8` in it; `let r : (A × B) × C := ..` with plain types only; an `( )` around a single type in a tuple.
* Done since: compiler code, proof, bridge.

## 9. Step 2: `UInt32`
`Testing/nano/arrays/uint32/uint32.patch`, on top of `small.patch`. The rules are those of `UInt8` with another width (UINT8.md); what the operators write is proved in Lean for all values (`uint32/facts.lean`, three axioms):

| | on the `UInt64` that holds the value |
|---|---|
| `+ - *` | the same, then `&&& 4294967295` |
| `<<<`, `>>>` | the amount `&&& 31`; after `<<<` the cut |
| `/ % &&& \|\|\| ^^^ < ≤ ==` | the same |
| `w.toUInt32`, `b.toUInt32`, `a.toUInt8`, `a.toUInt64` | `w &&& 4294967295`, `b`, `a &&& 255`, `a` |

* **Numbers** have three classes now: below 256 (any type), below 2^32 (not `UInt8`), larger (only `UInt64` and `Nat`). Lean takes `a + 4294967296` and cuts it; nano refuses it, as `b + 300` for a byte.
* **`[a.toUInt8, (a >>> 8).toUInt8]`** with `a : UInt32` works. The element's `put` has a mark of its own (134), because the user's own `put o a` with a `UInt32` is an error in Lean.
* **A trap:** nano writes a list element `E` as `(E.toUInt64).toUInt8`. With the new types `[a]` with a `UInt32` would have gone through, which Lean refuses. So that `.toUInt64` stays one for bytes only (131), and the user's own is another (133).
* **Tests (M):** `uint32/fuzz.py`, 116 programs by hand and 1,500 random ones that mix the three types, 0 wrong. Adler-32 and CRC-32 are among them.
* **Older programs:** 8,622: none refused that was taken, 2,848 give the same program.
* **Newly refused:** a def, a type or a variable of the user's own with the name `UInt32`. None of the older programs has one.
* **Refused, valid in Lean:** as with `UInt8`: `3 <<< a`, `0 - 1 + a`, `-a`, `~~~a`, a field of a structure or a tuple with `Bool`, `let y := 3; y + a`, `UInt32.ofNat`.
* Done since: compiler code, proofs, bridge. The type is token 135. An operator on two `UInt32` is the one on two bytes with 31 and 2^32 - 1 for 7 and 255 (`ParSpec.byteOp`).
* **Planted mistakes** (`uint32/plant.py`): 16, each noticed.

## 10. Step 3: arrays, the rules
`Testing/nano/arrays/arrays.patch`, on top of `uint32.patch`.

**The first target goes through unchanged:** `rowStart` and `bandCellsJ`, 51 lines with their own types (`band_target.lean`), equal to Lean on 300 inputs, by the rules, not by machine code. The inputs have every edge: empty and one-letter strings, K = 0, more rows than the read has, a window far away, both ends (54 `true`, 246 `false`).

**How it works.**
* **Lexer and layout.** `#[`, `]!`, `get!`, `set!` are tokens. A `[` that touches the name or `)` in front is an index; with a space it is a list, as in Lean. `a[i]!=b` is refused (Lean reads `a[i] != b`).
* **A stage in front** (`SmlSpec.arrs`, only for texts with an array) writes `a[i]!`, `a.size`, `a.push v`, `a.set! i v`, `a.getD i d`, `#[..]`, `Array.replicate n v`, `w.toNat`, `x.toByteArray`, `b.toList` as words in front of their operands. A field or def of the user's own with such a name (`size`, `push`) keeps its meaning.
* **The parser** has a type of array for each element (`Sh.arr`): `UInt64`, `UInt32`, `UInt8`, and `ByteArray` as one of its own. The nodes are `bget`, `bset`, `bpush`, `bsize`.
  `#[]` and `#[1, 300]` get a type for the time being that fits every array these numbers fit in; `let b := #[]` without a type is refused.
* **`w.toNat` and `a.size` are a `Nat` of one word** (`Sh.ix`), which is all an index needs. No arithmetic on it yet: `a[i.toNat + 1]!` is refused. As fuel (`f a.size a`) it becomes `UInt64.toNat w` in the Lean term: **a new constant in the term and in the proofs**.

**What Lean does that one would not guess:** `9 - a[0]!` is an error, `9 - a[i.toNat]!` is not. With a number, or something computed, as the index Lean finds the type of the read late, and the 9 has become a `Nat`. The number rule has this for shifts already (`NumSpec.ev`); now for such reads too.

**Tests (M):** `hand.py`: 68 programs that must be taken and 67 others, 0 wrong. `fuzz.py`: 390 random programs that mix the four kinds, 0 wrong, 88 of the 130 right ones taken; the rest is mostly conversions of bare numbers and arrays used twice. Older programs: 9,009, none refused that was taken, 3,148 the same, one newly taken.

**Refused, valid in Lean:** `Nat` arithmetic in an index; `a[i]?`; keeping the old array (step 4); arrays of arrays; `a == b`; `a.getD i d` with `d` not 0 and a computed `i`; `l.toByteArray` for a list that is not the input; a user's own def with the name `Array`.

* Not done: the planted mistakes (`arrplant.py` is written, not run), `extract`, `append`; compiler code, proofs, the bridge, the proof tool, `why`.

## 11. Lists and arrays of structures (step 3c, plan)
**In memory:** an `Array P` is a `Buf`. The elements lie side by side, `w` words each: the fields in order, as nano holds a `P` in registers today (a structure inside a structure is flat; an enum or `Bool` is one word; an `Option` or a type with several constructors is its number and all fields). So `w` is fixed by the type.

| Lean | nano |
|---|---|
| `a.size` | `bsize a / w` |
| `a.push p` | `w` times `bpush` |
| `a[i.toNat]!` | `if i < bsize a / w then` the `w` words from `i * w` on `else` the default |
| `a.getD i.toNat d` | the same with `d` |
| `a.set! i.toNat p` | `if i < bsize a / w then` `w` times `bset` `else a` |
| `match l with \| [] => .. \| p :: t => ..` | the loop over the index that nano writes for a list of bytes, with steps of `w` |

* **The trap:** `i * w` wraps round. For `w = 3` and `i = 2^64 - 1` the word product is `2^64 - 3`, and for other `i` it falls into the array. So the test is `i < size`, before the product, not `i * w < bsize a`. That is the first planted mistake.
* **`a[i]!` needs `deriving Inhabited`** on the structure in Lean (M); without it Lean refuses, and so must nano. The default is 0, `false`, the first constructor. `getD`, `push`, `set!` and `match` need nothing.
* **An array of pairs** `Array (UInt64 × UInt64)` is the same thing, and Lean has its default already.
* **A field that is an array or a list** makes the element an owner of memory. That is an array of arrays: not in this step.
* **`Array Bool` and arrays of an enum** are the case `w = 1` with a type check; they can come first.
* **Where:** in the types stage, which knows the fields; it writes the words above for each structure type that stands in an array. The parser needs one more element kind per such type, so that two structures of the same width stay apart. **This is the part to settle first.**
* **The Lean term** has the flat `List UInt64`. The proof tool needs, for each structure, that the flat list is the user's array: one lemma for `get`, `set` and `push` with `w` as a variable, then used for each type.
* **Cost (E):** a read is a comparison, a multiplication and `w` loads; `a.size` of a type with `w` not a power of two is a division (about 20 to 40 cycles), so nano should carry the bound `bsize a` instead where it can.

## 12. `UInt64.toNat` in nano's Lean terms
**Why:** `loop a.size a` hands over a `Nat` that is a word. nano's terms can make a `Nat` only from a number and from `len' x`. For `a[i.toNat]!` nothing new is needed: the term has `bget a i`.

**What must be believed: nothing about nano, one word more in the meaning of terms.** The final theorem over real Lean (`JointLean`) speaks of Lean's own `UInt64.toNat`, a constant of Lean's library and not one of nano's. The step in between (`Joint`) gives the terms a meaning by a small evaluator; it gets one line.

| place | change |
|---|---|
| `Nano/Expr/Eval.lean`, `prim` | **one line**: `"UInt64.toNat", [.w i] => .n i.toNat`. The definition is in `headline_defs.txt` (4,475 lines, pinned by hash), so its line there and those that use it change: **the owner sees this** |
| `ExprSpec.lean`, `args` | a word for a `Nat` parameter becomes `UInt64.toNat w`; `primNames` gets the name |
| `ExprSpec.reserved` | nothing: a name with a dot is refused already |
| `EvDet`, `Correct`, `EmitInduct`, `EmitSome`, `AcceptP`, `NoCapIff` | one more case |
| the bridge | a head and its stored equation, as `GenLenN.lean` has them for `len'` (about 130 lines). nano's own prelude there uses `UInt64.toNat` already inside `bget` and `bset` (`Gen/BufPrelude.lean`) |
| `TERM_CHECK.md`, `terms.py`, `gen_emitstr.py` | the new word in the text form of the terms |
| the compiler | nothing: a `Nat` below 2^64 is its word already |
| `Spec/`, `headline_statements.txt` | nothing |

**Without it:** only `a.size` and `w.toNat` as fuel or as an argument of type `Nat` stay refused, and `b.toList`, whose hidden loop runs `a.size` times. `bandCellsJ` itself does not need it; a program that turns its `ByteArray` into the output does, or writes that loop with a number as fuel. So the rest of step 3 can be built first.

**Agreed with NAT-TRIAL (2026-12-31):** the constant, its proofs and the bridge come with step 4 of `Nat` (keep_round1_nat4, NAT_STEP4.md), and `Nat.toUInt64` with it. In nano every `Nat` value is below 2^64, and `+`, `*` stop with -4 at 2^64. So `Sh.ix` disappears into `Nat`, and `a[i + 1]!` and `a.size - 1` come with it; an index sum that passes 2^64 stops, it is not held at the largest word (section 1). Order: UInt8, then step 4 of `Nat`, then the code of the small forms and arrays.
