# Lists as Lean writes them

Branch `keep_round1_lists`, base 3ead5591. **Step 1 (reading) is built; the other steps are a plan.** **M** = measured, **E** = estimate.

## The idea
The rest `t` of a list is no value. While compiling it is three words: **how many are left (a `Nat`), the list, the index.** Nothing new exists when the program runs.

| the user writes | the parser gets |
|---|---|
| `def s : List UInt8 → UInt64 \| [] => Z \| b :: t => S`, or `:= match x with ..` | `def s (%n : Nat) (%x : List UInt8) (%i : UInt64) : UInt64 := match %n with \| 0 => Z \| %n + 1 => S` (`CtrSpec` makes the loop) |
| `b.toUInt64` in S | `rd %x %i` |
| `s t`, `g t` (g another such def) in S | `s %n %x (%i + 1)`, `g %n %x (%i + 1)` |
| `s y` elsewhere | `s (len' y) y 0` |

`%n`, `%x`, `%i` are names that no text can write. Equations with several `→` become the clause form directly, with the list at any place.

## Step 1: what is there
* Rules `Nano/Lexer/LstSpec.lean` (trusted), code t279 to t309 in `Dsg.lean`, between the operator forms and the definition forms. `::` is token 86.
* **Proved:** the code gives what the rules say (`LstTop.t309_sound`), whole tokens and no `::` left (`LstTok.lst_tokWF`); both are part of the proof of the desugaring and so of the headline.
* **Proved once for all bodies:** the loop from `(len' y) y 0` is the recursion on the list `y` (`LstThm.loop_eq`), also when the body hands `t` to other such defs or calls itself several times. Examples: `sum_eq`, `two_eq`.
  It needs `y.length < 2^64`, because the index is a `UInt64` and `i + 1` would wrap round. The input has at most 2^20 bytes and a list that the program builds at most 2^21.
* **Tested, not proved:** that Lean reads the text as this recursion. `Testing/nano/lists/run.sh` (gate step `lists`).

**Accepted:** one list, taken apart by equations or by `match x with` as the whole body; the arms in either order; any other parameters; `_ :: t`, `b :: _`; `t` handed on several times; `Bytes` as well as `List UInt8`.
**Refused:** `b`, `t` or the matched name anywhere else, also as a new name; such a def called with anything but a name (`s (f x)`, `s []`) or named without a call; `rd t k` (`i + k` could wrap round 2^64 where Lean gives 0); an arm missing, twice, or a third one.
Recursion on another list than `t` (`s x` in its own body) is refused by the parser; Lean refuses it too.
Refused although Lean accepts it: `| []` with a second pattern that is no name, the whole `x` inside its own `match`, `a :: b :: t`, a number as a pattern in front of the list, and everything that the number rule refuses.

## Measured (step 1)
| | |
|---|---|
| `B2.bin` | 780,596 bytes, before 752,884: +27,712 (E was 20 KB) |
| native ARM compiler `GA_arm.bin` | 1,085,720 bytes, before 1,042,996. **It was 5.6 KB below 1 MiB, the reach of ARM's conditional branches.** `GenArm.lean` (unproven) now writes two words for a branch to a stub that is farther away, and takes up to 2 MiB; 15 small programs give the same code as before |
| instructions to compile the old source | +1.1 % |
| proof | 2,393 lines (E was 1,200) |
| rules against Lean | 155 cases by hand (Lean accepts 91, nano 53), 3,600 random programs, two thirds of them spoiled: 0 wrong accepts, 0 wrong values |
| machine code against Lean | the cases, 600 random programs, 6 programs with up to 1 MiB of input: 0 wrong, **0 out of memory (1 GiB), 0 compiled without frees** |
| planted mistakes in the rules | 12 kinds, each found |
| run time | 39 instructions per byte, 51 for `if i < len x` with an index |
| work memory | `b.toUInt64 + s t` keeps 64 bytes per byte of input: 65 MB for 1 MiB. In the accumulator form 17 MB |

Two planted mistakes have no effect, because a later check refuses the same programs: both arms of one kind, and the first instead of the last group with the name `x`.
**Found on the way, not repaired:** the clause form refuses `| 0, a => (0 : UInt64)` in the first arm of a loop (`FunSpec.hdK` reads `: UInt64 )` as the head of an equation). Only a refusal.

## Steps to come
2. **Building.** `e :: r`, `r ++ q`, `[a, b]`: see the plan below.
3. **Pieces:** `take`, or a view with an end. 26 of 46 tool files have loops up to an end before the end of the list (M, by text search); a view that always ends at the end does not replace those.
4. **`UInt8` as a type** (`b == 10`, `\| 10 :: t`, `def up (b : UInt8) : UInt8`). Idea: a row of the types stage, as an enum, so that `b + 1` cannot be taken for a `UInt64`. Not examined in detail.
5. `x.map f`, `x.filter p`, `x.foldl f a` with a named def: one loop written per use. Needs 4.
6. `match t with` inside a body, `a :: b :: t`, two lists at once.

What stays out: lists of anything but bytes, `fun` as an argument, `reverse`, views in structures, recursion that Lean proves by a measure.

## Ownership and freeing
**A list name at the left end of `++` in a `let` or an argument must not be used again**: `let r := y ++ [11]; r ++ y` and `id2 (y ++ y)` are refused, since the `++` takes `y` and grows it. In a `let` write `[] ++ y ++ [11]`, then `y` is copied. As the result of a def, `y ++ y` is copied by itself.

A view never outlives its list: every use of `t` names the list itself, so the last use of a view is a use of the list, and the stage frees it after that. A view cannot be stored, returned or put in a field; in step 2 returning `t` copies its bytes into the output.
A def's first `List UInt8` is the input and a built list is written `Bytes`, as before; a def used for both is written twice.

## Step 2, building (on branch keep_round1_lists)
Rules: `Nano/Lexer/BldSpec.lean`. Code: `t400` to `t437` in `Dsg.lean`, the stage is `t430`, between the list stage and the definition forms. Token 87 is `++`.
Proved, on Lean's three standard axioms: where the code gives a result, the rules give the same (`BldSpec.t430_sound`), it stays below 2^24 words, and it is whole tokens without `::` and `++` (`BldSpec.bld_tokWF`); so the whole desugaring meets its rules (`DsSpec.t10_sound`).
**Not proved:** that the rules mean what Lean means. That rests on the tests below, and on Lean theorems for the output loop alone (`Testing/nano/lists/building/BldThm.lean`).

A def whose result has `::`, `++`, `[e]` or a bare `t` gets one more parameter, the output so far, `%q`. It is written once, from left to right, and has one owner.

| the user writes, at a place that gives the result | the parser gets |
|---|---|
| `e :: R` | `let %q := put %q e; R` |
| `A ++ R` | `let %q := A'; R`, where `A'` is `A` written behind `%q` |
| `[]` | `%q` |
| `g a t` | `g a %n %x (%i + 1) %q` |
| `t`; a name `y` | one copy, byte by byte, behind `%q` |

A call from outside gets a new empty list.

### Grammar
    R  ::=  Q  |  E :: R  |  A ++ R  |  if c then R else R  |  let y := e; R  |  let y := A ++ R; R  |  match u with | p => R ..  |  ( R )
    A  ::=  [E, .., E]  |  Q
    Q  ::=  []  |  [E, .., E]  |  g args  |  y  |  t  |  ( Q )  |  if c then Q else Q
    E  ::=  b  |  a number  |  w.toUInt8  |  ( u ).toUInt8

`R`: the result of a def, its arms and branches, the body of a `let`. `Q`: every other place, so an argument, the left side of `++`, a branch of an `if` in parentheses. `( u ).toUInt8` only in an `R`. `g`: a def that builds a list; `y`: a list; `w`: a `UInt64` variable; `u`: a `UInt64` expression.
In `let y := A ++ R` the list ends with a `Q`. `(A ++ B) ++ C` is read; `m` cannot take its own list apart.
The difference between `R` and `Q` is an old limit: nano refuses a `let` inside the value of a `let` or inside an argument.

### Refused, valid in Lean
* `let r := f t; ..` inside `f`: every level would keep its own output. Measured: out of memory at 70 bytes with 1 GiB. The case `let r := f t; e :: r`, `r` used once and last, is to become `e :: f t`.
* `f t (b :: a)` with a list `a` that the program built: a full copy for every byte. Measured: 2.5 s for 3,000 bytes. `f t (a ++ [b])` is fine (`put a b`), and so is `rev t ++ [b]`.
* `b + 1` as an element (`UInt8` is no type yet, step 4), lists of anything but bytes.
* A list that is built in a `let` inside an argument or a condition: `let z := [11]` is open there in Lean, so nano refuses every such list.
* A `structure` or `inductive` directly behind a def that takes a list apart or builds one (found by NAT-TRIAL): both list stages look for the end of a def at the next `def`, so they read the declaration as part of its body and refuse. Put it in front, or a def between them. To be repaired with the next change of the compiler (3a); `why` gives a wrong reason until then.
* A `match` behind a `++` without parentheses (Lean refuses it too).

### Where nano could read something else than Lean
* `(5 - 7).toUInt8` is 0 in Lean (a `Nat`); `put o (5 - 7)` writes 254 (**M**). So the element is bound first, `let %v := 5 - 7; put %q %v`, and nano refuses that.
* `300 :: t` is the byte 44 in both.
* **A shift behind a numeral.** Lean reads the parts of a `++`, and a `let` value without a type, without knowing that they are bytes. `[1] ++ [(c >>> 4).toUInt8]` and `let z := [1, (c >>> 4).toUInt8]; ..` are refused by Lean, `1 :: (c >>> 4).toUInt8 :: y` is fine (**M**: 33 forms with 18 expressions each). nano refuses every shift behind a numeral element there.
* **A `let` with numerals only.** `let y := [10]; ..` is open in Lean until something decides, and a later shift by a number decides for `Nat`; `let z := [] ++ []` stays open. nano wants a byte, a name or a call in such a list.
* `b.toUInt64 + 1 :: t` and `f t[b]` are refused by Lean; `b :: x ++ y` is `(b :: x) ++ y`.
* Line breaks (asked Lean's parser: 7 expressions, 8 contexts, every token at the columns 0 to 13): `::`, `++`, `[`, `,`, `]` and the word behind them may stand at any column. Only the arguments of a call have the column rule that nano checks already.

### Measured on the target, written by hand (1 MiB of input)
`e :: f t`, `f t ++ [e]`, a copy of `t`: about 0.5 s each, in 128 MB of work memory. More than 2^21 bytes of output stop the program with -2, as before.

### Names
The names the stage writes are `%` and a letter: `%q` the output, `%p` the list value of a `let`, `%v` an element, `%a %j %k %l %e` the helper defs, `%b %r %c` marks from the stages before it. `%`, `%t`, `%f` and `%o` belong to `Bool` and `Option` (`DotSpec`): the first version used `%t` and `%o` too and refused every program with a list and a `Bool`.
The helper defs stand right before the first `def`, behind the declarations: `Option`'s declaration must come first.
`w.toUInt8` with one of nano's own words as `w` (`put.toUInt8`) is no element (`BldSpec.RES`).

### Tested (not proved)
* The rules against Lean: every program with up to three operations of the forms (125,758 different programs, 36,002 accepted), on the final rules: 0 wrong.
* Code against rules, word for word: 2,490 programs, 0 different.
* The finished machine code against Lean: 90 cases, 900 random programs (two thirds spoiled) and 16 with structures, enums, `Bool` and `Option`: 230 accepted, 0 wrong values, 0 out of memory, 0 compiled without frees.
* The compiler compiles itself to a fixed point: 865,788 bytes on RISC-V (with the check of the output block and with `UInt8`; 852,560 without `UInt8`), together with the constant texts and the growing lists.
* The compiler run on ARM gives the same bytes for its own source as on RISC-V.
* 9 planted mistakes in the rules, each found by the 111 cases and 600 random programs. All this is a gate step now: `Testing/nano/lists/run.sh`, part 5.
* The rule test (`check .. own`) runs ownership too: rules and compiler give the same verdict on 1,767 programs (13 refused by ownership).
* Each form with each older feature (enums, structures, `Bool`, `Option`, pairs, texts, characters, sections, loops, `Buf`, ..; `building/pairs.py`): 364 programs, all accepted, 0 wrong; 1,820 variants in a namespace, in a section or with comments give the same code.
* ARM and x86-64 as targets (`building/targets.py`): 522 programs, 4 inputs each, the same output and the same end as on RISC-V.
* Rules and code agree on all 125,758 programs once ownership is counted: 1,634 programs that the rules accept are refused by ownership, none the other way round.
* By-hand memory (`building/handpairs.py`): 54 programs, right on all three targets, with and without the routines.
* Built by Lean: the certificates, the source link, `SrcFacts`, Joint, JointLean, CleanStop, JointAccept; the 16 headline statements are as pinned, with Lean's three axioms. Not run yet for step 2: the gate, the RISC-V, ARM and x86 closes (`JointClose*`).
* The proof found what no test had: `_` in the body of `| _ :: t => ..` was read as the byte, and the output's size was checked before the helper defs were added.

## Step 3: the plan (no code yet)
`UInt8` as a type is in a work tree: [UINT8.md](UINT8.md).
In the main theorem a `UInt8` stands as a `UInt64` below 256. That this is the user's `UInt8` rests on the rules, the tests and, per program, on the proof tool: UINT8.md, "What the main theorem says".

The proof tool (`Testing/trialexport`) proves lists written with their elements (`[a, b]`). It has no theorem yet for list patterns with a result list
(`| b :: t => b :: f t`: nano's def has the output as one more parameter) and for `x ++ [33]`; both give a clear error of the tool, no theorem.

**Longer patterns (`a :: b :: t`), a question before building.** `f t` then makes the count smaller by two; nano's loop takes one step at a time and has no subtraction on `Nat` (both tried: refused). What nano takes today:
`| %n + 1 => if %i + 1 < len %x then .. f %n %x (%i + 2) .. else ..`. The count is then only an upper bound, and the index says where the list ends.
So every list def that such a `t` is handed to must test the index and not the count: else it would read behind the end, where `rd` gives 0. That changes the rule of step 1 and its theorem (`LstThm.loop_eq`), and costs one comparison for each step.
To decide: test the index in all list defs, or only in those that get such a `t`.

**Long lists written out.** `[0, .., 249]` is refused (250 elements): each element becomes a `let` and takes one of the 250 places in the frame. Two ways out, compared before anything is built (sizes measured on programs written by hand):

| | now | plain elements nested: `put (put %q 1) 2` | constants packed, as a constant text |
|---|---|---|---|
| for | every element | an element that is a number, a name or a byte that is read | numbers below 256 only |
| code per element | 84 bytes | 68 bytes | 7 bytes |
| limit | 249 elements | 1,000 tried, taken | 2,000 tried, taken |
| work | | one more case in `BldSpec.tr`, its code and its proof; order of evaluation does not matter for such elements | the stage in front of the program (`StrSpec`) also reads `[1, 2, ..]`; new rules, code and proof |

Nesting is the smaller step and lifts the limit for tables too, so it comes first. Packing pays from about 20 elements on and is worth it only if programs with tables turn out to be common.

**60 ordinary programs on a list of bytes** (`building/people.py`, all valid Lean): nano takes 16 and refuses 44. The 60 are my own choice, no statistics. What the 44 need, most frequent first (one program can need several):

| still refused | programs of the 44 | in Lean's own source: share of 1,588 definitions that name `List` |
|---|---|---|
| `b` used as a `UInt8`: `b == 32`, `b + 1`, a parameter or result of type `UInt8` | 17 | not counted |
| `fun b => ..` and `(· + 1)` as an argument | 9 | 35 % |
| `map` | 5 | 9 % |
| cases `[a]`, `a :: b :: t`, `32 :: t` | 4 | 3 %, 2 %, 0.1 % |
| `filter` | 3 | 2 % |
| two arguments taken apart at once (`Nat` and a list, or two lists) | 3 | not counted |
| `x[0]!`, `x[1]?`, `getD` | 3 | 3.5 % |
| `x.length`, `x.isEmpty` | 2 | 5 % each |
| `foldl` | 2 | 4 % |
| `take`, `drop` | 2 | 1 % each |
| `x = []`, `x == [97, 98]` | 2 | not counted |
| `any`, `all`, `contains` | 2 | 3.5 %, 3 % |
| a text or a character as bytes: `"ab".toUTF8.toList`, `'H'.toUInt8` | 2 | not counted |
| `f t (b :: a)`; `reverse`; a `Nat` as the result; `for`; `takeWhile`; `flatMap`; `let r := f t; b :: r`; `head?`; `replicate` | 1 each | `for` 8 %, `reverse` 3 %, the others 1 % or less |

Lean's source is a compiler and proofs, not programs on bytes, and the count is by text search: `map` there can be on an array or an `Option`. It shows which operations are common, not how often nano's users need them.

**Order** (each line: how many of the 60 then work)

| step | what | of 60 |
|---|---|---|
| now | | 16 |
| 3a | `UInt8` as a type: `b + 1`, `b == 32`, `b < 97`, as a parameter and a result | 22 |
| 3b | the cases `[a]`, `a :: b :: t`, `32 :: t` | 26 |
| 3c | two arguments taken apart; `x[i]!`, `x[i]?`, `getD` | 32 |
| 3d | `fun` and `·` as an argument of `map` and `filter` | 39 |
| 3e | `foldl`, `length`, `isEmpty`, `take`, `drop` | 45 |
| 3f | `list ==`, texts and characters as bytes, `any`, `all`, `contains` | 51 |
| later | the last row of the first table | 60 |

`UInt8` comes first: without it `map (· + 1)`, `filter (· == 32)` and nearly every `fun` on bytes stay refused. `let r := f t; b :: r` goes in with 3a, since everything is generated anew there.

## What the building stage costs in compile time (measured 2026-12-31, rv2arm.lean, instructions)
| pass | share of the whole |
|---|--:|
| `t402`, is there a `::`, `++` or `[ e ..` | 0.8 % |
| **`t423`, is there a byte list that must be copied** | **3.0 %** |
| `UInt8`: `t446` runs `t402` a second time | 0.8 % |
| `UInt8`: `t448`, the conversions, copies every word | 2.5 % |

* **Repaired after 40504e849** (`BldSpec.bare1`, `C.t423`, `C.t449`; proved again: `bare1_eq`, `t449_sound`, `Scan.bare1_no`): one pass over the text in place of three, `t402` once in place of twice, `t448` copies a token of one word at once. rv2arm.lean 112,064,797 to 108,347,851 instructions (-3.3 %), types.lean and sums.lean -1.8 %, the compiler 2,008 bytes larger, the same machine code for all three.
* **The estimate before was wrong:** it said that the copying was the cost. Leaving the copying out alone gives 1.0 %; walking over the words is what costs.
* **In general:** each stage first asks whether the text has something for it, 1 to 3 % each. Small forms, arrays, `Nat` and functions as arguments bring more of them. One pass that notes everything that occurs in a text, read by all stages, would stop that. Not planned yet.

## Two wishes of TOOLS (functions as arguments), tested 2026-12-31 against the rules with `UInt8`
| program | now |
|---|---|
| a `Buf` taken apart: `[] => ..`, `c :: t => ..` (their `map` and `foldl`) | refused (desugar), Lean takes it |
| a byte list taken apart, with one more byte list as a parameter | refused (parser), Lean takes it |
| a byte list taken apart, with a `Buf` as a parameter | accepted, equal to Lean |

Both refusals are gaps, not wrong results. The `Buf` one goes with the lists of words in ARRAYS.md: the same rewriting as for bytes, reading with `bget`. Nothing built yet.
