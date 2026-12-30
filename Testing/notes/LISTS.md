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
A view never outlives its list: every use of `t` names the list itself, so the last use of a view is a use of the list, and the stage frees it after that. A view cannot be stored, returned or put in a field; in step 2 returning `t` copies its bytes into the output.
A def's first `List UInt8` is the input and a built list is written `Bytes`, as before; a def used for both is written twice.

## Step 2, building: the plan (nothing of it is in the compiler yet)
A def whose result has `::`, `++`, `[e]` or a bare `t` gets one more parameter, the output so far, `%o`. It is written once, from left to right, and has one owner.

| the user writes, at a place that gives the result | the parser gets |
|---|---|
| `e :: R` | `let %o := put %o e; R` |
| `A ++ R` | `let %o := A'; R`, where `A'` is `A` written behind `%o` |
| `[]` | `%o` |
| `g a t` | `g a %n %x (%i + 1) %o` |
| `t`; a name `y` | one copy, byte by byte, behind `%o` |

A call from outside gets a new empty list.

### Grammar
    R  ::=  Q  |  E :: R  |  A ++ R  |  if c then R else R  |  let y := e; R  |  let y := A ++ R; R  |  match u with | p => R ..  |  ( R )
    A  ::=  [E, .., E]  |  Q
    Q  ::=  []  |  [E]  |  g args  |  y  |  t  |  ( Q )  |  if c then Q else Q
    E  ::=  b  |  a number  |  w.toUInt8  |  ( u ).toUInt8

`R`: the result of a def, its arms and branches, the body of a `let`. `Q`: every other place, so an argument, the left side of `++`, a branch of an `if` in parentheses. `( u ).toUInt8` only in an `R`. `g`: a def that builds a list; `y`: a list; `w`: a `UInt64` variable; `u`: a `UInt64` expression.
In `let y := A ++ R` the list ends with a `Q`. nano is meant to refuse `(E :: R) ++ R` with the parentheses, and `m` cannot take its own list apart.
The difference between `R` and `Q` is an old limit: nano refuses a `let` inside the value of a `let` or inside an argument.

### Refused, valid in Lean
* `let r := f t; ..` inside `f`: every level would keep its own output. Measured: out of memory at 70 bytes with 1 GiB. The case `let r := f t; e :: r`, `r` used once and last, is to become `e :: f t`.
* `f t (b :: a)` with a list `a` that the program built: a full copy for every byte. Measured: 2.5 s for 3,000 bytes. `f t (a ++ [b])` is fine (`put a b`), and so is `rev t ++ [b]`.
* `b + 1` as an element (`UInt8` is no type yet, step 4), two or more elements in a `Q`, lists of anything but bytes.

### Where nano could read something else than Lean
* `(5 - 7).toUInt8` is 0 in Lean (a `Nat`); `put o (5 - 7)` writes 254 (**M**). So the element is bound first, `let %v := 5 - 7; put %o %v`, and nano refuses that.
* `300 :: t` is the byte 44 in both.
* **A shift behind a numeral.** Lean reads the parts of a `++`, and a `let` value without a type, without knowing that they are bytes. `[1] ++ [(c >>> 4).toUInt8]` and `let z := [1, (c >>> 4).toUInt8]; ..` are refused by Lean, `1 :: (c >>> 4).toUInt8 :: y` is fine (**M**: 33 forms with 18 expressions each). nano refuses every shift behind a numeral element there.
* **A `let` with numerals only.** `let y := [10]; ..` is open in Lean until something decides, and a later shift by a number decides for `Nat`; `let z := [] ++ []` stays open. nano wants a byte, a name or a call in such a list.
* `b.toUInt64 + 1 :: t` and `f t[b]` are refused by Lean; `b :: x ++ y` is `(b :: x) ++ y`.
* Line breaks (asked Lean's parser: 7 expressions, 8 contexts, every token at the columns 0 to 13): `::`, `++`, `[`, `,`, `]` and the word behind them may stand at any column. Only the arguments of a call have the column rule that nano checks already.

### Measured on the target, written by hand (1 MiB of input)
`e :: f t`, `f t ++ [e]`, a copy of `t`: about 0.5 s each, in 128 MB of work memory. More than 2^21 bytes of output stop the program with -2, as before.

### The rules as a prototype
They run, without code and without proof, and are not on this branch yet. 65 cases by hand and 9,600 random programs with the last version, two thirds of them spoiled: 0 wrong accepts, 0 wrong values. Earlier versions had wrong accepts of the two kinds above; the random programs found them. About half of the right programs are refused, many of them by older rules (arithmetic on numerals only, a program whose `m` is just `x`).
