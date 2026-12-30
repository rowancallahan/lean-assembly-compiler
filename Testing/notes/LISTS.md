# Lists as Lean writes them

Branch `keep_round1_lists`, base 3ead5591. **Step 1 (reading) is built; steps 2 to 5 are a plan.** **M** = measured, **E** = estimate.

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
2. **Building.** `e :: r`, `r ++ q`, `[]` as a result. The def gets one more parameter, the output so far: `e :: r` is `put o e` and then `r`; `f t ++ [b]` is `put (f .. o) b`. Every list is written once, in linear time.
3. **Pieces:** `take`, or a view with an end. 26 of 46 tool files have loops up to an end before the end of the list (M, by text search); a view that always ends at the end does not replace those.
4. **`UInt8` as a type** (`b == 10`, `\| 10 :: t`, `def up (b : UInt8) : UInt8`). Idea: a row of the types stage, as an enum, so that `b + 1` cannot be taken for a `UInt64`. Not examined in detail.
5. `x.map f`, `x.filter p`, `x.foldl f a` with a named def: one loop written per use. Needs 4.
6. `match t with` inside a body, `a :: b :: t`, two lists at once.

What stays out: lists of anything but bytes, `fun` as an argument, `reverse`, views in structures, recursion that Lean proves by a measure.

## Ownership and freeing
A view never outlives its list: every use of `t` names the list itself, so the last use of a view is a use of the list, and the stage frees it after that. A view cannot be stored, returned or put in a field; in step 2 returning `t` copies its bytes into the output.
A def's first `List UInt8` is the input and a built list is written `Bytes`, as before; a def used for both is written twice.
