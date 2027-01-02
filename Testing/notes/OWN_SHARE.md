# Reading one list in several places (tier 1): what is missing, with sizes

Base b23de890, 2026-12-29. **M** = measured, **E** = estimate. "List" is a `Buf` or an output `List UInt8`; the program's input may be read anywhere already. Every small program below is valid Lean, and
its value was compared with Lean's (`Testing/nano/memory/needs.py`). Bytes: `B2.bin` of a compiler with this change in the code but not yet proved. Each one compiles itself to the same bytes.

| | what | example | today | B2.bin (M) | proof lines (E) |
|---|---|---|---|--:|--:|
| | today | | | 726,840 | |
| **1, built** | a `let` gives a read-only list a second name | `def f (b : Buf) := let c := b; bget c 0 + bget b 1` | accepted now | | 1 and 2 together: 525 (M) |
| **2, built** | a pair or structure written as an argument | `rdo (b, 1) 0 + rdo (b, 1) 3` | accepted now | **1 and 2: 726,100** (740 less) | |
| **3, built** | a new pair or structure around a read-only list, in a `let` | `let q : O := { o with n := 3 }; rdo q 9 + rdo o 9` | accepted now | **1 to 3: 726,972** (+872) | 330 (M) |
| **identity rule, built** | the same, written out | `let q : O := ⟨o.buf, 3⟩; rdo q 9 + rdo o 9` | accepted now | **728,584** (+1,048 on 727,536, the merge with the Option work) | 354 (M) |
| **4** | an `if` chooses which list is read | `let d := if n < 4 then b else c; bget d 0 + bget d 1` | refused | 731,020 (+4,044) | 800 |
| **5** | an owned list gets a second name, both only read | `let b := bpush bnew a; let c := b; bget c 0 + bget b 1` | refused | not built, +2 to 3 KB (E) | 800 |
| **6** | a def gives back one of its read-only lists | `def pick (b c : Buf) (n : UInt64) : Buf := if n < 4 then b else c` | refused | not built, +3 to 5 KB (E) | 1,500 |

**1, 2, 3 and the identity rule are built and proved** (2026-12-29; 1 and 2 are OWN_BORROW.md); "today" below means the compiler before them. 1 and 2 together are smaller than today's code, because the search for kinds got simpler: a second name now simply stands for the first one.
The rule of 3: each field goes to its own slot, and a read-only list only into a slot that is read-only too. So `let (p, q) := (n, b)` may give `n` away to be written and share `b` to be read, if they are two lists.
**The identity rule (built with 3's gap):** a structure written out in a `let`, `let q : O := ⟨o.buf, 3⟩` (also `{ buf := o.buf, n := 3 }` and `O.mk o.buf 3`), reaches this check with a call of an identity helper around **each field** (`@b o.buf`), and the parameter of that helper is an owner.
So in a list of arguments or fields, and as the next state of a loop, the call of a def with one argument that gives back exactly its parameters stands for its argument; the program's own such defs count too. B2.bin 728,584, +1,048 (M); the proof grew by 354 lines (M: 1,249 added, 895 removed).
On the merge with step B of the code generator (1c2ca5bc, 693,656 bytes) B2.bin is 694,788 bytes: all sharing rules together cost 1,132 there.
Not covered: `let c := i b` with an own def `i`, one call as the whole value of a `let`, still takes `b` as an owner would. Way out: `let c := b`.
"Read-only" means a parameter that the def only reads. In the def that made the list, `let q : O := { o with n := 3 }; rdo q 9 + rdo o 9` is still refused: that is 5. Way out: `rdo { o with n := 3 } 9`, or do it in a def with the parameter `o : O`.

## What 1 and 2 already give

All of these are refused today and accepted by 1 and 2 (M): a reader of a structure called twice; a reader that passes it on; read, then change; a loop that carries a structure or a pair, also `{ o with n := o.n + 1 }`
as its next state; `rdo { buf := b, n := 1 } 0` and `rdo ⟨b, 1⟩ 0`; a `let` for a field; a field passed on; a structure in a structure; one structure twice in a call; an output list in a structure.

With 3 also: a whole structure under a second name, `let p := o; rdo p 0 + rdo o 0` (the front end writes the structure out as a new pair), `{ o with .. }` in a `let`, also twice, nested, or as the state of a loop.

Accepted today already: two readers in one call; readers in readers; loops (nested, swapped, with a self-call that is not last) that carry a read-only list; `match` on numbers around a list; a list next to an `Option` or a `Nat`; an `Option` of a structure with a list. Since the dead-arm repair (1c2ca5bc) a `none` of such an `Option`, or a sum value that leaves such a field out, is refused: nano has no list to put in the empty place (`TypSpec.zeroW`). The type is still fine when every value is `some`.

## Refused for another reason

* **A value that leaves out a list of its type**: `none` of an `Option` that holds a list, or `none` of `| full (b : Buf) | none`. nano would need a list to fill the unused place. Not a question of sharing. Lean accepts such programs: 54 of the 4,038 compared ones were lost this way (M). **A wish:** it will be common, `Option Buf` is the plainest case. Way out today: a structure with the list and a number that says whether it counts.
* `let c : Buf := o.buf`: a `let` takes no type `Buf`. Leave the type out.
* `rdo (if k < 4 then o else p) 0` for structures needs 4 and 3 together, inside the `if`. Way out: put the `if` outside, `if k < 4 then rdo o 0 else rdo p 0`.

## How often

Every program in the repository was written for today's nano, so none of them is refused. What can be counted is where the forms could be used (M; a library function counts once for each tool that has it):

| | programs | defs | take the input | take another list | only read one | these also carry unchanged numbers | list in a pair or structure | `let` renames a list |
|---|--:|--:|--:|--:|--:|--:|--:|--:|
| `cli/tools` | 46 | 744 | 548 | 156 | 31 | 8 | 0 | 0 |
| `drivers/nano` | 7 | 84 | 73 | 19 | 6 | 3 | 0 | 0 |
| `kernels` (without the 5 that use the math library) | 23 | 84 | 65 | 32 | 3 | 1 | 0 | 0 |

So the need does not come from these programs. Nobody has put a list into a structure there, and until now nobody could have read it twice. The 12 defs in the sixth column are where a structure would shorten a parameter list.

## Could a wrong value come out?

* **Rules.** Random programs (syntax trees with words, lists and pairs, names used again on purpose) run twice: as Lean means them, and with writes in place and freed blocks. A set of rules that accepts a program with two different results is wrong.
  About 203,000 programs; 1 and 2 together, then each of 3, 4 and 5 added alone, then all: **0 wrong** (M). The control, without the checks on read-only names, has 4,581. The 23 attack programs: 0 accepted by any of them.
  How good is that test? Three planted mistakes (the second name may write; a def may give back a read-only list as its own; a lent list is not looked at again after the other arguments) show up in 51, 20 and 1 of
  240,000 random programs, so small runs would miss them. The attack programs find all three at once (19, 2 and 11 of 36 programs). The guarantee is the proof.
* **Code.** The changed stage against the rules, for 1 and 2: 24,000 programs. The stage accepts nothing that the rules forbid and loses nothing that today's compiler accepts (M). It refuses one program that the rules allow:
  a self-call that is not last gets a new list, and the search then makes that parameter an owner (as today). For 4 it also refuses 2 of 9,000.
* **Proof.** The machine code of an accepted program gives Lean's value, for all that is built here as for everything before (`nano_theorem`, unchanged statement).
* **As text against Lean** (`share.py`, in the gate's step `own`): 77 attacks refused, through structures, `{ o with .. }`, sums, `Option`, `Nat` and loop states; 72 ordinary programs give Lean's value on RISC-V and ARM. The three planted mistakes are found by 22, 2 and 11 attacks. Two more are aimed at one line each: a read-only slot that takes an owned list (found by 8 attacks), and any call taken for an identity (found by 3).
  With 3: 240,000 random programs, 8,881 accepted, 0 wrong. With the identity rule, and identity calls put into the random programs: 240,000, 12,530 accepted (828 only by this rule), 0 wrong; without the write check 7,066 of 71,787 wrong.
* 5 and 6 are more delicate than the others. In 5 the owner must keep still while the second name is in use. In 6 the caller must know which of its lists came back. 5 is in the random test, 6 is not.

## Not built: 4, 5 and 6

They wait for tier 2, or until a real program needs them. The way out: for 4 put the `if` outside; for 5 use the first name; for 6 read inside the `if` and give back the number.

## Two names with one code

nano finds names by a hash, so could it take one buffer or one def for another? No. A def or a variable is found by its hash, but then compared letter by letter, and this is proved: `v8_lookup` (defs), `v7_lookup` (variables), `t17_eq` and `t200_ok` (the stages before the parser); a hash that says "different" is never wrong.
The table of Lean's own names (`j10`, NameC.lean) keeps hashes only. There a hit always means **refused**, never "the same name" (`j10_sound`), so the 0.06 % of names that hit by accident, for example a def `o51`, are lost but not confused. Tested in `attacks.py`, w06 to w08.
