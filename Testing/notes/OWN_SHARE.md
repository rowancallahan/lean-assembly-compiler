# Reading one list in several places (tier 1): what is missing, with sizes

Base b23de890, 2026-12-29. **M** = measured, **E** = estimate. "List" is a `Buf` or an output `List UInt8`; the program's input may be read anywhere already. Every small program below is valid Lean, and
its value was compared with Lean's (`Testing/nano/memory/needs.py`). Bytes: `B2.bin` of a compiler with this change in the code but not yet proved. Each one compiles itself to the same bytes.

| | what | example | today | B2.bin (M) | proof lines (E) |
|---|---|---|---|--:|--:|
| | today | | | 726,840 | |
| **1, built** | a `let` gives a read-only list a second name | `def f (b : Buf) := let c := b; bget c 0 + bget b 1` | accepted now | | 1 and 2 together: 525 (M) |
| **2, built** | a pair or structure written as an argument | `rdo (b, 1) 0 + rdo (b, 1) 3` | accepted now | **1 and 2: 726,100** (740 less) | |
| **3** | a new pair or structure around a read-only list, in a `let` | `let q : O := { o with n := 3 }; rdo q 9 + rdo o 9` | refused | 726,976 (+876) | 300 |
| **4** | an `if` chooses which list is read | `let d := if n < 4 then b else c; bget d 0 + bget d 1` | refused | 731,020 (+4,044) | 800 |
| **5** | an owned list gets a second name, both only read | `let b := bpush bnew a; let c := b; bget c 0 + bget b 1` | refused | not built, +2 to 3 KB (E) | 800 |
| **6** | a def gives back one of its read-only lists | `def pick (b c : Buf) (n : UInt64) : Buf := if n < 4 then b else c` | refused | not built, +3 to 5 KB (E) | 1,500 |

**1 and 2 are OWN_BORROW.md. They are built and proved** (2026-12-29); "today" below means the compiler before them. Together they are smaller than today's code, because the search for kinds got simpler: a second name now simply stands for the first one.

## What 1 and 2 already give

All of these are refused today and accepted by 1 and 2 (M): a reader of a structure called twice; a reader that passes it on; read, then change; a loop that carries a structure or a pair, also `{ o with n := o.n + 1 }`
as its next state; `rdo { buf := b, n := 1 } 0` and `rdo ⟨b, 1⟩ 0`; a `let` for a field; a field passed on; a structure in a structure; one structure twice in a call; an output list in a structure.

Not with 1 and 2: a whole structure under a second name, `let p := o; rdo p 0 + rdo o 0`. The front end writes the structure out as a new pair, so this is 3.

Accepted today already: two readers in one call; readers in readers; loops (nested, swapped, with a self-call that is not last) that carry a read-only list; `match` on numbers around a list; a list next to an `Option` or a `Nat`; an `Option` of a structure with a list.

## Refused for another reason

* **A sum whose constructor has a list, beside one that has none** (`| full (b : Buf) | none`): nano would need a list to fill the unused place. Not a question of sharing.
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
* **Proof.** The machine code of an accepted program gives Lean's value, for 1 and 2 as for everything before (`nano_theorem`, unchanged statement).
* **As text against Lean** (`share.py`, in the gate's step `own`): 36 attacks refused, 13 of them new, through structures, sums, `Option` and `Nat`; 46 ordinary programs give Lean's value on RISC-V and ARM.
* 5 and 6 are more delicate than the others. In 5 the owner must keep still while the second name is in use. In 6 the caller must know which of its lists came back. 5 is in the random test, 6 is not.

## Recommendation

**Build 3 as well:** `{ o with n := 3 }` in a `let` is ordinary, and it costs less than 1 and 2 save. **Leave 4, 5 and 6** for tier 2, or until a real program needs them. Each has an easy way out: put the `if` outside, use the first name, read inside the `if`.
