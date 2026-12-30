# Plan: more than 62 constructors, more constant text, places of unnamed lists

Compiler of 5d84c48b, 796,516 bytes. **M** measured, **E** estimate.

**Sections 1 and 2 are built** (+880 bytes in the compiler). What came out differently from the plan:
* **Constructors: 255 at most.** The proof of the zeros of a constructor (`t314_ok`) goes through its numbers one by one; 255 is one byte. Up to 62 any order of the cases, above it the order of the declaration.
* **Texts: 126,** as many as one byte names; two bytes were not needed for the tools that asked.
* **One text: 32,672 bytes** (M; 1,021 calls inside each other, the parser's limit). **All together: about 100,000** (M: 126 of 800, 4 of 26,176; 3,276 blocks of 32 bytes and texts: what the parser's store holds).
* **Not solved: many constructors with fields.** A value has places for the fields of all constructors, and every case that names a field takes that many again: 61 constructors, 27 of them with together 33 fields, each case written out, need 1,289 places (M); a def has 250. With one field in every constructor 13 are accepted and 14 need 282 places (M).
* Tests: `Testing/nano/enumnative/many.py`; planted mistakes `order` (optionnative) and `open` (texts). `why` names each limit.

Section 3 is a plan only.

## 1. More than 62 constructors
**Where the limit comes from.** While the types stage reads a `match`, it keeps one number per open match whose bits say which constructors had their arm. The rule itself (`TypSpec.arm`) keeps a list; only the line `62 < cs.length` is there because of the code.

| way | bytes E | proof E | what is refused |
|---|--:|--:|---|
| two numbers | 1 KB | 150 lines | more than 126 |
| a list of bits, one number for 64 constructors | 2 KB | 300 lines | nothing, but every open match has a part of its own length: the stage's stack changes its form |
| **above 62: the arms stand in the order of the declaration** | 0.5 KB | 150 lines | a big `match` in another order; `_` at the end is fine |

**Recommended: the third.** The number then counts instead of marking. No new upper limit. Nothing that is accepted now is refused. An error text of `why` names the rule. The hidden `match` for texts is in order anyway.
Other limit behind it: a `match` is a chain of comparisons, so an enum with n constructors costs n steps; the code of a def must stay below 1 MiB.

## 2. More constant text
Two limits of today: 62 texts (section 1 takes it away) and about 7,900 bytes together (M: 7,936 accepted, 7,968 not).
**Why.** The hidden def of `puts` writes one `let o := "w o a b c d;` for 32 bytes. A name in a def is never given a second place, and a def has 250.
**Way.** Nested calls take no place: `"w ("w (.. o a b c d) e f g h) ..`. The rule writes the opening parts first, then the numbers in the same order as now.

| text (M) | `let`s, now | nested |
|---|--:|--:|
| 1,600 bytes | 12,180 | 13,132 |
| 7,936 bytes | 56,532 | 61,444 |
| 32,000 bytes | refused | 244,932 |
| 60,800 bytes | refused | refused (the parser's limit on nesting) |

Cost: +8 % code for texts; nano itself about the same size (E: under 300 bytes). Proof E: 100 to 150 lines in `StrSound` (whole tokens, length) and `StrVal` (the bytes); the kernel proofs per program need no change of method.
One text could then have about 40 KB (E: the nesting is the limit; I would measure it), all texts together what the code limit allows: a text costs 7.7 bytes of code per byte.
The names of the hidden constructors have one byte; above 126 texts they need two (E: 40 lines).

**Together:** 1 and 2 are one batch, E: 2 days, +1 KB. Trusted text gets shorter by the `62` and longer by the rule about the order.

## 3. Places of unnamed lists
**Now.** A list without a name must be freed, so the ownership stage gives it a name. For `bget (bpush bnew a) 0` it writes: let the list be p; let the result be q; free p; q. New names always take new places. M: 260 such expressions in one def take 781 places, 3 each; at most 250 are allowed, so about 80 are possible. Before lists were freed there was no such limit.
**Can a place be used again? Yes.** When the expression is over, p and q are out of scope. The checker (`w33`, `w35` in `Erase.lean`) today demands that a new place is written for the first time; the weaker demand "is not in scope now" is what the frees need, and `w34` already computes it.

| step | what | E |
|---|---|---|
| a | the finder (`Drop.lean`, not trusted) goes back to the old counter when the expression is over | 20 lines |
| b | the checker: `w34 = 0` instead of "never written" | under 200 bytes |
| c | proof: a value read is the one of the last `let` in scope, also if the place had another value before | 200 to 400 lines in `DropP`; **the risk**: the present proof may use in more places that a new place has one writer; I have not read all of it |

Result: the 260 expressions take about 4 places instead of 781 (E). No rule that a user sees changes.

**Not in this plan, but the larger case:** two arms of an `if` or `match` never run together, but the parser gives their `let`s different places. An interpreter with 40 arms hits the 250 for that reason, not because of lists. That is the parser's rule (`ParSpec`, trusted) and its proof (about 60 files `ParInv*`): E one to two weeks. Before deciding I would count how many places of real programs (awk, sed) could be shared.
**The limit of 250 itself** is what one load instruction can reach (2,048 bytes from the frame). A larger frame needs two instructions for far places: more code everywhere in the proof of the code generator. Not recommended.

## Order
1 and 2 together first (users meet them: messages of tools), then 3 (a to c), then the count for the shared arms.
