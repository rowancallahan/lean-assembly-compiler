# One room check per def: the definitions, old and new
Approved by the owner on 2026-12-30 (PLAN_SIZE.md, "For the owner"). **The code is built as a trial** (2026-12-31, on MEMORY-SHARE's d4be48ae, not proved, not regenerated): 707,832 bytes instead of 852,560, and 7 % fewer instructions when it compiles itself; it reproduces itself.

**The rule.** The stack grows down, the lists grow up. After every check, R = 2,000 bytes are free between the two. A def never has more than 250 words (2,000 bytes) pushed at once, so its pushes need no question of their own.

## 1. The meaning with room: two places change
| | old | new |
|---|---|---|
| start of a def (`defSF`, `defS`) | `H.top + 16 + 8 * (nl - p) ≤ sp` | `H.top + 16 + 8 * (nl - p) + R ≤ sp` |
| new memory for a list (`newS`) | `H.top + 8 * (capOf i + 2) + 8 ≤ sp` | `H.top + 8 * (capOf i + 2) + R ≤ sp` |
| a push (`leafF`, `leafS`) | `H.top + 8 ≤ sp`, else "no room" | **the same words**; a new theorem says that the answer is never "no" |
| a block used again (`takeS`, second case) | `H.top + 8 ≤ sp` | the same; the routine still asks |
| `Msp`, `spaceC`, `memoryNeeded` | the least work size with which no run says "no room" | the same words, other values |

PLAN_SIZE.md said that the question at a push goes out of the meaning. It is better to keep it there: the meaning then still says by itself that a push never runs into a list, and the proofs of all pushes that succeed stay as they are.

## 2. New: the most words that are open at once
`Dp` of an expression, its own result counted (`w` = its width):

| expression | `Dp` |
|---|---|
| number | 1 |
| variable of w words | w |
| `a op b` | max (Dp a) (1 + Dp b) |
| `if a cmp b then t else e` | max of Dp a, 1 + Dp b, Dp t, Dp e |
| `let x := v ; b` | max (Dp v) (Dp b) |
| fields, arguments e1 … en | max over i of (w1 + … + w(i-1) + Dp ei) |
| call | max (Dp of the arguments) (words of the result) |
| prim | max (Dp of the arguments) 1 |
| loop | max of the two sides |

**A def with `Dp` above 250 is refused** (new). The pass that checks the widths (`g53`) already goes over every node; it carries this number too.

## 3. The code
| | old | new |
|---|---|---|
| a push (`g21`, and once for a group in `g78`) | move the stack, compare, jump to the stop, store | move the stack, store |
| start of a def (`g38`) | move the stack, compare with the top of the lists, jump to the stop | the same with one instruction more: the compared number is 2,000 less |
| routine that takes a block (`g34c`) | compares the new top | the same with one instruction more; it takes the place of a word that is never run, so no routine moves |
| a routine written by hand that takes list memory (`ByHand/App.lean`, MEMORY_INTERFACE.md) | asks for its block | must ask for its block and R: the condition on such routines changes too |

## 4. The proof that a push never needs to ask
`sp0` is the stack after the check of the running def, `o` the open words, so sp = sp0 - 8 * o.
Kept by every step: **H.top + R ≤ sp0**.
* Start of a def: that is the new check.
* A list takes memory: the new top is at most sp - R, and sp ≤ sp0.
* A call comes back: the callee kept it for its own, lower sp0; so it holds for the caller.
* A push: o + 1 ≤ Dp ≤ 250, so H.top + 8 ≤ sp0 - 2000 + 8 ≤ sp0 - 8 * o = sp.
**Every other push, by reading the code (`g34a` .. `g35`):**
* The arguments of a call are in the caller's `Dp`; the callee's saved registers and places are in its own check.
* The routine that takes a block (`g34c`) pushes one word, the block, and **asks for it itself**, for new memory and for a block used again.
* The routine for a full list (`g34e`) moves the stack down by the 8 bytes that the push before it gave back: the two operands, which `Dp` counts. It saves the return address in a register. Its one real push is that of `g34c`.
* The routine that gives a block back (`g34b`) and the one that makes the empty heap (`g34d`) push nothing.
* The start code pushes nothing before it calls the last def, which has no parameters; that def's own check is the first one. The start code's own question (work of 240 bytes) stays.

The first version of the plan had only the check at the start of a def; the second line was missing.

## 5. Tests, before the proofs
On all three machines, each with exactly the reported memory (must finish) and 8 bytes less (must stop with -1):
1. a def that makes a list and then pushes 249 or 250 words; the same with the list made, or made longer, by a def that it calls; both also inside a loop;
2. Dp = 249, 250 accepted, 251 refused, for every line of the table in section 2;
3. a call at 240 open words of a def with a full frame of 250 places; 100 such calls inside each other;
4. a list that grows with 248, 249 and 250 words open (the routine pushes 1 word more and asks for it); a block used again there;
5. random programs with many open words: the code against the meaning.
Planted mistakes: R missing at the start of a def; R missing at a list; R = 1,992; limit 251; `1 +` missing for the second operand; the words of a call's result not counted.

## 6. What it costs
144,728 bytes less for nano (measured on the trial; 138,000 were computed). Up to 2,000 bytes of memory more for every program. All pinned numbers of least memory change.
