# Plan: room below 1 MiB of code

Plan only, nothing built (2026-12-30). Compiler of 5d84c48b, 796,516 bytes = 199,129 instructions. **M** measured, **E** estimate. Expected with LISTS step 2: about 850,000 of 1,048,576. (799,856 bytes with growing lists, fe21d114.)

## What is large (M)
| stage | bytes | defs |
|---|--:|--:|
| rewriting before the types (`Dsg`: scopes, dots, fields, operators, lists, `fun`, loops, match) | 215,372 | 218 |
| parser | 117,524 | 126 |
| types stage: structures, enums, `Option` | 92,120 | 97 |
| lexer | 77,092 | 50 |
| ownership with frees | 127,040 | 95 |
| code generator | 62,920 | 87 |
| layout | 39,704 | 35 |
| number rule | 25,096 | 33 |
| names of Lean's library | 25,836 | 8 |
| texts, `Bytes`, rest | 13,448 | 24 |

No single def matters: the largest (`j9`, the table of names) is 20,964, the next 12,064. The four keyword tables together are 33,640. The last features cost 16 KB (texts) and 28 KB (lists).

## Which shapes repeat (M)
| shape | how often | bytes | share |
|---|--:|--:|--:|
| **"is there room?" before a push: a branch and a jump to the stop** | 18,073 | 144,584 | **18.2 %** |
| the push itself: the pointer moves (18,073), the word is stored (30,774) | | 195,388 | 24.5 % |
| `bget`, written out: 10 instructions | 1,791 | 71,640 | 9.0 % |
| push and at once the pop | 356 | 5,696 | 0.7 % |

## (i) Shrinking
| | bytes won | speed | proof work E | risk |
|---|--:|---|---|---|
| **A. One room check per def**, for the most it can need, instead of one per push | about 138,000 (144,584 less, E: the checks at the start of a def and at a list a little longer), **17 %** | faster (one instruction less per push that runs; E 5 to 10 %) | 2 to 3 weeks: 45 files speak about room (M), most by one lemma for a push | middle: the first version of this plan had a gap, see the last section |
| B. The stop is reached by a short branch: a small jump to it stands in front of every def | 62,000 (E from M: 16,372 checks lie near enough), 8 % | same | 1 week: the lemma for a push gets two cases | low |
| C. `bget` as a routine that is called | about 64,000 (one instruction instead of ten), 8 % | slower: 2 to 3 instructions more per `bget` | 1 to 2 weeks | low |
| D. Right operands of `bget`, `bpush` without a push | about 25,000 (`CODE_LIMIT.md`) | faster | 1 week | low |
| E. Shorter source (tables, common parts of stages) | 5,000 to 20,000 | same | every changed def has its proof | against "structure over size" |

**A in detail** and what it changes for the owner: last section. (`CODE_LIMIT.md`, step 1, was a change of the same kind: an operand that is not pushed has no check.)
**The risk:** the meaning with room (`svF`) must be tied to the meaning without it for every kind of expression again. The step before (one check for the first simple operands of a call) changed 13 files under `Nano/Run`, about 1,000 lines.
B is pointless after A; C and D add up with it.

**Lasting?** Yes: the gain is a share of all code, so later features cost a sixth less as well, on all three machines, and programs of users become smaller and faster too.

## (ii) Far jumps on RISC-V (corrected 2026-12-30: the limit of 2^21 output bytes is gone in fe21d114)
**Now.** `jal` reaches 1 MiB. Above that nano refuses (`g14`, and `262143` instructions in `g42`). Only calls and stops can be far, no jump inside a def.

| way | what is new | cost |
|---|---|---|
| two instructions (`auipc`, `jalr`); prototype on `keep_round1_codelimit`: programs of 1.10 and 1.33 MB ran correctly | one more kind of instruction: both translators know 15 kinds, and each kind has its proof on the RISC-V, ARM and x86-64 model | +1.3 % code, +3.1 % instructions (M, older compiler) |
| **a stop on the way**: a far call jumps to a `jal` that stands between two defs, and that one jumps on | no new instruction | one jump more per far call; not tried |

**What else then limits a program above 1 MiB:**
| target | limit | where |
|---|---|---|
| RISC-V | 2 MiB with one stop on the way, more with several | the code generator itself: 16,777,215 words |
| x86-64 | 262,144 RISC-V instructions, the same 1 MiB: a test in the translator (`JX86.lean`, `XImg.small`) | must be raised with the RISC-V limit. The jumps themselves reach 2 GiB. The length of the output is no limit any more |
| ARM | the translator takes calls up to 2^23 instructions away; the test `262143` stands in `JArmTop` too | must be raised as well |
| all | the text of a program has at most 2^20 bytes (frozen files) | nano's own text has about 350,000 |

Proof E: 2 to 3 weeks. The frozen files are not touched.
**My judgement changes:** before, far jumps won 9 %; now they double the room, for all three machines. They do not make anything smaller or faster, and a user's program under 1 MiB gains nothing.

## A wall that is gone
`Nano.Expr.SrcFacts` needed 12.4 GB of the 15 GB machine. It checks C's text def by def now: 1.6 GB, and that does not grow with C.

## Recommendation
1. **A**, if the owner agrees (next section): 850,000 down to about 700,000, and faster programs for everyone.
2. Far jumps, with a stop on the way, when nano passes about 900,000 again; not C.
3. D with A: both change what is pushed.
If the owner refuses A: far jumps first, B only if speed of building matters.

## For the owner: one room check per def
The definitions, old and new: PLAN_ROOM.md (it changes less than the table below says).
**What changes.** The stack grows down, the lists grow up, in one block. Before every push the code asks "is there room for 8 more bytes?" and stops with status -1 if not. Proposed: a gap of R bytes always stays free between the two, and only two places ask for it: the start of a def, and every place where a list takes memory.
**Why the lists must ask too** (missing in the first version of this plan): a check at the start of a def alone would be wrong. The def, or one that it calls, can make a list afterwards, and the list would take the room that the def counts on.
With the gap it is right: after the last check there are R free bytes below the stack, a body never has more than R bytes of open pushes, and after a call the stack is higher again.
R is a fixed number, 2,000 bytes (250 pushes, as a frame has at most 250 places). A def with more open pushes at once is refused; nano's largest has 87, the next 27 (M, 773 defs, widths counted by a small script).

| | present | proposed |
|---|---|---|
| in the code | a branch and a jump before 18,073 pushes of nano | none there; the checks at the start of a def (773) and at a list's memory stay, each with R in it |
| definition | `spaceC x inp = max 16 (Msp p inp)`; `Msp` is the least work size with which the run never meets "no room" | **the same words.** `Msp` looks at the runs of the meaning with room (`svF`): there a push asks now (`pairF`, `leafF`, `localF`); then the start of a def and `bpushF` ask, with R |
| headline and clean-stop theorems | | wording unchanged; they speak about `memoryNeeded`, whose value changes |

**What a user sees.** Programs are about a sixth shorter and somewhat faster. The reported memory grows by at most R = 2,000 bytes, once for the whole run and not once per def. The smallest programs now report a few hundred bytes, then about 2,000; a program with 1 MB of lists sees no difference.
A def with more than 250 open pushes at once, accepted today, would be refused (E: only written by a generator).
**Does the number stay right?**
* *Enough:* with at least the reported memory no run stops with -1. A theorem today (`no_room`), to be proved again.
* *Exact for the code:* with less, the code does stop with -1. A theorem too (`nano_stop_memory`). It stays true, because `Msp` is defined by the runs of the code that is made, not by an estimate.
* *What gets worse:* up to 2,000 bytes are asked for and not used.
**Test that would show a mistake:** the clean-stop test runs programs with exactly the reported memory and with 8 bytes less, on all three machines. New for this: a def that pushes much right after it, or a def that it calls, has made a list.
