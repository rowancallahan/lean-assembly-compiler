# Plan: room below 1 MiB of code

Plan only, nothing built (2026-12-30). Compiler of 5d84c48b, 796,516 bytes = 199,129 instructions. **M** measured, **E** estimate. Expected with LISTS step 2: about 850,000 of 1,048,576.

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
| **A. One room check per def**, for the most it can need, instead of one per push | about 138,000 (144,584 less, E: 773 checks at the start of a def a little longer), **17 %** | faster (one instruction less per push that runs; E 5 to 10 %) | 2 to 3 weeks: 45 files speak about room (M), most by one lemma for a push | middle, see below |
| B. The stop is reached by a short branch: a small jump to it stands in front of every def | 62,000 (E from M: 16,372 checks lie near enough), 8 % | same | 1 week: the lemma for a push gets two cases | low |
| C. `bget` as a routine that is called | about 64,000 (one instruction instead of ten), 8 % | slower: 2 to 3 instructions more per `bget` | 1 to 2 weeks | low |
| D. Right operands of `bget`, `bpush` without a push | about 25,000 (`CODE_LIMIT.md`) | faster | 1 week | low |
| E. Shorter source (tables, common parts of stages) | 5,000 to 20,000 | same | every changed def has its proof | against "structure over size" |

**A in detail.** The code generator computes for every def the largest number of open pushes (a sum over the tree, about 40 lines) and asks once at the start of the def, where it already asks once. A def then needs its worst case even on a path that would need less, so the *memory needed* that nano reports changes (E: by less than 1 KB per nested call, less than 1 % of a normal run). It stays exact for the code that is made.
**For the owner:** `spaceC` keeps its name, but its definition changes, as with the last such step (`CODE_LIMIT.md`, step 1: an operand that is not pushed has no check). The wording of the headlines does not change. The numbers in the clean-stop test do.
**The risk:** the meaning with room (`svF`) must be tied to the meaning without it for every kind of expression again. The step before (one check for the first simple operands of a call) changed 13 files under `Nano/Run`, about 1,000 lines.
B is pointless after A; C and D add up with it.

**Lasting?** Yes: the gain is a share of all code, so later features cost a sixth less as well, on all three machines, and programs of users become smaller and faster too.

## (ii) Far jumps on RISC-V
**Now.** `jal` reaches 1 MiB. Above that nano refuses (`g14`, and `262143` instructions in `g42`).
**Way.** A jump that is too far becomes two instructions (`auipc`, `jalr`). Only calls and stops can be far, no jump inside a def. A prototype existed on `keep_round1_codelimit`: +1.3 % code, +3.1 % instructions, programs of 1.10 and 1.33 MB ran correctly.

| | |
|---|---|
| room won | up to 2 MiB for RISC-V: twice the room. But see x86 |
| frozen files | not touched. `Main/CleanStop.lean` says an output has at most 2^21 bytes: that is the next wall |
| RISC-V proof | the lemma for a call and for a stop get a second case; the machine step for `auipc` is new (E: 2 to 3 weeks; `jal` is mentioned in 72 files, M, most of them only use the lemma) |
| ARM | the translator must know the pair `auipc`, `jalr`: one more shape and its proof. Its own far branches exist in `GenArm`, which is not proved |
| x86-64 | the translator needs the same new shape; its jumps reach far. **But its code is 1.83 times as long (M), so x86-64 hits 2^21 bytes at 1,144,000 bytes of RISC-V code: only 9 % above today's wall** |
| speed | E: 3 % slower RISC-V for a compiler above 1 MiB, none below |

So far jumps alone win only 95 KB for the x86-64 compiler, three to four features, and a longer trusted path. To go further the owner's `2 ^ 21` would have to change.

## A wall that comes earlier than both
`Nano.Expr.SrcFacts` needs 12.4 GB (M, at 768,804 bytes) of the 15 GB machine: it proves facts about nano's whole text in one process. It must be cut into parts as the numeral check was (E: 2 days), before or with LISTS step 2.

## Recommendation
1. Cut `SrcFacts` first: small, and the next large feature may not build without it.
2. **A**: it brings 850,000 down to about 700,000, makes nano faster, and pushes the x86-64 wall away as well. The owner must agree to the changed definition of the memory needed.
3. D next (faster too), C only when room is short again. Far jumps not now.
If A is refused by the owner: B, 62 KB, changes no definition of memory.
