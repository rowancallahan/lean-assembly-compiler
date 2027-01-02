# SHRINK: making the compiler smaller, measured, not built

Measured on `keep_round1_enumall` b3ffaba42 (731,184 B, 2026-12-28) on whole self-compiled compilers (fixpoint each time).

`bpush` and `bget` are written out at every use (48 and 40 bytes); the desugaring stages (`t…`) use them 497 and 544 times. With a one-line def in between
(`def p (o : Buf) (a : UInt64) : Buf := bpush o a`) and calls of it in those stages:

| in the `t` defs | size | self-compile |
|---|--:|--:|
| **`bpush`** (decided) | **−21.2 KB** | **+0.9 %** |
| `bpush`, and `bget` in defs over 800 bytes | −35.4 KB | +2.5 % |
| `bpush` and `bget` | −40.2 KB | +11 % |
| `bpush`, also in the families `l`, `v`, `o`, `g` | −30.2 KB | +1.4 % |

* The programs that nano compiles do not change, so they stay as fast. The rules do not change, so the accepted set stays.
* The `bget` rows are only for the case that size forces it.
* Do it after the buffer fields, as both change `Typ.lean`. It is a mechanical rewrite of the text.
* **Not known:** how much of the proofs has to change. An idea to try first: `attribute [reducible]` on the new def, so that `simp` still sees `bpush`.
* Where the bytes are: 131 defs are new since green 0fdf1c30, 136.5 KB; the largest are `t343` 5.9, `t161` 5.0, `t253` 4.8, `t228` 4.7 KB. Repeated expressions in the parser
  (`bget x (d11 + bget x 3 + 0)`, 35 times) would give about 3 KB each at most, but touch its proofs.

## Built (2026-12-28, `keep_round1_optionbuild`)

`def t26 (o : Buf) (a : UInt64) : Buf := bpush o a` in `Dsg.lean`, used by every `t` def (`Dsg.lean`, `Typ.lean`): 740,380 to **718,464 bytes, −21,916** (711,492 with `keep_round1_batch_natbuf` merged).
* **Proofs:** `attribute [reducible] t26` is enough for `simp`; only `rw` and hand-written copies of the code had to spell `t26` (about 130 replaced words, no new lemma). The source builders drop the `attribute` line.
* **Speed:** `speed.py` cannot see this change: its inputs use no sugar, so the `t` stages pass them through and the counts are equal to the digit. On programs with sugar (M):
  the natural kernels +0.06 %, `examples_syntax` +0.21 %, 405 probe programs +0.01 %, worst single file +0.32 %. The +0.9 % above was measured before the scans `t350`, `t351`.

## Next: the code generator (2026-12-28, prototypes on 65ea538e, 742,008 bytes; C, H and B are built, see the end)

Each row is a changed `Gen.lean`, compiled by itself to the fixpoint; the unchanged compiler, compiled by it, still writes the old B2.bin. "Instructions" = the self-compile in RISC-V instructions (2,445 M before).

**Where the bytes are.** Stages: Dsg 215,188 (29 %), Par1 119,916, Typ 97,980, Lex2 76,904, Gen 71,284, Own 67,596, Lay 40,596, Num 25,472, NameTab 22,120, NameC 4,148.
Kinds of code: room checks 178 KB in 14,936 places (push 114,924, group 63,492; the third word of each is a jump of its own to the out-of-memory code), group operands 117 KB (locals 65,456, constants 51,880), `bget` 60,200,
pops into locals 48,300, the store of a push 38,580, right operands 33,784 and the reload of t0 after them 22,536, `if` 41,204, arithmetic 23,984, `bnew` 21,000, epilogues 19,608, jumps 19,724, `bset` 18,504, prologues 15,744, calls 13,484, `bpush` 10,464.

| | change | bytes | instructions | proof work (estimate) |
|---|---|--:|--:|---|
| C | a value of w words is popped with one move of t6, not w | −7,876 | −0.8 % | about 150 lines: `popN` and its length `3 * w` |
| H | `bpush` in `Gen.lean` through one def, as `t26` in `Dsg.lean` | −7,312 (on B+C) | +0.3 % self-compile, programs unchanged | below 100 lines |
| B | after a value, t0 holds the top of the stack: no reload before an operation, a pop, an epilogue, `bsize`; `bget` puts its result in t0 | −33,552 (on C) | −6.9 % | 600 to 900 lines: one more fact in `EVHwS` and `EVHS`, about 35 lemmas |
| G | `bget` of a local buffer with a leaf index: straight into registers | −10,676 (on B+C) | −4.0 % | 250 to 350 lines |
| F | `x + c`, `x - c` with 0 < c < 2048 as `addi` | −6,264 (on B+C) | −0.9 % | 100 to 200 lines |
| A | a room check is `addi; blt`: the branch goes to one jump word in front of the def (4 KB reach; else the old form) | −55,400 (on B+C) | 0 | 700 to 1,000 lines: a template's length then depends on its place (`lnV`, `lnT`: 270 lines name a length), the exit has one more step |

B+C: **700,580 (−41,428), −7.6 %**. A+B+C: **645,180 (−96,828), −7.8 %**; x86-64 1,350,432 → 1,267,195 (B+C) → 1,198,006 (A+B+C); ARM 701,380 → 659,924 → 662,756 (A gains nothing there: JArm joins the check and its jump already).
* **Same behaviour:** B+C and A+B+C: 120 runs with the same status, output and least memory to the byte (`memcheck.py`), and 60 programs of `grpmem.py`. Every room check stays, so `svF`, `stF` and `memoryNeeded` need no change.
* **A needs `blt`, not `bltu`:** the ARM translator has no atom for `bltu` alone and refused the whole program. Work addresses are below 2^63, so the answers are the same; the proof needs that bound.
* **B, width 0:** every shape is at least one word wide (`Sh.width_pos`), so `nres ≥ 1`, and a tuple has at least two parts; the proof needs it as a hypothesis (Gen refuses `nres = 0`).
* **Kernels, x86-64** (`kpad.py`, idle machine, 2026-12-29): B+C −3.8 % (geometric mean), worst bsearch +3.9 %, hamming −7.3 %, wc +0.5 %, fnv1a −8.6 %.
  **An earlier table here was wrong** (hamming +16 %, wc +11 %, fnv1a +7 %). Same binaries; two more series of these three kernels, variants interleaved, also show B+C faster (hamming −5.5 and −6.1 %, wc −4.0 and −4.4 %, fnv1a −11.4 and −8.9 %).
  The hot loop of hamming (`upopl`) alone: B only takes instructions away (31 → 27) and is faster at all 8 alignments tried; nops put into it make it slower, so it is not bound by store-to-load forwarding.
  What spoiled the first series is not known; it had one sample per position and ran while other test runs were stopped with SIGSTOP.
  **How it was measured:** `kpad.py` (deleted, last at 197694670) on an idle machine (variants in turn, 16 code positions, best of 3 rounds each); a slowdown counts only if it comes back.
* **Not worth it:** `bget` through a def in the source (+2.5 to +11 %); repeated expressions in the parser (3 KB each); the name table (22 KB; other hashes would change which names are refused).

## Built: C and H (2026-12-29, `keep_round1_optionbuild`)

| | commit | bytes | self-compile, M instructions |
|---|---|--:|--:|
| before | | 742,008 | 2,444.7 |
| C | 68d7df042 | 734,104 | 2,425.5 |
| H | d26b903e9 | 726,840 | 2,429.0 |

* `memcheck.py`: 120 runs with the same status, output and least memory to the byte; `speed.py`: worst +1.4 %.
* **C:** `popSlot`, `popG`, `popN` in `Templates.lean`. **H:** `g83 := bpush`, `attribute [reducible]`; every hand-written copy of the code in the proofs has to say `g83` too, else elaboration runs out of memory.

## Built: B (2026-12-29)

727,404 (with the rule for identity functions by kind) to **693,876 bytes, −33,528**.
* **The fact:** `TopR w s` (`EVSDefs.lean`): after a value of w ≥ 1 words, t0 (x5) = the word at t6. It is a part of `EVHwS`, `EVHS`, `EVHtS` and `DefXS`, so callers get it after a call too.
* **A new template** has to end with its result in t0; `Fin1S`, `Fin2S`, `Fin3S` ask for it. A template with an operand may use t0 instead of a load.
* **Who gives it up:** `lenT` goes through t0, `bgetT` uses a4 for the buffer, the epilogue copies through t1 and stores the top word from t0 (`copyS`), `popN` stores t0 first.
* **Width 0:** no check in Gen. A part of a tuple or of an argument list has at least one word: `TyL.cons` asks `k ≠ []`, the parser's shapes give it (`Sh.kinds_ne`), `OkL` carries it to `pairX`.
* **Proofs:** about 130 lines more in all, not the 600 to 900 of the estimate.
