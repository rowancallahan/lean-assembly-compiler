# CODE_LIMIT: room for programs above 1 MiB of code

Branch `keep_round1_codelimit`, base `keep_round1_wave1` @ bf30b4fa. **Phase 1: measured and prototyped, nothing proved, no compiler
source changed.** Tools: `Testing/nano/v2self/codelimit/` (`size_split.py`, `estimate.py`, `proto_far.py`).

## Where the bytes go (RISC-V code)

| | self_X, 742,336 B | B2.bin, 644,972 B |
|---|--:|--:|
| read a local and push it (5 words) | 31.1 % | 31.6 % |
| short constant and push (5 words) | 21.6 % | 21.8 % |
| buffers: `bget`, `bset`, `bpush`, `bnew`, `bsize` | 15.1 % | 15.4 % |
| arithmetic | 7.1 % | 7.2 % |
| `if`: compare | 6.1 % | 5.8 % |
| write a local | 5.4 % | 6.0 % |
| frames: def entry and exit | 5.6 % | 5.0 % |
| 64-bit constants in expressions (17 words + push) | 3.7 % | 2.9 % |
| jumps | 1.6 % | 1.6 % |
| calls | 1.3 % | 1.2 % |
| input byte, loop head, fuel, `len`, start | 1.3 % | 1.4 % |

* **Pushing is the cost, not constants.** self_X has 21,264 pushes of 4 words. Two of the four words are the stack check:
  170,112 B, 22.9 % of the program (it is spread over the rows above).
* A 64-bit constant is **17** instructions, not 16. self_X has 706, 69 different; 382 of them are inside `bnew`.
* The largest def is 17 KB. So jumps inside a def never get near 1 MiB; only calls and the jumps to the two stop stubs at the start do.
* Kernels (crc32, base64, isort, sieve: 1.9 to 3.5 KB) look the same, with more weight on frames, `bnew` and the start code.

## Options

Bytes: counted on self_X's code. Run time: C compiling itself, RISC-V instructions (12.7 % of them are pushes). Lines: my estimates,
from the sizes of the files and earlier commits involved (x86 back end proof; `blt` on ARM 151 lines, on x86 95).

| | bytes saved on self_X | run time | proof lines (shared / RISC-V / ARM / x86) | limit gone? |
|---|--:|--:|---|---|
| a1 constants, length by value | 30,064 (4 %) | about −2 % | 300 / 0 / 300 / 0 | no |
| a2 one constant area | 41,808 (6 %) | not estimated | 600 / 200 / 300 / 200 (data in the code) | no |
| b push through one helper | 255,168 (34 %) | **+25 %, over the limit** | 1,000 / 0 / 200 / 0 | no |
| **c far jumps, only when needed** | −9,692 (grows 1.3 %) | +3.1 % | 400 / 1,400 / 300 / 50 | **yes** |
| d1 no push when the right operand is a local or a constant | 117,032 (16 %) | faster, not measured | 1,500 / 0 / 200 / 0 | no |
| d2 one stack check per def | up to 170,112 (23 %) | up to −13 % | 3,000+ / 0 / 200 / 0; changes the memory-bound proofs | no |

## Recommendation: c, then d1

Gen writes a jump word that keeps its whole displacement, and each back end makes its own machine jump from it.
* RISC-V: a new last pass writes `jal` when the target is near and `auipc x16; jalr` when it is 240,000 instructions away or more.
* ARM: compare and jump are fused into one `b.cond` only when the target is near. **`b.cond` reaches ±1 MiB, not ±128 MiB**, and every
  stack check uses it, so native ARM has the same limit today.
* x86-64 is translated from the same RISC-V-shaped words, so it has the limit too. Only its size test changes.

Why this one: it removes the limit once, Gen's templates and the proofs that run them keep their shape, and later features add
nothing. a1, d1 and d2 only buy time. d1 is the best next step, because the x86 output limit below comes soon.

## Prototype (no proofs)

| | before | with c |
|---|--:|--:|
| self_X, RISC-V | 742,336 B | 752,028 B |
| self_X, x86-64 | 1,407,953 B | 1,426,280 B |
| C + ARM back end, ARM code | 651,624 B | 684,592 B (+5 %) |
| C on C's old source, RISC-V instructions | 2,085 M | 2,150 M (+3.1 %) |
| the same, ARM under qemu, 3 runs each | 3.09 to 3.24 s | 3.26 to 3.43 s (about +6 %) |

* Fixpoints hold: C on RISC-V, self_X on x86-64 (native), C + ARM back end on ARM (qemu).
* Same output as today: on 753 `.lean` files under `Testing/`, old and new C give identical results (432 accepted, 321 rejected).
* Above 1 MiB: self_X padded to 1,095,396 B and to 1,333,460 B of RISC-V code compiles self_X correctly on RISC-V and ARM; the first
  also passes its x86-64 fixpoint. Out-of-memory stops from the 1.33 MB program give status −1 at five memory sizes.
* Far jumps cost 4 B each: 3,682 at 1.10 MB, 10,547 at 1.33 MB (3 % of the code). Below 960,000 B there are none.

## Which limits come next

1. **x86-64 output, 2 MiB.** The output buffer holds 2^21 bytes. x86 code is 1.9 times the RISC-V code, so self_X stops at about
   **1.10 MB of RISC-V code** (padded: 1,095,396 B gives 2,052,565 B; 1.33 MB is stopped with status −2). The number 2^21 is in the
   statements of `Main/CleanStop.lean` (`out.length ≤ 2 ^ 21`), so raising it is the owner's decision. Without that: d1, or 8-bit
   displacements on x86 (−312,126 B, 22 %), which the decoder in `Testing/x86/Spec/X86/Kraken.lean` does not read today.
2. **Certificate build memory.** `Cert.Defs55`, `Expr.SelfSrc` and `Main.SelfC` peak at 12.6 to 12.9 GB of 15 (BUILD_SPEED.md). If that
   grows in step with C's source, about 15 % more source fills the machine. The x86 back end is not in these modules. Not measured here.
3. Work memory: self_X needs between 512 and 576 MiB, and the padded one the same; the x86 runner gives 896 MiB.
4. Defs: 516 of 2,048.
5. Source text, 2^20 bytes (owner's): self_X is 188,463 B. At 4 bytes of code per byte of source, the 2 MiB output limit comes first.

## Open points

* `rv2arm` (the older ARM route, not in a headline theorem) reads RISC-V bytes. Proposal: it rejects programs that contain far jumps.
* RISC-V needs a new step lemma for `auipc` on the Sail model, and a target with blocks of 1 or 2 words, like the x86 one.
* STRICT_GAPS.md, named in the task, is not on this base; its size section was not read.
