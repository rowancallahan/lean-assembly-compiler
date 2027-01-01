<!-- SPDX-License-Identifier: Apache-2.0 -->
# (b): 200,000 random 32-bit words

`gen_fuzz.py SEED START COUNT OUT`: `COUNT` 16-byte slots (`CSR.md`'s own layout,
`probe_kernel.S` unmodified), each one random 32-bit word followed by `ecall`. Deterministic -
`Random(f"{seed}:{index}")` per word, so any index's word can be reproduced without replaying the
whole stream. **No kernel patch, one `down()` call per word** - the same answer `MEM.md` already
gave to this file's own design question: a trap (or a successful run into the following `ecall`)
always returns to Machine mode on its own, so one 64 KiB window (4096 slots) is one QEMU boot,
and 200,000 words is 49 boots (`seed="rvfuzz"`, words `0..200703`, the last 704 unused).
`run_fuzz_batch.py` drives one boot; `results/fuzz_causes.json.xz` is all 200,000 `mcause`
values, compressed (the full `(cause, mtval)` pairs regenerate from the seed and `gen_fuzz.py`
without needing to store them).

**All 49 boots finished; no crash, ever.** `mcause` histogram, out of 200,000:

| `mcause` | meaning | count |
|---|---|---|
| `2` | illegal instruction | 106,218 |
| `5` | load access fault | 33,660 |
| `7` | store/AMO access fault | 32,948 |
| `8` | `ecall` reached: the random word executed with no fault | 24,375 |
| `1` | instruction access fault | 2,642 |
| `4` | load address misaligned | 110 |
| `0x8000000000000007` | **machine timer interrupt** - the program never trapped on its own | 39 |
| `3` | breakpoint (`ebreak`, by luck) | 8 |

The one category worth a second look is the timer interrupt, since it means the random word
didn't trap *at all* on its own, for a full fifth of a second - the time-slice mechanism, not the
trap mechanism, is what got the processor back. All 39 disassemble the same way: a compressed
conditional branch or jump to its own address (`beqz a4,0x0`, `bnez a1,0x0`, `j 0x0`, ...), taken
because the condition register happens to be `0` (`P`'s registers start zeroed). A tight
self-loop is exactly the case the slice timer exists for, and it caught every one of them within
one slice - this is the preemption mechanism being exercised for real, not a new finding.

Nothing in 200,000 words got out of the window, corrupted a register the harness didn't expect,
or survived past its own slice unaccounted-for. The remaining open question from `MEM.md` (`sc.w`
at a misaligned address with no reservation not faulting) did not recur here by chance, since
these probes have no paired `lr.w`/`sc.w` sequences at all - still open, still needs the Sail
reference simulator, not covered by this pass.

Not done: registers other than the all-zero default `P` gives (a second pass with `MEM.md`'s own
corrected, fully-populated register wrapper would reach code paths - memory-form instructions
with a real base address, mostly - that an all-zero register file can't).
