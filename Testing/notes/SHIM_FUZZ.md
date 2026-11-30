# SHIM-FUZZ: review and QEMU differential fuzzing of the two shims (UNPROVEN glue)

Base: `e00c89f` (keep_round1_final-green). Files: `Testing/nano/v2self/run/shim/{shim_rv.c,shim_arm.c,SHIM_EXPLAINED.md}` (changed),
`Testing/nano/v2self/fuzz/{shim_robust.py,shim_edge.py,shim_workedge.py}` (new). No change to `Spec/`, proofs or trusted models.
Not done: the Spec checked out here (`e00c89f`) does NOT yet contain `returnInRam`/`returnAbsent`; I read them from
`origin/build-slot-6-halt3` (`Spec/Top.lean`, `Halted`, `CompileCorrect` with `Halted`).

## Environment
The brief says qemu-riscv64/qemu-aarch64 are in `/usr/bin`; in this container they were not (nor `aarch64-linux-gnu-gcc`, nor Lean).
I installed `qemu-user` and `gcc-aarch64-linux-gnu` with apt and Lean from the GitHub release (no denial). The Lean reference
needs **v4.34.1** (`lean-toolchain`); with v4.29.0 (what `fuzz/README.md` and `setup/box.sh` say) `lake build Nano.Main.Sem` fails in
`Nano/Lexer/Lex2Sound.lean:1387,1700` (unsolved goals). With 4.34.1 it builds (sail-riscv-lean 51c635c as `../deps/sail-riscv-lean`).
`armfuzz.py` calls `qemu-aarch64-static`/`qemu-riscv64-static`; I put symlinks to the non-static names on `PATH`.

## 1. Review: bugs found and fixed (both shims)
Found by `fuzz/shim_robust.py` against the ORIGINAL shims (22 of 74 checks failed), fixed in this branch (74/74 pass):
1. **Empty code file** (or a directory, or an unreadable file) was executed: the zero-filled mapping is run, SIGILL (rc 132/-4) instead of a clear refusal. Now exit 2.
2. **Code length not a multiple of 4** (5, 6, 7, 4093 bytes ...): the trailing bytes were silently dropped and the run exited 0. Now exit 2.
3. **Silent wrong input on a read error**: stdin closed (`<&-`) or a directory (`< .`): `fread` returns 0, `ferror` was never checked, the program ran on EMPTY input and exited 0 with a plausible but wrong output. Now exit 2 (`ferror` on code file and stdin).
4. **RV return-address alignment**: `ra` (the instruction after `jalr`) was 4-aligned only by luck of the compiler's code layout (the asm block can contain 2-byte RVC instructions; `StartCorrect.returnAligned` needs `ra % 4 = 0`). The asm block is now `.option norvc` + `.balign 4`. (`work` is also 16-aligned now; the contract needs 8.)
5. ARM: `"cc"` added to the clobber list (the code uses `subs`; GCC's AArch64 back end adds it implicitly, so this is hygiene, not a found failure).
No change to: the status codes, limits (code <= 4 MiB, input <= 2^20, output 2^21, work 2^30), exit codes 1/2/3, stderr status line.
Reviewed and found fine: register clobbers (RV `ra,s1,t0-t6,a4-a7`; ARM `x5-x17,x19,x30`; `s1`/`x19` are in `KeptRegisters`), bounds (`IN+1`/`CODE+1` read, `a1 > OUT`/`a1 < 0` check after the call), exit 3 on a failed write (`/dev/full`, closed stdout), cache flush after the write, mmap flags.
Not changed, documented: on macOS an error exit leaves `pthread_jit_write_protect_np(0)` on (the process exits anyway); `a0 == 1` is not checked to imply `a1 == 0`; output overflow past `out[]` by code that violates the contract (>2^21 bytes) is not caught (the code returns -2 instead for accepted programs; every output length 0..2^21 tested below).
The Spec mismatch (`returnInRam`, `returnAbsent`, `inRam`, `configured`) is documented field by field in `SHIM_EXPLAINED.md` §9.
Pre-existing, unrelated to the shims: `arm/test_arm.sh` (NANORUN=1) gives 73 OK and 1 FAIL, "checked-in translator binaries differ":
`arm/rv2arm_arm.bin` (sha256 8012…) is not what the oracle `rv2arm.py` gives on `arm/rv2arm_rv.bin` (c154…), identical with the old and new shims; `rv2arm_rv.bin` itself matches. Not touched.

## 2. Differential fuzzing (RV vs ARM vs Lean reference)
Pipeline per program (`fuzz/armfuzz.py`, existing; `nanogen.py` + mutation; edge-biased inputs: empty, 1 byte, 0x00, 0xFF, 37x0xFF, 512 bytes, random 2..255, and with p=1/4 one 64 KiB+ input):
B2 compile under nanorun and RV code `B2.bin` under `qemu-riscv64 shim_rv`; `B2_arm.bin` (ARM-B2) under `qemu-aarch64 shim_arm` (its code must equal B2's, also for rejected programs);
run under `qemu-riscv64 shim_rv` and nanorun; translate with the ARM translator (must equal oracle `rv2arm.py`), run under `qemu-aarch64 shim_arm`;
reference = `semrun_batch.lean` (`Sem κC`, Lean 4.34.1) on inputs <= 4096 bytes; longer inputs: ARM vs RV only.

| seeds | programs | B2 accepts | compile ARM-B2 == B2 | RV qemu == Lean ref | ARM qemu == Lean ref | ARM run == RV run | translator == oracle | mismatches |
|---|---|---|---|---|---|---|---|---|
| 201, 202 (N=1500 each) | 3000 | 822 | 3000 | 4570 | 4570 | 5950 | 822 | 0 |
| 203, 204 (`BIG=1`, N=600 each) | 1200 | 873 | 1200 | 6875 | 6875 | 7184 | 873 | 0 |
| total | 4200 | 1695 | 4200 | 11445 | 11445 | 13134 | 1695 | **0** |
Plus 1293 runs (per architecture) where the code returned -1 (out of work memory) at the shims' 1 GiB while the reference is OK; RV, ARM and nanorun agree on all of them, but the output is NOT compared with the reference: a resource limit, not a result.
My unverified guess: each `put` allocates a fixed 2 MiB buffer and a large fuel (e.g. 238) needs more than 1 GiB (the minimal example: `m15` of seed 101: fuel 238, empty input, -1 even at 2000 MiB under nanorun). These are 22 % (662/2961) and 19 % (522/2793) of the reference-compared runs in seeds 201/202 and 1.5 % in seeds 203/204, so long-fuel programs are covered thinner than the counts suggest.
Crashes, timeouts, traps: none. (Mutation-sensitivity of the harness was not measured.)

### Edge sizes (`fuzz/shim_edge.py`, 608 runs = 296 per architecture + 8 refusals each)
The 8 examples (count sum maxbyte reverse upper hex rle fib) compiled by B2 under RV and by ARM-B2 under ARM (equal code), inputs of 0, 1, 2, 3, 255, 256, 4096, 65535, 2^20-1, 2^20 bytes in four patterns (zeros, 0xFF, random, ramp), compared with a Python model and with each other: **0 mismatches**.
This includes outputs of exactly 2^21 bytes (`hex`/`rle` on 2^20 bytes, the contract's output limit) and 2^20+1 bytes of input, which both shims refuse with exit 2.
### Work-block boundary (`fuzz/shim_workedge.py`)
Shim variants with an exact work size: `hex` on 2^20 bytes needs exactly 16777376 bytes (`reverse`: 16777344) on RV and ARM alike; one 16-byte step less gives status -1 (exit 1, no output), the minimal size gives output identical to the 1 GiB run. No off-by-one at the work top.
### Shim robustness (`fuzz/shim_robust.py`, 74 checks per run; original shims: 52 ok / 22 FAIL, fixed shims: 74 ok)
No/extra arguments, missing file, directory, empty and odd-size code (exit 2); code exactly 4 MiB ok, +1 and +4 bytes exit 2; input 2^20 ok, +1 exit 2; statuses 1, -1, -2, 2, 3, -3, 1000 (only 0/1 write output, others exit 1); output length 0, 5, 2^21 ok, 2^21+4096 and -1 exit 1; `/dev/full` (5 bytes: exit 3; 0 bytes: exit 0; failing status: exit 1), stdout opened read-only (exit 3), closed or directory stdin (exit 2); garbage and all-zero code die with SIGILL (never exit 0).

## Reproduce
```
export PATH=<dir with qemu-{riscv64,aarch64}-static symlinks>:~/.elan/bin:$PATH   # Lean 4.34.1; lake build Nano.Main.Sem
python3 Testing/nano/v2self/fuzz/armfuzz.py 201 1500 /tmp/w/a201      # and 202; BIG=1 ... 203 600 /tmp/w/a203
python3 Testing/nano/v2self/fuzz/shim_edge.py /tmp/w/edge 1
python3 Testing/nano/v2self/fuzz/shim_workedge.py /tmp/w/we /tmp/w/edge hex
python3 Testing/nano/v2self/fuzz/shim_robust.py /tmp/w/rob            # SHIMS=<dir with old shim_*.c> to test another version
```

## Not started (handed to HALT)
Coordinator tasks 4 (fixed point and diverse double-compiling), 5 (RV/ARM cross-compile byte comparison) and 6 (minimal single-file `shim_min`) were received after the work above and NOT started; nothing of them is in this branch.
