# fuzz_e2e: nano vs real Lean 4.34.1, end to end (UNPROVEN test glue)

Random programs in nano's fragment are compiled with `B2.bin` (RISC-V code, run under `nanorun`), the machine code is run
(`nanorun` and, with `QRV=1`, real `qemu-riscv64` + `shim_rv.c`), and the output bytes are compared with Lean's
`#eval m [input]` on `Nano.Main.Prelude` + the same source. `arm.py` compares native AArch64 (`native_arm/GA_arm.bin`
under `qemu-aarch64`) with the RISC-V result.

Setup used: Lean 4.34.1 toolchain, `lean -o /tmp/claude-0/ol/Nano/Main/Prelude.olean Nano/Main/Prelude.lean`,
`cc -O2 Testing/nano/v2self/run/nanorun.c -o /tmp/claude-0/nr/nanorun`, `riscv64-linux-gnu-gcc -static .../shim_rv.c -o /tmp/claude-0/shim_rv`,
apt `qemu-user gcc-riscv64-linux-gnu gcc-aarch64-linux-gnu`. B2 needs >120 MB work memory (`MB=1024` for compiling).

| file | what |
|---|---|
| `gen.py` | typed generator: UInt64 `+ - * &&& \|\|\|`, `<<< k`/`>>> k`, `rd`/`len`, `if` on `<`/`==`, `let`, pairs (nested, pair-valued `if`, pair-returning defs), lists (`put`), Buf (`bnew bpush bset bget bsize`), helper calls, fuel loops (let/if/pair-let in the body), Nat literal comparisons, fuel `len' x` |
| `fuzz.py SEED0 N [NIN]` | compile + run + Lean batch compare (`QRV=1` adds real qemu-riscv64) |
| `arm.py SEED0 N` | native ARM vs RISC-V |
| `prims.py` | per-primitive grids on edge values (0,1,2,255,256,2^32±,2^63±,2^64-1,..) and hand-written edge cases |
| `nano.py` | glue; `probe.py`, `census.py`, `rejstat.py`: acceptance probes |

Generator rules learnt by probing B2: numerals must be <= 2^64-1; a `let` cannot be an operand of `+ <` etc.; shifts need a numeral
right operand; `/ % ^^^ > <= >= !=` and Nat arithmetic are rejected.
Classification: `same` = equal bytes; `nano_rejects` = B2 gives empty code; `lean_rejects` = nano accepts, Lean does not
(numeral-typing differences, already known: see LEAN_DIFF.md M-classes); status -1 (out of work memory) is skipped.
