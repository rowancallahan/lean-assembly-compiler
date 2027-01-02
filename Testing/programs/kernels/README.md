# Testing/programs/kernels: small user-style programs for nano

UNPROVEN glue and test data. 28 scalar programs in nano's current subset (checksums, hashes, PRNGs, codecs, number
theory on the math library, sort / search / sieve / DP on a `Buf`), each with input → output cases, and the same
programs in the spelling one would write first (`natural/`). Results and what they say about missing features:
`Testing/notes/KERNELS.md`.

| file | what |
|---|---|
| `NAME.lean` | a kernel. Header: `-- NAME: what it computes`, optional `-- lib: math` (prepend `Nano/Lib/Math.lean`), `-- wanted: …` (FEATURE_BLOCKERS rows it had to work around, or `none`), `-- case (hex): IN -> OUT` lines |
| `natural/NAME.lean` | a natural spelling of kernel `-- of: K` (uses K's cases); `-- wanted:` names the feature it uses |
| `ref.py [--fill]` | independent Python models: checks every `OUT` (default) or rewrites it (`--fill`, after adding a case as `IN -> ?`) |
| `run_kernels.py [WORKDIR] [NAME …]` | runs everything, prints the two tables, exit 1 on any difference |

`run_kernels.py`: every kernel is compiled by B2 (RISC-V) and GA_arm (AArch64), B2's code is translated by JX86
(x86-64); every case runs on `qemu-riscv64`, `qemu-aarch64` and natively (x86-64), and under Lean (`#eval m IN` on
Prelude + the same file). All outputs must equal `OUT`. A compiled output that differs from Lean's is printed as
`MISCOMPILE`. `TARGETS=rv,arm` drops x86 (needed on a non-x86-64 host). The natural spellings must be accepted by Lean
and give `OUT`; whether B2 accepts them is recorded (accepted ones are compiled and compared too).

Gate: `KERNELS=1 Testing/scripts/main_checks.sh` (step `kernels`; SKIP without `KERNELS=1`). About 25 s.

New kernel: write `NAME.lean` with `-- case (hex): IN -> ?` lines, add a model to `ref.py`, run `ref.py --fill`.
