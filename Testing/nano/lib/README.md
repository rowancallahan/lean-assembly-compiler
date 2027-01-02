# Testing/nano/lib: tests of the nano math library (`Nano/Lib/Math.lean`)

UNPROVEN glue, like the other runners. The library and its proofs: `Nano/Lib/`; the design and the route analysis:
`Testing/notes/PRELUDE_MATH.md`.

| file | what |
|---|---|
| `calc.lean` | driver program: op byte + three 64-bit arguments (little-endian) → 8-byte result; ops 1–11 = the library's functions |
| `math_diff.py [SEED] [NL] [WORKDIR]` | the differential test (below); `NOSEM=1` skips the `Sem` column |
| `MathE2E.lean` | from `bridge/`: `lake env lean --load-dynlib=.. ../Testing/nano/lib/MathE2E.lean` (the library: first lines of the file): `emitXs` accepts every library program, `ProgCkN`/`ProgCkE` true |
| `examples/*.lean` | small programs that use the library (`-- input` / `-- expect` lines as in `v2self/examples/`) |

A program uses the library by being appended to it: `cat Nano/Lib/Math.lean prog.lean | grep -v '^--' > prog.src`
(the compiler takes no comments). The examples are kept out of `v2self/examples/`, whose scripts compile each file
on its own.

## math_diff.py

For every case (edge values per op, plus `NL` seeded random cases per op, default 12; 728 cases at the defaults):
the output of calc compiled by B2 and run on `qemu-riscv64`, compiled by GA_arm and run on `qemu-aarch64`, the
proved semantics `Sem` (`v2self/fuzz/semrun_batch.lean`), Lean's `#eval` of the same program (Prelude + Math + calc),
Lean's own definition (`min`, `max`, `UInt64.pow`, `Nat.gcd`, `Nat.sqrt`, `UInt64.log2`, `BitVec.cpop`,
`BitVec.clz`, `Nat` `*` `^` `%`) and a Python model must all be equal. Lean's `UInt64.pow` recurses on the exponent,
so that column is only computed for exponents < 4096 (52 of the 728 cases skip it; the other columns still apply).
Then each example: RISC-V, ARM, `Sem`, Lean `#eval` and the `-- expect` line must agree. Exit 1 on any difference.

Run by `Testing/scripts/main_checks.sh` (step `mathlib`, with `SEED`), together with `lake build NanoLib`, the
axiom check of the eleven `NanoLib.*` theorems and `MathE2E.lean`.
