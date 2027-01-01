# Testing/startwitness: the theorems' start conditions can be met

Every machine theorem says "for every state with `StartCorrect` (and `LoaderMaps`)". Here such states are built.

| file | theorem | says |
|---|---|---|
| `Common.lean` | `Room`, `room_of` | the layout conditions; every correct start has them |
| `Riscv.lean`, `X86.lean`, `Arm.lean` | `*_start_iff` | a correct (and loaded) start with a given `pc`, call, code and input exists **exactly if** `Room` holds |
| same | `*_start_exists` | for every code, input (below 2^64 bytes), output length and work length that fit the RAM window there is one |
| `EndRv.lean` | `rv_premises`, `rv_headline_applies` | the premises of `JointCloseRV.nano_theorem_rv` that speak of the state can be met for every accepted text whose sizes fit |
| `EndRv.lean` | `ex1_runs` | a program compiled by nano (`ex1`, input [5]) runs on a built state and leaves its output. **One hypothesis, `hy`**: the parser's run, checked natively only |
| `Riscv.lean` | `riscv_return_two`, `riscv_odd_refused` | one whose return address is 2 mod 4, with two-byte instructions there (the whole run: `compileC_returns_two`, `../membound/OnRv.lean`); none returns to an odd address |
| `EndX86.lean` | `copy_runs` | no hypothesis: the hand-written copy program on x86-64, every input, with a `nop` at the return address |
| `Riscv.lean`, `X86.lean`, `Arm.lean` | `*_return_exists`, `*_return_nop` | for every four bytes there is one with them **at the return address**; one with an instruction (`nop`) there |

`Room` is the clauses of `StartCorrect` that do not mention the state.

`./check.sh` (x86-64, RISC-V, ARM; about 35 s with built models) and `./check.sh rvend` (builds the RISC-V headline first).
Models: `../deps/sail-riscv-lean-435`, `../deps/kraken`, `../deps/code-verification`, as for the headline theorems.
Axioms: the three standard ones; the RISC-V files also the Sail model's pinned ones (`Testing/scripts/review_axioms.txt`).

Not done: a run of nano's own output on x86-64 or ARM (needs the translator's run on `ex1`'s code, and `hy`).
The x86-64 machine is the PROPOSED Spec file `Testing/x86/Spec/X86/Kraken.lean`.
