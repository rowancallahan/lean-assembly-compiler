# The restricted level of RISC-V: a program in User mode cannot raise its own rights

Model: the Sail RV64 model the repository pins (`../deps/sail-riscv-lean-435`). Not edited.

Build (first time about 10 min after the model is built), then list the axioms:

    cd Testing/restricted && lake build && lake env lean Check.lean

## Statement 1 (`user_step`, Restricted/Theorem.lean)
One step (`try_step`) begun in User mode ends with the machine
* still in User mode, or
* in Machine mode, `mtvec` as before, `PC` = the model's `tvec_addr mtvec mcause`, or
* in Supervisor mode, the same with `stvec` and `scause`.

Every instruction word, exceptions and interrupts, direct and vectored mode.

## What it does not say
* Only steps that end `.ok`. A step that ends in a model error (failed assertion,
  `internal_error`) is not covered. We have not listed which states do that.
* `QuietHooks` is assumed: the model declares `plat_term_write`, `load_reservation`,
  `cancel_reservation`, `get_16_random_bits` as bare axioms, which could write any register.
  It is an assumption about the model, not about the state; no state can discharge it.
* One step. Nothing about many steps, or about what the handler does.
* Memory is not mentioned (that is statement 3, PMP).

## Not empty
`interrupted_runs` (a User state that traps) and `asleep_runs` (a User state that stays) show the
hypotheses can be met. Neither fetches an instruction: there is no witness yet that runs one.
`Restricted/Planted.lean`: wrong versions, proved false.

## Files
| file | content |
|---|---|
| Keeps.lean | "this computation writes no rights register", and the rules |
| Prims.lean | the Sail primitives; `QuietHooks` |
| Gen.lean | the tactic `keeps`, and a command that proves it for every function reached |
| Manual.lean | by hand: the mutual recursion, the page walk, `write_CSR`, `doCSR` |
| Execute.lean, Step.lean | runs the command; Step also has the trap |
| Theorem.lean | the step |
