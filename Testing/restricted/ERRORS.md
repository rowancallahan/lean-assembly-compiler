# When a step ends in a model error (and the statements say nothing)

Found by reading the model (`../deps/sail-riscv-lean-435`), not proved. There is no theorem that
a User step never ends in an error.

| error | causes a User step can reach | condition on the state that rules it out |
|---|---|---|
| `Unreachable` | a register is read that the state does not hold | every register present |
| `OutOfMemoryRange` | a fetch or load of a byte that PMA and PMP allow but `mem` does not hold | `mem` defined wherever they allow access |
| `Assertion` | about 190 functions have `sail_assert`; most are vector code and name printing. Also: PMA rules for atomics, PMP `NA4` with a grain, page walk and `satp` mode, `try_step`'s own hart-state checks, trap to Supervisor without Supervisor mode | none found short of one per assert |
| `User` (`internal_error`) | taking a trap whose `mtvec`/`stvec` has a reserved mode (bits 1:0 = 2 or 3); HTIF access with HTIF off; bad `satp` mode; acquire/release forms on unsuited accesses | `mtvec`, `stvec` mode 0 or 1; the rest per case |
| `User` (`reserved_behavior`) | configured as fatal: reserved `vtype`; PMP `R=0,W=1` and `CBIE=2` are CSR writes, not reachable from User | |
| `User` (`not_implemented`) | `load.rl`, `lr.rl` encodings | |
| `Exit` | unmatched cases of generated pattern matches (e.g. a vector-crypto form in `execute`) | |

The reserved `mtvec` mode matters most: there the model has no trap, so statement 1 is silent.
Hardware cannot hold that value if only CSR writes set `mtvec` (the model legalizes them).
