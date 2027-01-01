# `NanoDoes` against nano's theorem

`NanoDoes`: `Restricted/Kernel.lean`. nano: `CompileCorrect` (`Spec/Alloc.lean`), `StartCorrect`
(`Spec/Top.lean`), `Cfg` (`Spec/Riscv.lean`), `C_correctLO` (`Nano/Main/RvTop.lean`).

**Found:** up to 47489fd `NanoDoes image` was FALSE (`Link/Refute.lean`, `not_nanoDoes`): no premise
said that the register `pmpaddr_n` exists, and every fetch reads it. Fixed in d9d4d8c. Nobody has
yet shown that the present version is true.

## The route

Do not apply `C_correctLO`: its statement is about a machine with other PMA regions, takes
`try_step 0 false` only and says nothing of the states on the way. Instead use the generic proof
under it (`JT.JTarget`, `Nano/Run/Target.lean`; `NanoMain.code_ok`, `Nano/Main/TopOn.lean`) with our
own machine: the real state, and a step that exists only if
the pc is in `decide`, the mode is Machine, `try_step n w` gives one result for all `n w`, and no
register or byte goes away. Every `Runs` of that machine has those facts at every state. No
statement of nano changes.

## Premises: what nano's `StartCorrect` asks, and where it comes from

| nano asks | here | state |
|---|---|---|
| `Cfg`: PMA region 0x80000000..2^32 | region from 0 (box.S writes the timer) | **missing**: step lemmas under `Mach`, copied from `Nano/Base/Riscv/Steps/Gen*.lean`; carried over to nano's simulation because a step is a function |
| `Cfg`: the rest (mode, misa, mstatus, pmpcfg 0, …) | `Mach`, the pmp premise | have |
| `Cfg`: `pmpaddr_n` present | premise since d9d4d8c | have |
| code at pc, aligned | `I.code`, `I.decide`; that these bytes are nano's output is clause 7 | need clause 7 |
| input loaded, ≤ 2^20 | `Holds inbuf (encode u p)`, ≤ 2488 bytes | have |
| registers a0–a3, sp | premises | have |
| work, output present; blocks in RAM, apart | premises and the image's numbers | have (arithmetic) |
| `returnInRam`: ra ≥ 0x80000000 | only `ra < inbuf` | **missing premise** |
| `returnOutsideCode` | only `ra < inbuf` | **missing premise** |
| `returnAbsent`: no byte at ra | our code is at ra | our machine's `observe` hides that byte |

**Asked of the owner of `Kernel.lean`:** add `0x80000000 ≤ (reg s 1).toNat` and
`(reg s 1).toNat + 4 ≤ I.decide.toNat`. The kernel's ra is 0x800000bc, decide is 0x80000210. It
only makes the assumption weaker.

## Conclusion, clause by clause

| clause of `NanoDoes` | from | state |
|---|---|---|
| 1. some run reaches `s'` with pc = ra | `code_ok` on our machine | after the laws of the machine |
| 2. it is the only run | `try_step` one result for all arguments (our step) | easy |
| 3. before the end: pc in `decide`'s code | our step's guard. The last state has pc = ra, outside | easy once 1 holds |
| 4. before the end: Machine mode | our step's guard | easy once 1 holds |
| 5. a next state, the same for all arguments | our step's guard; shown per instruction | in the step lemmas |
| 6. sp, gp, tp, s0–s11 kept | `KeptRegisters` | given |
| 7a. all other non-x registers kept | nano says `Cfg` again, nothing on the rest | our step's guard; shown per instruction |
| 7b. no register, no byte goes away | nano says nothing | same |
| 8. a0 = 0 | `code_ok`: status = 1 only for an empty output; `m` gives 24 bytes | given |
| 9. a1 = 24 | `outputLength` | given |
| 10. output = `m (encode u p)` | `code_ok` gives the meaning of nano's program `p` | **missing**: certificate `SemF p x = m x` |
| 11. memory outside output and work unchanged | nano's clause (addresses < 2^64), above that in `inv` | given |

## Not in nano's theorem at all

| | what | how |
|---|---|---|
| A. the bytes in `KernelImage.lean` are nano's for `Box/Program.lean` | `gen_kernel.py --check` runs nano; not Lean | kernel evaluation of `C.g41` on the AST of the program = the words of `decide` |
| B. that AST means the Lean `m` | nothing: nano's theorem links to Lean only through the expressions `emitXs` gives | certificate by `Testing/nano/v2self/cert/gen_cert.py` (made for nano's own source), or by hand: 7 definitions |

With A and B the parser and the source text are not needed: the AST is checked to give these bytes
and to mean `m`.

`Joint.nano_theorem` is not used: it adds the set-theoretic model, which `NanoDoes` does not ask.

## Estimate

About 1500–2500 new lines. My guess is 5–10 hours of work, builds included; it could be much more.
Risks, neither tried yet: kernel evaluation of the code generator (A), and using `gen_cert.py` on
another program (B).
