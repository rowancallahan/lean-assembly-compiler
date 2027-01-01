# CODE_LIMIT: room for programs above 1 MiB of code

Branch `keep_round1_codelimit`, measured on bf30b4fa, merged with `keep_round1_wave1` @ 26ce131e. Step 1 (d1, this page) is built.
**Status: all steps of `main_checks.sh` up to the RISC-V headline pass on the tree merged with 26ce131e (ARM, x86-64 and RISC-V
included). The root step failed in the test module `SelfInQuiet` (stale generated list); fixed, its rerun passes.**

## Step 1 (d1): no push for a simple right operand

The right operand of an arithmetic operation or an `if` comparison is loaded straight into register t1 when it is a constant or a
one-word local. Before, it was pushed (4 words, two of them the stack check) and popped again.

| same source, old and new compiler | before | after | |
|---|--:|--:|--:|
| self_X (compiler + x86 back end), RISC-V | 742,336 B | 653,496 B | −12.0 % |
| self_X, x86-64 | 1,407,953 B | 1,238,327 B | −12.0 % |
| the compiler alone (B2) | 644,972 B | 568,016 B | −11.9 % |
| pushes in self_X | 21,264 | 17,179 | −19.2 % |
| the compiler on its old source, RISC-V instructions | 2,085 M | 1,803 M | −13.6 % |

* Fixpoints hold on RISC-V, ARM and x86-64; the 8 `rv2arm` cross-checks pass.
* 753 `.lean` files under `Testing/`: 431 accepted by both compilers with the same status and output on 4 inputs each, 321 rejected
  by both, no difference. One (`p417`) was not compared: neither compiler finished it in 6,500 s.
* Least work memory, 560 files: 1,084 runs need less, 532 the same, none more. This is a test, not a proof.

## For the owner's review: changed definitions in the headline's closure

The text of the headline and clean-stop theorems is unchanged. The generic ones (`nano_theorem`) hold for any compiler and do not
reach these definitions. The ones for a target do, because they name `compileC` (closure tool on `nano_theorem_rv`: `leafR`, `rightS`,
`rightF`, `sv`, `svF`; not `st`/`stF`, which are listed for completeness). `compileC` sets the memory that `memoryNeeded` reports, so
that value gets smaller; it is still the exact least memory of the emitted code. The rule is one sentence: **an operand that is not pushed has no
room check.**

New definitions (`Nano/Run/NdSem.lean`, `Nano/SelfHost/Bridge/SemX.lean`):
```
def leafR : Nd → Option (Env → UInt64)
  | .const v => some (fun _ => v)  | .loc s 1 => some (fun env => env s)  | _ => none
def rightS (b : Nd) (S : SemW)  : SemW  := match leafR b with | some V => fun env _ H => some ([V env], H) | none => S
def rightF (b : Nd) (S : SemWX) : SemWX := match leafR b with | some V => fun env _ H => .ok ([V env], H)  | none => S
```
Changed lines. In `svF` (`stF`: the same two `if` lines, with `ifTF`):
```
bin,          old: pairF 1 (svF K fsX a) (svF K fsX b)              new: pairF 1 (svF K fsX a) (rightF b (svF K fsX b))
if, signed <, old: pairF 1 (localF s 1) (localF s' 1)               new: pairF 1 (localF s 1) (rightF (.loc s' 1) (localF s' 1))
if, others,   old: pairF 1 (svF K fsX a) (svF K fsX b)              new: pairF 1 (svF K fsX a) (rightF b (svF K fsX b))
```
In `sv` and `st`: the same lines with `S` for `F` (`pairS`, `localS`, `rightS`).

The theorems that tie `svF`/`stF` to the language meaning (`MainConv*.lean`, `MainBridge*.lean`) are proved again with the same
strength: same premises, same conclusions; where a statement spells out the operand pair it now says `rightS`/`rightF`.

One listed audit theorem has a new number, because it states the exact memory of a small example: `AuditSpace.spaceC_ex1_eq`,
16777328 → **16777320** bytes.

## Step 2: far jumps (prototype, no proofs)
(The prototype is `Testing/nano/v2self/codelimit/proto.py OUT 0 far` at 197694670; deleted after that.)

A call or a jump to a stop stub reaches 1 MiB at most. Prototype: a last pass writes `auipc; jalr` instead of `jal` when the target is
240,000 instructions away or more. ARM has the same limit (`b.cond` reaches ±1 MiB). Before d1 it cost +1.3 % code and +3.1 %
RISC-V instructions, about +6 % time on ARM; programs of 1.10 and 1.33 MB ran correctly. `rv2arm` should reject such programs with
an error.

## Which limits come next

1. **x86-64 output, 2 MiB** (owner). The buffer holds 2^21 bytes and the number is in `Main/CleanStop.lean`. x86 code is 1.9 times the
   RISC-V code, so self_X hits it at about 1.10 MB of RISC-V code, soon after the jump limit.
2. **x86-64 8-bit displacements** (owner): −22 % x86 code before d1 (−312,126 B), but the decoder in
   `Testing/x86/Spec/X86/Kraken.lean` does not read them.
3. **Build memory, 15 GB machine: this limit was hit first.** At 417 definitions `Expr.SelfSrc` was killed at 13.8 GB, because the
   numeral check of the whole compiler ran in one kernel process (about 2.4 GB per 100 definitions). It now runs in modules of 64
   definitions (`Cert/Num*.lean`, generated, at most 4.45 GB); new definitions add a module, not memory.

   | module, built alone | before (409 defs) | now (417 defs) |
   |---|--:|--:|
   | `Expr.SelfSrc` | 13.80 GB | 7.70 GB |
   | `Main.SelfC` | 13.66 GB | 7.86 GB |
   | certificate of `C.g56` (one fixed definition, cause not checked) | 12.18 GB | 12.20 GB |

4. Work memory of self_X: between 512 and 576 MiB before d1; the x86 runner gives 896 MiB.

## Follow-ups for smaller code (not done)

* Right operands of `bget`/`bpush`, and `let x := constant or local`: about 28 KB together on self_X.
* One stack check per definition instead of one per push: up to 137 KB, but it changes the memory proofs.
