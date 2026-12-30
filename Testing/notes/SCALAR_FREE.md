# SCALAR_FREE: release the heap allocated inside a scalar expression

**Taken out on `keep_round1_memory`** (below: how it was). Freeing single lists (MEMORY_TIERS.md) replaces it, and the two do not go together: the word
below the heap top will be the head of the list of free blocks, and a reset of the top would lose it. Until the compiler puts in the frees, programs need
more memory than before, the compiler too: a chain of 200 defs runs out of 1 GB (`own/pass.py`, "chains"); the prototype of `memory/free` compiles it.

Base: `keep_round1_final-green` @ e24d3637. Branch: `keep_round1_scalarfree`. Spec/ is not touched.

## Phase 1: soundness and the rule

**Phase 1 is the plan, written before the implementation. Where it differs from Phase 2, Phase 2 and
`Nano/Run/Rel.lean` are current.** Known differences:
* cost per qualifying site: 9 instructions (`relN`: 4 for the checked push, 5 for the restore), not 8;
* the restore goes through t1 (`restT`, Gen `g60`: `ld t0,0(t6); ld t1,8(t6); addi t6,t6,8; addi t5,t1,0;
  sd t0,0(t6)`), not `ld t5,8(t6)`;
* `GenArm` also frees (`a37`); Phase 1 says it does not.

### How heap use is counted today

* Spec: `CompiledA.events`. C reports one event, `[.alloc (spaceC text inp)]` (Nano/Main/Compile.lean:66,
  Nano/Main/TopOn.lean:23). `spaceC = max 16 ∘ Msp p`.
* `Msp p x` (Nano/Run/RunsDef.lean) is the EXACT work bound: the least number of usable bytes for which the machine
  semantics `semAtF` (Nano/SelfHost/Bridge/SemX.lean, over `sv`/`st` of Nano/Run/NdSem.lean) never returns `room`.
  The heap image is `Hp = ⟨top, m⟩` (Nano/Run/HeapEV.lean). `bnewS` moves `top` up by 8(κ+2). Every push checks
  `top + 8 ≤ sp`. Nothing ever lowers `top`.
* `Sem κC` (Nano/Main/SemCore.lean) has NO heap: buffers are values (`W.b l`). It counts only capacity (`Stop.cap`).

So `memoryNeeded` is defined from the machine semantics, not from a separate list of events. If the code and `sv`
restore the heap top, `Msp` gets smaller by itself. Adding `free` events to `events` is therefore not needed. The
single `alloc (Msp …)` event stays: it is already the peak. Spec, `Sem`, `κC` and the Lean meaning of every program
stay as they are.

### Escape routes, checked against the code

A block allocated while an expression is evaluated must be unreachable after the expression. The only references
to heap blocks are buffer words (Gen keeps a buffer as the address of its block). Checked:

| route | can a buffer allocated inside escape? | why (file) |
|---|---|---|
| globals | no | nano has only defs; a constant is a 0-parameter def, evaluated by a call into a fresh frame (ParSpec `DefA`) |
| a buffer stored inside a buffer | no | `Buf = List UInt64`. `bpush`/`bset` take a word (`TyN`: word destination; OwnSpec "word destinations accept only words") |
| the output block / `put` | no | `put` pushes a word onto an owned `List UInt8` buffer. Main's output is copied by the start code from main's result buffer, which is a def result, not a word expression |
| the input `x` | no | not in the heap (t3/t4, input region; `inpW`) |
| `let` inside the expression | no | `let` writes only fresh slots (`OkV`, MainOk "let writes fresh"). Those slots are out of scope after the expression; `EnvI` only covers slots known in the outer Γ |
| frame slots of the current def | no | `sv K e env` takes `env` as input and returns only `(words, heap)`. Known slots are never written |
| a callee's frame | no | popped on return. Only the result words come back (`defS`, `callS`) |
| a callee returning a live buffer | no | it can return only what it owns: a fresh block or a consumed argument (OwnSpec: a read-only slot may only be borrowed, never returned) |
| in-place `bpush`/`bset` of an older block | harmless | that block lies below the saved top and is not freed. Its slot is consumed (dead) |

### Which positions qualify

Gen sees no types. The flat AST (`ParSpec.Nd`) has no result kinds. `DefA.nres = 1` is the same for a def returning
`UInt64` and for one returning `Buf`. So "a call with a `UInt64` result" cannot be recognised by Gen without a kind
pass. That pass would mean new code in Gen and its proof, or a change to the IR. Choices:

| position | result a word by construction? | Gen can tell? | chosen |
|---|---|---|---|
| `bsize e` (PRIM 6) | yes (`prim 6 [.b l] = .w`) | yes: tag 9, p = 6 | **yes** |
| `bget e i` (PRIM 7) | yes | yes: tag 9, p = 7 | **yes** |
| `len`, `rd`, `ISIZE` (PRIM 1–3) | yes | yes | no. The operand is the input or an index; no buffer is consumed |
| user / prelude call with `UInt64` result | yes, but only the kinds show it | **no** | no (needs kinds in Gen) |
| BIN, IF condition, CONTINUE payload of words | yes | needs kinds for CALL operands | no |

**Rule (chosen): a BSIZE or BGET whose buffer operand is not a LOCAL saves the heap top before its operands and
restores it after the prim.** A LOCAL operand allocates nothing (only the index of `bget b i` could). Skipping it keeps
C's hot path (`bget x i`, `bsize o`, ≈1000 sites, all LOCAL) unchanged. C's own source has no non-LOCAL BSIZE/BGET
operand (`grep 'b(size|get) ('` finds 0 in the stage sources), so C's code is unchanged at the source level. Only
Gen's own new lines change C's binary.

Why it is sound (the proof plan; the bridge already has the pieces):
* BSIZE/BGET BORROW the buffer operand (OwnSpec `dsP 6 = [2]`, `dsP 7 = [2, 0]`). Only a LOCAL node can return a
  live, unconsumed buffer (OwnSpec header: "only a LOCAL node itself returns tagged entries"). A non-LOCAL operand
  therefore yields either a fresh block (allocated after the save) or a block whose owner slot was consumed.
* The result is one word (`rk 6 = rk 7 = 0`, entries `[0]`). `ResI` and `Src` for a word do not mention σ.
* Bridge invariant after the node (`NodeOK`, Nano/SelfHost/Bridge/MainBridgeNode.lean:50): take σ_r = σ' restricted to
  blocks ending at or below the saved top. (1) `AHeap` holds for the restored heap: a subset of blocks, all below the
  new top, cells unchanged. (2) `EnvI` holds: a readable known slot after the node was readable before (`Mono`), and
  its value and word are unchanged (`env`, `ew` are inputs). So it pointed to a σ-block before the node, which ends
  below the saved top (`AHeap σ H`), and `Ch` gives σ' = σ there. (3) `Ch σ σ_r` and `Grow σ σ_r` hold for the same
  reason: every pre-existing block survives the restriction.
* J level (`EVHwS`, Nano/Run/EVSDefs.lean): the frame clause covers only cells at or above the old t6, so heap cells
  are free to change. `HRel` after the restore needs `top_saved ≤ t6` (the push's room check) and the known cells below
  the saved top. To avoid a heap-top monotonicity lemma over every combinator, the restored image keeps `m` only below
  the inner result's top (`m a` if `a < H'.top`, else `none`).
* Failure (cap/room) inside the operands exits through the stubs as before. The save is a checked push, so it can only
  fail with `room`.
* Shift invariance (MainShift1–4): the restored top is `H.top`. `OutR` asks `H.top ≤ H1.top`, which holds with equality.

What it frees: everything allocated while evaluating `bsize e` / `bget e i` with `e` not a variable. That covers
fresh2 (`bsize (f bnew bnew)`) and the old x86 pass-1 pattern (`bsize (e121 c n bnew bnew i)`).
What it does not free: allocation inside a word-returning user call (`g (mk bnew)` with `g : Buf → UInt64`), inside
`bget b (g …)` with `b` a variable, inside BIN/IF operands and loop states, and buffers that stay live.
Cost: per qualifying site, 8 bytes of expression stack during the operands, 8 instructions (push t5 with its room
check: 4; restore: 4). A program with no qualifying site gets the same code. A program whose qualifying site allocates
nothing (`bsize (bpush b 1)`) needs 8 more bytes per nesting level at that point, so its `Msp` can grow by 8.

### Code shape (RISC-V words through J; ARM and x86 translate J)

* visit of PRIM p ∈ {6, 7} with operand tag ≠ 2 (Gen `g36`, c = 8): emit `push t5` (`g22 o 30`: addi t6,−8; bgeu
  t6,t5; jal → stub 1; sd t5,0(t6)) before the operand items;
* the PRIM's closing item (`g32`) for those sites appends `ld t0,0(t6); ld t5,8(t6); addi t6,t6,8; sd t0,0(t6)`.
  No new work item, no new J instruction kind.
* `GenArm` (native AArch64 prototype, unproven, not on the proven path) is left as it is: it does not free. Its
  output is unaffected for programs without qualifying sites (C, GenArm itself).

### Files that change, and estimate

| layer | files | what |
|---|---|---|
| code | Nano/Codegen/Gen.lean | g36 PRIM visit, g32 restore (≈ 6 lines) |
| generated | Nano/SelfHost/Cert/*, SrcLink/*, CertArm/Src.lean, Nano/Expr/{CData,LeanC,…} as their generators decide; Testing/nano/v2self/B2.bin, native_arm/GA_arm.bin | regenerate |
| J semantics, templates | Nano/Run/NdSem.lean (+ a small `freeS`/templates file) | `sv`, `tm`, `lnV` for the qualifying PRIM |
| Gen = templates | Nano/Codegen/GenRef.lean (`CG.prim`, `v_prim`, g32 lemmas), Nano/Run/NdCG.lean, NdCGw.lean, NdCGt.lean, GenWidth/GenTop if lengths are used | the prefix and the suffix |
| J runs | Nano/Run/EVS* (new success fragment), CapRun/RoomRun (failure through the wrapper), CapNode (PRIM case), TmGood | one wrapper lemma per layer + PRIM case |
| bridge | SemX (`freeX`), MainBridgeNode (`node_prim`), MainConv (`Mo`, `Ex`), MainConvX, MainConvF, MainShift1–4 | one wrapper lemma per layer + PRIM case |
| tests | Testing/nano/v2self/fuzz/alias/{fresh2,loop variant}, regression script | constant memory |

ARM-closure (Arm/apc, JArm*, NatA/NatT) is untouched as long as no new J kind appears. It consumes the J templates
per instruction kind.

Estimate: 4–7 agent-days, under the ≈10 limit. **Decision: continue with Phase 2 under the rule above.**

## Phase 2: implementation and proofs

### The rule, as implemented

A PRIM node `bsize e` / `bget e i` whose first operand `e` is not a LOCAL (Gen `g59`, J-side `relP`) releases its heap:
* code: the visit pushes t5 (`g22 o 30`, the checked push: no room ⇒ stub 1, `room`); the PRIM's closing item emits
  `g32` and then `g60`: `ld t0,0(t6); ld t1,8(t6); addi t6,t6,8; addi t5,t1,0; sd t0,0(t6)` (5 words; only
  instruction forms Gen already emits, so rv2arm, J→ARM and J→x86 need nothing new). The item carries the flag in
  its third field (was 0).
* `GenArm` (native AArch64 prototype, unproven) does the same (`a37`): without it the RISC-V / native ARM
  cross-check (`native_arm/edge/heap.lean`, `bsize (bpush bnew a)` per step) disagreed (status 0 vs −1).
* semantics (`Nano/Run/Rel.lean`): `freeS S env sp H = if H.top + 8 ≤ sp then (S env (sp−8) H).map (·.1, relH H.top ·.2)
  else none`, `relH t H' = ⟨t, m restricted below H'.top⟩`. `sv (.prim pn as) = relS (relP pn as) (primS K pn (svL K as))`
  (`primS` = the old PRIM semantics); kinded `svF` likewise with `freeF` (`room` when the push fails).

### Memory accounting (Spec untouched)

`CompiledA.events` stays `[.alloc (spaceC text inp)]` with `spaceC = max 16 ∘ Msp`. `Msp` is the EXACT work bound of
the machine semantics (`semAtF`, which now restores the top), so `memoryNeeded` dropped by itself. No `free` event is
needed: the single event is already the peak of the run, and Spec was not changed (spec_check: FROZEN matches).

### Proofs (one wrapper lemma per layer; each PRIM case = old proof on `primS` + the wrapper)

| layer | file | lemma |
|---|---|---|
| Gen = templates | Codegen/GenRef.lean | `CG.prim` with the push prefix and `g60` suffix; `v_prim`, `g59_rf`, `pi_g60`, `rpre_*` |
| | Run/NdCG.lean, NdCGw.lean | `g60_rest`, `g60_prim`, `rpre_push`, `rf_relP` (Gen's flag = `relP`), `cgV_prim` |
| J success | Run/EVSRel.lean | `rest_run`, `rest_srun`, **`freeX`** (EVHwS of the wrapper from the inner node's) |
| J failure | Run/EVSRelF.lean | **`freeCap`** (no room at the push ⇒ stub 1; inner failure ⇒ inner stub) |
| node theorem | Run/CapNode.lean | `primO` (old PRIM case), `runVO` PRIM = `primO` or `freeX`/`freeCap` |
| side facts | Run/NoW.lean, TmGood.lean | `relT_ok`; push/restT words are good |
| bridge ⇒ | Bridge/MainBridgeNode.lean | **`nodeOKS_free`**: ghost heap σ restricted to blocks ending below the saved top; `node_prim0`/`node_prim` |
| bridge ⇐ | Bridge/MainConv.lean | `freeS_mo`, `relS_mo`, `ex_free`, `ex_prim0`/`ex_prim` |
| cap | Bridge/MainConvX.lean | `freeF_mo`, `relF_mo`, `exc_free`, `exc_prim0`/`exc_prim` |
| failure kinds | Bridge/MainConvF.lean | `NodeFailS`, `nodeFailS_free`, `fail_prim0`/`fail_prim` |
| shift invariance | Bridge/MainShift1.lean, MainShift3.lean | `freeF_sim`, `relF_sim` |
| kinds | Bridge/SemX.lean, SemXSelf.lean | `freeF`, `relF`, `primSF`, `oW_free`, `oW_rel`, `oW_primS`, `relF_env`, `primSF_env` |
| tests | Tests/SelfInQuiet.lean, SelfInPath.lean, AuditSpace.lean | push-free list regenerated (244 defs); def indices ≥ 280 shifted by 2 (g59, g60); AuditSpace's kernel copy of `svF` |

The soundness argument of Phase 1 is exactly `nodeOKS_free`: it needs only that the node's entries are `[0]` (one word;
`rk 6 = rk 7 = 0`), the old `EnvI`/`AHeap` (every block a readable slot or the old heap knows ends below the saved top)
and the node's own `Ch`/`Grow`. It holds for any node with a one-word result, so widening the rule later (e.g. to calls
with word results once Gen has kinds) needs only Gen/template work, not a new bridge argument.

No sorry/admit/native_decide/axiom; `review_axioms.sh`: 8 theorems, axioms as pinned. Spec/ unchanged. Headline
statements unchanged (no file under Main/, Spec/, and no headline theorem text touched). Sail/DeepMind/Kraken untouched.
`sorry_scan.sh` could not finish in this 15 GB container (killed for memory, exit 137; it is not a main_checks step);
the added lines were grepped instead (0 hits).

### Files and line delta (hand-written; generated files and binaries not counted)

+1,006 / −261 lines in 27 files: Gen.lean +15/−2, GenArm.lean +11/−2, GenRef.lean +70/−26, Rel.lean +55 (new),
EVSRel.lean +159 (new), EVSRelF.lean +56 (new), NdSem +14/−9, NdCG +27/−2, NdCGw +47/−7, CapNode +129/−99, NoW +5/−1,
TmGood +7/−1, SemX +47/−17, SemXSelf +1/−4, MainBridgeNode +94/−11, MainConv +48/−11, MainConvX +43/−6, MainConvF +42/−11,
MainShift1 +31, MainShift3 +11/−9, SelfInQuiet +2/−2, SelfInPath +28/−28, AuditSpace +2/−12, lakefile (Chain434 roots,
chain434_roots.py) +1/−1, tests +61. Regenerated by their generators: Cert (73 files), SrcLink, CData, LeanC, self_S,
B2.bin/B3.bin/B2.sha256, arm/B2_arm.bin, native_arm/GA_arm.bin (+ SHA256SUMS), generated.sha256.
ARM-closure files touched: none of Arm/, Nano/Run/{JArm*,NatA,NatT,Arm*,A64*}; the ARM gate's inputs that changed are
Gen.lean (→ B2, B2_arm, GA_arm), GenArm.lean and the shared Run/NdSem, CapNode, NdCG* (the J templates the ARM
proofs consume per instruction kind; no new J kind).

### Memory before / after (nanorun, status a0 by n = input length)

| program | B2 | 64 MiB | 512 MiB |
|---|---|---|---|
| fresh2 (`bsize (f bnew bnew)` per step) | before | 0 at n=1, −1 from n=2 | 0 up to n=15, −1 from n=16 |
| | after | 0 for n = 1 … 100,000 | 0 for n = 1 … 100,000 |
| loopfree (`bget (g a) 1` per step) | before | 0 up to n=2, −1 from n=15 | 0 up to n=16, −1 from n=31 |
| | after | 0 for n = 1 … 100,000 | 0 for n = 1 … 100,000 |

After: fresh2 needs 49 MiB for n = 1 and for n = 100,000 (48 MiB fails at both: three 16 MiB buffers, the output and
the two in flight, plus stack). `Testing/nano/v2self/fuzz/scalar_free_regress.sh`: fresh2 and loopfree at
n = 1, 16, 1000, 100000 give status 0 and Lean's output on nanorun (64 MiB), qemu-riscv64 + shim_rv, rv2arm ARM on
qemu-aarch64, native ARM (GA_arm), and natively on x86-64 (J→x86 translator): all PASS.
Self-host: B1 → B2 → B3 = B2 (605,652 bytes, was 9013c282… now bc3a19ae…); ARM-B2 compiles C to B2.bin;
GA_arm(self_A) = GA_rv(self_A); B2_na compiles C to B2.bin.

### Gate: `ROOT=1 X86=1 Testing/scripts/main_checks.sh` at 613ce32 (this container, 4 cores, 15 GB) — exit 0

| step | result | time | note |
|---|---|--:|---|
| generated | PASS | 0 s | 221 inputs/outputs as recorded |
| joint | PASS | 860 s | 8 finals: propext, Classical.choice, Quot.sound |
| leanchecker | PASS | 863 s | `--fresh Joint`, `JointLean`: exit 0 |
| nocap | PASS | 2 s | `noCap_iff`: 3 standard axioms |
| bridge | PASS | 303 s | `lake build BridgeReal` |
| close_e2e | PASS | 29 s | 16/16 fragments, PreOk true |
| arm | SKIP | – | S5 (ARM gate runs elsewhere) |
| x86 | PASS | 759 s | X86K, JointCloseX86 (3 axioms, leanchecker), objdump, m1, test_jx86 (x86 self-host), image_check |
| root | PASS | 3 s* | full root build + CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness; review_axioms: 8 theorems as pinned |
| selfhost | PASS | 83 s | gen regenerates identically, B3 = B2, ARM fixpoints, cross matrix |
| fuzz_lean | PASS | 132 s | |
| fuzz_qemu | PASS | 41 s | OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | 24 s | |
| mathlib | PASS | 107 s | 728 cases |
| leanc | PASS | 239 s | LeanC regenerates identically; CLean builds |
| nk_lean | SKIP | – | not in this tree |

\* the root targets were already built in this checkout.

### Cold build A/B (`lake build`, default targets, `.lake` of the repo and of ../deps/sail-riscv-lean-435 removed first; sequential, nothing else running)

| tree | exit | wall |
|---|---|--:|
| base e24d3637 | 0 | 2024 s |
| keep_round1_scalarfree 8852837 | 0 | 1884 s |

Not slower (−7%, within run-to-run noise; the change adds 3 small modules and grows ≈15 others).
