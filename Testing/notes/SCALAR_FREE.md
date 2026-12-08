# SCALAR_FREE: release the heap allocated inside a scalar expression

Base: `keep_round1_final-green` @ e24d3637. Branch: `keep_round1_scalarfree`. Spec/ is not touched.

## Phase 1: soundness and the rule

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
