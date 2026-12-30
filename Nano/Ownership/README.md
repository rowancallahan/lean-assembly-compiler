# Nano/Ownership: soundness of the ownership stage `C.o41` (stage 3)

**What / where.** `C.o41` (`Own.lean`) runs between the parser (`Nano/Parser`) and the code generator (`Nano/Codegen`).
Gen's BPUSH/BSET/PUT update buffers in place, so a program must use each buffer linearly. `o41` returns its input AST
with a `let s := free j` where an owned list is dead (or unchanged, if the check of that says no), or the empty buffer (reject).
What it returns is `NanoMain.StageOut` (`Nano/SelfHost/Bridge/DropTop.lean`, `stage_ok`): it satisfies `NanoMain.LinearK` and has the
value of its input. `LinearK` is defined in
`Nano/Main/SemDefs.lean`: `OwnSpec.progOk` holds for some slot kinds, and all kinds are ≤ 2. `OwnSpec.Linear`
(`progOk` without the kind bound) has no user. Design note: `Testing/notes/archive/NANO_V2_OWN.md`.

Used by `Nano/Main/Compile.lean` (`stage_ok`), `Nano/SelfHost/Bridge/MainBridge{,Node,Prog}.lean` and
`Nano/Tests/OwnNV.lean`.

## Files
- `Own.lean`: the code of the walk `o30`, its check (mode 0) and its inference (mode 1), in the nano subset. `Erase.lean`: the eraser `w24` (a def
  without its new names and frees is the old one) and the check of the scopes `w33`. `Drop.lean`: what writes the frees (not trusted) and the
  stage `o41`. Proofs of these two: `Nano/SelfHost/Bridge/{EraseWord,EraseWalk,EraseScope,EraseTy,DropP,DropTop}.lean`. Generator input. The function numbers
  `o0` … `o45` are stable ids, not an order: some numbers are unused and the file is not in numeric order.
- `OwnSpec.lean`: the discipline: `progOk`, `defOk`, `chk`, `dest`, `join`, `okAll`, … (pure Lean, no machine).
- `OwnSelf.lean`: the walk of a loop's step arm also passes in the self-free view, where the def is one more callee
  (`chk_view`). Used by the bridge.
- `OwnWF.lean`: well-formedness of parser output (`NdAr` PRIM arities, `WFP`), given the size bounds `Bnd`.
- `OwnPBase` (parts [OwnP0–1]): word arithmetic (`u n`, `uw` simp set); walk-state representation (`AS`, `WCx`, `Fr`,
  `RS/RF/RV/RT`).
- `OwnPLoops` ([OwnP2–7]): leaf loops/passes of `o41`, each equal to an `OwnSpec` function (dest, ok1/okAll,
  finC/finB/strip, entry pushes, flag loop `o22`, join, let check).
- `OwnPFrame` ([OwnP8–13]), `OwnPNode` ([OwnP14–21]): one walk step per frame kind (phase 0/1/2, pops, finishes,
  IF/LET/LOOP, list nodes), then each node = `OwnSpec.chk`.
- `OwnPRoot` ([OwnP22–26]): the root LOOP frame; the walk loop `o34` against `Reach`; def body = `defOk`.
- `OwnPProg` ([OwnP27–30]): def-level buffer loops, def table, flags buffer `o42`, one verified def (`ver_ok`).
- `MainKeep.lean`: static facts of the walk: it kills only owned (kind 1) slots (`Keep`), and tagged entries carry
  their slot's kind (`TagsOK`). Used by `Nano/SelfHost/Bridge/MainBridgeNode.lean` for the liveness of read-only slots.

## Decisions
- Spec is a separate pure function over `DefA`; the machine code is proved equal to it piecewise, so each step lemma
  is a local simulation (alternative: one monolithic run proof; rejected, too costly to check).
- Numbers are `UInt64` words; `serialize` wraps mod 2^64, so size bounds `Bnd` and `|serialize p| < 2^64` are premises.
- `Reach W σ P`: finitely many `o30` steps ending in P or the error flag. This gives soundness without termination
  bookkeeping.
- The slot kinds are inferred by an unverified pass (mode 1 of the walk); the verify pass (mode 0) is what is proved.

## Main results
- `OwnPProg.lean:ver_ok` (part [OwnP30]): a def that the walk accepts passes `defOk`; `OwnPFrame.lean:Reach`.
- `DropTop.lean:stage_ok`: `ParsesProgram ts p`, `OwnWF.Bnd p` and `|serialize p| < 2^31` ⇒ `o41` accepting ⇒ its output is
  `serialize p'` with `StageOut p p'`.
- `Bnd` is proved from the parser width cap in `Nano/Main/ParCapBnd.lean` (`Templates.parsed_bnd`).

## Check
`cd Main && lake build Nano.SelfHost.Bridge.DropTop`; whole repo: `lake build`, then `Testing/scripts/review_axioms.sh` (prints `OK`
when the axioms are as pinned).

Tests outside this folder: `Nano/Tests/OwnNV.lean` (one accepted, one rejected program), `Nano/Tests/FreeWitness.lean` (one that frees),
`Testing/nano/memory/free/` (the frees),
`Testing/nano/v2self/fuzz/alias_regress.sh`, `Testing/nano/v2self/own/` (run drivers).

## Limits
- Soundness only (accepted ⇒ `LinearK`); completeness is not proved. `o41` may reject a linear program.
- One buffer passed twice in one call (`f b b`) is rejected when at least one of the two parameters is owned, and
  accepted when both are read-only.
- Capacity limits of `o41` (constants in `Own.lean`); a program over a limit is rejected:
  AST below 2^40 words; at most 4096 defs; per def npw, nslots, nres below 2^20; at most 2^30 walk frames and
  2^30 flag snapshots; at most 2^24 value entries per walk.
- Kind inference runs at most 1000 rounds per def; after that the verify pass runs on the kinds reached.
- OwnP* are hand-written (not generated).
