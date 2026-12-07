# TABLES: binary operators as data

Branch keep_round1_tables (from keep_round1_final-green @ 50bf83ad). Structure only: no operator, comparison or
behaviour added; C's source (`Nano/Codegen/Gen.lean`, `Par1`, `rv2arm`) and every generated file are unchanged.

## The operator table (`Nano/Base/OpTab.lean`)

One row per `.bin op` / J `.alu op` code (1..10). Columns:

| column | read by (name kept) | meaning |
|---|---|---|
| `code`, `tag`, `prec` | `ParSpec.opInfo` (checked by `MainTyP.opInfo_tab`) | AST code, token tag, precedence |
| `lean` | `NanoMain.binop` (Sem), `CallProbe.binR` | Lean's value |
| `alu` | `CallProbe.aluf` (J `.alu` step) | the RISC-V instruction's value (`divu` by 0 = all ones) |
| `rv`, `rop` | `CallProbe.aluF` (g31's funct7/funct3), `SimW.ropOf` | RV64 encoding |
| `arm`, `armV` | `ArmEnc.aluC`, `ArmBlock.aluC` (Arm/apc), `JT.aluV` | one AArch64 word and its value; `none` = multi-word template |
| `lc` | `ExprSpec.binX`, `Bridge.Typed.binHead` | Lean constants the emitter writes |
| `guard` | `CallProbe.binG`, `binL`, `bin6` | BIN appends the zero guard (op 9) |
| `x86` | (none yet) | hook for the Kraken x86-64 backend |

* `OpOk op` (`1 ≤ op ∧ op ≤ 10`, `@[simp]`) is the only place the range is written; `op_cases h` splits a goal into
  one per row; `row_cases op` gives `OpOk op ∨ row op = bad` for facts over every code.
* An unknown code reads the row `bad` (zero values, no encoding). The former `else` arms (xor in `aluf`/`aluV`/
  `aluF`/`aluC`/`ropOf`, shift-right in `binX`) are gone; every theorem about an operator takes `OpOk`.
  `ArmEnc.aluC` still reads `eor` for a code without a word: rv2arm's `e58` (C code) does, `jab_l4_alu`.
* `row.eq_1 … row.eq_11`, `row_big` are `@[simp]`: `simp [aluf]` on a literal code reaches the value, a symbolic
  `row op` stays folded. `simp only [aluf]` needs `OpTab.row` added (`simp only [aluf, OpTab.row]`).

## How to add a binary operator (checklist)

1. `Nano/Base/OpTab.lean`: a row (all columns), raise the bound in `OpOk`, extend `ok_cases` / the `op_cases`
   macro (one more `rfl`), move `| _ + 11 => bad` and `row_big` to the next code, add the new `row.eq_k` to the
   `attribute [simp]` line. `row_code`, `alu_lean`, `guard_iff` re-check the table.
2. Front end (inherent: token and C parser): `Lex2Spec.opTable`, `Lex2`, `Lex2Sound`, `ParSpec.opInfo`
   (`MainTyP.opInfo_tab` fails until it agrees), `Par1` (C), `ParInvLook`/`ParInvBuild` (`op ≤ 10` in the C parser's
   invariant).
3. Code generator (inherent: C): `Gen.g31` funct table and range check `op - 1 < 10`; `ExprExact.g31_exact`,
   `NdCGv` (the C range check). Regenerate (`Testing/scripts/generated.py`).
4. RISC-V: nothing if `rv`/`rop` are filled (`aluf_eval`, `encG_alu`, `alu_code` are per-row `decide`).
5. ARM (inherent: per-instruction model proofs): one-word op: `A64Sem` law bound (`op ≤ 9`), `A64DM.F_alu` (one
   `dm_*` case), `KAlu.alu_word`, the `op ≤ 8` single-word bounds (`ArmEnc.armOK`, `ArmTarget`, `ArmRA`, `ArmNat*`,
   `NatA/Start`, `ArmBlockDefs.validJ`); multi-word op: a template in `ArmEnc.body` / `NatImg` and its proof; rv2arm
   (C) `e58`.
6. Bridge coverage (optional): `Bridge/Typed.binList` (`op ≤ 7`), `Real/VType`.
7. Sem, Expr emitter, SelfHost bridge, `Correct`, `EvalEmit`, `XshOk`, `CjUnique`, `SafeRun`, `EVSFin`, `JLay`,
   `ExprBridge`, `SimW`, `MainTy`, `MainBridgeNode`: nothing (they read the table / take `OpOk`).

## Touch count (measured)

`touch.sh` (below): files outside generated code and Testing/ that hold a literal op-indexed chain (`if op = K then`,
`| K => …`, a 10-way `op = 1 ∨ …` case list) or a literal bound on the op code (`op ≤ 8/9/10`, `1 ≤ op`,
`op - 1 < 10`). Every such file must be edited when a code is added.

| | chains | bounds | union |
|---|--:|--:|--:|
| green 50bf83ad | 20 | 28 | **34** |
| keep_round1_tables | 6 | 15 | **15** |

The 15 left: `OpTab` itself; ARM per-instruction files, touched only for an op with a one-word ARM instruction
(`A64Sem` law, `A64DM`, `KAlu`, `ArmBlockDefs.validJ`, `ArmEnc.armOK`, `ArmTarget`, `ArmRA`, `ArmNat`, `ArmNatTm`,
`NatA/Start`) or a multi-word template (`ArmEnc.body`, `NatImg`); the C parser/codegen range checks (`ParInvBuild`,
`NdCGv`), which change with the C source; the bridge's coverage list (`Typed`, optional). Not counted by the grep
but always touched for a new operator: the token (`Lex2Spec`, `Lex2`, `Lex2Sound`, `ParSpec.opInfo`, `Par1`) and
the C code generator (`Gen.g31`, `ExprExact.g31_exact`) plus regeneration.

Estimate for a new single-word ALU operator: before ≈ 34 + 7 front-end/C files ≈ 41 hand-edited files (A3/A4
measured 64 with generated churn); after ≈ 1 + 7 + 10 ARM ≈ 18; an operator without an ARM single word (like `%`):
≈ 1 + 7 + 2 (template) + 2 C range ≈ 12.

    # touch.sh DIR
    G='--include=*.lean'; X='Nano/SelfHost/SrcLink/Data|Nano/SelfHost/Cert/Defs|^Testing/'
    grep -rlE $G '(if|else if) op = [0-9]+ then|^ *\| [0-9]+ => (\.ok \(a|\("H|0x[0-9A-F]+ \|)|op = [0-9] ∨ op = [0-9]+ ∨ op = [0-9]+ ∨' Nano bridge Arm | grep -vE "$X"
    grep -rlE $G '\bop'"'"'? ≤ (8|9|10)\b|1 ≤ op'"'"'?\b|op'"'"'? - 1 < 10|op ≤ 10\)' Nano bridge Arm | grep -vE "$X"

## Part 2 (comparison table): stopped, large rework

Not started in code; measured on this branch. `cmp` is not a self-contained code like `op`:

* Sem (`SemCore.ev`, `ite`): `if c = 1 then (x = y) else if c = 2 then (x < y) else stuck`; the same literal shape
  `if (if c = 1 then x1 = x2 else x1 < x2) …` is restated in 8 SelfHost bridge lemmas (MainBridgeNode, MainBridgeProg,
  MainConv ×2, MainConvF ×2, MainConvX ×2) and in `Expr/Correct` (5 sites). Making the test a table lookup changes
  each of these statements and its proof.
* The Expr emitter's `iteX` emits a different Lean term shape per comparison (`BEq.beq` + `instDecidableEqBool` for
  `==`; `LT.lt` + `decLt` with `dropHead` for `<`); a table row would carry a term-building function, and 4 bridge
  files prove facts about `iteX` by its two branches.
* The machine side has a third, internal code: the signed compare is recognised by an AST pattern (`NdSem.sigS`,
  14 files / 48 lines; `sigLen`) and compiled as `cmp 3` (`EVX.cmpJ`/`cmpF`: 9 + 11 files, 83 lines; `ifHeadG` 11 files;
  `GenRef.ifHd`/`ifHdS` 4 files / 57 lines, tied to C's `g4` branch choice). The `IfHd` record of STRUCTURE_SURVEY_1
  S2 has to absorb `sigS`, i.e. the per-kind node lemmas in `NdCG*`, `CapNode`, `GenRef` (critical path).
* 13 files test `c = 1 ∨ c = 2` / `cmp = 1` literally; most are C-coupled (`GenRef`, `NdCG`, Own/NumP walkers).

Estimate (consistent with STRUCTURE_SURVEY_1 S2, 6–10 d): ~25–30 files, several proof re-structurings on the critical
path, each verified by a 30–60 min build cycle here. Recommended order if the owner wants it: (1) `CmpTab` with
`code / sem / rvBranch / armCond / tag` and `CmpOk`, used by `SemCore.ev`, `ExprSpec`, `MainTy`, `Correct` and the
8 bridge lemmas (one `cmpSem c x y` instead of the nested `if`); (2) `cmpJ`/`cmpF` as lookups (signed = row 3);
(3) `IfHd` replacing `sigS` + `ifHeadG`/`ifHdS` only after (1)–(2) are green.
