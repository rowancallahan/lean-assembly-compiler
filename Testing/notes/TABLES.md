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

## Part 2: comparisons as data (branch keep_round1_cmptab, from keep_round1_final-green @ b6a83f8a)

Structure only: no comparison added, no behaviour change. C's source (`Gen`, `Par1`, `rv2arm`), every generated file,
`Spec/` and the headline statements are unchanged. Steps 1–2 done; step 3 done for the machine-side run lemmas, stopped
before the bridge (below).

### The comparison table (`Nano/Base/CmpTab.lean`)

One row per `.ite cmp` code (1 `==`, 2 `<`, 3 = the signed `<` that only Gen's pattern produces). Columns:

| column | read by (name kept) | meaning |
|---|---|---|
| `code`, `tag` | (`row_code`; `ParSpec.pExpr` still writes 23 / 20 itself, see "not done") | AST code, token tag (0: none) |
| `src` / `CmpOk c` | `SemCore.ev`, `ExprSpec.emit`, `MainTy.TyN.ite` | a source code: parsed, meaningful, emitted |
| `sem` | `SemCore.ev` (`CmpTab.sem`), `EVX.cmpF` | the test on the (left, right) values |
| `br`, `swap` | `EVX.cmpJ` (`brJ`, `cmpR`), `GenRef.ifHdM` | the IF head's branch (`beq bltu bgeu blt`) and whether it reads (x6, x5) |
| `Br.f3` | `GenRef.ifHdM`, `NdCG.ifHdM_enc` | RV64 funct3 |
| `Br.arm`, `Br.x86` | (none yet: `ArmEnc.compBr` and the x86 translator's `e128` hold the same numbers) | AArch64 condition, x86 jcc |

* `CmpOk c` is `c = 1 ∨ c = 2` (`@[simp] abbrev`; source codes need not be contiguous, 3 is machine-only).
  `cmp_cases h` splits it; `row_cases c` covers every code (`1 | 2 | 3 | bad`).
* `taken_iff` is the one Sem ↔ machine fact about a comparison: the row's branch on (x5, x6) is taken iff `sem`. It is
  checked row by row inside the table; `EVX.step_cmp` is its corollary, for every row.
* Operands are never reordered (FRONTNARROW §4): `a` is evaluated first into x5, `b` into x6. `>` and `<=` are rows
  with `swap := true` (`bltu` / `bgeu` reading x6, x5). `bgeu` and `swap` have no row yet; every generic lemma
  (`step_br`, `safe_cmp`, `ifHeadG_good`, `cmpJ_ok`, `ifHdM_enc`) already covers them.
* An unknown code reads `bad` = unsigned `<` on the machine side (the former `else` arms of `cmpJ`/`cmpF`, and what C's
  `g37` emits: `beq` for 1, `blt` for 3, else `bltu`, `GenRef.ifHdM_C`). `Sem` rejects it (`CmpOk`).
* `GenRef.ifHdM` is `[irreducible]` after its lemmas: the inversions of the Gen relation (`NdCG.inv_ite` …) otherwise
  unfold the table while unifying `ifHd x` with `ifHdS` (whnf timeout).

### What changed, by step

1. `CmpTab` (the module, nothing reads it).
2. Lookups: `SemCore.ev` (`if CmpOk c then if CmpTab.sem c x y …`), `NanoMain.ev_ite_w` (replaces the 8 restated
   `if (if c = 1 then x1 = x2 else x1 < x2)` in MainBridgeNode/Prog, MainConv, MainConvF, MainConvX), `Correct.ev_ite`
   / `cond_ev` (take `CmpOk`, `CmpTab.sem`), `EVX.cmpJ` / `cmpF` / `cmpF_iff` (now `Iff.rfl`) / `step_cmp`,
   `EVSDefs.safe_cmp` (was three copies of an unfold-and-split in EVSComp, EVSTail, CapRun), `TmGood`, `NoW`,
   `GenRef.ifHd` / `ifHdS` = `ifHdM`, `NdCG.ifHdM_enc` (every row; `ifHd_enc` lost its `c ≠ 3` hypothesis).
3. `NdSem.IfHd` = (table row, the two operand nodes Gen compiles); `ifHdOf c a b` is `⟨3, loc s 1, loc s' 1⟩` for the
   signed pattern and `⟨c, a, b⟩` otherwise. `sv_ite`, `st_ite`, `tm_ite`, `tmT_ite`, `lnV_ite`, `lnT_ite`: each of
   these functions reads an IF only through its head; `ite_hd`: an IF is, for all of them, the plain IF of its head.
   Used in `CapNode.runVO` / `runTO`: the signed case is now "run the plain IF of the head, widen the read/write
   sets" (CapNode +51 −95; `EVHtS.mono` added).

### Step 3: where it stopped, and why

`sigS` is still split by name in 15 files (`touch_cmp.sh`, last line). A new comparison with its own table row never
reaches them (its head is `⟨c, a, b⟩`), so this is debt of the signed special case, not cost of the next comparison.

* Machine side with a structural recursion (`NdSem.tm_len`, `NoW`, `TmGood`, `AuditSpace`): the head's operands are
  not subterms, so `ite_hd` needs a well-founded recursion there (CapNode already had one). Not converted: no gain.
* Gen relation (`GenRef.CG.sIte`, `NdCG`, `NdCGv`, `NdCGt`): the second constructor mirrors C's pattern test `g57`;
  it goes only if C changes.
* Bridge (`MainBridgeNode`, `MainBridgeProg`, `MainConv`, `MainConvF`, `MainConvX`, `MainShift3`, `SemXSelf`): `Sem`
  has no code 3, so the node cannot be normalised at the `Nd` level. The shape that works: one operand lemma per
  family, "the head's operand block yields machine values (p, q) and the Sem values (x, y) of `a`, `b` with
  `CmpTab.sem hd.cmp p q = CmpTab.sem c x y`" (`sem_signed` for the pattern, `rfl` otherwise), after which both
  branches of each node lemma are one. 8 node lemmas × 2 modes, each ~50 duplicated lines; estimate 2–4 d. Not started.

### Not done (and why)

* `ExprSpec.iteX` and `Bridge.Typed.condX` still dispatch `if cmp = 1` (the Lean term of `==` and of `<` differ in
  shape); `bridge/Bridge/Gen/{XshOk, Calls, EmitScope, NoFuel}` unfold `iteX` and belong to the PARSE-EMIT session.
* `ParSpec.pExpr` (`c = 23 ∨ c = 20`, `if c = 23 then 1 else 2`) does not read `tag`: parser files are the
  PARSE-EMIT session's area. The `tag` column is therefore unchecked.
* `Br.arm` / `Br.x86` are not read: wiring `ArmEnc.compBr` to them edits ARM-closure encoders that this session
  cannot build (ARM step SKIP).

## How to add a comparison (checklist)

Case A, the machine test is a `Br` kind J already has (`==`, unsigned `< > <= >=`, signed `<`):

1. `Nano/Base/CmpTab.lean`: a row (`code tag src sem br swap`), the code in `CmpOk` (source code) and in the
   `cmp_cases` macro, one more alternative in `row_cases`, move `| _ + k => bad` / `row_big` / the `row.eq_k` simp
   list, a `sem_k` simp lemma, one line in `taken_iff` and `ok_iff`.
2. Front end (inherent: token and C parser): `Lex2Spec`, `Lex2`, `Lex2Sound`; `ParSpec.pExpr` (token → code),
   `Par1` (C), `ParRunExprMain`, `ParSpecTail`, `ParInvExpr2`.
3. Code generator (inherent: C): `Gen` / `GenArm` range check (`b - 1 < 2`) and `g37`'s compare word; `GenRef`
   (`cmpw12`, `ifHdM_C`, the range in `CG.ite` / `CT.ite`), `NdCG.inv_ite`. Regenerate (`Testing/scripts/generated.py`).
4. Lean term (inherent: each relation has its own instance shape): `ExprSpec.iteX`, `Correct.cond_ev`,
   `Bridge.Typed.condX`, `Bridge/Gen/Ann`, `Bridge/Gen/XshOk`; the certificate rules `Cert/Rules` (`DenT.ite*`).
5. Nothing: `SemCore`, `MainTy`, `EVX`, `EVSDefs`, `EVSComp`, `EVSTail`, `CapRun`, `CapNode`, `TmGood`, `NoW`, `NdSem`,
   `NdCGv`, `NdCGt`, `MainBridge*`, `MainConv*`, `MainShift*`, `SemX`, RISC-V / ARM / x86 back ends (they translate J
   instruction by instruction).

Case B, a new branch kind (`!=` as `bne`, signed `>=`): additionally a `Br` constructor with `holds f3 arm x86`, one
case each in `EVX.brJ` / `step_br`; and the per-instruction side conditions, which today reject it at offset +2:
`JLay.SafeX` and `SimXB.GoodX` (`bne` only at +4), then the ARM / x86 proofs of that instruction. `!=` as `beq` with the
arms exchanged is not a table row (the head's layout changes).

Not covered: `&&`, `||` (a condition tree, STRUCTURE_SURVEY_2 P2).

## Touch count for a comparison (measured, `Testing/scripts/touch_cmp.sh`)

Files outside generated code and Testing/ with a per-code dispatch on `cmp` (chains) or a literal bound / token test
(bounds). The script prints the lists; `A64Sem` and `ArmRA` are excluded by name (their `if c = 1` is not a cmp).

| | chains | bounds | union |
|---|--:|--:|--:|
| green b6a83f8a | 23 | 7 | **27** |
| keep_round1_cmptab | 10 | 7 | **15** |

The 15: `CmpTab`; C and its mirrors (`Gen`, `GenArm`, `GenRef`, `NdCG`); parser (`ParSpec`, `ParRunExprMain`,
`ParSpecTail`); Lean term (`ExprSpec`, `Correct`, `Typed`, `Ann`, `XshOk`); per-code rules (`Cert/Rules`,
`Tests/SelfInPath`). Gone: `SemCore`, `MainTy`, `EVX`, `EVSComp`, `EVSTail`, `CapRun`, `TmGood`, `NoW`, and the five
bridge files `MainBridgeNode`, `MainBridgeProg`, `MainConv`, `MainConvF`, `MainConvX`. Not counted by the grep, always
touched: the lexer (3 files), `Par1`, `ParInvExpr2`, regeneration.

## Part 2 gate (measured at 916b973, same machine as the baseline)

Cold root `lake build` (repo and Sail-dependency `.lake` removed, one run each):

| | seconds | jobs |
|---|---|---|
| A: b6a83f8a | 1597 | 739 |
| B: keep_round1_cmptab | 1744 | 740 |

B is 9.2% slower: under the 10% report line, but close to it, and one run
each says nothing about noise. The likely cost is `CmpTab` unfolding in the
node proofs (`ifHdM` had to be made irreducible to stop `whnf` timeouts);
re-measure before building on this.

`ROOT=1 X86=1 Testing/scripts/main_checks.sh`: exit 0.

| check | result |
|---|---|
| generated | PASS (221 inputs/outputs as recorded; no Gen change) |
| joint | PASS (8 finals, axioms propext, Classical.choice, Quot.sound) |
| leanchecker | PASS |
| nocap | PASS |
| bridge | PASS |
| close_e2e | PASS (16/16) |
| arm | SKIP (no ARM model here) |
| x86 | PASS (27939 instructions, 0 mismatches) |
| root | PASS (8 theorems, axioms as pinned) |
| selfhost | PASS |
| fuzz_lean, fuzz_qemu, fuzz_j, mathlib, leanc | PASS |
| nk_lean | SKIP (not in this tree) |

ARM-closure files touched (JointCloseDM imports them; ARM not built here):
`Nano/Base/CmpTab`, `Codegen/GenRef`, `Expr/{Correct, ExprSpec}`, `Main/SemCore`,
`Run/{CapNode, CapRun, EVSComp, EVSDefs, EVSTail, EVX, NdCG, NdCGt, NdCGv, NdSem, NoW, TmGood}`,
`SelfHost/Bridge/{MainBridgeNode, MainBridgeProg, MainConv, MainConvF, MainConvX, MainTy}`.
No `Arm/` or apc file touched.

`Testing/scripts/spec_check.sh`: exit 0 (`Spec/` unchanged; it is not part of `main_checks.sh`).
