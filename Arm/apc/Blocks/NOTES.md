# `Arm/apc/Blocks`: the A64 instruction forms and the back-end proofs on DeepMind's `Arm64.Step`

Lean 4.35.0-rc3. Standalone: `lake build Blocks` from `Arm/apc` (DeepMind `arm64` at b0f729a as in `../README.md`); the
gate builds the same files through `Main/lakefile-arm.toml`. `Blocks/Axioms*.lean` print the axioms (expected for every
lemma: `propext, Classical.choice, Quot.sound`). No `sorry`, `native_decide`, `bv_decide`.

## Shape of a form lemma

`dm_X`: premise `hK : w &&& K = C` (the opcode mask), field premises `(w.extractLsb' i n).toNat < 31`, state premise
`At t w` (running, PC 4-aligned, executable, `read32 = w`); conclusion `∃ t', Arm64.Step Pg t t' ∧ abs t' = effect (abs t)
∧ Post t t' pc' mem'` (`Post` = running, PC, memory, sp unchanged). `abs` = `Apc/Agree.lean` (x0..x30 + NZCV as the
small machine's `AState`, `Apc/Small.lean`).

## Lemmas

| form (mask) | lemma | file |
|---|---|---|
| movz `0xFF800000/0xD2800000` | `dm_movz` | Imm |
| movk `0xFF800000/0xF2800000` | `dm_movk` | Imm |
| add imm `0xFFC00000/0x91000000` | `dm_addi` | Imm |
| sub imm `0xFFC00000/0xD1000000` | `dm_subi` | Imm |
| add reg `0xFFE0FC00/0x8B000000` | `dm_addR` | Reg |
| sub reg `…/0xCB000000` | `dm_subR` | Reg |
| subs reg `…/0xEB000000` (NZCV) | `dm_subsR` | Reg |
| and/orr/eor reg `…/0x8A/0xAA/0xCA000000` | `dm_andR`, `dm_orrR`, `dm_eorR` | Reg |
| lslv/lsrv `…/0x9AC02000/0x9AC02400` | `dm_lslv`, `dm_lsrv` | Reg |
| madd `0xFFE08000/0x9B000000` | `dm_madd` | Reg |
| udiv `0xFFE0FC00/0x9AC00800` | `dm_udiv` | Reg |
| b `0xFC000000/0x14000000` | `dm_b` | Branch |
| bl `0xFC000000/0x94000000` | `dm_bl` | Branch |
| b.cond `0xFF000010/0x54000000` (all 16 codes) | `dm_bc` (+ `cond_abs`) | Branch |
| cbz `0xFF000000/0xB4000000` | `dm_cbz` | Branch |
| br `0xFFFFFC1F/0xD61F0000` | `dm_br` | Branch |
| ldr `[xn,#8·imm]` `0xFFC00000/0xF9400000` (`[x16]` = imm 0) | `dm_ldr` | Mem |
| str `0xFFC00000/0xF9000000` | `dm_str` | Mem |
| ldrb `0xFFC00000/0x39400000` | `dm_ldrb` | Mem |
| strb `0xFFC00000/0x39000000` | `dm_strb` | Mem |

The seven forms only the native generator emits (`movn`, `cbnz`, `ldur`, `stur`, `ldp`, `ldrb` register offset, `add`
register lsl #3) are in `A64DMN.lean`.

## Block correctness (`Frame.lean`, `Block.lean`, `K*.lean`)

`ArmBlockDefs.lean` = copy of ArmBlock's definitions (not verbatim: `aluC` and the `.blt` arms differ, see its header). `RelD C D K (pc, s) t` = ArmBlock's
`RelA` on DeepMind's state (`abs` for registers, `Memory.canExec`/`read32` for code, `canRead`/`canWrite`/`read8` for
the cells of `D`; x16/x17/NZCV free; x18..x29 and sp kept). `blk_<kind>`: `C[pc]? = some j`, `validJ`, `RelD` at
`(pc, s)` ⟹ `Reach t (RelD … (J's next state))` in ≤ 4 DeepMind steps.

**Premises.** `AccOK` carries `NoWrap` for addi/ld/sd/lbu/sb: J's `ea` clamps with `Int.toNat` and the A64 block
wraps (`addi rd x0 -1` is 0 in J, 2^64 − 1 on A64), so `BlockOK` is false without it. `validJ` bounds `jal`'s offset
(b/bl reach ±2^23 J instructions) and rejects `.blt`.

| J kind | theorem | status |
|---|---|---|
| addi (rd = 0: 4 PAD; rs = 0: movz; add/sub imm) | `blk_addi` | proved |
| alu (8 ops; `movz x17, #0` first for an x0 operand or mul; `madd …, x17`) | `blk_alu` (+ `alu_word`) | proved |
| slli / srli (`[movz x17, #0]`, `movz x16, #sh`, `lslv`/`lsrv`) | `blk_slli`, `blk_srli` (`blk_shift`) | proved |
| beq (x0,x0: `b`; one x0: `cbz`; else `subs x16; b.eq`) | `blk_beq` (`b_blk`, `cbz_blk`, `blk_cmp`, `cmp_tail`) | proved |
| bne / bltu / bgeu (`subs x16; b.ne/lo/hs`, x17 prefix for x0) | `blk_bne`, `blk_bltu`, `blk_bgeu` | proved |
| jal x0 (`b`) / jal x1 (3 PAD, `bl`) | `blk_jal` | proved, extra premise `-2^23 < o < 2^23` |
| jalr x0, rs (`br`) | `blk_jalr` | proved, premise = ArmBlock's `AccOK` for jalr |
| ld (`ldr [xn, #off]` or `add/sub x16; ldr [x16]`) | `blk_ld` | proved; premises `AccOK` (cell in D), `0 ≤ x[rs] + off` |
| sd (same forms; x0 stored from x17 after `movz x17, #0`) | `blk_sd` | proved; same premises. Stores keep the code: `CodeOK.w8` (DeepMind's `canWrite` = w ∧ ¬x) |
| lbu (`ldrb [xn, #off]` or via x16) | `blk_lbu` (`lb_eq`: byte lane = J's `lbm`) | proved |
| sb (`strb`, x0 via x17) | `blk_sb` (`sb_byte`, `memOK_w8`: = J's `sbm`) | proved |

**`blockOKD : BlockOKD`** (`BlockOK.lean`): ArmBlock's `BlockOK` with the same premises (`C[pc]? = some j`,
`validJ`, `s.ly = LinkLay.lin 3`, `AccOK`), with `RelD` for `RelA` and DeepMind steps (`Reach`, ≤ 4) for `Runs`, for
the 14 J kinds `validJ` accepts.

## `armDM` and `A64Sem` (`ArmDM.lean`, `A64DM.lean`, `A64Inst.lean`)

`Proven.Apc.Blocks.armDM : Proven.Top.Machine` (the proof-side machine; Spec's is `Spec/ARM/DeepMind.lean`): `step` = DeepMind fetch/decode/eval as a function while `Running`
(`stepDM_of`: a running `Arm64.Step Pg` is an `armDM` step; `Pg` has no extern hooks); `observe` = pc, x0..x30,
register 31 = sp, mapped bytes (`read8`); `configured` = `Running`; `mapping = armMapping`; RAM `[2^31, 3·2^30)`.
Permissions for `A64Sem`'s W^X split: `XD s a` = byte executable, `WD s a` = readable ∧ writable.

Per-form fields, in `A64Sem`'s exact statement (`GoesK`, `FetchX`, `PcOK`): `F_movz`, `F_movk`, `F_addi`,
`F_subi`, `F_alu` (8 ops, madd with general x17), `F_cmpbr` (subs + b.cond, two steps), `F_cbz`, `F_b`, `F_bl`,
`F_br`, `F_ldr`, `F_str`, `F_ldrb`, `F_strb` (stores: observed memory = `store8`/`store1`, permissions kept).
`a64DM : A64Sem armDM XD WD` (`A64Inst.lean`), against `Nano/Run/A64Sem.lean`. The loader layout is the
per-start-state `JT.ArmLoader XD WD`, the premise of `CompileCorrectP` / `CompileRunsP` (`Nano/Main/TopOn.lean`), not a
field.

**Top theorems.** All are stated on Spec's `Proven.Top.armDM` as `CompileCorrectLoaded` / `CompileRunsLoaded`
(`Spec/Loader.lean`: Spec's `CompileCorrect` / `CompileRuns` for start states whose loader maps the code executable and
the data blocks readable+writable). `ArmDMTop.lean` proves them on the proof-side machine and moves them over
(`obs_spec`, `armDM_lift`, `armDM_lift_runs`).

| file | theorems | compiler | premise left |
|---|---|---|---|
| `ArmDMTop` | `C_correct_armDM`, `C_runs_armDM` | `compileOn ArmRA.rv2arm` (C, then rv2arm) | none |
| `ArmDMNTop` | `C_correct_native_armDM`, `C_runs_native_armDM` | `compileNative` (GenArm) | `NativeTemplatesOK armDM XD WD` |
| `ArmDMETop` | `C_correct_nativeE_armDM`, `C_runs_nativeE_armDM` | `compileOn enc` | `EncOKN enc` |
| `ArmDMNanoTop` | `C_correct_nano_armDM`, `C_runs_nano_armDM` | `compileNano` (C, then `C.e64`) | `JT.StepOK` |
| `ArmDMRelease` | `C_correct_native_release_armDM`, `C_runs_native_release_armDM` | `compileNano` | none |

`ArmDMRelease` is the one `Main/JointCloseDM.lean` uses. `ExprDM.lean`: `expr_armDM`, `self_expr_armDM`, `entry_armDM`.
