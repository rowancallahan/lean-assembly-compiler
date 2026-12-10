# BACKEND_GROWTH: what a tiny alignment kernel needs from the back end (branch keep_round1_backend-align)

## 1. The kernel in TODAY's subset: it works
`Testing/nano/align/`: three DP kernels, input `la, a[la], b[rest]`, output 8 bytes LE.
| file | computes | layout |
|---|---|---|
| `ed.lean` | Levenshtein distance | one Buf, two rows by parity, `bset` in place |
| `nw.lean` | Needleman–Wunsch global score (+2/−1/−2) | same, Int as two's complement UInt64 |
| `sw.lean` | Smith–Waterman local score, clamped at 0 | same, best cell carried as a pair result |
| `*_rows.lean` | the same with one `bnew` per DP row | fails at ~64 rows (see A1) |

Checked: `run.sh` compiles each with `B2.bin` on QEMU RISC-V and compares with `semrun` (reference semantics) and
`ref.py` (Python). Results: 36/36 small cases agree; 40 random inputs × 3 kernels (`lb` ≤ 3000, alphabets AC/ACGT/all
bytes) agree. Speed: SW at 255 × 30000 cells = 1.8 s under QEMU.
Not checked: ARM, the Sail models, any proof about the kernels beyond the compiler's own theorem.

What was awkward or failed, in the order I hit it:
1. A def that returns the output `List UInt8` must take the input `x` first, even if unused (`def g (x) (v) (o)`); without
   it PARSE REJECT. No diagnostic from B2 (empty code); only `semrun` names the stage.
2. `^^^` is rejected by the lexer (no `^` token), although `Sem.binop` has op 8 and the codegen/back ends emit `xor`.
   Workaround: the signed compare uses `a + 2^63 < b + 2^63` (adding 2^63 = flipping the top bit).
3. Signed Int: none. Two's complement on UInt64 works for `+ - *`; `max`/`min` need the bias trick above (2 extra adds
   per compare) and a zero-arity def `h := 9223372036854775808`. Negation is `0 - x` (`-x` rejected).
4. Buffers: each `bnew` reserves 2^21 words (16 MiB) from a bump heap that is never freed (`g_999`, Gen.lean:34;
   `g32` p=5, Gen.lean:145). With the 1 GiB work block that is ≤ ~63 `bnew` per run. One Buf per DP row runs out of
   work memory (status −1) at 64 rows. Workaround: one Buf, manual row offsets, `bset` in place.
5. Silent wrong answers: `bget` out of range returns 0, `bset` out of range is a no-op, and fuel exhaustion returns the
   zero arm. All three are Lean's semantics, so the compiled code is right by the theorem, but a fuel mistake in my
   init loop (`i0` needs 2(lb+1) steps, fuel `len' x` gave fewer) produced wrong scores with no error.
6. Fuel: every loop needs a Nat fuel argument; the only fuel source is `len' x` or a numeral. Loops longer than the
   input (row init of 2 rows) need two calls.
7. No 2D arrays, no structures, no Option: offsets `(i &&& 1) * (e + 1) + j` and pairs were enough here.
8. Not needed by these kernels but by the real lean-align ones (see assess/leanalign-1/2): `/` and `%`, UInt32/UInt8
   arithmetic, Option/structures, arrays of arrays, typeclass-generic code.

## 2. Lists
### (a) Back-end features, with cost through the chain
Chain stages: Sem (`Nano/Main/Sem.lean`) → Ev/emitXs (`Nano/Expr/*`) → Close/FullOk slices (`bridge/Bridge/Close/*`) →
codegen (`Gen.lean` = `self_S` g-functions) → RV/ARM (`Nano/Base/Riscv/Steps`, `Nano/Run/A64*`) → self-host
(regenerate `self_S`, B1/B2/B3 fixed point, DDC). A one-op change touches ~20 files (helper trace; sizes estimated).
| # | feature | why (kernel) | Sem | Ev/emitXs | Close | codegen | RV / ARM | self-host | estimate |
|---|---|---|---|---|---|---|---|---|---|
| A1 | buffer reuse / smaller or per-call capacity | per-row Bufs, temporaries | memory model (`push`/`.cap`, `NoCap`) | Buf invariants | slice for new prim | heap layout | none new | regenerate | large (memory model) |
| A2 | signed compare (cmp 3, `blt` / ARM LT) | max/min of scores | `ite` case 3 | `EvB` case | cmp case split | `g36` bound, IF funct3 4 | RV `blt` step; ARM `condV` LT/GE | regenerate | medium (≈ increment 2: 1–2 days) |
| A3 | xor on the proof side (op 8) | bias trick, hashing | done | `binV`/`binX`/`bin_case` | op case split | done | done | none | small |
| A4 | `/`, `%` (UInt64, x/0 = 0) | decimal output, banding | binop 9/10 | Ev cases | case split | `divu`/`remu` + zero guard (RV divu/0 = −1) | RV M-ext steps; ARM `udiv`/`msub` | regenerate | medium |
| A5 | checked `bget`/`bset` (fail on out-of-range) | fail-fast | needs a Lean-level def that is not `getD` | | | | | | needs owner: changes the subset's meaning |
| A6 | Int64 as a type (signed `<`, `/`, `>>>` arithmetic) | Int scores | new value type | width/shape | new kinds | sign ops | `sra`, `div` | big | large |
| A7 | structures / Option / arrays of arrays | lean-align mapper | new shapes | R/ArgsR | slices | layout | — | big | large |

### (b) Front-end features (for later)
- lexer/parser tokens `^^^`, `/`, `%` (A3/A4 back end lands first, coordinator 2026-12-02: ops 8-10 are reached through
  the Lean-elaborator Expr entry until then; Lex2Spec unchanged in the A3/A4 batch); unary `-x`; hex literals; comments in the compiler input;
- output helpers without the dummy `x` parameter; diagnostics naming the rejected construct (B2 is silent);
- identifiers longer than one letter + digits; `for`/`while` sugar desugaring to fuel loops with computed fuel;
- `Int64` surface (`a.toInt64 < b.toInt64`) for A2/A6; `structure` and pattern `let` beyond pairs.

### (c) Cross-cutting: prelude growth (owner decision)
The Close/Denotes bridge checks every Lean constant a program's Expr uses against the con-leche prelude
(`closePre tinyg`, `Testing/denotes_real/tinyg.ndjson`, 2892 constants since rc3, `check_prelude.sh`). Any feature with a new Lean
surface adds constants there, so it needs a re-export of tinyg, `PreludeOk` re-checked by con-leche, Denotes facts for the
new constants, and a bridge lemma. Candidates can be batched into ONE prelude extension + one con-leche rerun (as
`bool_sep` was, SEPARATION.md). Constants each feature would add (none is in tinyg today; checked by grep):
| feature | Lean constants to add (with their instances / defs) |
|---|---|
| A2 signed compare with a surface | `Int64`, `UInt64.toInt64`, `Int64.lt` / `instLTInt64`, `Int64.decLt`, `BitVec.slt` (or a prelude def `slt` over them) |
| A3 xor | `HXor.hXor`, `instHXor`, `UInt64.xor`, `instXorUInt64`, `BitVec.xor` |
| A4 `/` `%` | `HDiv.hDiv`, `HMod.hMod`, `UInt64.div`, `UInt64.mod`, their instances, `BitVec.udiv`/`umod` |
| A6 Int64 type | A2's set + `Int64.add/sub/mul/neg/div`, `Int64.ofInt`/`toInt`, `BitVec.sdiv`/`sshiftRight` |
| A7 Option / structures | `Option`, `Option.none/some/casesOn`, `Prod`-like user structures and their `casesOn`/projections |
A2 is therefore done as A2' (below) for now; A3 and the rest wait for the prelude decision.
A1 (buffer reuse, 16 MiB per `bnew`) and the silent out-of-range `bget`/`bset` / fuel-exhaustion behaviour (§1 items 4-5)
are for the owner's bounds/memory decision; the memory model is not changed on this branch.

## 3. Proposal for step 3 (needs the coordinator's pick)
Nothing in the kernel is blocked today. The two smallest back-end features that improve it:
- **A2 signed compare (recommended).** One new condition code through Sem → Ev → Close → codegen → RV `blt`/ARM LT.
  Surface: through the Lean-elaborator Expr entry (`a.toInt64 < b.toInt64` in Lean) first, nano's parser later. It
  removes the bias trick from every max/min in nw/sw.
- **A3 xor on the proof side.** Smaller, but it only removes a two-add workaround, and it needs the lexer change to
  be visible in nano source (front end).
A1 (buffer reuse) is the one that actually bit the kernel (per-row Bufs fail), but it is a memory-model change, not a
small step.

## 4. Decision (coordinator, 2026-12-01): A2' = codegen recognises the biased compare
Keep `a + h < b + h` (h = 2^63, Lean-valid, in tinyg) as the signed compare; Gen emits one signed branch (RV `blt`,
ARM `cmp` + `b.lt`) for `ite 2 (bin 1 a (const h)) (bin 1 b (const h))` instead of two adds + `bltu`. Statements unchanged.

## 5. How-to: add a new instruction kind (the A2' template, RV layer)
A2' added one J kind (`J.blt`, RV `blt`) and one recognised source pattern (`ite 2 (bin 1 (loc s 1) (const 2^63))
(bin 1 (loc s' 1) (const 2^63))`). Statements did not change; every layer below gained a case. In build order:

| layer | files | what to add |
|---|---|---|
| semantic fact | `Nano/Run/SignedCmp.lean` (new) | the arithmetic lemma the new instruction relies on (`bias_lt_iff`: biased unsigned `<` = signed `<`) |
| J kind | `Run/Call.lean` (constructor + `step`), `JLay` (`SafeX`), `RvEnc` (`encJ`), `ExprExact` (`encG`), `ExprBridge` (`GoodW`, `encG_encJ`), `SimXB`, `CjUnique` (opcode/funct3 key, injectivity), `Target` (one `StepLaws` field + dispatch) | the instruction, its encoding, and its uniqueness among J words |
| ARM interim | `ArmEnc` (`armOK .blt = false`), `Arm/apc/Blocks/ArmBlockDefs` (`validJ .blt = False`), `ArmTarget`, `ArmRA2` (`t0_ok`, `c0_ok` via `c0_blt`: rv2arm's `b3 4 = 99` rejects it), `ArmRA3` (`encG_lt`) | the ARM back end rejects the kind until its own layer lands; the ARM theorems keep holding |
| codegen | `Codegen/Gen.lean` (`g57` matcher, `g58` emitter, `g37` cmp 3) | recognise the pattern, emit the new head |
| codegen proof | `GenRef` (`SPat`, `CG.sIte`/`CT.sIte`, `ifHdS`, `v_sif`/`t_sif`, `visit_all`), `GenAll` (`sk_sA`/`sk_sB`) | the relation case and the visit proof |
| Nd templates | `NdSem` (`sigS`, `sigLen`, branches in `sv`/`st`/`tm`/`tmT`/`lnV`/`lnT`), `EVX` (`cmpJ 3`, `cmpF 3`, `step_cmp`), `NdCG`/`NdCGv`/`NdCGt` (`ifHdS_enc`, `inv_site`, `cgV_site`, `cgT_site`), `TmGood`, `NoW`, `CapNode` (`runVO`/`runTO`), `CapRun`/`EVSComp`/`EVSTail` | the template, its code match, its success and failure contracts |
| bridges | `SemX` (`svF`/`stF`), `MainBridge6` (`chk_sigop`, `sigop_val`, `node_ite`), `MainBridge12`, `MainConv1/2/4`, `MainConvX1/2/4/5`, `MainConvF2/F4`, `MainShift3` | each lemma that cases on `ite` splits on `sigS` |
| RISC-V (slot 6) | `SimW` (`sim_blt8` from `GenBranch.blt_t/blt_n` + `SignedCmp`), `RvTarget` (`rvSteps.blt`) | the step law on the Sail RV64 model |
| self-host | `boot/fixpoint.sh`, `selfhost_gate.sh` (regenerates `self_S`, Cert, SrcLink; B2/B3) | commit the regenerated files and the new `B2.bin` |

Pitfalls met (each cost a rebuild):
1. **2^64-sized numerals.** `simp`, `split <;> omega`, `decide`, `Iff.rfl` and `rw`'s closing `rfl` on a goal that holds
   `cmpF 3` (i.e. `x + 9223372036854775808`) can exhaust memory (exit 137). State lemmas generically in the constant
   (`sig_sub`, `sig_eqF` take `u` and `hu : cmpF 2 (x+u) (y+u) ↔ cmpF 3 x y`), discharge `hu` once (`sig_cmp`, by
   `if_neg`/`if_pos` rewrites), rewrite hypotheses rather than goals, and use `generalize` before `simp [ev]`.
2. **Matches as one atom.** `omega` sees `match sigS … with … => lnV …` as an atom; put the length in a helper
   (`sigLen`) and prove `sigLen_some`/`sigLen_none`.
3. **Splitting.** `split` fails on `(match sigS c a b with …) env sp H`; use `cases hsig : sigS c a b` and then
   `simp only [hsig, …]`, or `show` the reduced form before `rw`.
4. **Positions.** After `simp` the template positions are literal (`h + 10 + 5`); pass those to the recursive call and
   move to `h + (lnV a + lnV b) + 5` with `rw [e5] at hT` / `CapT.pcEq e5`.
5. **Room.** The new operand block needs 16 bytes of stack room, the old one 24. Success transfers from old to new
   (`sig_sub`); failure-side lemmas assume room ≥ old + 24 (`sig_eqF`, `N + 24`) or are proved directly
   (`fail_ite`: LOCAL operands only fail with `.room`).
6. **Iterating.** A standalone file importing the predecessor module checks a lemma in ~2 s (`lake env lean T.lean`);
   a full Arm/apc root build takes ~10 min.

## 6. Build notes and cleanup (A2' track)
**Slot 6 (root package, Lean 4.34.1)**:
- Do not build it locally. `origin/build-cache` only has `sail-riscv-lean` built with 4.29.0. Under 4.34.1, lake rebuilds that model and fails ("Function expected" in `LeanRV64D/*`).
- The slot-6 runner uses `../deps/sail-riscv-lean` at `4cf120c8` (branch `keep_round1_deps-rv-regen434`), with its Lake cache in that checkout's `.lake`.
- To file a build, push `build-slot-6-<name>` = your sha + a `.build-request` file (`reply:`/`targets:`/`full:`/`axioms:`/`notes:`; copy one from an existing `build-slot-6-*` ref). Then message the runner.
- A2' used `build-slot-6-a2b` (f41cfd9).

**Generated files tied to C's source**: when C's source changes, regenerate all of them:
- `self_S`, B1, B2 (`boot/fixpoint.sh` steps).
- Cert (`cert/dump_pc.lean` + `gen_cert.py`).
- SrcLink (`srclink/gen.lean`).
- **`Nano/Expr/CData.lean`** (`Testing/nano/expr/gen_cdata.lean self_S_input.txt ExprC`). This one is not in `selfhost_gate.sh`. If it is stale, `Nano/Expr/CExpr` fails with a kernel `decide` mismatch.
- **`Nano/Expr/LeanC.lean`** (TRUSTED step: `XOUT=true Testing/nano/expr/lean_side.sh OUT self_S_input.txt`, then
  `gen_leanc.py OUT.x Nano/Expr/LeanC.lean`; checked by `Nano/Expr/CLean`). Also not in `selfhost_gate.sh`.
- `native_arm/GA_arm.bin` and `arm/B2_arm.bin`, plus their `SHA256SUMS`.
- If `rv2arm.lean` changes: CertArm (`gen_cert.py … arm`), `rv2arm.py` (the oracle), and `arm/rv2arm_rv.bin`, `rv2arm_arm.bin`,
  `B2_arm.bin` + `SHA256SUMS` (`test_arm.sh` checks them).

**Cleanup items (found during A2', present before it)**:
1. FIXED (e8cb192: work area moved above the QEMU device tree at 0xbfe00000; B3 = B2 under qemu-system again). Was: `boot/fixpoint.sh`'s qemu-system step (`selfrun.py O 80 512`) returns a0 = −1 here, also for the committed B2 and with larger sizes. So `selfhost_gate.sh`'s `fix` step fails. The 1 GiB user-mode shim (`qemu-riscv64-static shim_rv`) gives B3 = B2.
2. FIXED (A2' ARM layer, ffe07fc): `arm/rv2arm_arm.bin` was stale; regenerated with `rv2arm_rv.bin` and `B2_arm.bin`
   when `rv2arm.lean` changed. `test_arm.sh` reports the checked-in binaries match.
3. Arm/apc full-library build: RESOLVED.
   - `Blocks/BlockOK`: FIXED on keep_round1_backend-cleanup (premise `s.ly = LinkLay.lin 3`); `lake build Blocks` exit 0.
   - The `Apc` lib is not broken: it needs `stage.sh` first, by design (staged files are gitignored); then
     `lake build Apc.Axioms Apc.Stack` exit 0, 13 `#print axioms` lines, all standard (as `check.sh` does).
   - `Nano.Main.RvTop` / `Nano.Expr.CExprTop` build only in the root package (Sail RV), by design.

## 7. A3/A4: `/`, `%` (and xor on the proof side), branch keep_round1_backend-divxor
**Design (coordinator-approved, 2026-12-02).**
- J level: `aluf 9` = RV `divu` (x / 0 = all ones), `aluf 10` = `remu` (= Lean `%`). One J word = one RV word (`LinkLay.lin 0`), so J
  must carry RV's semantics.
- Codegen zero guard (Gen `g31`, p = 9): `divu t0,t0,t1; divu t1,t1,t1; srl t1,t1,t1; add t0,t0,t1`. t1/t1 is 1, or all
  ones when t1 = 0; shifted by itself that is 0, or 1, which turns divu's all ones into 0 (`Call.guard_div`). The guard is
  branch-free, so `bin_run` stays an exact-step lemma. BIN's template is 8 J words for op 9 and 5 otherwise (`binL`); its
  value is `binR` (= Lean `/` for op 9).
- Lean side: `Sem.binop` 9 = `/`, 10 = `%`; `binop_binR`; `TyN`/`OpV`/`SafeX`/`GoodW`/Gen `g36` admit BIN ops 1..10.
- ARM, first cut (decision (a), superseded): both ARM targets rejected ops 9/10, because the Sail ARM model's UDIV is
  computed in `Float` (FakeReal: `Arm/model/Armv9/FakeReal.lean:6`, `Instrs64.lean:34643`), wrong above 2^53 and
  unprovable (TRUST.md "Known defect").
- **ARM policy (owner, 2026-12-02):** ARM is proved on DeepMind only, RISC-V on Sail RV; Sail ARM is frozen at
  keep_round1_backend-divxor @ 051035f0 (`joint_close_sail` / `nano_correct_sail` / `nano_theorem_sail`). On
  keep_round1_backend-armdiv: (a) rv2arm path: `A64Sem` alu op ≤ 9 with `udiv` (`dm_udiv`), blocks `blk_div`
  (`cbz m,+3; udiv d,n,m; b +2; sub d,m,#1`) and `blk_rem` (`udiv x16,n,m; movz x17,0; madd x16,x16,m,x17;
  sub d,n,x16`), `armOK` accepts 9/10 with a, b ≠ x0; (b) native JArm path (`compileNano`): J `alu 9` / `alu 10`
  stay alu atoms with 4-word bodies (NatImg `NTm.a`): divu `udiv x16,n,m; udiv x17,m,m; sub x17,x17,#1;
  add d,x16,x17` (branch-free, scratch only until the last word; `ArmNat.div_eq`/`n_div`), remu as `blk_rem`
  (`n_rem`); `NTm.ok` op ≤ 10, `jk`/`jC`/`jop` unconditional again, translator `e15`/`e58`/`e40` (nano) extended; no
  new `A64SemN` fields. J-level test: `native_arm/edge_j/divrem_j.py` (test_jarm step 5). A fused guard atom (the
  8-word guarded `/` as one `udiv`) is a possible later optimisation; (c) gates: S5 JointCloseDM + leanchecker, slot 6, both fixed points, test_arm, test_native, cross matrix.
- Front end: no `^^^`, `/`, `%` tokens yet (§2(b)); the ops are reachable through the Lean-elaborator Expr entry.

**Pitfalls met.**
1. An `if op ≤ 8 then 8 else 0` in a view function (`NatEnc.jk`) breaks every `cases j <;> simp [jk] at k` that relied on
   `rfl`; `NatEnc.ite8_eq` (simp) closes the other kinds' cases, and the fused atoms need op ≤ 8 derived first.
2. rv2arm source is nano: a leading literal elaborates as `Nat` (`8 < b1 …` fails in CertArm); write `b1 … - 9 < 2`.
3. A generic `rw [a3_eq _ _ …]` matches the FIRST `a3` in the goal; remove the branches it must not see before.


## 8. rc3 migration notes (branch keep_round1_rc3)
- UInt64 `==` elaborates through `Std.PreorderPackage.toBEq … _private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`
  on rc3. `ExprSpec.beqInstU` emits that chain (owner: the emitter tracks elaboration); the `0` component is `Name.num`,
  so trusted `trName` folds `trComp` (`"0"` under a `_private` root becomes `.num _ 0`; every other name is unchanged).
  Close `deqB` fuel 13 → 19; InferN instance fuel 40.
- PARKED (coordinator, 2026-12-02, option (b)): `bridge/` lib `BridgeLegacy` (not a default target, kept in-tree) holds
  the legacy Mini-model spikes `Cmp`, `Ite`, `IteNat` and everything importing them (`Final`, `Final3`–`Final9`, `IteLt`,
  `Len`, `Push`, `Index`, `Bytes`, `Arith`, `Shift`, `Bits`). They state UInt64 `==` with the pre-rc3
  `instBEqOfDecidableEq` instance (`BeqEnv`), so they no longer match what rc3 elaborates. `GenIte` (BridgeReal)
  supersedes them; no gate uses them. `TopC` (was in `BridgeC`) imports `Final9`, so it is parked too.
  On rc3 every non-parked lib builds: Bridge (default), NanoExpr, NanoC, BridgeC, BridgeReal (815 jobs).
- `selfhost_gate.sh` step(): the old `( set -e; f ) || rc=$?` ignored `set -e` (bash disables it on the left of `||`),
  so a step PASSed whenever its last command did. Fixed to `( … ); rc=$?`. Gate results before this fix (8130b096 on)
  only show that each step's final echo ran.
