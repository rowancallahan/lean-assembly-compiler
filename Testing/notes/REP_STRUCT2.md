# REP-STRUCT-2: the component relations as structures, and a frame lemma for `Rep`

Branch `keep_round1_repstruct2`, base `keep_round1_final-green` @ f19456fe. Follows `REP_STRUCT.md` (its "not done" items 2 and 3).

Scope check first: `ArenaRep`, `ArenaRepI`, `TokensAt`, `DefsRep`, `RowRep` occur only in `Nano/Parser/ParInv*.lean` and in
notes: not in `Spec/`, `Main/*.lean`, a headline statement, `review_axioms.txt`, `Testing/scripts/generated.sha256`
(generator inputs) or a compiler source (`Par1`, …). None skipped. Only the 37 `ParInv*` files changed.

## 1. Structures

| relation | file | fields (old position → name) |
|---|---|---|
| `TokensAt h ts` | `ParInv.lean` | `word`, `sent0`, `sent2`, `count` (h[7]) |
| `RowRep h j d` | `ParInvState.lean` | `name`, `npw`, `nni`, `res`, `loop`, `nparams` (cell 6), `pfit` (cell 5), `params` |
| `DefTab h defs cur inDef` | `ParInvState.lean` | `nDefs` (h[12]), `defsLe`, `pfreeLe` (h[27]), `row`, `curRow`, `zeroAbove`, `pfreeZero`, `shRows`, `hashRows` |
| `ArenaRepI h arena vals I` | `ParInvRep.lean` | `nArena` (h[9]), `arenaLe`, `nVals` (h[8]), `valsLe`, `recs`, `ops`, `opsInj`, `opsSep` |
| `ArenaRep h arena vals` | `ParInvRep.lean` | `exI : ∃ I, ArenaRepI h arena vals I`; `nArena`, `arenaLe`, `nVals`, `valsLe` are theorems on it |

Two choices that are not the plain recipe:

- **`DefsRep h st inDef` is now `abbrev … := DefTab h st.defs st.cur inDef`.** A structure indexed by `st` itself would not be
  kept by `{ st with arm := a }` (the two states are not definitionally equal, and every `Rep` rebuild relied on that for the
  old `def`). Indexed by the two fields it reads, it is kept by `rfl`, like `BindsRep h st.binds` and `ArenaRep h st.arena st.vals`
  already were. Field access (`rD.curRow`) and `{ nDefs := …, … }` work through the abbrev; `DefsRep.hash` / `.len` are kept.
  The `curRow` field keeps its `if inDef then … else …` (opened with `simp only [ite_true]`, as before). `hashRows` is stated
  on `defs ++ [cur]` (was `rows st`): two proofs that rewrote with `rows_names` (`ParInvAssign`, `ParInvHdr`) now rewrite the
  list directly.
- **`ArenaRep` is `∃ I, ArenaRepI`** instead of a second copy of the 8 conjuncts (the old `ArenaRep.exI` is the field).

Method: every positional use was found by the compiler, not by grep: a temporary first field `dummy0 : True := trivial` in
each structure makes every positional read, `obtain` and `⟨…⟩` build fail while named ones still compile; all failures were
converted (positional projection → field; `obtain ⟨…9 names…⟩` → `have x := r.field` with the same names; `⟨…⟩` → `{ … }`),
then the dummy fields were removed. Nested patterns that are still `∧` (`⟨⟨crow, cs⟩, dlt⟩ := dcur`, `ShRows`) stay.

## 2. `Rep.frame` (`ParInvStep.lean`)

```
theorem Rep.frame (r : Rep h ts st fs) {K : UInt64 → Prop}
    (e : ∀ (i : UInt64), K i → bget h' i = bget h i) (ed : h'.drop 184384 = h.drop 184384)
    (tokens := by frame_keep) (shapes := by frame_keep)
    (status : ((Keeps K 0 1) ∧ (st'.acc = st.acc)) ∨ (bget h' 0 = …) := by frame_keep)
    … one such argument per component …  : Rep h' ts st' fs'
```

`K` is "the cells that did not change" (`Keeps K lo hi`: every cell of `[lo, hi)` is in `K`). Each component has a default,
`frame_keep`: its cells are in `K` (`omega`, with the caller's hypotheses) and the state fields it reads are the same (`rfl`,
or a hypothesis such as `hd : inDefF fs' = inDefF fs`). A component that changed is given by name. Example, all of `rep_arm`:

```
  exact r.frame (K := fun i => i.toNat ≠ 30) e (drop_bset0 _ _ _ (by decide))
    (arm := .inr (bget_bset_eq _ _ _ _ rfl (by rw [u]; omega)))
```

Of the 26 fourteen-line builds, **17 are now a `frame` call** (1–3 lines, plus `?_` goals for the changed components):
`rep_scratch`, `rep_arm`, `rep_sslot`, `rep_binds_clear`, `rep_flag`, `rep_asg`, `rep_arena`, `rep_v6`, `rep_cur`, `rep_nxss`,
`rep_set29`, `rep_take`, `rep_set11`, `rep_same`, `rep_tasks`, `rep_tok`, `rep_ty`. With the builds went their preambles
(`have rT := r.tokens; …`, `et`, `es`, `ea`).

A new `St` field / heap cell now costs: one field in `Rep` and `RepZ`, one argument with its default in `Rep.frame` and one
line in its proof, one line in each of the 8 builds below; nothing at the 17 frame sites unless they change that cell (if a
site's `K` wrongly covers it, `frame_keep` fails there, by name).

Not converted (8 builds, plus the one inside `Rep.frame`):

| build | why |
|---|---|
| `rep_append` (`ParInvAppend`) | the tail grows (`H ++ ws`): no `ed`, only `TokAgreeN` |
| `rep_init` (`ParInvInit`) | built from nothing |
| `rep_open` (`ParInvDefs`) | 11 of 14 components change |
| `repZ_of`, `rep_of_repZ` | field copies between `Rep` and `RepZ` |
| `repZ_frame` (`ParInvDefs`), `repZ_frameT`, `RZ` in `h_defClose` (`ParInvClose`) | `RepZ`, not `Rep`: would need a `RepZ.frame` (a copy of `Rep.frame` without `tasks`, ~35 lines for 2 sites; the third starts from a `Rep`). Not done. |

## 3. `NumP*` / `ParRun*`: listed, not changed

Not the same kind of chain: almost all are `Prod` projections on *values* (result tuples of compiler-source functions such
as `u42`, `bindSlots.go`, and list elements like `Nat × Nat × Ps`), so naming them means changing compiler-source types,
which is out of bounds. Lines with `.2.2`: `NumP*` 153, `ParRun*` 51 (also `MainTyP` 11, `ParSpecTail` 9, `SelfOKP` 5,
`ParInduct` 4, `NumSound` 3, `DBPar` 1, `NumSpec` 1).

| where | chains (depth ≥ 2) | what |
|---|---|---|
| `NumPLw` 49 lines, `NumPWalk` 30, `NumPDef` 28, `NumPMain` 20, `NumPCol` 17, `NumPBase` 7 | `R.…` 64 | result tuple of `u40`/`u42` (up to 11 components) |
| | `hsz.…` 57, `hsc.…` 24, `hnb.…` 15 | size / scan / bound hypotheses: 3–4-way `∧` (proof-side; the only candidates for a structure) |
| | `p.…` 53, `L.…` 29, `r.…` 20 | elements `Nat × … × …` of spec lists, `lf` results |
| `ParRunHdr` 12, `ParRunLoop` 10, `ParRunDef` 6, `ParRunExprMain` 5 | `e.…` 18, `(bindSlots.go …).2.2` | `bindSlots` results and their elements |

Left in `ParInv*` (61 lines): `NameAt`/`NameOK` results (`hNm.2.2`, 20), `BindsRep` (`rB`), `TasksRep` (`rK.2.1`),
`FrameArgs` results (`fX`, `fY`, `fE`, `fields`), `hg`/`k` case splits.

## Numbers

| | before (f19456fe) | after |
|---|---|---|
| lines with `.2.2` in `Nano/Parser/ParInv*` | 136 | 61 |
| lines with `.2.2` in `Nano/Parser` (all) | 374 | 299 |
| projection chains of depth ≥ 3 in `ParInv*` | 125 | 32 |
| fourteen-field `Rep`/`RepZ` builds | 26 | 9 (one is `Rep.frame`) |
| lines, `ParInv*` (48 files) | 11029 | 10971 |
| diff | | 37 files, +489 −547 |
| compile time, the 48 `ParInv*` modules of the Main build one at a time (`lean`, alternating base / new) | 158.3 s, 150.2 s | 156.7 s, 145.1 s |
| warnings per `ParInv*` module | | same count in every module |

Compile time: no real change. (The machine ran about twice as slow as in `REP_STRUCT.md`'s measurement; the base / new
runs were interleaved, so the comparison holds.) The line count drops by 58 although `Rep.frame` (61 lines with `Keeps`, `frame_keep`
and its doc) and the field docs were added.

## Verification

Machine: 4 cores, 15 GB, Lean 4.35.0-rc3, no `../deps/sail-riscv-lean-435` (so no root package: `ROOT=1` not possible).

- `cd Main && lake build Joint JointLean`: green before (958 jobs, from empty) and after (958 jobs, 7 min 10 s incremental, 0 errors).
- Each `ParInv*` module also compiled one at a time after every step (structures, frame lemma, each batch of sites).
- No `sorry` / `admit` / `native_decide` / new axiom; `joint` below prints the axioms of the 8 finals.
- `Testing/scripts/main_checks.sh`, on the final sources:

| step | result | detail |
|---|---|---|
| generated | PASS | [0s]  generated files: 222 inputs/outputs as recorded |
| spec | PASS | [0s]    Spec/ matches FROZEN.sha256 (16 files) |
| joint | PASS | [2s]  Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker | PASS | [1229s]  leanchecker --fresh Joint, JointLean: exit 0 |
| nocap | PASS | [1s]  ExprSpec.noCap_iff builds; axioms [propext, Classical.choice, Quot.sound] |
| bridge | PASS | [1s]  bridge/: lake build BridgeReal: exit 0 |
| close_e2e | PASS | [43s]  CloseE2E: 16/16 fragments all true; PreOk true (prelude, closePre) |
| prelude | PASS | [204s]  check_prelude.sh: exit 0 (tinyg.ndjson + PreludeX.lean sha256 as pinned; PreludeOk: acc ACCEPTED (2892 constants, 2500 declarations), ok PreOk = true) |
| prelude_reexport | SKIP | REEXPORT=1 check_prelude.sh (TinyG.lean re-export = pinned tinyg.ndjson): needs leanexport (lean4export v4.35.0-rc3) on PATH; not present |
| arm | SKIP | JointCloseDM + ApcSrc/BlocksSrc + leanchecker --fresh JointCloseDM: S5 (Main/lakefile-arm.toml); set ARM=1 to run here |
| x86 | SKIP | x86-64 back end on Kraken (Main/lakefile-x86.toml, native x86-64 self-host): set X86=1 to run here |
| rv | SKIP | RISC-V headline JointCloseRV.nano_theorem_rv (root package, Sail RV model): slot 6; set ROOT=1 to run here |
| root | SKIP | full root build + CLean, SelfInQuiet, SelfInPath, AuditSpace, SelfInWitness + review_axioms: slot 6; set ROOT=1 to run here |
| selfhost | PASS | [132s]  SELFHOST GATE PASSED |
| fuzz_lean | PASS | [226s]  widen_probe: 79 probes on rv arm, 0 FAIL, 5 narrow |
| fuzz_qemu | PASS | [73s]  qfuzz seed 20261203 n 150 nin 3: OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | [38s]  PASS remu: 344 pairs (RISC-V = translated A64 = model) |
| mathlib | SKIP | nano math library (NanoLib build, axioms, MathE2E, math_diff): needs ../deps/sail-riscv-lean-435 (root package dep); not present |
| leanc | PASS | [17s]  LeanC regenerates identically; CLean (C_lean_all) builds |
| nk_lean | SKIP | nk_lean: DEPFREE's checker, not in this tree |

`MAIN CHECKS: no FAIL (see SKIP lines for the parts slot 6 / S5 must run)`

A first run of the script failed `selfhost`, `fuzz_lean`, `fuzz_qemu`, `fuzz_j` because this container had no
`qemu-{riscv64,aarch64}-static` and no `aarch64-linux-gnu-gcc` (its Lean steps all passed); after installing them the
run above is the full second run. SKIPs: `rv`, `root`, `mathlib` need the Sail RISC-V model (`../deps`), absent here;
`arm`, `x86` are opt-in (S5 / Kraken); `prelude_reexport` needs `leanexport`; `nk_lean` is not in this tree. The root
package (`lake build` at the top, `review_axioms.sh`) was NOT built: `ParInv*` is in it too (lib `NanoSelf`), from the
same sources as `Main/`'s `NanoSrc`.
