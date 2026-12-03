# DEPFREE — a prelude checker in nano's subset, proved against con-leche (plan, 2026-11-30, PROGCK-ALT-A)

**Invariants that must never break (owner, 2026-11-30).** Every step of this plan preserves:
1. **Compiled code = con-leche's denotation.** The main theorems hold: the code compiled from a source computes exactly
   what con-leche denotes for the emitted expressions, with the link to Lean at the expression level.
2. **Self-hosting.** nano compiles itself; `nk` is written in nano's subset and compiled by nano, never by Lean's
   compiler.
3. **The expression side channel.** nano emits, for every definition, the Lean `Expr` its AST means (EXPR.md), and
   `nk` is subject to the same channel like any other nano program.


Owner's task: write a checker `nk` in nano's subset and prove it sound against the ONE con-leche fact the chain uses,
"`checkDecls .verified` accepts, hence a model exists" (`Close.PreludeOk.acc`), only for the constructs the prelude
uses. CLOSE-A option B, narrowed. This is a plan, sent before much code is written.

## 0. The target theorem

```
theorem nk_sound (bytes : List UInt8) (h : nkCheck bytes = true) :
    ∃ pre envPre, Close.closePre bytes = .ok pre ∧ Cached.checkDecls .verified closePins pre = .ok envPre
```

* With `PreOk pre = true` (also checked inside `nkCheck`, a syntactic `Bool` already in Lean, so it can be compiled
  as is), this is `Close.PreludeOk pre envPre`.
* Every downstream use is unchanged: `model_exists'`, `stores_of_accepted`, `natRec_of_accepted`, …
* `nkCheck` is an ordinary Lean function in nano's subset. Compiled by nano, the machine theorem says the code
  computes `nkCheck bytes`. So a machine run that answers 1 gives `PreludeOk` with no Lean-compiled binary in the loop.

**Why refinement of `Cached.checkDecls`, not a new model proof.**
* con-leche's soundness (`model_exists` → `Cached.checkDecls_sound` → `checkDecls_fullyChecked` →
  `fullyChecked_sound`) is stated over ACCEPTING RUNS of its cached functions:
  * `InstallRun` is phase A's chain of `annotDeclStep`s;
  * `GroupChecked` is phase B's `checkPending` from a fresh memo state.
* There is no theorem relating the pure reference checker (`Kernel/CheckDecl.lean: checkDeclsPure`) to the cached
  one, and no soundness theorem for the pure one.
* So the cheapest sound target is: "`nkCheck` accepts ⇒ con-leche's cached checker accepts the same declarations".
* A new model construction from scratch would redo con-leche's ~200k lines of model theory.

**Form of each simulation lemma: PARTIAL refinement.**
* `nk_f (enc x) = some (enc y) → f x = .ok y`, i.e. `nk` may give up (`none`, then a global reject) anywhere, but
  whenever it answers, con-leche answers the same.
* Soundness never needs completeness. Completeness on tinyg is a test (§3), not a theorem.
* This is what makes "only the constructs the prelude uses" possible: a branch the prelude never takes is implemented
  in `nk` as `none`.

## 1. What has to be mirrored (con-leche @3b37939f, measured)

Entry `Cached/Installed.lean:452 checkDecls`:
* **phase A**: `ds.foldlM annotDeclStep` (install, annotate, pending records);
* **phase B**: `checkPendingList` (re-check each record from a fresh memo state: `infer`, sort, `defeq` at
  `checkFuel = 100000`).

| piece | con-leche code (lines) | used by the prelude? |
|---|---|---|
| levels: subst, simplify, `leq` (fuel 10000), `isEquiv`, zeroness | `Kernel/Level.lean` (≈ 400) | yes: `param`/`succ`/`max`/`imax` all occur (tinyg: 11/16/21/8 level nodes) |
| expr ops: instantiate / abstract / lift / loose bvars / `annotate` (let elimination) / level instantiation | `Cached/ExprOpsC.lean` 1421 + `Kernel/ExprOps.lean` 3021 | yes (612 `letE`, 160 `proj`) |
| core: whnf (beta, delta, iota, proj, Nat-literal ops), infer, defeq (lazy delta, eta, struct-eta, proof irrelevance, offsets) | `Cached/CoreC.lean` 2029 (twin of `Kernel/Core.lean` 2115) | yes; which ARMS fire is measured in milestone M0 |
| memo state | `Cached/StateC.lean` 447 (`CheckCM := StateT CState CheckM`) | `nk` keeps NO memo; see risk R2 |
| declaration kinds | `Cached/ParsedC.lean` 307, `Installed.lean` 571 | tinyg: 984 def, 1324 thm, 3 axiom, 1 opaque, 4 quot, 127 inductive blocks |
| Nat-op pins (div/mod/gcd/land/lor/xor/shiftL/shiftR certificates) | `Kernel/Checker.lean` ≈ 300, `NatOpPins.lean` (generated) | yes (the Nat basis) |
| inductive installation: recognition, telescope, positivity, recursor generation, struct projection tables | `Kernel/Inductives/*` 6229 + `Cached/CheckerC.lean` 191 | yes: 127 blocks (Nat, List, Prod, Bool, Eq, …); only the SHAPES these use |
| reader: ndjson bytes → `Array Declaration` | `Frontend/*` | yes; CLOSE-A's `ndr.lean` (142 subset lines) already matches con-leche's parse on tinyg (structural hashes, byte-identical) |
| strings | `strVal` literals: 148 nodes | `strLitToConstructor` is needed only if a defeq/infer on a string literal fires (M0 decides) |

## 2. Milestones

Each milestone ends with: `nk` code in the subset, its Lean refinement lemmas (standard axioms, no sorry), and a
differential test (§3).

* **M0 — measure (≈ 3–5 d).**
  * Instrument a COPY of con-leche (local branch, never pushed upstream) to log, per declaration of tinyg ++
    preludeX:
    - which `whnfCore`/`infer`/`defeq` arms fire;
    - which inductive shapes are recognised;
    - which pins are used;
    - max fuel used, max expr size, total allocation.
  * Output: the exact arm list `nk` must implement.
  * Run con-leche on its own source as well, to see the margin.
  * Also decide the input route. tinyg is 8.0 MB and `Spec`'s `StartCorrect.inputSmall` is ≤ 2^20 bytes. Options:
    - (a) an owner Spec change raising the bound;
    - (b) chunked input with the tables carried between runs (CLOSE-A's chunking, needs a glue lemma);
    - (c) a compact binary encoding of the prelude produced by a proven encoder.
    M0 measures (c)'s size.
* **M1 — levels (first slice, ≈ 5–8 d).**
  * Mirror `Kernel/Level.lean`: `subst`, `simplify`, `leqCore`/`rest`/`imaxRules`/`byCases` (fuel 10000),
    `leq`, `isEquiv`, `isNeverZero`, `zeronessOf`, `instantiateLevelParams`, `allParamsDefined`.
  * Representation: levels as nodes in a `Buf` arena (tag word + child indices), names as interned `UInt64` ids.
  * Refinement relation `LvRel arena i l` ("node `i` of the arena encodes `l`").
  * Lemmas `nk_leq_sound : nkLeq a i j = some b → LvRel a i l → LvRel a j r → Level.leq l r = some b`, and one per
    function.
  * Pure, first-order, fuel-bounded functions with `Option` results: the smallest complete exercise of the method
    (arena encoding, partial refinement, fuel matching).
* **M2 — expressions (≈ 15–25 d).**
  * Expr arena; `instantiate`, `abstract`, `lift`, `hasLooseBVars`, `instantiateLevelParams`, `annotate` (let
    elimination).
  * `ExprRel` over the arena; lemmas per function against `ExprOpsC`.
* **M3 — core (≈ 30–50 d).**
  * whnf / infer / defeq, only the arms M0 lists, at the SAME fuel discipline (`checkFuel = 100000`), so that
    `nk`'s answer is con-leche's answer, not merely "a" correct answer.
  * Each `nk` call returns `none` where con-leche would consult its memo in a way `nk` cannot mirror.
* **M4 — declarations without inductives (≈ 10–15 d).**
  * Phases A and B for def/thm/opaque/axiom/quot plus the Nat-op pins.
  * Lemma: `nkFold` accepting ⇒ `InstallRun` and `∀ i, GroupChecked` (hence `checkDecls … = .ok`, via
    `checkDecls`' own unfolding: the two phases are `foldlM`s).
* **M5 — inductives (≈ 25–40 d).**
  * Recognition, telescope, positivity, recursor and rule generation, struct projection tables.
  * Only the block shapes M0 lists. A block of an unlisted shape makes `nk` reject.
* **M6 — assemble (≈ 10–15 d).**
  * `nk_sound`; `nkCheck` compiled by nano (needs packed output / per-buffer κ if the code exceeds 2^21 bytes: CLOSE-A
    §5 estimates several MB);
  * the per-program `Ev = Lean value` certificate for `nkCheck` (as `Cert.sem_C`/`C_lean` for C);
  * the machine theorem: running the code answers 1 ⇒ `PreludeOk`.

**Total**: ≈ 100–160 d of one agent. CLOSE-A's option B estimate was 100–185 d; narrowing to the prelude's arms and
shapes trims the top. The proofs dominate. Slow, steady pace: M0 and M1 first, then re-estimate.

## 3. Differential testing against the con-leche binary on tinyg

Three levels, each automated, each run in CI style on every `nk` change.

1. **Function level** (from M1).
   * A Lean harness (`#eval`, interpreted, or a compiled test exe) runs con-leche's function and `nk`'s mirror on the
     same inputs and compares `decode (nk (enc x))` with `f x`:
     - the inputs are every level / expr / defeq query that con-leche's instrumented run (M0) logs on tinyg ++
       preludeX;
     - plus random terms, and mutations of logged queries.
   * Any `some` answer that differs is a soundness bug (the lemma would be false).
   * `none` answers are counted: completeness on tinyg must reach 100% before M6.
2. **Declaration level** (from M4).
   * Per declaration of tinyg ++ preludeX: accept/reject and a structural hash of the installed constant (type, value,
     generated recursors), `nk` vs con-leche (`Cached.checkDecls` on the prefix).
   * CLOSE-A's reader already compares structural hash rows byte for byte.
3. **Whole run** (from M6).
   * `nkCheck` as nano machine code (nanorun, then QEMU/Sail) on tinyg vs `con-leche --verified` (2837 constants
     accepted).
   * Negative controls:
     - the swapped-motive `bool_sep` variant (con-leche rejects it, `nk` must too);
     - the false `nrec_succ` variant;
     - 100 single-byte mutations of tinyg (the verdicts must agree, and `nk` must never accept where con-leche
       rejects).

## 4. Risks

* **R1: fuel and order fidelity.** con-leche's answers depend on its exact fuel and dispatch order. `nk` must match
  them where it answers. The partial form helps: `nk` may stop earlier, never later.
* **R2: memo.** con-leche's cached core threads `CState` (memo tables). For `nk`'s refinement, results must not
  depend on memo contents. Either:
  - (a) con-leche already proves memo transparency (an invariant `CSOK…` appears in the soundness proofs; M0 checks
    whether a result-level lemma exists); or
  - (b) refine against the run with an EMPTY memo at each call, if con-leche's semantics allow (phase B already
    starts every record from `{}`).
  This is the main unknown; it is resolved in M0 before M1's proofs.
  **Resolved by design (2026-11-30).**
  * `CState` (`Cached/StateC.lean:102`) memoizes:
    - `whnfCore` (two modes), `whnf`, `infer`, `inferIO`, `defeq`, `annot` and `lsimp` results;
    - constant types and values and rule right-hand sides at level instances, all in `Std.HashMap`s;
    - `flushC` clears them at fixed points.
  * Because the core is fuel-bounded, a memo hit can answer where a fresh run at the remaining fuel would not.
    Transparency would need a fuel-monotonicity theorem that I did not find.
  * So `nk` MIRRORS the memo: functional association maps with the same lookup / insert / flush points. The
    refinement relation includes `MemoRel` (each `nk` map relates entry-wise to con-leche's map).
  * HashMap facts are used only through `get?`/`insert`/`{}`; to be checked that no code iterates a memo.
  * Cost: memory, bounded by the same flush points.
* **R3: input size** (8 MB vs the 2^20 Spec bound): an owner decision in M0 (§2).
* **R4: code size and memory.** nano has a bump allocator and no GC. M0 measures con-leche's total allocation on tinyg.
  If it is too large for the proven RAM window, `nk` needs arena reuse between declarations (natural: each record is
  checked from a fresh state).
* **R5: con-leche moves.** Pin to `3b37939f`. Any con-leche update re-runs §3 and may break lemmas.

## 5. First slice (approved by the coordinator 2026-11-30: M0 + M1, slowly; R3 waits for the owner; Spec/ untouched)

* M0's arm/shape log on tinyg ++ preludeX (instrumented local con-leche copy). The R2 question is answered with it.
* M1's `nkLeq`/`nkIsEquiv` in the subset, with the arena encoding, `LvRel`, and the two refinement lemmas.
* M1's differential test on every level comparison con-leche performs on tinyg.


## 7. Goal widened (owner, 2026-11-30): check ALL our proofs, as a coverage ladder

The design is unchanged: per-function partial refinement of con-leche's cached checker, so `nk` may give up and its
coverage grows monotonically. The target theorem generalises from the prelude to any export:

```
nkCheck bytes = true → ∃ ds env, parse bytes = .ok ds ∧ Cached.checkDecls .verified pins ds = .ok env
```

`model_exists` then gives the model for that export.

**The ladder.** Each rung is a differential-test target and a coverage number (§3):

| rung | input | declarations | status |
|---|---|---|---|
| L1 | the prelude (`closePre tinyg`) | 2451 decls, 2837 constants | first target (milestones M0–M6 above) |
| L2 | growing slices of the Joint export | dependency-closed prefixes of `Joint.nano_correct`'s export: the bridge, then Nano/Expr, then Spec/Arm | after L1 |
| L3 | the full final-theorem exports | `nano_correct` / `nano_close` / `nano_theorem*` | last |

**Measured: the `nano_correct` export** (the one SECOND-OPINION / check 7 ran; leanexport, 2026-11-30):

| quantity | L1 prelude (tinyg) | L3 `nano_correct` export | factor |
|---|---|---|---|
| bytes / lines | 8.0 MB / 155,804 | **777 MB / 14,036,137** | ≈ 97× |
| declarations | 2443 | **41,839** (17,653 def, 23,639 thm, 533 inductive blocks, 7 opaque, 3 axiom, 4 quot) | 17× |
| expr nodes (hash-consed DAG) | ≈ 138 k | **≈ 13.4 M** (app 11.1 M, lam 1.38 M, forallE 0.70 M, letE 131 k, proj 6.4 k) | ≈ 97× |
| names | 14,659 | 581,339 | 40× |
| Nat literals | 59 | 198, the largest **65 bits** | — |
| con-leche native (`--verified`, one export) | 2.2 s, 0.07 GiB peak RSS | **check 65.8 s, 1.58 GiB peak RSS** | ≈ 30× / 23× |

**What L2/L3 need beyond L1.**
1. **Constructs.**
   * 533 inductive blocks against 127. Measured (§6, M0 part 2): the full export adds mutual blocks (10),
     nested-inductive recursor rules (5 nested types) and string literals. All three are required at L3,
     because Spec-side and core types use them (`ExprSpec.Ev/EvB/EvL`, `ExprSpec.Na`, `ParSpec.Nd`, `Lean.Syntax`).
   * Nat literals above 64 bits: `reduceNat` and `litToCtorIfNat` on multi-word naturals. `nk` needs limb arithmetic
     on `Buf`s (CONLECHE_SUBSET.md G6), proved against `Nat` ops.
   * More `letE` (annotate) and projections; the same code paths, more volume.
2. **Input size.**
   * 777 MB against Spec's `StartCorrect.inputSmall` (2^20 bytes): ≈ 740× over. Chunking with the checker state
     carried between runs is not viable, because the state is the whole environment (≈ GBs).
   * L3 needs a STREAMING input interface in the spec (read the next block of the export from the machine), or one
     much larger input bound. This is an owner/Spec decision (R3, now required for L2/L3; L1 needs it too at 8 MB).
   * A compact binary pre-encoding of the export by a proven encoder could cut the size by perhaps 3–5× (ndjson is
     verbose), but not by 740×.
3. **Memory.**
   * con-leche peaks at 1.58 GiB for this export.
   * nano has a bump allocator with no reclamation, inside the proven RAM window (the ARM machines' window is
     `0x80000000..0xC0000000`, 1 GiB).
   * L3 therefore needs either:
     - (a) a compact `nk` representation: arena words instead of Lean objects (likely 3–5× smaller than con-leche's
       heap: no headers, no hash-map slack, names interned); or
     - (b) reclamation at declaration boundaries: phase B checks every record from a fresh state, so per-record
       scratch can be dropped and only the environment kept; or
     - (c) a larger proven RAM window.
   * (a)+(b) is the plan. The environment itself (≈ 13.4 M nodes × ≈ 4 words × 8 B ≈ 430 MB) fits, but not with
     room for copies.
4. **Run time.**
   * con-leche natively: 66 s.
   * nano code is unoptimised; estimate 10–100× slower, i.e. 10 min to 2 h per export on hardware, and much longer
     under nanorun/QEMU. Acceptable for a once-per-release check.
   * The differential tests (§3) run per declaration, so they can be sharded.

**Effect on the plan.**
* M0–M6 (L1) stand.
* New milestones after M6:
  - **M7** (L2): multi-word Nat; the remaining inductive shapes from the L3 coverage run; declaration-boundary
    reclamation. Differential runs on growing dependency-closed slices of the Joint export.
  - **M8** (L3): streaming input (needs the Spec decision); a full run per final theorem against
    `con-leche --verified`.
* Estimate after the L3 coverage run (§6, M0 part 2): M7 +35–60 d (multi-word Nat ≈ 10–15 d; mutual + nested
  installer and `pinArgsI` paths ≈ 15–25 d; string literals ≈ 3 d; reclamation ≈ 7–15 d). M8 +15–30 d once the Spec
  input decision is made. Total +50–90 d; the extra function count is small (6), but mutual/nested installation
  carries the heaviest refinement proofs in the installer.

## 8. Co-design of our proofs for checkability (owner, 2026-11-30)

The proofs about THIS compiler are ours, so we can write them in the styles our checker finds cheap: small, simple
kernel terms. Fewer checker features are then needed, and runs are faster.

**Where the `nano_correct` export's size comes from.**
* Method: "new nodes per declaration" = expression nodes lean4export emits right before each declaration (first use),
  over the 13.4 M nodes of the 777 MB export.
* Data: `/home/user/m0/joint_rows.pkl`; the script is in the session log.

| owner | nodes | share | declarations |
|---|---|---|---|
| con-leche's own proofs (`ConLeche.*`, incl. private) | 8,730,360 | **65.1 %** | 22,044 |
| bridge (ours) | 3,077,698 | 22.9 % | 8,467 |
| Lean core / Std / other | 1,089,338 | 8.1 % | 9,777 |
| nano Expr + nano (ours) | 512,920 | 3.8 % | 1,544 |

* `nano_correct` is machine-generic (`CompileCorrect` is a hypothesis), so the compiler proofs themselves are NOT in
  this export.
* The per-machine theorems (`nano_correct_dm` / `_sail`) add them. Measure those exports next.

**By name tag** (nodes; overlapping):

| tag | nodes |
|---|---|
| `_proof_` / `proof_` (tactic-generated auxiliary proofs) | 1.56 M |
| `match_` (matcher auxiliaries and their equations) | 1.21 M |
| `_eq_` | 0.32 M |
| `eq_def` | 0.18 M |
| well-founded recursion (`_unary`/`_binary`, 289 decls) | 0.38 M |
| `below` / `brecOn` (structural recursion) | 0.11 M |
| `decide` | 1,980 |
| `omega` | 710 |

**Biggest single declarations** (nodes):

| nodes | declaration |
|---|---|
| 173,156 | `Bridge.Close.ntr2._unary` (ours: WF recursion) |
| 161,564 | `ConLeche.Model.genNodeCalls` |
| 68,117 | `ConLeche.Cached.whnfAppC_sim._mutual` |
| 63,233 | `ConLeche.Model.blockTablesStage_of` |
| 49,445 | `Bridge.Close.lp_out` (ours) |
| 44,923 | `Bridge.GenIte.case_ite` (ours) |
| 44,380 | `ExprSpec.Ev_det` (ours) |
| 31,269 | `Bridge.Gen.XshProg.res_reserved` (ours) |
| 26,327 | `Bridge.Gen.RenProg.xshApp_ren` (ours) |
| 25,192 | `Bridge.Gen.XshOk.xshApp.match_12.eq_8` (ours, private) |

**Rules**, ordered by payoff.
1. **Modular boundary at con-leche (−65 %).**
   * Check con-leche's proof closure ONCE per pinned con-leche version, as its own export.
   * Our per-release export then imports `model_exists` (and the few other con-leche theorems we cite) BY STATEMENT:
     the checker verifies that each imported constant's statement hash equals the one in the separately checked
     export.
   * Our export drops to ≈ 4.7 M nodes, and con-leche's to a one-off run.
   * This is a checker feature (an "import with hash") plus a split export (lean4export of a module set). It is not a
     proof-style change.
2. **No well-founded recursion in our definitions** where structural recursion or fuel works.
   * `termination_by` compiles to `WellFounded.fix` with large `_unary` terms (382 k nodes over 289 decls; the top
     offender is ours).
   * nano code already uses fuel. Bridge-side helpers (`ntr2`) should follow it.
   * WF terms also need `Acc` reduction in the checker: a feature we can then omit.
3. **Small matches.**
   * Matchers and their equation lemmas are 1.5 M nodes. Big multi-arm `match`es on large inductives (e.g. `xshApp`'s
     `match_12`) generate one equation per arm, each restating the whole pattern.
   * Split them into small helper functions, one constructor each, and avoid overlapping or nested patterns and
     literal patterns.
4. **Small tactic proof terms** (1.56 M `_proof_` nodes).
   * Prefer lemma applications and `rfl` / `decide` on SMALL propositions.
   * `simp` closing big goals leaves big `Eq.mpr` chains: state intermediate lemmas instead.
   * `decide`/`omega` are already small here (≈ 2.7 k nodes); keep `decide +kernel` off large data.
5. **Nat literals ≤ 64 bits** where possible.
   * Located (§6, M0 part 2): six literals ≥ 2^64 − 2. Those above 64 bits are in core's `USize.size_eq` (2^64)
     and in con-leche's `satSucc_lt` / `toNat_sub_one` proofs (2^64 + 1, 2^65 − 2). None are ours.
   * With the con-leche boundary (rule 1), core's 2^64 remains, so `nk` needs multi-word literals anyway (M7).
   * Literals above 64 bits force multi-word arithmetic in the checker (M7). Write `2^64` as `UInt64.size`, or as a
     computed `Nat.pow` the kernel does not need to evaluate.
6. **Simple inductive shapes in our code.**
   * Structures and plain enumerations only.
   * No nested or mutual inductives, no indexed families unless needed.
   * Measured (§6, M0 part 2). Ours: mutual `Bridge.Real.Engine.HasTy/ArgsTy` and `Conv/ConvL`, mutual
     `NanoMain.TyN/TyL`, nested `Bridge.Close.RK`. Avoiding these does not remove the checker work, because Spec and
     core need the same shapes. Merging them is therefore low priority and should be done only where it simplifies
     a proof anyway.

**Process.**
* Rules 2–6 apply to new bridge/nano proofs.
* The listed offenders are refactored opportunistically, with the export's node count tracked per release as a
  metric: the "new nodes per declaration" script, run in CI on the export.
* Rule 1 is a design item for M6/M8.

## 6. Status

### M0, part 1: function coverage on tinyg (2026-11-30)

**Method.**
* `valgrind --tool=callgrind` on the UNMODIFIED native `con-leche --verified --jobs=1 tinyg.ndjson`
  (con-leche 3b37939f, Lean 4.35.0-rc3), so no source instrumentation was needed.
* The incoming call counts are aggregated per compiled function.
* Raw data: `Testing/depfree/m0/calls.json` (name → calls) and `uncalled.json`.
* Natively: 2.2 s, peak RSS 0.07 GiB, 2443 declarations accepted. Under callgrind: 10.6 G instructions.

**Coverage.** 687 of the 910 con-leche functions compiled into the binary are called (closures excluded):
* `Cached_*`: 139 of 174;
* `Frontend_*`: 92 of 159;
* `Driver_*`: 22 of 89.

**Fires** (calls):

| area | functions and call counts |
|---|---|
| whnf | `whnfCoreStepI` 118,725; `whnfStepI` 23,757; `unfoldDefinitionI` 95,684 |
| defeq | `quickDefEqI` 82,446; `defeqOffsetI` 53,782; `defeqBodyI` 49,706; `lazyDeltaReductionI` 16,174 |
| Nat literals | `reduceNatI` 88,915; `litToCtorIfNatI` 12,929 |
| infer | `inferSpineI` 72,478; `inferBodyIOI` 9,477; `inferBodyI` 7,455; `annotateBodyI` 5,033 |
| projections | `reduceProjCoreI` 26,224; `projCertI` 10,788 |
| iota | `iotaRecI` 8,471; `iotaCertsIAux` 32,064 |
| irrelevance | `propIrrelI` 33,125; `proofIrrelI` 135; `stuckIrrelI` 137 |
| structure certificates | `structEtaCertI` 270; `structUnitCertI` 133 |
| levels | `Level.simplify` 62,991; `Level.isEquiv` 16,055; `Level.leqCore` 15,061; `Level.leq` 322; `imaxRules` 53; `byCases` 83 |
| declarations | `checkPending` 2,295; `checkDeclC` 149; `checkBlockKS` 124 (inductive blocks); `checkBasisDeclC` 5; `certifyNatEqs` 7; `checkDivModPinF` 7 |
| inductive installation | nested positivity (`nestPos`, `Expr.nestOcc*`); struct field sorts |

**Never fires on tinyg** (89 checker-side functions; `nk` may implement these as `none`):
* `strLitToConstructor`: string literals are only type-inferred, never unfolded;
* the reduce-op pins (`ofReduceOp`, `ofReducePinA`, `reduce*PinGuard/Stored`, `checkReducePinF`), `trustCompilerOkF`;
* `checkShapelessS`; `projIndexedStructLike`; `structEtaProjCertsI`; `whnfTelescope` in the sum telescope;
* `Expr.mentionsConst*` / `mentionsAnyConst` (the non-nested positivity path);
* `checkOpaqueValC`, `checkThmValC`, `checkDefnValC`: these cached-path names do not fire, because phase A defers and
  phase B's `checkPending` does the work;
* error-message builders.

**Conclusion.** The prelude exercises almost the whole core (whnf, infer, defeq with all certificate families, iota,
projections, Nat literals) and the inductive installer, nested positivity included.
* Narrowing to "what the prelude uses" trims the edges: strings, reduce-op pins, shapeless blocks, indexed
  structure-like projections.
* It does not trim the core. The M3 and M5 estimates stand.

**Next in M0.**
* Arm-level counts inside the big matchers (callgrind sees functions, not match arms): a `dbg_trace` copy of
  `CoreC.lean`, only if M3 needs it.
* The memo-iteration check for R2.
* The total allocation for R4 (`--tool=massif`, or the RSS above: 0.07 GiB peak).

### M0, part 2: L3 coverage on the full `nano_correct` export (2026-11-30)

**Method.**
* The same callgrind method as part 1, on `con-leche --verified --jobs=1` with the 777 MB export.
* The run hit its 7000 s cap (835 G instructions).
* Phase A completed (41,840 `annotDeclStep`). Phase B got through 34,806 `checkPending` calls of ≈ 41.8 k (≈ 83%).
* Data: `Testing/depfree/m0/joint_calls.json` (incoming calls per con-leche function).

**Result: 6 functions beyond tinyg.**

| function | shape |
|---|---|
| `checkBlockDomsAtF` (block-agree spec), `memberIdxAt?`, `ctorMember?` | mutual inductive blocks (parameter agreement, positivity and ctor membership across members) |
| `Cached.pinArgsI`, `Expr.instSpineC` | nested-inductive recursor rules (pin instantiation) |
| `strLitToConstructor` | string literals reduced to `String.mk` |

* All else that the partial run reached was already reached on tinyg. The 217 functions that stay uncalled are
  mostly reduce-op pins, shapeless blocks and driver/IO code.
* Volume grows, not breadth: `reduceNatI` 16 M calls (tinyg 89 k), `readNatAt` 42 M, 530 inductive blocks checked.

**Shapes in the export, from the inductive records.**
* Mutual (10 blocks):
  - `ExprSpec.Ev/EvB/EvL`, `NanoMain.TyN/TyL`;
  - `Bridge.Real.Engine.HasTy/ArgsTy`, `Conv/ConvL`;
  - con-leche's `Rules.*` (6 members);
  - the `.below` companions of all of these.
* Nested (5): `ParSpec.Nd`, `ExprSpec.Na`, `Lean.Syntax`, `Bridge.Close.RK`, `ConLeche.PosTree`.
* Reflexive (6): `Acc`, `ConLeche.Denotes`, `Tower.TeleS`, `Rules.*`, `SetTheory.BT`.

**Big literals.**
* There are 6 literals ≥ 2^64 − 2.
* The ones above 64 bits: `USize.size_eq` (2^64, core) and con-leche's private `satSucc_lt` / `toNat_sub_one`
  proofs (2^64 + 1, 2^65 − 2).

**Consequences.**
* L3 needs the mutual and nested installer paths and string literals; Spec and core use them, so co-design cannot
  remove them.
* It needs multi-word literals as well, because core's 2^64 remains after the con-leche boundary.
* The M7 estimate is in §7.

### M1, pilot: the level arena and `isNeverZero` (2026-12-01)

**Code** (`bridge/Depfree/`, lib `Depfree` in bridge/lakefile.toml; std axioms, no sorry, no warnings):
* `LevelArena.lean`:
  - Arena: node `k` = words `3k, 3k+1, 3k+2` = tag, child/name id, child (tags 0 zero, 1 succ, 2 max, 3 imax,
    4 param). Children are node indices `< k`.
  - `LvAt nms a k l`: node `k` encodes `l`.
  - `z1`: `nk`'s `isNeverZero` for every node, by bottom-up tabulation (one fuel loop, `Buf` prims only).
  - `z1_sound`: `k < (z1 n a bnew 0).length → LvAt nms a k l → bget (z1 …) k = enc l.isNeverZero`, assuming
    `a.length + 3 < 2^64`. This is partial refinement: every entry produced is right.
  - Supporting lemmas: `z1_good` (loop invariant), `step_ok` (one node), `z1_len`.
* `Tab.lean`: the generic tabulation loop `tab` (a proof device). `tab_sound` gives partial refinement from a
  one-node step lemma. Each `nk` tabulation is shown equal to an instance by `zN_eq` (induction, `simp only`).
* `allParamsDefined`:
  - `y2` searches the parameter-id `Buf` and returns 1/0, or 2 when out of fuel.
  - `z2` tabulates over the arena; 2 propagates as "undetermined", so a fuel cut never gives a wrong verdict.
  - `z2_sound`: entry `k` is 2 or `enc (l.allParamsDefined params)`, under `PRel` (the ids name exactly `params`;
    interning is injective).
* `SubsetCheck.lean` (#eval): reads the `-- nk:begin`/`-- nk:end` regions of LevelArena.lean, so it checks exactly
  the proved text. `ExprSpec.emitXs` ACCEPTS `[z1, y2, z2, m]`.
* `DiffLevel.lean` (#eval), against con-leche on all 1200 levels of depth ≤ 2 over two parameters:
  - `z1` vs `Level.isNeverZero`: 1200 agree, 0 differ.
  - `z2` vs `allParamsDefined` at three parameter lists: 3600 agree, 0 differ, 0 undetermined.

**Front-end rules learnt** (nano's parser is stricter than Lean):
* `let x := v;` needs the `;`; a newline is not enough.
* A `Buf` argument must be `bnew`; `[]` is only the empty `List UInt8`.
* Locals cannot be named `a`, `e`, `j`, `l`, `m`, `r` (def letters); `_` patterns are rejected.
* An `if` used as a `let` value needs parentheses.
* Where no type is expected (a `let` value), an `if` must not mix a literal branch with a `let` branch
  (NumSpec `mixIte`); inline the `let` instead. The front end reports this as "num".
* An inner loop's fuel must be a numeral (< 2^64) or `len'` of the input; the outer fuel binder cannot be passed on.
  With partial refinement, the fuel amount matters only for completeness, not soundness.
* `set_option linter.unusedVariables false` is needed, since loop arms must name every state.

**Gap carried to M6.** That compiled code computes the Lean `def` is proved for C only (`C_lean_all`, EXPR.md §0).
For `nk` it needs the general `Ev` = Lean-evaluation result, or a per-program certificate as C has.

**Cost so far.** Writing and proving the pilot took about half a day, mostly `UInt64`↔`Nat` index bookkeeping.
The invariant pattern ("every present entry is right for every encoded level", induction on `LvAt` children) is
reusable for `allParamsDefined`, `subst`, `simplify` and `instantiateLevelParams`.

**`subst` (2026-12-01, `LevelSubst.lean`).**
* `y3` is the name search: first match, "none" (= `bsize`), or `U = 2^64-1` when out of fuel.
* `z3` builds the result in a second arena `d`, which is preloaded with the nodes of `vs`. `o[k]` is the result node
  or `U`, and `U` propagates to parents. The loop state is `(o, d, u)`.
* `tabS`/`tabS_inv` (Tab.lean): the generic loop with a state and an invariant indexed by nodes done.
* Lemmas:
  - `LvAt.mono`/`LvIn.mono`: a node entirely inside an arena keeps its meaning when words are appended.
  - `go_found`/`go_none`: con-leche's `subst.go` as a first-match lookup.
  - `F3_shape` and the per-tag `F3_t*`; `new3` (the new entry, case by node); `step3`.
* `z3_sound`: every entry is `U` or a `d`-node encoding `l.subst ks vs`.
  - Hypotheses: `KRel` (ids intern `ks`), `Inj`, `VRel` (preloaded nodes encode `vs`), and the 64-bit bounds.
  - Also `ks.length = vs.length`. con-leche's `subst.go` stops at the shorter list, so a caller must check the
    lengths, as con-leche's instantiation does before calling `subst`.
* `emitXs` ACCEPTS `[z1, y2, z2, y3, z3, m]`. Differential test (`decL` decodes `d`): 3600 agree with
  `Level.subst`, 0 differ, 0 undetermined.
* Cost: about 410 lines of Lean, and roughly 3 hours including the generic lemmas. Most of it is per-tag case work
  and arena-growth bookkeeping. `mono`, `tabS` and `w_new` carry over to `simplify`, `instantiateLevelParams` and
  M2's expression arena.

**`simplify` (2026-12-01, `LevelSimp.lean`; proved).**
* `combining` takes three loops:
  - `y4` peels the common `succ`s;
  - `g6` applies the base rules (zero / zero / `max`);
  - `y5` re-wraps the `succ`s.
* `z6` tabulates `simplify`. The `imax` tests (`= zero`, `= succ zero`, `rs` zero/succ) read node tags, which
  determine a node's level constructor.
* Overflow guard: a node met when `d` already holds `2^60` nodes gets `U`, so all index arithmetic is exact.
  (`combining` can add up to about 2^32 nodes per source node.)
* Lemmas:
  - `y4_ok` (peel), `y5_ok` (wrap), `g6_ok` (`combining` via `comb_succPow` and `comb_base`);
  - the shape-only `y5_shape`, `g6_shape` and `F6_shape`, needed because the loop invariant must also hold on
    malformed input;
  - `simp_imax_*` (con-leche's `imax` clause, case by case), `imaxR`, `new6`, `step6`.
* `z6_sound`: every entry is `U` or a `d`-node encoding `l.simplify`.
* `emitXs` ACCEPTS `[…, y4, y5, g6, z6, m]`. Differential test: 1632 agree with `Level.simplify` (1200 small
  levels, plus 432 `max`/`imax` over `succ` towers), 0 differ, 0 undetermined.
* Cost: about 600 lines of Lean, roughly 5 hours.
* Two techniques were needed against Lean's `split`, which exhausts simp's step budget on a large loop body:
  - equations are proved by `by_cases` with `rw [iteT/iteF]` on both sides (macro `both`);
  - shapes are proved with `ite_P`, "a predicate true of both branches holds of the `if`".

**Proof cost so far (M1).** `isNeverZero` and `allParamsDefined` took about 0.5 d together. `subst` (about 410 lines)
and `simplify` (about 600 lines) took about 1 d together. The arena, the growth lemmas and the generic loops are now
reusable for `instantiateLevelParams` and M2.

**Next in M1.** The `leqCore` explicit-stack pilot is done (G5 not needed; see the G5 pilot section). Next: the
`imax` arms of `leqCore`, `instantiateLevelParams`.

### Front-end certificate for nk (2026-12-01; owner direction via the coordinator)

**What.** The analogue of C's `CLean`/`C_lean_all`:
* `ExprLeanNK.nk_lean : emitXs ExprLeanNK.src = .ok ExprLeanNK.defs` (bridge/Depfree/NKLean.lean; kernel; standard
  axioms).
* nano's front end accepts nk's source bytes and emits, for every def, exactly Lean's elaborated and normalized
  Expr. That is 10/10 defs: z1, y2, z2, y3, z3, y4, y5, g6, z6 and `m`.

**How.** `Testing/depfree/fe/nk_fe.sh [--check]` does:
1. extracts the source from the `-- nk:` regions;
2. runs `lean_side.sh` (`XOUT=true`) to get Lean's Expr of every def;
3. runs `gen_leannk.py` to write `LeanNK.lean`. Steps 2–3 are the TRUSTED step, exactly as for C (EXPR.md §3);
4. runs `gen_stages.lean` to write `NKStages.lean` and `NKLean.lean`;
5. builds, and checks the axioms.

With `--check` it fails if the committed certificate is stale. Rerun it after any change to nk's source. It takes
about 30 s; the kernel checks take about 25 s.

**Why staged.** One `decide +kernel` of the whole `emitXs` run exceeded 15 GB.
* The kernel therefore checks the stages separately: lex, desugar, tokens, one `pDef` step per def via `chkDef`
  (chained by C's `SrcLink.pDefs_step`, now built in the bridge as lib `NanoSrcLink`), the numeral check, `emitAll`,
  and the final checks.
* `nk_lean` assembles them by unfolding `emitXs`.

**Finding: toolchain.**
* The certificate is checked against Lean **4.34.1**, the toolchain nano's emitter and C's certificate target.
* On **4.35.0-rc3** (con-leche's toolchain, which elaborates the Depfree proofs and the Joint/JointLean theorems),
  `x == y` on `UInt64` elaborates through `Std.PreorderPackage.toBEq … instLinearOrderPackageUInt64`, not
  `instBEqOfDecidableEq instDecidableEqUInt64`. So 9/10 nk defs (all that use `==`) do not match there.
* Consequences:
  1. `FrontEndOk` (JointLean, rc3) cannot hold for ANY program that uses `==` if its `lds` come from an rc3 export.
     This affects every nano program, C included. Fix options:
     - (a) nano's emitter targets rc3's instance;
     - (b) the normalization N1–N4 identifies the two instances;
     - (c) programs are exported with 4.34.1.
     It is the owner's call; it is reported to the coordinator.
  2. Transfer of `z1_sound` and the others to compiled code. Those lemmas are about the rc3 constants, and the
     certificate is about 4.34.1's elaboration. The missing link is the analogue of `C_lean_expr`: `Ev`(emitted Expr)
     equals the rc3 function. The two `==` instances are the same Bool function (both lawful), so this is a
     per-def proof, not a gap in meaning.
  3. Alternatively, nk could avoid `==`: x == y is ¬(x < y) ∧ ¬(y < x), and `<` elaborates identically on both
     toolchains. That would need the M1 proofs reworked, so it waits for the owner's choice on 1.

### G5 pilot: `leqCore` as an explicit-stack machine (2026-12-02): code, test and PROOF done (`y8_sound`)

**Decisions so far.**
* The owner moves the project to 4.35.0-rc3, and nano's emitter will follow rc3's `==` instance during HALT's
  migration. After that, regenerate the certificate with `Testing/depfree/fe/nk_fe.sh` on rc3: change the
  `ELAN_TOOLCHAIN` line from 4.34.1 to rc3 and update its comment. nk keeps using `==`.
* `y8` is NOT yet covered by `nk_lean`: `extract_nk.py`'s `NK_FILES` lists only LevelArena/LevelSubst/LevelSimp, and
  `MAIN` does not call `y8`. At the rc3 regeneration, add `bridge/Depfree/LevelLeq.lean` to `NK_FILES` and a `y8`
  call to `MAIN`, so it is done once rather than twice.

**Code** (`bridge/Depfree/LevelLeq.lean`, `nk` region; accepted by `emitXs`, so `SubsetCheck` lists `y8`).
* `y8 n s k z m l r e f v` is con-leche's `leqCore f l r d` restricted to the arms without `imax`. An `imax` arm, or
  fuel exhaustion (con-leche's `none`), returns `U`.
* State:
  - mode `m`: 0 = evaluate the task `(l, r, e, f)`; 1 = return the value `v`;
  - `e` = d + 2^63;
  - the stack is an APPEND-ONLY linked list in `k`. The frame at word `z - 1` is [kind (0 AND / 1 OR), l2, r2, e2,
    f2, parent z]; `z = 0` means empty; push = 6 `bpush`es with the new `z = bsize k + 1`; pop = `z := parent`.
* Arms, in con-leche's order (Kernel/Level.lean `leqCore`/`rest`):
  1. `f = 0` → U (con-leche: `none`);
  2. q: l zero ∧ d ≥ 0 → ret 1;
  3. w: r zero ∧ d < 0 → ret 0;
  4. then, with g = f - 1:
     - param/param → ret (ids equal ∧ d ≥ 0);
     - param/zero → 0;
     - zero/param → ret (d ≥ 0);
     - succ/_ → task (l.child, r, e - 1, g);
     - _/succ → task (l, r.child, e + 1, g);
     - max/_ → push AND (l.child2, r, e, g), then task (l.child1, r, e, g);
     - param or zero / max → push OR (l, r.child2, e, g), then task (l, r.child1, e, g);
     - everything else (imax) → U.
* Return mode:
  - `v = U` → U; empty stack → v;
  - AND frame: if v = 1, task (frame) and pop; else ret 0 and pop;
  - OR frame: if v = 1, ret 1 and pop; else task (frame) and pop.
* Differential test (`DiffLevel.diff8`): pairs of imax-free levels, d ∈ {-1, 0, 1}, fuel ∈ {10000, 3}. Result:
  207,558 agree, 0 differ, 0 cases of U against a con-leche verdict, 182,592 cases both none (fuel 3).

**Proof (done, 2026-12-02; `bridge/Depfree/LevelLeq.lean` after `nk:end`; std axioms, no sorry, no warnings).**
* `y8_sound`: `LvIn nms s i l → LvIn nms s j r → e.toNat = d + 2^63 → |d| + f < 2^62 → Inj nms →
  s.length + 3 < 2^64 → k.length + 6n < 2^64 → y8 n s k 0 0 i j e f 0 ≠ U →
  Level.leqCore f.toNat l r d = some (y8 … == 1)`.
* Structure, as planned:
  1. Semantic machine: `Fr`, `K` (frames on a result; `none` absorbs: `K_none`), `Sem` (`eval`/`ret`), `Ans`.
     `rest_max`, `rest_orP`, `rest_orZ` turn `rest`'s `do` arms into `Option.bind`; `K_and_bind`/`K_or_bind` say a
     pushed frame continues exactly that bind.
  2. Encoding: `Dec` (bias 2^63), `StkAt` (inductive over frames; `StkAt.mono`, `StkAt.le`, `StkAt.push`), `R8`.
  3. Step function: `S8` (the loop body with each self-call replaced by `.inr state`, each result by `.inl`) and
     `y8_succ : y8 (n+1) … = G8 n s (S8 …)`, proved by `simp only [apply_ite (G8 n s)]`: no `split` at all.
     `step_ret` (return mode) and `step_eval` (task mode: `cases lv <;> cases rv <;> by_cases d < 0`, one `simp only`
     on the tags, then a `first` over the transition lemmas `T_U`, `T_ret`, `T_ev`, `T_and`, `T_push`, `T_pp`).
  4. `y8_run` (induction on the loop fuel) and `y8_sound`.
* Elaboration trick: `step_eval` took 28 s until `Step8` was made locally irreducible (failed `refine`s in the
  `first` were unfolding it); now about 3 s. The whole file builds in about 6 s.

**G5 measurement and decision.**
* Cost: 428 lines (with comments and blank lines), about 0.5 h of proof work, against `z6`'s 600 lines / 5 h
  and the 2× threshold (1200 lines / 10 h). The explicit-stack proof cost LESS than the tabulation proofs.
* Recommendation: do NOT do G5 (non-tail recursion in nano) on this evidence. Keep explicit stacks.
* Reusable for M2/M3: the step-function pattern (`S`/`G`/`apply_ite`), the continuation semantics `K`/`Ans` with
  exact answer preservation, transition lemmas under a locally irreducible `Step`.
* Caveat, not measured: the `imax` arms. `byCases` and `imaxRules` call `subst`/`simplify` on NEW levels mid-recursion,
  so nk needs arena building inside the stack machine (z3/z6-style tabulation over appended nodes, or per-node
  versions of them). That is where the next cost is; measure it when those arms are added, before revisiting G5.

### Next: the `imax` arms of `leqCore` (design sketch, 2026-12-02; not started)

**Why they are needed.** On tinyg, `imaxRules` fires 53 times and `byCases` 83 times (M0). `isEquiv`, with 16,055
calls, also needs structural equality.

**What they need beyond `y8`.**
1. **Structural equality of two nodes (`eqL`).** It is used by the `imax`/`imax` shortcut (`a = x && b = y`) and by
   `isEquiv` (`simplify l = simplify r`). Implement it as an explicit-stack walk over node pairs, the same pattern as
   `y8` but with one frame kind. Estimate: about 150 lines.
2. **A growing arena.** `byCases` and the distribution rules build NEW levels in the middle of the recursion:
   - `simplify (subst [p] [zero] l)` and `… [succ (param p)] …`;
   - `max (imax a y) (imax x y)`.

   So the machine's arena becomes part of the state and only ever grows. `LvAt.mono` keeps every node index held in
   a frame valid.
   - Builders for the distribution rules are direct appends (`w_new`).
   - `ss p v x` = `simplify (subst [p] [v] x)` placed into the SAME arena: run `z3`, then `z6`, into a scratch arena,
     then copy the result's reachable nodes back with an index offset. The copy is a tabulation with a remap; its
     proof is `LvAt` of the copied node. Estimate: about 250 lines.
3. **A third frame kind, BYCASES `(p, l, r, d, f)`.**
   - On `true`: compute `ls`, `rs` with `ss p (succ (param p))`, then continue on the task `(ls, rs, d, f)`.
   - On `false`: return `false`.
   - `K` gets the matching arm, and answer preservation carries over.
   - Estimate: about 300 lines on top of `y8`'s proof, more than `y8` itself because `R` now quantifies over a
     growing arena.

**Progress.**
* Part 1 (`eqL`) is done, 2026-12-02: `bridge/Depfree/LevelEq.lean`, `y9`.
  - `y9_sound`: `LvIn` for both nodes, `Inj nms`, bounds, and `y9 n s k 0 i j ≠ U` give
    `(y9 … == 1) = decide (l = r)`. Standard axioms, no warnings.
  - `emitXs` ACCEPTS `[…, y8, y9, m]` (SubsetCheck).
  - Differential test (`DiffLevel.diff9`, all pairs of 600 levels of depth ≤ 2, fuel 100000 and 3): 697,896 agree,
    0 differ, 22,104 U (the fuel-3 runs).
  - Cost: 246 lines, about 15 min. The `y8` pattern (`S`/`G`/`apply_ite`, irreducible `Step`, `first` over the
    transition lemmas) carried over unchanged.
  - Not yet in `nk_lean`. Add `LevelEq.lean` to `NK_FILES` at the rc3 regeneration, like `y8`.

* Part 2 (`ss`) is done, 2026-12-02: `bridge/Depfree/LevelSS.lean`, `c10` (shifted copy) and `s11`.
  - Guards: the arena and the simplified arena must be below 2^40 words, so all index sums are exact. Because
    nano has no `/`, the node count travels with the arena.
  - `s11_ok`: `Inj nms`, `nms[p] = pn`, `c ∈ {0,1}`, `a.length = 3·na`, `LvIn a x l`, `s11 a na x p c = (b, nb, y)`
    and `y ≠ U` give:
    - `b = a ++ _`;
    - `b.length = 3·nb`;
    - `b.length < 2^41`;
    - `LvIn b y (simplify (subst [pn] [vOf c pn] l))`, where `vOf 0 = zero` and `vOf 1 = succ (param pn)`.

    Standard axioms.
  - Supporting lemmas:
    - `z3_all` and `z6_all`: the `z3`/`z6` soundness plus the result arena's length;
    - `c10_eq`: the copy loop equals `a ++ cp g f 0 m`;
    - `LvAt.copy`: a shifted copy keeps meaning;
    - `W0_ok`: the scratch value arena.
  - `emitXs` ACCEPTS `[…, y9, c10, s11, m]`. Differential test (`diff11`, all levels of depth ≤ 2 with imax,
    p ∈ {u, v}, both values, encoded after a prefix level; also checks the prefix and the node count):
    4,800 agree, 0 differ, 0 U.
  - Cost: 367 lines (with the nk code), about 1 h.
  - Lessons for later proofs. Prove such things over a version with the loop fuel ABSTRACTED (`s11F n`, with
    `s11 = s11F 4294967296` by `rfl`). With the literal present, three things hung for minutes:
    - `generalize` (kernel deep recursion);
    - `cases` on a tuple equation;
    - an inline `show … by omega` inside `rw`, whose fix is to hoist it to a `have`.

* Part 3 (the full `leqCore`, NOT STARTED; design, 2026-12-02). A new def `y12`, so that `y8` and its proof stay as
  they are.
  - **State.** `y8`'s state plus the arena `s` and its node count `na`; the arena is growing and part of the state.
    Invariant: `s.length = 3·na < 2^41`.
  - **Frames.** 7 words: kind (0 AND, 1 OR, 2 BYCASES), `l2`, `r2`, `e2`, `f2`, `p` (BYCASES only), parent.
  - **Arms after `y8`'s** (con-leche `rest`'s last arm, then `imaxRules`). They are reached only when `l` is
    zero/param/imax, `r` is zero/param/imax/max, and the pair is not one `y8` handles:
    1. `imax a b` / `imax x y` with `d ≥ 0`: `y9 a x` and `y9 b y` (fuel numeral). Both equal → ret 1; any `U` → `U`.
    2. `l = imax _ (param p)` (else `r = imax _ (param p)`): BYCASES. Push frame `(2, l, r, e, g, p)`, then
       `l0 := s11 l p 0`, `r0 := s11 r p 0`, and task `(l0, r0, e, g)`. On return `true`: `ls := s11 l2 p 1`,
       `rs := s11 r2 p 1`, task `(ls, rs, e2, f2)`. On return `false`: ret 0.
    3. `l = imax a (imax x y)`: append `imax a y`, `imax x y`, then their `max`; task `(new, r, e, g)`. Same on the
       right (rule 5).
    4. `l = imax a (max x y)`: append `imax a x`, `imax a y`, then their `max`; `simplify` it with a simplify-only
       `s13` (z6 plus copy, a subset of `s11`'s proof); task. Same on the right (rule 6).
    5. Otherwise `U` (con-leche: `none`).
  - **Semantics.** `K` gets a BYCASES arm: `some true ↦ K st (leqCore f (ss l p 1) (ss r p 1) d)`,
    `some false ↦ K st (some false)`. A lemma unfolds `byCases`' `do` into that bind, as `rest_max` does.
  - **Relation.** `R12` is `R8` over the current arena; `StkAt` gets the `p` word and a BYCASES case. Arena growth
    is handled by `LvIn.mono` and a new `StkAt.monoS`.
  - **Proof technique.** Abstract all literal fuels (`y12F`), and keep the `S`/`G`/`apply_ite` step function, the
    irreducible `Step`, and transition lemmas per arm.

* Part 3 status (2026-12-02, HANDOFF POINT): code written, proof NOT started.
  - `bridge/Depfree/LevelLeqFull.lean`: `s13` (simplify into the arena) and `y12` (the full `leqCore`). Mode 2 is
    a separate iteration for `imaxRules`/`byCases`; it uses loop fuel but not con-leche fuel. `emitXs` ACCEPTS
    `[…, s13, y12, m]`.
  - Differential test `diff12 25` (pairs of the first 25 distinct simplified levels, d ∈ {-1,0,1}, fuel 10000 and 3):
    2,601 agree, 0 differ, 0 cases of U against a verdict, 1,149 both none.
  - **Performance defect: FIXED (2026-12-02).** `s11`/`s13` used to copy the whole arena back, so the arena could
    double per `byCases`. Now `e14` first extracts `x`'s subtree into a fresh arena:
    - `y16`: a zero buffer;
    - `y14`: a descending mark pass with `bset`;
    - `y15`: an ascending compaction with a remap table.

    `diff12 120`: 47,511 agree, 0 differ, 0 cases of U against a verdict, 38,889 both none, in about 20 s. It did not
    finish in 10 min before the fix.
  - Proof of `e14_ok` (std axioms): a `Sub` predicate (nodes of `x`'s tree); `MI` (tree nodes at or above the cursor
    are marked, with marked children; `MI.step`, `y14_ok`); `CI` (tree nodes below the cursor have their copy;
    `CI.step`, `y15_ok`). `s11_ok`'s statement is unchanged; its proof gained the extraction step. `LevelSS.lean`
    is now 782 lines (about 410 of them for `e14`, about 1 h).
  - `s13_ok` is proved (simplify into the growing arena; the same statement shape as `s11_ok`, with `simplify l`).
  - **HANDOFF (2026-12-02, DEPFREE-2, context long): next is the `y12` proof.** Every building block is proved:
    - `y9_sound` (equality);
    - `s11_ok` (ss with v = zero / succ (param p));
    - `s13_ok` (simplify);
    - `LvIn.mono` (arena growth);
    - `y8`'s whole proof pattern (`LevelLeq.lean`), to copy and extend.

    Plan, in order:
    1. Semantic lemmas: `rest`'s last arm, `imaxRules`' six arms, and `byCases` as an `Option.bind`. For example,
       `byCases f p l r d = (leqCore f l0 r0 d).bind (fun b => if b then leqCore f ls rs d else some false)`, by
       `simp [Level.byCases]`, as `rest_max`. The `K` BYCASES arm needs `ls`, `rs` in the frame's terms:
       `vOf 1 pn = succ (param pn)`.
    2. `Fr` gets a kind (and/or/bc) and `p : Name`. `StkAt` gets 7-word frames and the `p` word (`nms[p]? = some pn`
       for bc). `StkAt.monoS`: arena growth `s → s ++ t` keeps `StkAt` (the frames' `LvIn` move by `LvIn.mono`).
    3. `R12` = `R8` + arena invariants (`s.length = 3·na`, `s.length < 2^41`). Mode 2 (`imaxRules`) relates to the
       semantic state `.eval l r d (f+1)` with "`rest` reached its last arm". It is simplest to make the mode-2
       semantic state `.imx l r d f st` with `Ans = K st (rest-last-arm f l r d)`.
    4. `S12`/`G12`/`y12_succ` via `apply_ite`, exactly as `y8_succ`. Mode 2 has `let (s1, q1) := s11 …`
       destructurings; prove `y12_succ` first and check that `apply_ite` still reaches the leaves through the
       matches. If not, give `G12` a `match`-commuting lemma.
    5. Step lemmas per mode: eval (as `step_eval` plus the branches into mode 2), mode 2 (by tags of `l.c2`/`r.c2`),
       and return (and/or/bc).
    6. `y12_run`, then `y12_sound`. Add hypothesis `nms.length < 2^64 - 1` (so no param id is `U`) and `Inj`.

    Expected cost: about 600–800 lines. Abstract every literal fuel (y9, s11 and s13 are called with literals
    inside `y12`, but they are separate defs, so treat them through their `_ok` lemmas and never unfold them).

  - A hypothesis needed by `y12`'s proof: `nms.length < 2^64 - 1`, so no param id is `U` (mode 2 uses `U` as "no
    param").

* **Part 3 PROOF DONE (2026-12-02, DEPFREE-3): `y12_sound`.** Standard axioms (`propext`, `Classical.choice`,
  `Quot.sound`), no sorry, no warnings; `lake build Depfree.LevelLeqPf` about 9 s.
  - Statement: `s.length = 3·na`, `s.length < 2^41`, `k.length + 7n < 2^64`, `Inj nms`, `nms.length < 2^64 - 1`,
    `LvIn` for both nodes, `e.toNat = d + 2^63`, `|d| + f < 2^62`, `y12 n s na k 0 0 i j e f 0 ≠ U` give
    `Level.leqCore f.toNat l r d = some (y12 … == 1)`.
  - Files: `bridge/Depfree/LevelLeqSem.lean` (123 lines: `Fr12`, `K12` with the BYCASES arm, `Sem12` with the
    `imx` state = `imaxRules` pending, `Ans12`, `byCases_bind`, `K12_bc`, `imR_l/r/3/4/5/6` for `imaxRules`' arms)
    and `bridge/Depfree/LevelLeqPf.lean` (889 lines, of which about 250 are the two verbatim copies of the loop
    body, `BV12` and `S12`). Proof proper: about 760 lines with the semantics, at the top of the 600–800 estimate.
  - Structure, as the handoff planned: `StkA` (7-word frames, `p` word for BYCASES; `mono`, `monoS`, `push`),
    `R12` = arena invariants + `RM` per mode, `Step12`; `two_s11` (both `s11` calls of `byCases`, used by the
    BYCASES push and the BYCASES return), `T_s13`, `dist_ok` (the three appended nodes of a distribution rule),
    `T_bc12`, `T_go12`, `T_d6`; `step_ret12`, `step_eval12` (incl. `T_ii12`, the `imax`/`imax` shortcut through
    `y9_sound`), `step_imx12` (81 shape cases, one `first`); `y12_run`, `y12_sound`.
  - **Elaboration traps found (record for M2/M3):**
    1. `y12`'s equation lemmas do not generate (even `#check @y12.eq_1` runs > 3 min). Workaround: `y12_unf :
       y12 (n+1) … = BV12 n …` by `rfl`, with `BV12` the body copied VERBATIM (same `let (a, b) := …` matches).
       A copy with projections (`T.1`, `T.2.1`) instead of the matches makes the KERNEL whnf the `s11`/`s13`
       calls (struct eta) and it never finishes.
    2. For the same reason every `simp` over the loop body needs `(config := {etaStruct := .none})`: plain
       `simp`/`dsimp` rewrites the `Prod` matches into projections, and the kernel then reports deep recursion.
       `G12` is pushed through the matches by `G12_m1`/`G12_m2` (`cases T; rfl`).
    3. `lake env lean` does not pass the lakefile's `--tstack=400000`; pass it by hand when checking one file.
  - Not yet in `nk_lean`: add `LevelLeqFull.lean` (with LevelLeq/LevelEq/LevelSS) to `NK_FILES` at the rc3
    regeneration (pending HALT's migration).

* **`isEquiv` DONE (2026-12-02, DEPFREE-3): `bridge/Depfree/LevelEquiv.lean`, nk `q17`, `q17_sound`.**
  - `q17 s na x y`: `s13` both nodes into the arena, `y9` on the results (equal → 1), else `y12` (fuel
    `defaultFuel` = 10000, diff 0) both ways on the simplified nodes. The `l == r` fast path is omitted: it is
    verdict-neutral (con-leche's `isEquiv_eq_withoutPtr`, which the proof uses).
  - `q17_sound`: `s.length = 3·na`, `s.length < 2^41`, `Inj nms`, `nms.length < 2^64 - 1`, `LvIn` for both nodes,
    `q17 … ≠ U` give `Level.isEquiv l r = some (q17 … == 1)`. Standard axioms. 94 lines with the code; about 20 min.
  - `emitXs` ACCEPTS `[…, y12, q17, m]`. Differential test `diff17 200` (all pairs of 200 levels of depth ≤ 2,
    imax included, not pre-simplified): 40,000 agree, 0 differ, 0 U.
  - Not yet in `nk_lean`: add `LevelEquiv.lean` to `NK_FILES` at the rc3 regeneration.

* **M1 status (2026-12-02, DEPFREE-3).**
  - DONE: `isNeverZero` (z1), `allParamsDefined` (z2), `subst` (z3), `simplify` (z6), structural equality (y9),
    `ss`/simplify into the arena (s11, s13), full `leqCore` (y12; `leq` is y12 at `defaultFuel`, diff 0, see
    `y12_leq`), `isEquiv` (q17). All proved, standard axioms.
  - `instantiateLevelParams` is NOT a level function. It is `Expr.instantiateLevelParams` (Kernel/Level.lean:230;
    the cached `instLevelParamsP`, ExprOpsC.lean:753) and needs the Expr arena, so it moves to M2. Its level
    part (`vs.map (Level.subst ks us)`, sorts) is `z3`, done. Its binder part is `Level.substPW ks us m.pw`.
  - `zeronessOf`/`substPW` also move to M2. They produce `PropWhen` (Kernel/PropWhen.lean, 1081 lines), a sealed
    type whose canonical form is a list of names sorted by `Name.cmp`. They are used only in binder metadata.

### M2 plan (draft, 2026-12-02, DEPFREE-3; not started)

**What nk must refine.** `Cached.checkDecls` runs the `…XP` memo walks of `Cached/ExprOpsC.lean`. Each is proved
equal to a pure `…P` spec (`resTerm_eq`/`resBool_eq`): `instantiate1P`, `instantiate1LiftP`, `instantiateListP`,
`instantiateRevP`, `abstract1P`, `abstractRangeP`, `instLevelParamsP`, `wscopedBP`, `leavesSubP`. nk refines the
`P` specs and never sees a memo. The `P` specs cut off on derived data (`bvarB ≤ d`, `fvarB`, `!hasLP`) and return
the node itself. Mirroring a cutoff is optional, since it is semantically the identity, but it saves work.

**Encoding (step 1, about 300 lines).**
* An Expr arena separate from the level arena, with 4-word nodes `[tag, a, b, c]`:
  - bvar `[0,i]`, fvar `[1,idx,ty]`, sort `[2,lvl]`;
  - const `[3,name,lstart,len]`, with the level ids in a separate list buffer;
  - app `[4,f,a]`, lam `[5,ty,body,pw]`, forallE `[6,ty,body,pw]`, letE `[7,ty,val,body]`;
  - lit `[8,litId]`, proj `[9,sname,idx,e]`.
* `ExAt nms lits a k e`, like `LvAt`, with `mono`, `rd_*` read lemmas and `w_new` builders, copied from
  LevelArena/LevelSubst.
* **Names are interned in `Name.cmp` order** (an encoder obligation, checked once on the input table). Then
  `PropWhen`'s canonical sorted list is a sorted id list, and `inter` is an id-merge.

**PropWhen (step 2, about 400–600 lines, the main RISK).**
* nk keeps a pool of sorted id lists (`never` is a distinguished word).
* The proof goes through the type's PUBLIC API only. CHECKED 2026-12-02, and it is sufficient:
  - `toList`/`toList?` and `sorted_toList` are public;
  - `ifAllZero_toList : pw ≠ never → ifAllZero pw.toList = pw`;
  - also `eq_of_toList`, `casesZ`, `canon`/`merge` (public, sorted by `Name.cmp`).

  So every datum is `never` or `ifAllZero` of a `Name.cmp`-sorted list. Encode it as the sorted id list; no
  upstream request is needed.
* Functions: `zeronessOf` (tabulation over the level arena), `inter`, `substPW`.

**One generic rebuild machine (step 3, about 700–900 lines, as `y12`).**
* `instantiate1P`, `instantiateListP`, `instantiateRevP`, `abstract1P`, `abstractRangeP`, `liftLooseBVars`,
  `lowerBVars` and `instLevelParamsP` are all the same shape: a structure-preserving rebuild in which only the
  leaves (bvar, fvar, sort, const) and the binder metadata change, and the depth grows under `lam`/`forallE`
  bodies and the `letE` body.
* Write ONE nk explicit-stack machine `xm op …` with an op word selecting the leaf action. Prove it once against a
  generic Lean spec `mapD (leaf : Nat → Expr → Expr) (meta : BinderMeta → BinderMeta) d e`.
* Then each con-leche `P` op is a pure-Lean lemma `opP … = mapD …`: about 30–80 lines each, no nk.
* nano has no higher-order functions, so the op word is the only way to share the code. The cost is one big
  case split in the leaf step.
* `instantiate1`'s leaf `lift v d` is a call into the same machine (op = lift), placed into the arena first.

**Bottom-up predicates (step 4, about 150 lines each, `tab` pattern).** `bvarBound` (`lam t b ↦ max (bvarBound t)
(bvarBound b - 1)`), `hasFvar`, `hasLP`, then `wscopedBP d e` = `bvarBound e ≤ d`, by a lemma. `leavesSubP` needs
the fvar-leaf list. Treat it in M3 with its caller.

**Then `annotate` (let elimination, Checker.lean:40).** Read it first. It interleaves with `infer`, so it may
belong to M3.

**Proof-engineering rules carried over from M1.**
1. Abstract every literal fuel (`…F n` with `rfl`).
2. Prove one-iteration unfolding with `rfl` against a VERBATIM body copy; equation lemmas of big loop defs may
   never generate.
3. Use `simp (config := {etaStruct := .none})` on any body with `let (a, b) :=`.
4. Use the step-function pattern `S`/`G`/`apply_ite` with `Step` locally irreducible and transition lemmas per arm.
5. Pass `--tstack=400000` when checking a single file.
6. `rw [e]; rfl` rather than `simp [e]` where `List.append_assoc` normalisation breaks a match.

**Order and estimate.** 1 → 2 (check the API first) → 3 → instances → 4. About 2,500–3,000 lines. At M1's rate
(y12: about 760 lines in about 2 h of proof work after setup) that is about 2–4 working days, well under the
original 15–25 d.
* Coverage on tinyg (M0) decides what can stay `U`. `instantiateRevP` and `abstractRangeP` should be confirmed as
  hot before they are done.

* **HANDOFF (2026-12-02, DEPFREE-3, context long).**
  - M1 is complete except the two items moved to M2 (above). Latest commits: `y12_sound` b9c0e24, `q17` a6dd474,
    and the M2 plan.
  - Build: `cd bridge && lake build Depfree.LevelEquiv` builds everything. Elan was installed by hand
    (`~/.elan`), and `lake build ConLeche.Verify.Level` / `Nano.Expr.ExprSpec` are needed for LevelEquiv /
    SubsetCheck.
  - Next: M2 step 1, the Expr arena, starting with the interning-order obligation. Before coding,
    confirm the hot `P` ops from M0's callgrind data (`Testing/depfree/m0/calls.json`).
  - Still pending (HALT): rc3 switch of `nk_fe.sh` and `NK_FILES` += LevelLeq, LevelEq, LevelSS, LevelLeqFull,
    LevelEquiv; regenerate the certificate.

**Estimate.** About 700 lines, about 1–1.5 d at the observed rate. That is still below the G5 threshold. Re-measure
after `eqL` and `ss`.

### M2 progress (2026-12-02, DEPFREE-4)

**Design change from the draft plan: ONE arena.** Levels and expressions share M1's 3-word arena. Level nodes
keep tags 0–4, so every M1 lemma (`LvAt`, `y9`, `y12`, `s11`, `q17`, …) applies to the mixed arena unchanged.
Expression nodes use tags ≥ 5, and 3-field nodes go through a helper node:
* `[5,i,0]` bvar; `[6,idx,ty]` fvar; `[7,u,0]` sort;
* `[8,name,ls]` const, with level lists 9 nil / `[10,u,tail]` cons;
* `[11,f,a]` app;
* `[12|13,ty,q]` lam/forallE with `q=[15,body,pw]`;
* `[14,ty,q]` letE with `q=[16,val,body]`;
* `[17,litId,0]` lit;
* `[18,e,q]` proj with `q=[19,sname,idx]`;
* PropWhen: 20 never, or a name list `[21,id,tail]`/`[22,0,0]` meaning `ifAllZero ns`.

Spec: `ExAt nms lits a k e` (bridge/Depfree/ExprEnc.lean).

**Name interning order is NOT needed for soundness.** `inter (ifAllZero ps) (ifAllZero qs) = ifAllZero (ps ++ qs)`,
and `ifAllZero` depends only on membership (`eq_of_mem_iff`). So nk builds PropWhen lists in any order, with
duplicates. Canonical (sorted, deduplicated) lists are only needed where M3 compares binder data for equality.
Decide this when M3 needs it.

**Slices 1–2 DONE (commits de07d52, 007a0b6): the generic depth-indexed rebuild.**
* nk `x20`/`x21` (ExprArena.lean): one explicit-stack machine with 9-word frames. The op word selects:
  - 0 `instantiate1`;
  - 1 `liftLooseBVars`;
  - 2 `instantiate1Lift`, which switches to a lift task at the hit;
  - 3 `abstract1`;
  - 4 `abstractRange`;
  - 5 `instantiateList` over the first `q` values of `vb`. The hit is a nested task with the shorter prefix.
    `instantiateRev` is this op on the reversed buffer.
* Spec (ExprEnc.lean): `rb op c e`, plus `rb_i1/lf/i1l/a1/ar/il`, which show `rb` = con-leche's Kernel functions.
  con-leche's own `*_spec` theorems show those equal the cached `…P` walks.
* Proof `x21_ok` (ExprArenaPf.lean, 1002 lines): any non-`U` answer is a node of the grown arena (the old arena is
  a prefix, `AI` holds) encoding `rb op c e`. Named instances: `x21_inst1`, `x21_lift`, `x21_inst1Lift`,
  `x21_abstract1`, `x21_abstractRange`, `x21_instList`. Standard axioms.
* Diff `DiffExpr.diff 3000 6`: 21,000 agree, 0 differ, 0 U. `emitXs` ACCEPTS.

**Slice 3: `instantiateLevelParams` (ExprILP.lean).**
* nk `y23`/`q23` = `Level.substPW`; `x24`/`x25` = the full rebuild (levels, level lists, fvar types, binder pw
  via `q23`).
* Results are the arena plus a TRAILER node `[23, result, count]`, so there are no tuple results and no
  destructuring (avoids the y12 trap).
* Diff `diff25 3000 6`: 12,000 agree, 0 differ. `emitXs` ACCEPTS.
* PROVED, standard axioms, no sorry:
  - `q23_ok` (ExprILPPf.lean): `substPW`. It uses `zl`/`sl` (zero-ness as `Option (List Name)`), `Eqv`
    (agreement up to membership), `zeronessOf_eq` and `substPW_ifAllZero`. `Fin23` includes a length bound, so
    the trailer can be read even for a `U` result.
  - `x25_ok` (ExprILPPf2.lean): `FinI s (x25 kb ub s na x) (.e (e.instantiateLevelParams ks us))`. Hypotheses:
    `AI`, `KU` (the ids `kb` intern `ks`, the nodes `ub` encode `us`, equal lengths), `Inj`, `ExIn`.
  - Values are a sum `Vx` (expr | level | level list). The frame stack is TYPED (`StkI … e`: the sort a returned
    value must have), which is what makes the binary builds (`nb_binV`) well-sorted.
  - Kind 5 (binder) calls `q23` and reads the trailer (`trl`).
* Line count, M2 so far: 3,037 (code 262, proofs about 2,600, test 180).

**HANDOFF (next).**
1. Bottom-up predicates (`bvarBound`, `hasLP`, `allLevelParamsDefined`). Then `annotate` (Checker.lean:40):
   read it first; it may belong to M3.
2. Optional: corollaries linking `x21`/`x25` to the cached `…P` functions via con-leche's
   `Verify/Cached/OpsC.lean` `*_spec` lemmas (instantiateRev = instantiateList on the reversed list).
3. Still pending, HALT's: rc3 `nk_fe.sh`, and `NK_FILES` += LevelLeq, LevelEq, LevelSS, LevelLeqFull,
   LevelEquiv, ExprArena, ExprILP.

Build: `cd bridge && lake build Depfree.ExprILPPf` (elan in `~/.elan`). Single file:
`lake env lean --tstack=400000 F`.

### M2 slice 4 and the M3 plan (2026-12-03, DEPFREE-5)

**Slice 4 DONE: the bottom-up predicates (commits 56f5a46 code + test, dee3aa7 proofs).**
* nk (`ExprPred.lean`, 171 lines incl. spec): five `tab` loops over the mixed arena, one result word per node.
  Each loop can start from a nonempty table, so the tables extend as the arena grows.

  | loop | computes | values |
  |---|---|---|
  | `z26`/`c26` | `Expr.bvarBound` (the `bvarB` field) | exact below 2^40; ≥ 2^40 = undetermined |
  | `z27`/`c27` | `Expr.fvarRange` (the `fvarB` field) | same |
  | `z28`/`c28` | `Expr.hasLevelParam` (`hasLP`), `Level.hasParam`, level lists, PropWhen | 1/0, exact |
  | `z29`/`c29` | `Expr.allLevelParamsDefined params` (params = id buffer `q`), also levels, lists, PropWhen | 1/0, 2 = undetermined |
  | `z30`/`c30` | `wsI`, the `d`-independent half of `wscopedB`; reads the `z27` table | 1/0, 2 = undetermined |

* `wscopedB_eq : e.wscopedB d = (decide (e.fvarRange ≤ d) && wsI e)`. This is what makes `wscopedB` (whose
  cursor changes at `fvar`) bottom-up. `looseBVarsBounded k ↔ bvarBound ≤ k` and `hasFvar ↔ fvarRange ≠ 0` are
  con-leche's own lemmas (`looseBVarsBounded_iff`, `fvarRange_bne_zero`).
* PROVED (`ExprPredPf.lean`, 422 lines), standard axioms, no sorry: `z26_good`/`z26_sound`, `z27_good`, `z28_good`,
  `z29_good`, `z30_good`, `ws_ok` (reads `wscopedB d e` off the two tables). Each is one `step` lemma (one case per
  constructor of `LvAt`/`LsAt`/`NlAt`/`PwAt`/`ExAt`) plus `tab_good`. New helpers: `rdhp` (helper-node reads at
  `p = 3k`) and the tactic `tg` (unfold a tag test).
* Diff `DiffExpr.diffP 3000 6`: every node of the arena that decodes to an expression is checked against con-leche
  (`bvarBound`, `fvarRange`, `hasLevelParam`, `allLevelParamsDefined` for 3 param lists, `wscopedB` for d = 0..5).
  Result: 112,887 agree, 0 differ. The generator adds fvar annotations that contain fvars, so `wsI` is exercised.
  The older suites still give 21,000 / 12,000 agree, 0 differ. `emitXs` ACCEPTS (z1 … z30).
* Cost: about 2 h including container setup (elan reinstall). Lines: code 171, proofs 422, test +45.

**Decision: `annotate` (and its let elimination) is M3, not M2.** `annotateBodyI` (CoreC.lean:1825) is a slot of the
knot: its `letE` arm calls `r.infer`, `ensureSortI` and `r.defeq` before ζ-reducing with `inst1M`; the binder arms
call `inferIO`/`ensureSortI` to write the PropWhen datum (`annotPwPiI`, `annotPwLamI`); the `proj` arm calls `whnf`.
Its pure parts (`inst1M`, `abstractRangeM`, `instListRevM`) are M2's `x21` ops, already done.

**M2 is complete.** Total M2: code ≈ 600 nk lines (`x20`, `x24`/`q23`, `z26`–`z30`), proofs ≈ 3,000 lines, tests
≈ 260 lines. Optional leftovers: corollaries from `x21`/`x25` to the cached `…P` walks via con-leche's `*_spec`
lemmas (OpsC.lean). They are cheap and best done when M3 first calls them.

#### M3 plan: the core (whnf / infer / defeq / annotate, con-leche's `Cached/CoreC.lean`)

**What is mirrored (measured, CoreC @3b37939f).**
* 2,029 lines, 77 defs. The knot `coreKnotI fe fuel` (CoreC:1961) is a record of six closures: `whnfCore`
  (two modes, cheap-proj or not), `whnf`, `infer`, `inferIO`, `defeq`, `annotate`. Level `n+1` calls level `n`
  (`prev ()`); level 0 throws. So the knot fuel is the NESTING DEPTH (`checkFuel = 100000`), not a step count.
* 136 knot call sites (`r.whnf` 33, `r.defeq` 28, `r.inferIO` 26, `r.infer` 21, `r.whnfCore` 14, `r.annotate` 14).
  385 monadic binds in total; most of the rest are calls to M2 operations (`inst1M`, `abstractRangeM`,
  `instListRevM`, …) or pure reads.
* Biggest bodies: `majorToCtorI` 125, `inferBodyI` 106, `iotaRecI` 97, `annotateBodyI` 97, `reduceNatI` 75,
  `structEtaCertWithI` 68, `inferBodyIOI` 52, `inferSpineI` 51, `proofIrrelI`, `lazyDeltaStepI`, `defeqStuckI` 49.
* NO `try`/`catch` anywhere in CoreC, StateC, ExprOpsC or Installed. Every throw ends the record, so nk needs no
  error values: a con-leche throw is an nk give-up (`U`). Only success paths are simulated.
* Memo (`CState`, StateC:102). Two kinds:
  - knot memos, keyed by `Expr` (not by depth): `whnfCoreC`, `whnfCoreCheapC`, `whnfC`, `inferC`, `inferIOC`,
    `annotC`, and `defeqC` keyed by `(Expr × Expr)`. A hit returns a result computed at another fuel level, so these
    can change success vs failure. **nk mirrors them exactly** (as decided under R2).
  - pure-function memos: `lsimpC`, `lnzC`, `eqvC` (levels), `instC` (bulk instantiation, flushed at 32 M entries),
    `constTyAt`, `constValAt`, `ruleRhsAt` (constant instances). An entry is always `(k, f k)` for a pure `f`, so
    nk does NOT keep them. It recomputes, and the proof uses a one-line invariant per map ("entries are `f`-correct").
  - `Expr`'s `BEq` is lawful (Expr.lean:995), so a memo is a finite map up to structural equality.
* Flush points: `flushC` in CheckerC.lean (environment transitions), and a fresh state per phase-B record.

**Design.**
1. **Hash-consing (M3a).** Memo keys must compare in O(1). Make the arena hash-consed: every node is built by
   `mk t a b` (look up the triple, else append). Invariant `HC`: no triple occurs twice. Lemma: `HC` ⇒ `ExAt k e ∧
   ExAt k' e → k = k'` (by induction on `e`), so `Expr` equality is node-id equality and memo keys are node ids.
   * Needs CANONICAL PropWhen lists: strictly sorted by name id, no duplicates. (Not `Name.cmp` order: any order
     works, given injective ids. Two strictly sorted id lists with the same members are equal, and
     `ifAllZero` depends only on membership.) This settles the question left open in DEPFREE-4's notes.
   * Levels are nodes too, so `HC` also makes level equality O(1). `isEquiv` stays as M1 proved it.
   * Rework: `x20`/`x25` build through `mk` instead of `a20`; `q23` (substPW) sorts and deduplicates its output.
     The proofs change only at the node-building lemmas (`nb_*`); `AI` (old arena is a prefix) still holds.
2. **Finite maps in nk (M3a).** One open-addressing table in a `Buf` (keys of 1–3 words, linear probing), used for
   the interning table and for the 7 knot memos. Spec: an association list. Lemmas: lookup is sound AND complete
   (a miss means absent). Completeness is required because a missed hit would desynchronise the memos.
3. **Environment tables (M3b).** `FEnv.find?` by name id, constant kinds, level params, type and value nodes, the
   projection table (`findProj?`), recursor rules. Constant instances (`constTyAt …`) = `x25` on demand. Built by a
   Lean-side encoder in the tests now. M4 builds them in nk from the parsed declarations.
4. **The knot in nk (M3c–M3g).** Two ways. This is the one decision M3 needs from the owner/coordinator:
   * (A) **Explicit stack, as now.** One machine for the whole knot, with defunctionalised continuations: about
     140 return-point frame kinds (one per knot call site) plus the telescope loops. Proof = per-frame transition
     lemmas against con-leche's monadic bodies, as for `y12`/`x20`, with the memo state in the relation. In M2 the
     ratio was about 7 proof lines per nk line (`x20`: 120 nk → 1,000 proof).
   * (B) **G5** (non-tail recursion on fuel in nano's subset; CONLECHE_SUBSET.md, compiler side, 15–25 d of
     someone else's time). nk then mirrors CoreC one function per function, recursion on the knot fuel. Proofs
     are by induction on fuel, function by function, about 3 proof lines per nk line (M1's structural proofs).
   * Recommendation: **(B) if G5 can be scheduled before M3c**, otherwise (A). M3a and M3b do not depend on the
     choice and come first either way.
5. **State in nk.** Arena, predicate tables (`z26`–`z30`, extended after each build), memo tables, fuel, and
   the result as a trailer node (the `x25` convention, so no tuple results).
6. **Nat literals.** 64-bit values with give-up on overflow. The known literals ≥ 2^64 (2^64, 2^64 + 1, 2^65 − 2)
   are in the full export (L3, §7). Whether tinyg's literal arithmetic stays below 2^64 is NOT yet measured; the
   M3d diff test will show it.

**Slices, each with a differential test.**
The test oracle runs con-leche's own knot (`coreKnotI fe checkFuel`) by `#eval`, from a fresh or a logged
`CState`, on (i) random well-scoped terms over a small hand-built environment and (ii) queries logged from a
con-leche run on a tinyg prefix (a `dbg_trace` copy of CoreC, the M0 follow-up). It compares result and memo
contents after the call.

| slice | content | nk | proof (A) | proof (B) | days (A / B) |
|---|---|---|---|---|---|
| M3a | hash-consed arena, canonical PropWhen, finite maps, rework of `x20`/`x25`/`q23` | 400 | 2,000 | 2,000 | 4–6 |
| M3b | environment tables, constant instances, `getAppFn`/args spines | 300 | 1,200 | 1,000 | 2–3 |
| M3c | knot skeleton + memos; `whnfCore` (beta, `betaPeel`, proj of ctor, let-free), `whnf` | 500 | 4,000 | 1,500 | 4–6 / 2–3 |
| M3d | delta (`unfoldDefinitionI`), Nat literals (`reduceNatI`, `litToCtorIfNatI`), iota (`iotaRecI`, `majorToCtorI`, certificates) | 700 | 5,500 | 2,200 | 6–8 / 3–4 |
| M3e | `infer` (body, spine, λ/∀ telescopes, `ensureSortI`, proj, literals), `inferIO` | 600 | 4,500 | 1,800 | 5–7 / 3–4 |
| M3f | `defeq` (quick, body, offsets, lazy delta, eta, struct eta, unit, proof/prop irrelevance, stuck) | 800 | 6,000 | 2,500 | 6–9 / 3–5 |
| M3g | `annotate` (let elimination, binder PropWhen writes, telescopes) | 300 | 2,500 | 1,000 | 3–4 / 1–2 |
| | **total** | ≈ 3,600 | ≈ 25,700 | ≈ 12,000 | **30–43 / 18–27** |

* Rates are M1/M2's measured ones: M2 was estimated at 15–25 d and took about 2 calendar days (2026-12-02 to
  12-03, three sessions). The core is less
  uniform than M2 and the estimates do not assume that speed-up. The old M3 estimate was 30–50 d.
* Arms that never fire on tinyg (M0: `strLitToConstructor`, `structEtaProjCertsI`, `projIndexedStructLike`, the
  reduce-op pins) are `U` in nk.
* Main risks:
  - (A)'s stack proofs scale with the number of frame kinds;
  - memo fidelity: exact hit/miss, and `defeqC` keyed by ordered pairs;
  - the `ioGate` mode split (`inferIO` under its own memo only when `mode.ioGate`). nk mirrors only
    `.verified`'s mode; that fixes the mode word.

**HANDOFF (DEPFREE-5 → next).**
1. M2 is done. M3a steps 1–3 are done (table `y31`/`w31`, `ExAt_inj`, interning `m32`; see "M3a progress"
   below). NEXT: step 4, the port of `x20`/`x25` to `m32`, plus preservation of `Pad` and `Srt`. `Srt` needs a
   sorted, deduplicated output from `q23`. Then M3b. Neither depends on the (A)/(B) decision. (Context ran long in
   DEPFREE-5; this is the handoff.)
2. Ask (via the coordinator) for the owner's (A)/(B) decision before M3c.
3. Still pending, HALT's: rc3 `nk_fe.sh`, and `NK_FILES` += LevelLeq, LevelEq, LevelSS, LevelLeqFull, LevelEquiv,
   ExprArena, ExprILP, ExprPred.
4. Build in a fresh container: install elan (`curl … elan-init.sh -y --default-toolchain none`), then
   `cd bridge && lake build Depfree.ExprPredPf Nano.Expr.ExprSpec`. Tests: `lake env lean Depfree/DiffExpr.lean`
   (about 20 s), `lake env lean Depfree/SubsetCheck.lean`.

#### M3a progress (2026-12-03, DEPFREE-5)

**Step 1 DONE (4ff6b7f): the nk finite map** (`HTab.lean`, 284 lines).
* `h31` hashes the key (`&&& (c−1)`, `c` a power of two; the subset has no `%`/xor).
* `y31` probes linearly WITHOUT wrap-around: slots `c … N−1` are overflow room, and running off the end returns
  `U`. `w31` writes a slot. Slot = `[k0+1, k1, k2, v]`; 0 = empty.
* Spec: `Inv hf ht N M` (`M : K3 → Option UInt64`). Lemmas:
  - `y31_find`: `U`, or a hit with `M k`'s value, or a miss with `M k = none` at the empty slot that ends the probe
    run;
  - `w31_inv`: insertion there keeps `Inv` for `upd M k v`;
  - `inv_empty`.
* Standard axioms. `emitXs` accepts. `DiffHTab.lean`: 4,390 agree, 0 differ, 10 give-ups (a table with no overflow
  room, by design).

**Step 2 DONE (ffa3d0b): hash-consing ⇒ unique encodings** (`HCons.lean`, 212 lines).
* Arena invariants, all over the first `N` nodes:
  - `HC`: node triples are unique;
  - `Pad`: unused words are 0;
  - `Srt`: name-list cells strictly increase in name id;
  - `Uniq nms`, `Uniq lits`: no duplicates in the name and literal tables.
* Lemmas: `LvAt_inj`, `LsAt_inj`, `NlAt_inj` (equal membership ⇒ same node; the head is the id-minimum),
  `PwAt_inj` (via con-leche's `ifAllZero_eq_iff`), `ExAt_inj`. Standard axioms.
* Helpers: the inversion lemmas `ExAt.bvar_inv`/`fvar_inv`/`proj_inv`. They are needed because those
  constructors carry an arena word as data, so a second `cases` cannot unify the two nodes.

**Step 3 DONE: `m32`, the interning constructor** (`Intern.lean`, about 130 lines).
* `m32 s ht na c t a b` returns `(arena, table, count, id)`. It returns the old id on a hit; on a miss it appends
  the node and writes the table.
* Joint invariant `ArI c N s ht na` (`AI` + table `Inv` + "the table maps each node's triple to its id, and
  nothing else").
* `m32_ok`: unless it gives up, `ArI` is kept, the old arena is a prefix, and the id is a node `< na'` with triple
  `(t, a, b)`. `ArI.hc` gives `HC`. Standard axioms. `emitXs` accepts.
* `DiffHTab.runM`: 150 distinct triples → 150 nodes, 0 mismatches.
* LESSON (the OOM): never let a `let r := m32 …` or a `change` expose `m32`'s literal-fuel `y31 4294967296` to
  defeq. The kernel tried to evaluate it, and Lean was OOM-killed (exit 137). Instead, state results through an
  equation `hr : m32 … = r`, `simp only [m32, hj] at hr` after generalizing the `y31` call, then `subst hr` per
  branch.

**Next: step 4, the port.**
* `mk` looks up `(t, a, b)` with `y31`: a hit returns the old id; a miss appends the node and `w31`s it.
* Joint invariant `ArI s na ht`, with `M (Tri v) = some v` for `v < na`, and `M key = some v → v < na ∧ Tri v = key`.
  HC is a corollary.
* `Pad` and `Srt` must be preserved by every builder. `Srt` needs a sorted-insert or merge of name ids in `q23`
  (substPW). The 21-cells are built only there and in the test encoders.
* Step 4, port `x20` (via `a20`) and `x25` to `mk`. The proofs change at the `nb_*` lemmas only, where "new node at
  index `na`" becomes "node `mk` returns, with the same triple". The 2^40 guards stay.
* Then M3b (environment tables).

#### M3a step 4 progress (2026-12-03, DEPFREE-6)

**Done, proved, tested (commits 29b3fc8, b8f8643, 4983430):**
* `Mk.lean`: the full arena invariant `AJ` = `ArI` + `Ord` (every pointer field points below its node) + `Pad` +
  `Srt`, and `mk_ok` (one `m32` build keeps `AJ`; the id has the requested triple). `Ord` is NEW and needed: a
  table HIT returns an OLD node, and `ExAt` asks for children below the node.
* `ExprIntern.lean`: `x33`/`x34`, the port of `x20`/`x21`. `ExprInternPf.lean` (785 lines): `x34_ok` and the six
  instances (`x34_inst1` … `x34_instList`): refines `rb` AND keeps `AJ`. Standard axioms.
* `ILPIntern.lean`: `y35` (collect ids), `e35` (emit strictly sorted, deduplicated list by selection), `q35`
  (= `substPW`), `x36`/`x37` (port of `x24`/`x25`). `ILPInternPf.lean`: `y35_run`, `e35_ok`, `q35_ok` PROVED.
  `q35_ok` needs `nms.length < 2^64` (no name id equals `U`).
* `DiffIntern.lean` (interning encoder, checks HC/Pad/Ord/Srt on every result arena): `x34` 21,000 agree,
  `x37` 15,000 agree, 0 differ, 0 give-ups. `emitXs` accepts through `x37`.
* LESSON 2 (OOM, again): a `let (a, b) := m32 …` match INSIDE a recursive nk body makes Lean's equation-lemma
  generator evaluate `m32`'s literal-fuel probe (out of memory, even with `m32` irreducible). Fix used everywhere:
  the arena state travels as ONE tuple argument `(arena, table, count, value)`; a build passes `m32 …` straight
  into the recursive call; the next iteration destructures the (variable) tuple and stops on `U`. Two-node builds
  (binder, `let`) use extra modes (`x33`: m = 2; `x36`: m = 2, 3, and a frame kind 9).
* LESSON 3: `len` is reserved in nano's subset (`emitXs` says only "parse").

**DONE: the `x36` proof** (`ILPInternPf2.lean`, 676 lines). `x37_ok`: refines `instantiateLevelParams` and keeps
`AJ`. ExprILPPf2's machine reused; `RJ`'s `.ret` clause has mode 1, mode 2 (frame 9 `H9` on top, `PwIn v P`), mode 3
(frame 9 with `BQ v b P`, or `let3` with `LQ v val b`).

**M3a step 4 COMPLETE (DEPFREE-6).** All of M3a is done: table (`y31`/`w31`), `ExAt_inj`, `m32`, and the ports
`x34_ok` (+6 instances), `q35_ok`, `x37_ok`, all keeping `AJ` (hence `HC`, so `ExAt_inj` applies to every arena nk
builds). Standard axioms, no sorry; `lake build Depfree` green. Lines: nk 251 (ExprIntern 111, ILPIntern 140),
proofs 2,047 (Mk 119, ExprInternPf 785, ILPInternPf 467, ILPInternPf2 676), test 232.
* The old `x20`/`x21`/`q23`/`x24`/`x25` are superseded (they build without interning). They and their proofs stay
  for now (DiffExpr uses them); later nk code calls only `x34`/`q35`/`x37`.
* Hypotheses the new theorems add: `AJ` on the input (an encoder must intern, see `DiffIntern.encE`), and
  `nms.length < 2^64` for `q35_ok`/`x37_ok`.
* For the rc3 front-end certificate (HALT's, pending): `NK_FILES` must also get Mk? (no nk region), ExprIntern,
  ILPIntern.

**Next: M3b (environment tables).** Design sketch (DEPFREE-6, measured on CoreC @3b37939f; not started):
* What the core reads. `fe.find?` 20 call sites (`defnInfo` 1, `indInfo` 3, `ctorInfo` 4, `recInfo` 3, the rest any
  kind via `toConstantVal`); `constTyAt` 12, `constValAt` 1, `ruleRhsAt` 1 (StateC.lean:264–320: `find?` and then
  `instLevelParamsM`, i.e. `x37` on demand; these memos are pure, nk recomputes); `findProj?` 3; the guards
  `natLitSupportedF` 5, `strLitSupportedF` 6, `natOpStoredF` 1; `towerSlotsAllF` 3, `recSlotsAllF` 1,
  `andRescueSlotsF` 1. Fields read: `levelParams`, `type`; defn `value`; ctor `numParams`/`numFields`; rec
  `majorIdx`, `rulePrefix`, rules (`ctor`, `nfields`, `ctorParams`, `fire`, `rhs`, `k`, `eta`, `compareParams`);
  caps `eta*`, `unitlike`/`unitParams`, `ruleK`, `sortZ`; proj entries (`body`, `fieldSort`, `structSort`,
  `numParams`, `ctor`, `numFields`, `off`).
* nk layout proposal. Name ids are dense (`nms`), so `find?` = one read: `et[id]` = record offset + 1 (0 = absent).
  Records in one `Buf` `cb`: `[kind, counter, nLP, lp ids…, type node, kind fields…]`; expressions as arena nodes
  (interned, `AJ`). Visibility: `counter < visibleBelow` (FEnv's prefix view; M4 needs it, M3b tests can ignore).
  Level params are copied out to a fresh `kb` for `x37` (small loop). Rules: `[ctor id, nfields, ctorParams, fire
  tag, k, eta, compareParams, rhs node]`; `fire = .nested lvls pins` needs a list of levels and of expressions:
  store as level-list node and an expression-list (new node kind, or a count + node ids).
* Spec: `EnvRel nms lits s cb et fe`: for every id `n`, `et[n]` is nonzero iff `fe.find? nms[n]` is some, and then
  the record encodes that `ConstantInfo` (expressions via `ExIn`). Then one lemma per accessor (`find?`, `constTyAt`
  through `x37_ok`, `findProj?`, the guards). Test: a Lean-side encoder from a hand-built `FEnv` plus the tinyg
  prefix, `#eval` against con-leche's accessors.

**HANDOFF (DEPFREE-6 → next, 2026-12-03; context long).**
1. M3a is COMPLETE (see "M3a step 4 progress" above; head b543a6c). All new theorems use standard axioms, no
   sorry. `lake build Depfree` is green.
2. NEXT: M3b. The design sketch is above, under "Next: M3b". Start with slice 1: the `find?` table `et` (indexed by
   name id) and the record header `[kind, counter, nLP, lp ids…, type]`. Then `constTyAt` = copy the lp ids, then
   `x37` (proof by `x37_ok`). Then the kind fields, rules, projection tables and guards. Each gets a Lean-side
   encoder plus a `#eval` diff against con-leche's accessors.
3. Then stop before M3c. The owner's (A)/(B) choice is still open; the coordinator has been asked.
4. Rules learned this session (both cost an OOM or a confusing "parse"):
   - In a recursive nk def, never destructure a call result with `let (a, b) := f …`. Pass the tuple into the
     recursive call and destructure the variable at the top of the next iteration.
   - `len` is a reserved word in the subset.
5. Build: elan with `--default-toolchain none`; `cd bridge && lake build Depfree`.
   Tests (each about 2–5 min): `lake env lean Depfree/DiffIntern.lean`, `lake env lean Depfree/SubsetCheck.lean`.
   Run Lean under `ulimit -v 12000000` while experimenting.

#### M3b: environment tables (2026-12-03, DEPFREE-7): COMPLETE

Commits 9c2dfd7, ed7ca00 (slice 1), 9661d9b (2a), 5d27143 (2b), 14be9b9 (3). Files: `EnvTab.lean` (nk, 159 lines),
`EnvTabPf.lean` (proofs, 997 lines), `DiffEnv.lean` (test, 403 lines). Standard axioms, no sorry; `lake build
Depfree` green; `emitXs` ACCEPTS through `e46`.

**Layout (nk).** Name ids index two tables into one record buffer `cb` (`cb[0]` is a pad word, so 0 = absent):
* `et[id]` = record offset of the constant named `id`; `pt[T]` = record offset of `projTableName T` (by STRUCTURE id).
* Record at `o`: `[kind, counter, nLP, lp ids…, type node, kind fields…]`; visible iff `counter < vb` (FEnv's
  `visibleBelow`). Kind fields from `p = o + 4 + nLP` (`g40 cb o k` reads field `k`):
  defn `[value, hint code, height]`; ctor `[numParams, numFields]`; ind `[eta, etaCtor id, etaParams, etaFields,
  unitlike, unitParams]` (only what CoreC reads); rec `[majorIdx, rulePrefix, nRules]` + 11-word rules `[ctor id,
  nfields, ctorParams, fire, k, eta, compareParams, rhs, lvls node, nPins, pins offset]`; proj table `[numParams, ctor
  id, numFields, structSort node, off, structName id, nBodies, nGuards, bodies…, guards…]`.

**Accessors and theorems** (each against an abstract lookup `F : Name → Option ConstantInfo`, instantiated with
`fe.find?`; the `…F` twins are `rfl`-equal to con-leche's: `findProj_eq`, `natLit_eq`, `isCtorApp_eq`, …):

| nk | con-leche | theorem |
|---|---|---|
| `f38` | `FEnv.find?` | `f38_ok` (0 iff absent/invisible, else `HdAt`) |
| `c39` (via `i39`, `k38`, `u38`, `x37`) | `constTyAtM`'s value | `c39_ok`, `c39_ok'` (`Expr.instLevelParams` form) |
| `c40` | `constValAtM` | `c40_ok` |
| `r41`, `c41` | `ruleRhsAtM` (first rule by ctor) | `r41_ok`, `c41_ok` |
| `n43` | `natOpStoredF` | `n43_ok` |
| `p42` | `findProj?` | `p42_ok` |
| `t44` | `towerSlotsAllF` (O(1)) | `t44_ok` |
| `h45`, `a45` | `getAppFn`, `getAppArgs` (reversed) | `h45_run`, `a45_run` |
| `d46`, `i46`, `k46`, `u46`, `e46` | head record; `isCtorAppC`, `headHintC`, `unfoldableHeadC`, `etaCtorShapeC` | `d46_ok`, `i46_ok`, … |

Specs: `EnvRel` (et/cb; `HdAt` = header + `KdAt` kind fields + `RuleAt`/`FireAt`), `ProjRel` (pt), `GRel` (the two
literal guards `natLitSupportedF`/`strLitSupportedF` as environment-level words: computing them is M4's, when nk
builds the tables). All relations are monotone in the arena (`EnvRel.mono`, `ProjRel.mono`).

**Findings.**
* `constTyAtM` does NOT check `us.length = levelParams.length` at most CoreC call sites, and `Level.subst.go` ZIPS.
  The first nk version gave up on a mismatch (19,756 give-ups in the diff). nk now truncates both lists to the shorter
  one; exact by `go_take` + `ilp_cong` (instantiateLevelParams depends on `(ks, us)` only through `subst.go`).
* `RecRule.compareParams` is a derived function (field `paramsBlind`); nk stores the derived bit.
* UInt64 wrap: `e46` compares `args.length` with `numParams + numFields`; nk gives up unless both are `< 2^32`.

**Diff** (`DiffEnv.diff 1500`: random environments of all kinds, a projection table or two, random level params,
hints, rules incl. `.nested` fires, random visibility bound; every stored field read back; accessors compared with
con-leche's own functions run by `#eval`): **454,190 agree, 0 differ, 0 give-ups** (about 3 min).

**Deferred to M3d** (they need `projFnName` ids, resp. level `isEquiv` through `fireOk`): `recSlotsAllF`,
`andRescueSlotsF`. Also for M3c: the `constTyAt`/`constValAt`/`ruleRhsAt` MEMOS are not kept (pure; nk recomputes,
per the M3 plan).

**Cost:** about 5 h including container setup (toolchain download, first build 2 min).

**HANDOFF (DEPFREE-7 → next, 2026-12-03).**
1. M3a and M3b are COMPLETE (head 14be9b9 + this note). STOP before M3c: it waits on the owner's (A)/(B) choice
   (explicit-stack knot vs G5 recursion), which the coordinator will relay.
2. M3c will call: `d46` + `g40` for head data, `c39`/`c40`/`c41` for constant instances (pass `AJ`, `EnvRel`, `LsIn`
   of the `const` node's level list), `a45` for spines, `p42` + `g40 cb o (8 + i)` / `(8 + nBodies + i)` for a
   projection entry's body / guard.
3. Still pending, HALT's: the rc3 front-end certificate; `NK_FILES` now also needs `EnvTab` (nk region `f38`…`e46`).
4. Build/tests: `cd bridge && lake build Depfree`; `lake env lean Depfree/DiffEnv.lean` (3 min);
   `lake env lean Depfree/SubsetCheck.lean`. Proof-writing lessons this session: state a kind test as
   `(bget cb f == c) = true` with `c : UInt64` (`kind_t`/`kind_f`), so `if_pos`/`if_neg` match the literal
   syntactically; `rcases` alternatives inside a tuple need parentheses; `dsimp only` after `unfold` to zeta the
   `let`s, then `generalize` each literal-fuel call before splitting (never let it reach defeq).

#### Front-end certificate on rc3, all of nk (2026-12-03, DEPFREE-7; coordinator's go-ahead after rc3 landed)

`keep_round1_depfree` merged with the rc3 green (74d23956; one conflict, `bridge/lakefile.toml`, resolved by taking
green's BridgeReal roots and keeping the Depfree/NanoSrcLink libs). Then `Testing/depfree/fe/nk_fe.sh` regenerated
`LeanNK`/`NKStages`/`NKLean`: **PASS**, `ExprLeanNK.nk_lean : emitXs src = .ok defs` for all **75 defs** (74 nk defs
z1 … e46 + `m`; 57,536 bytes; 28 lex chunks; 61,916 words; 19,478 tokens), axioms propext, Classical.choice,
Quot.sound. About 10 min (lean side 1 min, kernel checks 8 min, peak ≈ 12 GB in one `decide`).

Changes:
* `extract_nk.py`: `NK_FILES` = every nk file, and `MAIN` = SubsetCheck's `m` (calls every top def), copied from
  `Depfree/SubsetCheck.lean` so the two cannot drift.
* `nk_fe.sh`: the Lean side on **rc3** (since the migration `==` on UInt64 goes through the rc3 instance), with
  `PREDEFS="y12"`: `y12`'s `eq_def` (leqCore's explicit-stack machine) is not proved by Lean in 30 min, so ITS
  Lean-side Expr is read from the stored pre-definition (lean_expr.lean N1: elaborator output, not kernel-checked; as
  C's `u40`). Every other def is read through its kernel-checked `eq_def`.
* `gen_leannk.py`: `src` in newline-aligned chunks (≥ 2000 bytes) `src0 ++ src1 ++ …` (one 57 KB literal exceeds the
  elaborator's heartbeats).
* `gen_stages.lean`: words per chunk (`w{j}`, `ws` = their concatenation; checked equal to the whole lexing at
  generation time); `maxHeartbeats 0` on the data module.
* `NKLean` (generated): `set_option Elab.async false` (one kernel check at a time, as `CLean`); `s_lex` from per-chunk
  `decide`s chained by `lex_cons` and closed by `lex_fuel` (one `lexAll` of the whole source needs > 13.6 GB);
  `s_ds : ds ws = some ws` from C's `DsSpec.ds_id` (no `match` token, < 2^24 words, no `let x := []`, each a whole-list
  `decide`); `nk_lean := emitXs_of s_lex s_ds …`, i.e. no tactic on the concrete data (`unfold`/`delta`/`simp
  [emitXs]` on it made the elaborator's reduction run the lexer: > 13.6 GB).
* New hand-written `Depfree/NKLex.lean`: `lexAcc_mono`, `lexAcc_acc`, `lexAcc_app` (newline-terminated chunks
  compose, via `SrcLink.step_app`), `lex_cons`, `lex_fuel`, `emitXs_of` (emitXs from its stages, over variables).
  `NanoSrcLink` lib: + `Nano.Lexer.DsSound`, `Nano.Lexer.DsTok`.
* `nk_fe.sh --check`: PASS (regeneration reproduces the committed files).

#### M3c pilot: (A) vs (B), owner decision relayed 2026-12-03 (task; RESULT below)

**Task (coordinator, from the owner).** Pilot BOTH M3c approaches on the same small knot slice (a few hours each),
measure lines, hours, and the proof cost per extra arm, then PICK the faster/simpler one and continue M3c on it
without waiting; report the choice and the numbers. Merge-relevant checks: `nk_fe.sh --check`, a differential test
against con-leche per slice, std axioms / no sorry / no native_decide; Spec/ untouched; (A) must pass SubsetCheck.
* (A) explicit-stack machine in today's subset (as `y8`/`y12`/`x36`): frames, step function, simulation proof.
* (B) G5 form (HALT's `Testing/notes/G5_DESIGN.md` on `keep_round1_g5` @ 047e7abf, §1–2, §9): ONE fuel loop
  `f : Nat → …` whose step arm may call `f n …` (n = the predecessor) in ANY expression position, several times; NO
  mutual recursion, so whnf/whnfCore/infer/defeq/inferIO/annotate become ONE self-recursive def dispatching on an op
  word. Lean elaborates it as structural recursion (brecOn); prove the Lean def now, compiling waits for G5. If the
  syntax needed differs from G5's, message HALT (session_01MfKuVdL4E9qcPAidjdfXTg) with the exact form.

**What the knot looks like (read so far, CoreC.lean @3b37939f).**
* `coreKnotI fe (fuel+1)`: six closures over `prev () = coreKnotI fe fuel`, each wrapped in a memo:
  `memoEI (·.whnfCoreC)` / `whnfCoreCheapC` / `whnfC` / `inferC` / `annotC` / `inferIOC` (keyed by `Expr`, shared
  across fuel levels: a hit can return a value computed at another level) and `memoBI` for defeq. Level 0 throws.
* `whnfCoreBodyI = whnfCoreLoopI … whnfCoreLoopFuel`, a step loop: atoms (sort/fvar/forallE/lam/const/lit) return;
  `app`: `v ← r.whnfCore cheap depth (getAppFn e)` (KNOT call) then `whnfAppI` over `getAppArgsC e`:
  - lam head: if `mode.betaSkip mb.pw` then `betaPeelI` (batched `instListM` = `x34` op 5) else the β CERTIFICATE
    `ta ← r.inferIO depth a; r.defeq depth ta ty` (two KNOT calls), then peel, or stop with `mkAppNM`;
  - other head: `iotaRecI` only when `iotaArityOk`, else accumulate `.app`;
  - `proj`: scrutinee by `r.whnf` (or cheap `r.whnfCore`), then `reduceProjCoreI`; `letE` throws; `bvar` throws.
* `whnfBodyI = whnfLoopI … whnfLoopFuel`: `whnfCore false`, then `reduceNatI`, then `unfoldDefinitionI` (= `c40`
  constValAt + `mkAppNM` with the args), loop.
* Still to read before coding: `mode.betaSkip`, `memoEI`/`memoBI` (StateC/CoreC top), `iotaArityOk`, `mkAppNM`,
  `whnfCoreLoopFuel`/`whnfLoopFuel` values, and con-leche's own spec lemmas for these bodies
  (`Verify/BetaSpine.lean`, `Verify/Cached/*`) which may give simpler pure mirrors to prove against.

**Suggested pilot slice (same for A and B).** `whnfCore false` and `whnf` with their two memos, on: atoms; `app` with
the head normalized by a knot call; β when `betaSkip` holds (else give up `U` in the pilot); non-lam heads with
`iotaArityOk` false (accumulate); `whnf`'s delta step through `c40` + spine rebuild; `reduceNatI` → `U` if it would
fire (pilot). Then "a bit of infer": `infer` on `sort`/`const` (`c39`) to see a second op word / second frame kind.
State: arena + `AJ`, `EnvRel`, the memo tables (HTab `y31`/`w31`, key = node id by `HC`), fuel; result as a trailer.
Spec: a relation between nk's memo tables and `CState`'s two maps (exact hit/miss, by `ExAt_inj`), and the theorem
"nk's answer ≠ U → `((coreKnotI fe fuel).whnf d e).run st = .ok (e', st')` with e' at the result node and st' related".
Diff: con-leche's own knot by `#eval` on random terms over a small env with defs (DiffEnv's generators reuse).

**State of the branch.** Head 94b11c0b (+ this note): M3a, M3b complete; rc3 merged; the front-end certificate PASSES
for all 75 nk defs (`nk_fe.sh --check`). Build/tests as in the M3b handoff.

#### M3c pilot RESULT (2026-12-03, DEPFREE-8): (B) chosen

**Both pilots on the same slice.** The slice is `whnfCore false` and `whnf` with their memos, `infer` on
sort/fvar/const with its memo, the whnfCore loop (atoms, app head by a knot call), `whnfAppI`, β under `betaSkip`
(batched `betaPeelI`, `instListM` through `x34`), the ι guard (`iotaArityOk`; a recursor head is `U`), whnf's loop,
`reduceNatI` (`U` when it could fire), and delta (`unfoldDefinitionI`: `c40`, then the spine rebuild).
* (B) `k48` (KnotB.lean). ONE self-recursive def on fuel with ops 0–10. A knot call is a self-call `k48 n`. The
  code after a knot call is a CONTINUATION op whose state input is the inner self-call:
  `k48 n OPK p (k48 n OP q a)`. No stack. Every con-leche counter is DATA (knot level `l`, loop budgets `f`, set to
  2^62), so nk gives up exactly where con-leche throws, plus on its own fuel. All 29 self-calls pass `n` (G5 §1).
* (A) `k49` (KnotA.lean). The same ops as a tail-recursive machine in today's subset. A (B) nested call becomes
  a push of the 9-word frame `[OPK, p…, parent]` followed by a call of `OP`; a value return pops the top frame and
  calls its op. Append-only stack.

**Checks.**
* `k48_ok` (KnotBPf1–3): PROVED for all 10 ops of the slice. Standard axioms (propext, Classical.choice,
  Quot.sound), no sorry, no native_decide. The claim: if nk answers (≠ `U`), con-leche's computation
  (`coreKnotI .verified fe l` …) run from `st` returns `.ok (e', st')`, `e'` is encoded at nk's answer, the states
  are related, and the arena only grew.
  - State relation `KR`: `AJ` arena + `EnvRel` + the memo table (`Inv` + `MRel` for `whnfCoreC`/`whnfC`/`inferC`,
    exact hit/miss by `ExAt_inj` and the new `ExAt_det`) + correctness invariants for the pure memos
    `instC`/`constValAt`/`constTyAt`.
* `k49`: `emitXs` ACCEPTS it (SubsetCheck with KnotA added: all defs through `f49, k49, m`).
* Diff (`DiffKnot.lean`; con-leche's own `coreKnotI .verified` by `#eval`, sessions of 10 queries sharing state on
  both sides, random acyclic environments with lambda-valued defs; no bvar heads, so β cannot loop). Old k48, 400
  sessions: 3,028 agree, 0 differ, 0 memo-table mismatches, 550 agreements are real reductions (β/δ), 137 nk give-ups
  (pilot `U` arms), 835 both fail. Current k48 + k49 on the same inputs (identical tuple required), 300 sessions: 2,277 agree, 0 differ, 0 memo
  mismatches, 402 real reductions, 99 nk give-ups, 624 both fail, **0 (A) ≠ (B)** (12 min).

**Numbers** (wall clock of this session; (A) was done second and reuses (B)'s lemmas):

| | (B) `k48` | (A) `k49` |
|---|---|---|
| nk code (lines, the knot def) | 135 | 139 + frame push `f49` (3) |
| shared nk helpers (`g47 n47 l47 v47 b47`) | 25 | same |
| proof, shared infrastructure (spines, `ExAt_det`, memo relation `MRel`, `KR`, monad and memo lemmas) | 437 (Pf1, Pf2) + ≈ 500 in Pf3 | same files |
| proof, approach-specific framework | `nest`/`nest48`, `k48_U`, `res_*`: ≈ 60 | frames `FrS`, `SkA`, `FW`, push/read lemmas, `Kchain`, `KCA`, `memoEI_bind_miss`, `memo_kr`: ≈ 200 |
| arms WCORE / LOOP / APP (lines) | 36 / 43 / 77 = 156 | 38 / 54 / 79 = 171 (+10 %) |
| other arms | PEEL 64, WHNF 34, WLOOP 14, WSTEP 51, WUNF 93, INFER 113 | not done (pilot scope; `Testing/depfree/pilot/KnotAPf.lean.txt`, `sorry` there, not built) |
| return / pop arm | none (the IH composes nested calls) | 18 + memo op 20 + sort2 10 |
| hours | ≈ 0.75 h code + diff + full proof | ≈ 0.25 h code + framework + 3 arms (reusing (B)'s lemmas) |

**Cost per extra arm.**
* (B): the arm's content. Each nested knot call costs one `nest48` application of 4–6 lines.
* (A): the same content plus about 10 %: a push costs 4 lines (`push_top`, `SkA` constructor, length bound
  `k.length + 9n < 2^63`), and the monad side needs `bind_assoc` against `Kchain`. Each NEW continuation kind also
  costs a `FrS` constructor, a `SkA` constructor (frame layout), a `Kfr` case and a pop case: about 12 lines. The
  full knot has about 140 such return points (M3 plan).

**Choice: (B).** It is simpler and slightly faster:
* no frame layout, stack relation, stack-length invariant or pop dispatcher;
* per arm about 10 % fewer lines, and about 12 fewer per continuation kind;
* the proof follows con-leche's call structure, so nested calls compose by the induction hypothesis;
* at run time the stack is the machine stack, reclaimed on return. (A)'s append-only Buf stack grows with the
  TOTAL number of pushes, not the depth, so a long check needs in-place frames and a harder stack relation.

The pilot's finding is that the gap is small: designing (B) first and deriving (A) from it mechanically (one frame
per continuation op) made (A) cheap. The old 7:1 vs 3:1 estimate (M3 plan) does not hold for this design. Costs of
(B):
* `k48` runs only after G5 lands (HALT's grammar: all self-calls pass the predecessor `n`; no mutual recursion);
* `k48` is NOT in `NK_FILES` until then. It sits in a `-- nkG5:begin/end` region. Its helpers `g47`…`b47` ARE in
  `NK_FILES` and in SubsetCheck's `m` (certificate regenerated: `nk_fe.sh` PASS for all 80 defs, 59,116 bytes, std axioms, 20 min).

**Findings.**
* `l47` (level-list length) returns `U` on fuel exhaustion, and an unguarded `l47 … == nLP` would be unsound if
  `nLP = U`. Both arms now test `U` first.
* The memo relation needs `ExAt_det` (a node encodes at most one Expr), which was not in M3a. Proved now.
* Pure memos: `instListM`, `constValAtM` and `constTyAtM` return the pure function's value in every branch (hit,
  miss, the `bvarB ≤ d` cut). The proof keeps only "entries are correct" invariants (`KR.ic/cv/ct`), as planned.

**HANDOFF (DEPFREE-8 → next).** M3c continues on (B), in `k48`:
1. Cheap `whnfCore` mode: `whnfCoreCheapC`, memo κ 3, a `cheap` word on WCORE/LOOP.
2. The proj arm: `reduceProjCoreI`; the scrutinee by WHNF, or by cheap WCORE in cheap mode. Its firing path goes
   through `projCertI → iotaCertsI` (knot calls `inferIO`/`defeq`), so in M3c only the stuck paths (`findProj?`
   none, head not the entry's ctor, guards false) are in scope; the firing path is `U` until M3e/f.
3. Lift the pilot `U`s in later slices: reduceNat (M3d), ι (M3d), the β certificate (needs inferIO + defeq: M3e/f).
Rules:
* keep every con-leche counter as data;
* each new op gets a `KC` constructor, and its arm is one case of `k48_ok`;
* keep `k48` G5-shaped (self-calls pass `n` only).
Build: `cd bridge && lake build Depfree`. Diff: `lake env lean Depfree/DiffKnot.lean` (300 sessions ≈ 20 min).

#### M3c slice 2 (2026-12-03, DEPFREE-9): cheap `whnfCore` mode and the proj arm's stuck paths: DONE

**nk (`k48`, KnotB.lean).** Two new arguments: `pt` (the projection table, M3b `p42`) after `vb`, and `q` (the
`cheap` word, 1 = cheap) after the op word. All self-calls still pass `n` only (G5 form).
* Cheap mode: ops 0–3 carry `q`. WCORE's memo key is `3q`: κ 3 = `whnfCoreCheapC`. The whnf family (ops 4–7, 10)
  passes `q = 0`.
* LOOP's `proj` arm: the scrutinee goes through WHNF (`q = 0`) or cheap WCORE (`q = 1`), then the new op 11 PROJ.
* PROJ returns the proj node itself on `reduceProjCoreI`'s stuck paths:
  - no table entry (`p42` = 0);
  - the scrutinee's head is not a constant;
  - a cheap guard is false: the head is not the entry's ctor (name ids, injective), the argument count is not
    `numParams + numFields`, or the level count is not the table's `nLP`.
* PROJ gives up (`U`) on a literal scrutinee (`projLitToCtorI`; M0: never fires on tinyg) and when all three cheap
  guards hold. That is the firing path: `fireOk`, then `projCertI → iotaCertsI`, which needs inferIO/defeq (M3e/f).

**Proof.**
* `KR` gains two things:
  - `pj : ProjRel … pt …`;
  - a fifth memo relation, `MRel 3 … whnfCoreCheapC`.
* KC's whnfCore-family constructors take `ch : Bool`, with `q = cw ch`. The new constructor `proj` is op 11, with
  the continuation left abstract (`PJ`).
* `k48_proj` (new file KnotBPj.lean) proves op 11 outside the induction, since it makes no knot call. Its
  con-leche side is `rp_none`: `reduceProjCoreI` returns `none` and leaves the state alone under `PStuck`.
* WCORE is generic in `ch` (`gW`/`sW`, `wc_memo`, `memo_resW`, `memo_res3`).
* `k48_ok` is PROVED for all 11 ops and both modes. Standard axioms (propext, Classical.choice, Quot.sound), no
  sorry, no native_decide. Spec/ untouched.
* Cost: about 0.5 h of proof work for about 30 nk lines. KnotBPj is 210 lines; KnotBPf2/3 changed by about 90.

**Checks.**
* `nk_fe.sh --check`: PASS, 80 defs, unchanged (`k48` is still outside NK_FILES; its helpers did not change).
  The script's full `lake build Depfree` passes, KnotA included.
* Diff (DiffKnot.lean, 300 sessions, 17 min). Changes to the generators:
  - the environment gains a projection table for `c` (random ctor among the `k`s, `np` ≤ 1, `nf` ≤ 3, levels
    `[]`/`[u]`);
  - terms gain `proj c i e` / `proj w i e` (`w` has no table);
  - queries gain `whnfCore true`;
  - the memo check covers key 3;
  - the old pilot's (A) = (B) check is gone: `k49` is a frozen pilot record.

  Result: 2,299 agree, **0 differ**, 122 nk give-ups, 579 both fail, **0 memo mismatches**, 323 agreements are
  real reductions, 775 agreements are on queries containing a proj.

**HANDOFF (DEPFREE-9 → next).**
1. M3c's remaining whnf/infer arms that need no defeq/inferIO:
   - `infer` of literals: needs the `GRel` words (`natLitSupportedF`, `strLitSupportedF`) and the name ids of
     `Nat`/`String` as environment words, plus a `const _ []` build;
   - the `forallE` telescope (`inferPisI`: infer, whnf, `imax` fold, PropWhen check);
   - the `lam` telescope (`inferLamsI`/`inferLamsLeafI`);
   - `infer` of `proj` (`typeAtI` + `isEquiv` guards).

   None of these calls `defeq`/`inferIO`. `infer (app)` (`inferSpineI`) does, in `.verified`, so it is M3f.
2. Then M3d: `reduceNatI` (64-bit with give-up), `iotaRecI`/`majorToCtorI` (ι). After that, M3e (inferIO) and M3f
   (defeq). Those lift the remaining `U`s: the β certificate, `projCertI`, ι certificates.
3. When G5 lands: move `k48` into NK_FILES (drop the `nkG5` markers), add it to SubsetCheck's `m` under G5's
   checker, and regenerate the certificate (`nk_fe.sh`, then commit).
4. Build in a fresh container: elan installation as in the M3a handoff, then `cd bridge && lake build Depfree`
   (cold, about 25 min; NKLean alone is 13 min).

#### B2 rejects nk at ownership (o41): diagnosis and restructure (2026-12-03, DEPFREE-9; DONE by DEPFREE-10, below)

**Finding (from HALT-2, via the coordinator).** emitXs accepting nk (SubsetCheck, `nk_fe.sh`) is only the Expr side.
Compiling nk needs `compileNano = some`, and C's ownership stage `o41` REJECTS nk.

**Diagnosis.**
* Tool: `Testing/depfree/own/b2_nk.sh` (new). It runs B2 via shim_rv on qemu-riscv64. Comments are stripped, since
  B2's lexer takes none. It adds defs one at a time onto the accepted prefix, with a stub `m`.
* The Lean pipeline (`s10 t10 y16 u10 o41`) confirms o41 is the rejecting stage (def #9 = `y8`).
* Originally rejected directly: `y8 y9 y12 y15 x20 y23 x24 x33 y35 x36`, and also `k49`, which is outside NK_FILES.
  The others fail only because they call these.
* The rule (OwnSpec, argument lists): a buffer CONSUMED by a nested argument (`bpush k …`, `f20 k …`, `a20 s …`,
  `bpush rm c`) is dead for every later argument of the same call. Direct local arguments are pinned, so
  `f k (bsize k)` is fine.
* nk's stack machines push a frame and read the old stack or arena in one call:
  `y8 n s (bpush … k …) (bsize k + 1) …`, `x33 … (f20 k …) (bsize k + 1) 0 (bget k z) …`,
  `y23 … (a20 s …) … (bget s (3 * h + 2))`. Under in-place BPUSH these would MISCOMPILE, so the rule is right and nk
  must change.

**Fix (mechanical, semantics-preserving).** Hoist each read to the top of the fuel arm, where the buffer is still live:
`let zk := bsize k + 1; let kz0 := bget k z; …; let sh2 := bget s (3 * h + 2); …`. Then replace the uses.
* Tool: `Testing/depfree/own/hoist.py FILE DEF 'expr=>var' …`. It is only valid when the expression's variables are
  parameters that are NOT rebound in the arm. Check `let`s and destructurings: x24/x36 bind `a`, y12 binds `x`, and
  x36 binds `s` from its tuple, so its `s`-hoists go AFTER `let (s, r1) := a; …`.
* Applied (uncommitted to the main branch; on depfree9_wip):
  - y8 (`zk`);
  - y9, y12, x20, y23, x24, x33, y35, x36 (`zk`/`kz*`, plus `s*` where safe);
  - y15 (`rk := bget rm (bget a (3 * k + 2))`).
* Proofs: LevelLeq/LevelLeqPf build unchanged after y8's hoist, because simp's zeta inlines the `let`. The build of
  LevelEq, LevelLeqFull, LevelSS, LevelLeqPf, ExprArenaPf, ExprILPPf2, ExprInternPf, ILPInternPf2 and KnotBPf3
  (70 jobs) also builds green with every hoist above: no proof needed changing.
* B2 now accepts y8 y9 y15 x20 y23 q23 y35. Still rejected:
  - directly: `s11`, `s13`, `y12`, `x24`, `x33`, `x36`;
  - via calls: q17 x25 x34 x37 i39 c39 c40 c41.

**Remaining, by def.**
* `s11`/`s13` (LevelSimp): `c10 … a g …` consumes `a`, then `bsize a` is read and `a` is RETURNED on the failure
  branches. Fix: hoist `bsize a`. On the post-`c10` failure branch, return something other than `a`, for example
  `(b, na, U)`, and check the proofs' failure-case statements; or drop the redundant `bsize b == …` guard if its
  proof shows it always holds.
* `y12`, `x24`, `x33`, `x36`: other consumed-then-read pairs remain (for example `x33`'s `(s, ht, na, v)` tuple and
  `e`, or reads of a `let`-bound `a`/`x`). Find each with the Lean pipeline: `owndbg` in the scratchpad runs C.o38
  def by def and prints the cursor, about 100 s per small input. Or bisect sub-expressions with b2_nk.sh.

**HANDOFF.**
1. Finish the six defs above until `b2_nk.sh` reports PASS. Keep `lake build Depfree` green (repair proofs where a
   hoist changes a goal's shape), then run `nk_fe.sh` (regenerate, commit) and the diff tests (DiffKnot,
   DiffExpr, DiffEnv, …).
2. Add `b2_nk.sh` PASS to the standing checks (coordinator's request).
3. `k48` (G5 form) also needs to pass B2-with-G5 once it exists. Its nested calls take tuples, but it has `m32 s …` /
   `x34 … s …` calls with reads of `s` in later arguments, for example `(mt, m32 s ht na c 11 v (bget s (3*g+2)))` is
   fine (pinned), but check each with the tool.

#### B2 accepts nk: DONE (2026-12-03, DEPFREE-10)

`b2_nk.sh`: **PASS b2 compiles nk (status 0)**. The fixes, by def:
* `s11`/`s13`: `let sa := bsize a` at the top; the post-`c10` guard is `bsize b == sa + bsize g`, and its give-up
  returns `(b, na, U)`, not the consumed `a`. `s11_ok`/`s13_ok` only speak about non-`U` results: no proof change.
* `y12` (m = 2 arm): `sx1 sx2 sy1 sy2 := bget s (3 * x|y + 1|2)` hoisted; the `bpush s …` chains read them.
* `x24` (h = 5): `q23` consumes `s`, so its two give-ups are `a20 s1 23 U U`. Proof: ExprILPPf2's `C24` mirrors this;
  new `FI_U'` (a give-up on any extension of `s`).
* `x33` (m = 0, t ∈ 11–14, 18): `sx1 sx2`, plus `sh1 sh2` in t = 12/13/14. `x36` (m = 1): `sa1 sa2 sb2`. The tuple
  `(s, ht, na, v)` consumes `s` before the later `bget s` arguments.
* `q17`: the first `y12` consumes `s2`, and the second one (swapped arguments) reads it. NEW def
  `b17` (a word copy loop) gives `s3`, and the first `y12` runs on that copy. Guard: `bsize s2 < 2^32`, else `U` (the
  copy's fuel). Proof: `b17_run`/`b17_id`, plus one `by_cases` in `q17_sound`.
* Checks: the touched proof modules build green (standard axioms). `nk_fe.sh` regenerated: 81 defs (b17 new), PASS,
  `nk_lean` standard axioms; committed f0155a6.

**k48 ownership (by eye, since B2 cannot parse G5 yet).** Two patterns, fixed in the next commit:
* `a` used whole after `let (mt, r0) := a; …` destructured it (ops 1-proj, 3, 5, 6, 10): replaced by the tuple
  `(mt, s, ht, na, v)`. That is definitionally the same: `k48_ok` is stated on the tuple.
* op 10: `n47 … s v 0` read `s` after `c40 … s …` consumed it. The `let m` and its `U` test now come before `let r`.
Mechanical check (coordinator's pointer): `Testing/depfree/own/b2g5_k48.sh` runs keep_round1_g5's G5 B2.bin on nk + k48
and bisects by op arm on FAIL. It found one more case: op 10's give-up `(mt, s, ht, na, U)` sat after `let r := c40 … s …`.
Now `m` is tested before `c40`. **b2g5_k48.sh: PASS** (provisional until the G5 B2 is merged to green). `lake build
Depfree` green, `k48_ok` standard axioms. DiffKnot: 2,299 agree, 0 differ, 0 memo mismatches. Standing checks from now
on: b2_nk.sh, b2g5_k48.sh, nk_fe.sh --check, the diff suite, axioms.
Pinned reads such as `m32 s ht na c 11 v (bget s (3*g+2))` and `c40 et cb vb s ht na c (bget s …) (bget s …)` are fine.

#### k48 joins nk under G5 (2026-12-03, DEPFREE-10)
* Merged green (keep_round1_final-green 61e2054e, G5) into keep_round1_depfree. Note: `lake build Nano.Expr.ExprSpec`
  BEFORE running nk_fe.sh after such a merge. gen_stages runs on the existing oleans, and stale ones reject k48
  (`pDef REJECT at def 80`).
* KnotB's `-- nkG5` markers are now `-- nk`. Both `m`s (extract_nk.py, SubsetCheck.lean) call `k48`. b2g5_k48.sh is
  retired: `b2_nk.sh` (the repo's B2.bin is now G5) covers k48. **b2_nk.sh: PASS** on the full nk (82 defs).
* Certificate: k48 made NKLean exceed the 15 GB container. Peaks measured alone:

  | Check | Peak |
  |---|---|
  | `s_tok` | 12.1 GB |
  | `s_nonil` | 10.2 GB |
  | `s_len` | 9.2 GB |
  | `s_em` | 6.2 GB |
  | `s_num` | 5.9 GB |

  `s_lex` was 13.6 GB, because its final `exact` made the kernel unify a left-nested `src` with the chain's
  right-nested appends, unfolding the lists. Fixes in gen_stages.lean:
  - `s_lex` rewrites `src` by `List.append_assoc` first;
  - the five heavy checks each go in their own module, chained by imports so lake builds them one at a time:
    NKEmit (`D*`/`L*` and `s_em`) ← NKTok ← NKNonil ← NKNum ← NKLen ← NKLean.

  nk_fe.sh and the lakefile list the new files. **nk_fe.sh PASS, --check PASS** (82 defs, 67,005 bytes; `nk_lean`
  standard axioms). SubsetCheck: ACCEPTED.

**STATE at DEPFREE-10's end (2026-12-03 ~23:00 UTC, owner timebox). Everything is pushed; keep_round1_depfree @ b9c2c34+.**
* Green on keep_round1_depfree:
  - b2_nk.sh PASS: the full nk, 82 defs including k48 and b17, on green's G5 B2;
  - nk_fe.sh PASS and `--check` PASS;
  - SubsetCheck ACCEPTED;
  - lake build Depfree green; standard axioms, no sorry/native_decide; Spec/ untouched.
* Diff suite, last run before the green merge (no Depfree defs changed since): every test 0 differ.
  - DiffLevel and DiffHTab: 0 differ.
  - DiffExpr 33k, DiffIntern 36k, DiffEnv 454,190.
  - DiffKnot: 2,299 agree, 0 memo mismatches.
* Coordination (coordinator, 22:43 UTC):
  - FABLE-CERT (branch keep_round1_depfree-cert) is making the nk_fe certificate cheaper. Do not edit NK*.lean or
    nk_fe.sh/gen_stages.lean until it reports. The memory split above (NKEmit…NKLen) may be superseded by its work.
  - FABLE-DEFEQ (branch keep_round1_depfree-defeq) is piloting defeq in DefeqB* files. Neither touches k48/infer.
* Next for this track: M3c infer of literals, per the handoff below. Not started; the design choice is (b), an `lk`
  kind buffer plus `gw` global words.

**HANDOFF (DEPFREE-10 → next): M3c, infer of literals (not started; design first).**
* The arena's `lit` node (tag 17) has `[17, lit index, 0]`, and only the Lean-side `lits` list knows nat vs str.
  nk needs a kind word. Options:
  - (a) field 2 = kind (0 nat, 1 str). This touches ExprArena/ExprEnc's `lit` clause and the interning invariants
    (HC/Ord), so it is a broad change;
  - (b) a separate `lk` buffer indexed by lit id, plus a relation `lk[i] = kind (lits[i])`, threaded like `pt`.
    This is local to KR.
  Recommend (b).
* Global words: add a `gw` buffer, `GRel`-style, holding `[natLit, strLit, natName id or U, stringName id or U]`.
  KR then gains `GRel gw fe.find?` plus the two name-id facts.
* Op 7, t = 17: if the word is 1, build `const natName []`. The empty level list is node tag 9, so this is
  `m32 … 9 0 0`, then `m32 … 8 id lnil`. Then memo (op 8). If the word is 0, return `U` (con-leche throws).
* The forallE/lam telescopes need `instListRevM` (bulk instantiate, M2's `x34`-style) and a domain loop. Each step
  is infer, then whnf, then a sort check. These are G5 self-calls, then a fold of `imax` with the PropWhen check
  (`inferPisOutI`). This is a larger slice.
* Keep k48 ownership-clean: never use `a` after it is destructured, and do reads before the call that consumes the
  buffer.

#### M3c literal-infer: `lk`/`gw` threaded, op 7 on literals (2026-12-03, DEPFREE-11; branch keep_round1_depfree-lk)
* k48 is now `k48 n et cb vb pt lk gw c op …`. `lk[i]` = kind of `lits[i]` (0 nat, 1 str); `gw` =
  `[natLit, strLit, Nat name id or U, String name id or U]`. Both are read-only, passed unchanged to every self-call.
* KR gains `lkr : ∀ i l, lits[i]? = some l → w lk i = lkd l`, `gr : GRel gw fe.find?`, and the name-id facts
  `gn : w gw 2 ≠ U → nms[w gw 2]? = some natName` and `gs` (the same for `gw[3]` and `stringName`).
  Every KR construction just copies the four facts.
* Op 7, t = 17: `g := lk[lit id]`. If `gw[g] = 1` and `gw[g+2] ≠ U`: `m32 … 9 0 0` (lnil), then `m32 … 8 gw[g+2] lnil`,
  then MEMO (op 8). Otherwise U. con-leche throws when the flag is false. A U name id is nk's own give-up.
  Ownership: the lnil tuple is destructured, and `s1 ht1` are consumed only by the second `m32`.
* Proofs: new `mkNil_ok` and `mkConst0_ok` (KnotBPf3), and a `lit` arm in `k48_ok`'s infer case (a `key` lemma per
  literal kind: GRel's flag → `natLitF`/`strLitF` true → the `inferBodyI` run is `const natName/stringName []`).
  **k48_ok and k48_proj are green, standard axioms**, with no sorry/native_decide.
* Checks: `lake build Depfree.KnotBPf3 Depfree.KnotBPj` green; **b2_nk.sh PASS** (the extracted nk has the new k48).
  extract_nk.py's and SubsetCheck's `m` pass `bnew bnew` for lk/gw. **SubsetCheck ACCEPTED** (83 names incl. k48, m).
  **DiffKnot: 2,299 agree, 0 differ, 0 memo mismatches** (122 nk-U/ref-ok, 579 both U; the same as the baseline).
* DiffKnot passes the real `LK` (from its `lits`) and `gwOf fe` (con-leche's own `natLitSupportedF`/`strLitSupportedF`,
  and `nms.idxOf`). Its random environments have no Nat/String basis, so the flags are 0 and the literal path is only
  tested on the U side. TODO: add a Nat-basis environment to the generator to test the success path.
* NOT done (coordination): the nk_fe certificate (LeanNK.lean/NK*.lean) is now STALE for k48's new signature, and
  `nk_fe.sh --check` will fail until it is regenerated. I did not touch it, because FABLE-CERT owns NK*/nk_fe.sh/gen_stages.
  Regenerate after FABLE-CERT merges.
* **HANDOFF (DEPFREE-11 → next), in order:**
  1. **Compiled nk as a standing check (owner priority, via the coordinator 23:09).** Today b2_nk.sh compiles nk with
     a stub `m`. Add a real `m : List UInt8 → List UInt8` that reads a byte-encoded batch of queries (levels, exprs,
     env, knot ops), runs nk and writes the results. Then a script that compiles nk with green's B2, runs it under qemu
     (RV, and ARM via GA_arm or native), and compares the output byte for byte with Lean `#eval` of nk and with
     con-leche, on the existing diff-test inputs.
     **Plus a LIGHT fuzz in the same check (owner request, 23:09).** A fixed seed and a few hundred random queries per
     category: levels; exprs/intern; env lookups; knot ops, including literal queries with a Nat/String basis in the env
     (this closes the DiffKnot literal TODO above); and the defeq slice once merged. Every query goes through compiled
     nk (qemu RV + ARM), Lean `#eval` nk and con-leche, and all outputs must agree byte for byte. A few minutes in total.
     It becomes a standing DEPFREE check next to b2_nk.sh and nk_fe.sh.
  2. Merge order: FABLE-CERT → -lk → nk_fe regen (the certificate is stale for k48's new signature).
  3. forallE/lam telescopes (instListRevM + the domain loop), per the DEPFREE-10 handoff.
* **Before defeq joins k48** (FABLE-DEFEQ pilot, keep_round1_depfree-defeq @ 076378b, DEPFREE_DEFEQ_PILOT.md):
  - `q17` CONSUMES its arena, so B2 rejects a later use of `s`: it needs a non-consuming interface;
  - KR needs the level-memo invariant `LI` as a field;
  - KC/Res should be generalised over the result type (Bool / Option Bool) before defeq ops join the op word.

### M1 design note: no general recursion in nano's subset (2026-11-30)

**The constraint.**
* nano's subset has tail self-calls only, inside fuel loops (`CONTINUE`, EXPR.md §1).
* Calls to OTHER defs are fine; non-tail self-recursion is not.
* Every tree-recursive con-leche function therefore needs a loop form.

**Two techniques, both first-order.**
1. **Bottom-up tabulation over the arena.**
   * The arena is append-only and children are pushed before parents, so `child index < parent index` always holds.
   * A function defined by structural recursion becomes ONE forward pass `k = 0, 1, …, size-1` filling a parallel
     result `Buf` (`res[k] := F(node k, res[children])`).
   * This covers `simplify`, `subst`, `allParamsDefined`, `isNeverZero`, `instantiateLevelParams` and, in M2,
     `instantiate`/`lift`/`hasLooseBVars`.
   * Proof: a loop invariant `∀ j < k, Rel (res[j]) (f (decode j))`, one induction.
   * Cost: every node is computed, not only the reachable ones. The arena per query is small, so this is fine.
2. **Explicit work stack** for genuinely branching recursion (`leqCore`: the `max` arms make two dependent calls;
   later `whnf`/`infer`/`defeq`).
   * Frames live in a `Buf`; continuations are defunctionalised into tags.
   * The fuel is con-leche's own fuel, so the step count matches.
   * Proof: a simulation between the stack machine and the recursive definition (a frame-stack invariant).
   * This is the expensive part, and M1's `leqCore` is its pilot.
* `Int` offsets (`leqCore`'s `diff`) are encoded as `UInt64` with a bias of 2^63. All diffs stay within ±fuel.

**Decision point after M1.** If the explicit-stack proofs cost much more than direct structural proofs, extend nano's
subset with non-tail recursion on fuel (CONLECHE_SUBSET.md G5: front 5–10 d, proof 10–15 d), compiler side, before M3.
M1's measurements decide it.
