# CONLECHE_SUBSET — what it takes for nano to compile con-leche (research, 2026-11-30, PROGCK-ALT-A)

Question (owner, via the coordinator): how much work on nano's expression subset would let nano compile con-leche, as a
step toward a dependency-free chain?  Research only; no code.  Base: `keep_round1_final-green-g` @5d2cffd6,
con-leche pinned at `3b37939f`.

**Sources.**
* Most numbers below are CLOSE-A's measurements (`Testing/notes/CLOSE_A.md` and `Testing/close_a/` on
  `keep_round1_close-a` @d3d5d92d). I re-read them and did not re-run them; they are cited as such.
* What is new here:
  * the per-category sizing and ordering (§3);
  * the fork-versus-extend comparison (§4);
  * the dependency inventory (§5).

## 1. What con-leche executes

Two entry points matter.
* **`Cached.checkDecls .verified pins ds`** is the pure checker; `model_exists` / `checkDecls_sound` are about it.
  * Input: an already-parsed `Array Declaration`.
  * Its computational closure is in CLOSE-A §5 (`lean4export` of `ConLeche.Cached.checkDecls`, then
    `Closure.lean`):
    - 3863 constants reached;
    - **2686 code defs**, of which 1879 are `ConLeche.*` and **807 are Lean core / Std** (HashMap, Array, Nat,
      String, …);
    - 170 inductive types, of which 57 are `ConLeche.*`.
* **The binary's `main`** adds the run-time layer.
  * Path: `Main.lean` → `ConLeche/{Driver,Frontend,Cached,Kernel,Term,Rules}`.
  * Size: 85 files, 42,944 lines, 1728 def-like declarations (CLOSE-A §1).
  * It adds:
    - the ndjson front end (`Frontend`, String/ByteArray parsing);
    - IO (file reading, exit codes);
    - the parallel driver (`Task`, `Std.Async`, `Mutex`: 11 uses plus 3 imports);
    - all 11 of con-leche's `partial def`s (they live in Driver/Frontend, none in the checker).
  * The ~200k lines of `Verify/Model/Semantics/SetModel/SetTheory/Complete` are proofs, erased at run time.

## 2. nano's accepted subset today, and the gap

**The subset** (EXPR.md, `ExprSpec`/`DsSpec`, `emitXs`):
* first-order functions over `UInt64`, `Nat` (only as loop fuel), one buffer type `Buf` (UInt64 words, capacity
  κ = 2^21), tuples (`Prod`), and `List UInt8` input/output;
* `let`, `let (a, b) :=`, `if`/`ite` on `==`/`<`, tail self-calls and the 2-arm fuel loop (`Nat.casesOn`);
* no inductive types, no `match`, no closures, no type classes, no monads, no strings;
* names are checked against `reserved`.

**Running nano's front end on con-leche** (CLOSE-A §1; `B2.bin`, the self-compiled compiler, via `nanorun`):
* **0 / 85** run-time files are accepted; the first token, `module` / `public import`, is already outside the grammar;
* **1 / 1531** top-level defs are accepted when tried alone (`Kernel/Expr.lean: satPred`, a UInt64 bit trick).

**Through the Expr side channel** (`ExprSpec.X`, CLOSE-A §5.3): **66 / 2686** code defs of `checkDecls`'s closure are
accepted raw.

**Gaps by feature, in code defs of the `checkDecls` closure** (CLOSE-A §5.2). A def can be counted in several rows;
examples are from con-leche's sources.

| # | feature | defs | example |
|---|---|---|---|
| G1 | inductive data: constructors, `casesOn`, `proj` (170 types; not `Prod`/`Bool`) | 2049 (1879 `ConLeche.*`) | `Expr`, `Level`, `Name`, `ConstantInfo`, `Declaration`, `KernelException` |
| G2 | match compilation (`match_N` auxiliaries) | 548 | every `match e with \| .app f a => …` in `Kernel/TypeChecker` |
| G3 | closures / higher-order functions (inner λ) | 826 | `List.all (fun x => …)`, `Array.foldl`, `Expr.replace` callbacks |
| G4 | type classes: instances, and defs that take an instance | 220 / 318 | `BEq Name`, `Hashable Expr`, `Monad (Except ε)` |
| G5 | non-tail / structural recursion (`brecOn`) + well-founded (`WellFounded.fix`) | 221 + 9 | `instantiate`, `Level.normalize`, `whnfCore` |
| G6 | big `Nat` arithmetic (GMP at run time) | 296 | Nat literals in `Nat.add`/`mul`/`div`/`pow`/`gcd`/`land`, `natOpPinSets` |
| G7 | small fixed-width ints: `UInt8/16/32/USize` | 110 | `ByteArray.uget`, `USize` loop indices, hash mixing |
| G8 | containers: `Array` / `HashMap`-`HashSet`-`TreeSet` / `ByteArray` / `String`-`Char` | 113 / 99 / 34 / 41 | the installed-constant tables (`Cached/Installed`), name interning |
| G9 | `extern` / `implemented_by` (Lean models compiled instead of C) | 114 | `Array.push`, `Nat.add`, `String.append` |
| G10 | opaques with NO Lean value | 6 | `mixHash`, `String.hash`, `ptrAddrUnsafe`, `isExclusiveUnsafe`, `System.Platform.getNumBits`, `String.Internal.append` |
| G11 | monads / `do` (Except, Option, StateM; IO only in the binary layer) | 835 lines (grep, run-time dirs) | `checkDecls`' `Except KernelException` threading |
| G12 | heap allocation without reclamation | all of G1/G3/G8 | nano has a bump allocator, no GC, and proven RAM < 4 GiB |
| G13 | input/output: `Array Declaration` in, verdict out; the 2^20 input bound in `Spec` | — | tinyg.ndjson is 8.0 MB (155,804 records) |
| G14 | code size above κ = 2^21 bytes (≈ 2700 defs give several MB of machine code) | — | needs packed output / per-buffer κ |

## 3. Effort per category, and an order

Estimates are in agent-days. **Front** means front-end / emitter work only (parse, emit Expr, compile through the
existing back end). **Proof** means the back-end and Expr-level correctness proofs (`eval_emit`, `expr_rv`/`armDM`/
`armSail`). The proof column dominates, as CLOSE-A found.

| # | category | size | front | proof | confidence | note |
|---|---|---|---|---|---|---|
| G7 | UInt8/16/32/USize | **S** | 1–2 | 2–3 | high | same shape as UInt64, masked |
| G10 | 6 value-less opaques | **S** | 1–2 | 2–4 (con-leche proofs re-checked) | medium | `mixHashK`, `strHashK` exist (CLOSE-A §6 patch); every con-leche proof still builds |
| G14 | packed output / per-buffer κ | **S–M** | 2–4 | 3–6 | medium | compiler-side; also needed by every other route |
| G13 | proven byte decoder in front of `checkDecls`; Spec's 2^20 bound raised | **M** | 3–5 | 7–10 + an owner Spec change | medium | CLOSE-A's `ndr.lean` (142 lines) already matches con-leche's parse byte for byte |
| G6 | big Nat on limb buffers | **M** | 5–8 | 10–17 | medium | needed by Nat literals and the Nat-op pins |
| G5 | general recursion (call stack; structural recursion via `eq_def`; the 9 WF defs via fuel) | **M** | 5–10 | 10–15 | low–medium | nano has only tail self-calls and fuel loops |
| G4 | type classes | **S–M** | 3–5 | 2–5 | medium | rides on G1 + G3, or on Expr-level specialisation (monomorphise at the use site) |
| G11 | monads / `do` | **S** after G1+G3 | 2–3 | 2–4 | medium | `Except`/`Option`/`StateM` are inductives + closures once those exist |
| G2 | match compilation | **M** | 5–8 (read `match_N` from the export) | 5–10 | medium | reuse Lean's own matchers via the kernel export instead of compiling `match` |
| G3 | closures / HOF | **L** | 5–10 | 10–20 | low | defunctionalisation (finite: the closure is known) beats a general closure representation |
| G1 | heap data: constructors / `casesOn` / `proj` for 170 types | **L** | 10–15 | 15–25 | low | the core of a verified functional back end |
| G8 | Array / HashMap / ByteArray / String with in-place update | **L** | 5–10 | 5–10 | low | without uniqueness, O(n) copies: correct but slow |
| G12 | memory: GC or region reuse + proof | **L** | 5–10 | 15–30 | low | the hardest; con-leche allocates freely |
| G9 | `extern`: compile Lean's model bodies | **S** given G1–G8 | 1–3 | — | medium | the models are Lean code; they inherit G1–G8 |

**Totals.**
* Front-end only, without the proofs: **≈ 50–90 days**.
* With proofs: **≈ 140–255 days**. This matches CLOSE-A §5.4; I found no reason to change it.

**Order**, cheapest-first and each step useful on its own:
1. **G14** packed output, **G7** small ints, **G10** opaque surgery. These are small and unblock everything else.
2. **G13** proven decoder plus the Spec bound. This is CLOSE-A plan D's first slice and is already half done.
3. **G6** big Nat and **G5** general recursion. These are needed by any checker written in the subset.
4. **G1** heap data, then **G2** matchers, **G3** defunctionalised closures, **G4** type classes, **G11** monads.
5. **G8** containers, then **G12** memory, last. Until G12, run with a large bump region and no reclamation; whether
   tinyg fits is not measured.

## 4. Extend nano, fork con-leche, or rewrite the checker

| route | what | days (CLOSE-A) | verdict |
|---|---|---|---|
| A. extend nano until con-leche compiles as is | all of G1–G14 for the full binary (Frontend + Driver + IO + Tasks too) | > 150 (front end); 140–255 for the `checkDecls` back-end route | most general; nano becomes a small verified functional-language compiler |
| F. **nano-friendly con-leche fork** | rewrite con-leche's hot data structures inside con-leche, keeping its proofs: `HashMap` → Nat-indexed arrays/assoc lists (G8), `USize` → Nat/UInt64 (G7), value-less opaques → defined (G10), no Tasks; keep `Expr`/`Level`/`Name` as inductives | fork 10–20 (CLOSE-A §6: HashMap/USize replacement 5–10, plus re-proving ≈ 45 HashMap and 60 USize lemma uses); then A minus G8/G10/parts of G7: **≈ 110–200** | **cheaper than A by ≈ 30–50 days** and keeps con-leche's soundness theorem; still needs G1/G3/G12 |
| B. new kernel checker `nk` in today's subset, proved to refine con-leche | Buf-encoded expr arena, whnf/defeq/infer, inductive installation | 100–185 | no heap-data / closure / GC work: the subset stays first-order |
| D. **suffix checker** `nk-S` (B without inductive installation): check only the per-program suffix S against the fixed prelude P; P checked once by con-leche | reader + expr ops + whnf/defeq/infer + refinement proof | **65–115** | **cheapest route to a nano-checked per-program run**; B extends it to remove the one trusted run on P |

**Where a fork is cheaper.**
* Fork wherever con-leche uses a Lean runtime facility nano would otherwise have to model with a proof:
  * Std `HashMap`/`HashSet` (99 defs) and `USize` (110): the fork costs 5–10 days and saves the G8 hashing part.
  * The six value-less opaques: they must be forked anyway, since they cannot be compiled from any Lean value.
  * The parallel driver (Tasks/Mutex): a sequential driver is trivial.
  * `String`-keyed names: intern them to UInt64 ids in the reader.
* Do NOT fork the kernel algorithms themselves (whnf/defeq/infer). Their proofs are con-leche's value; re-proving them
  is route B.
* Combined recommendation: **D now, F's surgery in parallel** (it also unblocks CLOSE-A §6's in-kernel evaluation for
  small exports), and A/F's heap-data work only if a full-prelude, fully nano-compiled con-leche is required.

## 5. Every runtime dependency in the chain today, and its replacement

Chain: source → nano compile → machine code (proved), plus the meaning side (emitted Expr → con-leche model,
`nano_correct`).

| # | dependency | used for | trusted today? | replacement |
|---|---|---|---|---|
| 1 | **Lean toolchain** (elaborator + C++ kernel, v4.35.0-rc3) | elaborates and checks every proof (Spec, Nano, Arm, bridge, Main) | kernel: yes (one of the root checkers); elaborator: by definition (ROADMAP six items (2)) | proofs: cross-checked by con-leche on the export (check 7 already does it for `nano_correct`: 41,838 declarations accepted); a nano-compiled con-leche (§4) removes the Lean-compiled checker binary; the elaborator stays as the spec ("white whale": a small pure elaborator, 5–15k lines, not started) |
| 2 | **Lean's compiler + C runtime + GMP** | builds the `con-leche` binary, `leanchecker`, `leanexport`, and B₁ (the Lean-compiled bootstrap) | yes, for those binaries | con-leche: nano-compiled (route D/F/A); bootstrap: B₂ is already self-compiled (`Testing/nano/v2self/B2.bin`, `Nano.V2.nano_stack_correct`); leanchecker: not needed once con-leche runs as nano code |
| 3 | **lean4export** (`leanexport`) | produces `tinyg.ndjson` (the prelude) and the theorem exports con-leche reads | not proved; shared by every export-reading checker (ROADMAP "exporter") | per-program records: nano's E (the emitter, already a nano program) can serialise the emitted Exprs directly, with no exporter; prelude: fixed bytes, re-export reproducibility checked (`check_prelude.sh REEXPORT=1`); later a round-trip theorem `parse (export ds) = ds` (ROADMAP) |
| 4 | **con-leche binary** (Lean-compiled, 3b37939f) | THE ONE CHECK on the prelude (`check_prelude.sh`); cross-check of the theorem export (`check_theorem.sh`) | its soundness is proved, but its compilation is trusted (via item 2) | nano-compiled checker (§4): D for per-program suffixes, B/F/A for the prelude |
| 5 | **QEMU / Sail-in-Lean runs** | testing generated code (QEMU RISC-V and AArch64, `Testing/arm-qemu`); Sail runs | not trusted: tests only; the theorems are against the Sail models (ROADMAP items (4)/(5)) | none needed for soundness; real hardware runs the code |
| 6 | **`nanorun.c`** (RV64IM interpreter in C, compiled with `cc`) | running nano code on any host (self-compile, `close_a` reader) | UNPROVEN GLUE (its header says so); not part of any theorem | run on hardware or under Sail; or prove nanorun against the Sail RV64 model |
| 7 | **loader / start-up shims** (`StartCorrect`, `LoaderMaps` premises; boot code under `Legacy/Riscv/Back/Boot`, `Arm/apc`) | establishing the start state the theorems assume | assumed as premises of `nano_correct*` | proved boot sequence (partly done for RISC-V boot); for ARM, the DeepMind loader contract stays a premise |
| 8 | **Python / shell scripts** (`gen_leanc.py`, `lean_expr.lean`, `closure.py`, spot-check `gen.py`, `check_*.sh`) | reading Lean's environment for the C certificate (`C_lean`: TRUSTED step, EXPR.md §0); generating tests; driving checks | `gen_leanc.py` + `lean_expr.lean` are trusted for `C_lean`; the rest is test glue | replace `gen_leanc.py` with the kernel export + con-leche parse (a pure Lean function), then compile it with nano |
| 9 | **Set theory instance** | `nano_correct` is stated for any `V` with con-leche's `SetTheory` class; no instance is constructed | assumption (TRUST.md §Set theory) | cannot be removed in Lean without assuming inaccessibles; stays a stated assumption |

**The dependency-free target**, in the ROADMAP's own terms:
* The trusted base shrinks to: the Sail models and their axioms; the hardware; Lean's logic; the elaborator as the
  definition of meaning; one first checker run, made robust by intersecting checkers.
* Items 2, 3, 4 and 6 become nano code with proofs; 5 is test-only; 7 is partly proved; 9 stays an assumption.
* The single biggest step is item 4, a nano-compiled checker, and route D is its cheapest first stage.
