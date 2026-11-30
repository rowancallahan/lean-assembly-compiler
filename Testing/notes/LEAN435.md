# Does nano's main build on Lean 4.35.0-rc3? (S5 measurement, branch `keep_round1_lean435` off `keep_round1_armfix` a15cdd0)

Setup: `lean-toolchain` = `leanprover/lean4:v4.35.0-rc3`; RISC-V model = orphan branch `deps-rv-regen434` @ 4cf120c checked out at
`../deps/sail-riscv-lean` (as MODEL_PROVENANCE.md §4; it pulls lean-sail `v10` through lake); `lake build Nano.Expr.RvExpr`. Log: 765 jobs.

**Result: does NOT build. One root cause, in the Sail RISC-V model, not in nano.**
* 764 of 765 jobs OK, including every nano module that does not import the model (all of Nano.Lexer/Parser/Ownership/Codegen/Run/SelfHost/Base up to
  the model-importing ones; `Nano.Expr.SelfSrc` built, 138 s). 0 errors in nano's own files. The only failing job is `LeanRV64D.Defs`; everything that
  imports it (including `Nano.Expr.RvExpr`) is therefore not built.
* Errors (102, from one declaration, `LeanRV64D/Defs.lean:759`, `inductive instruction`; maxErrors 100 cut the list):
  | kind | count | message |
  |---|---|---|
  | model breakage (the cause) | 1 | `tag for constructor 'LeanRV64D.instruction.VIMCTYPE' is too big, this is a limitation of the current runtime` |
  | consequences | 2 | ``LeanRV64D.instruction` was not compiled; `compileDecls` must run on inductive types first`` |
  | consequences | 97 | `failed to compile definition, consider marking it as 'noncomputable' because it depends on 'instruction.ctorElim' / 'instruction.<ctor>', which is 'noncomputable'` |
  | meta | 1 | `maximum number of errors (100) reached` |
* `instruction` has about 350 constructors (hand count of the `| ` lines, approximate). 4.35.0-rc3's compiler refuses the constructor tag for it (4.34.1 accepts).
  So the Sail model needs a change (regenerate with fewer constructors per inductive / split the type, or mark the inductive and its dependents
  noncomputable via a patch, or ask lean4 / lean-sail whether the tag limit is a regression in rc3) before the RISC-V theorem and con-leche's can share
  one toolchain. Not attempted ("don't fix big things").
* Warnings only (no errors) in nano's modules: about 7300 warning lines, mostly unusedVariables hints (about 600) and `deprecated` (7280 mentions; e.g.
  Nano/Run/NdCG.lean:265, Nano/Ownership/OwnP14.lean:137, Nano/Parser/NumP27.lean:645/647: `X has been deprecated: Use Y instead`, the
  `if_pos/if_neg/...` renames already seen in DENOTES_SPIKE §5 H2). No renamed-lemma errors appeared in nano.
* Not measured: `ArmSail.ExprSail` (Arm/sail); the root (the model it needs) was not reached, and the 4.35 Arm model was not built. Also not measured:
  whether the model's own non-`instruction` parts compile (lake stopped at `Defs`).

## ARM side on 4.35.0-rc3 (second measurement; `LEAN_NUM_THREADS=1`, trusted models unedited)
* **DeepMind** (`google-deepmind/code-verification` @ b0f729a, sparse checkout at `/home/user/deps/code-verification`, their files untouched; only OUR
  `Arm/apc/lean-toolchain` set to 4.35.0-rc3, `stage.sh` run): `lake build Blocks.ExprDM` does **NOT** build, 1 root cause, in nano, not in the model.
  * Their `arm64` package built (`Arm64.Trusted.*` etc.), as did `Blocks.ArmDM`, `Blocks.ArmDMTop`, `Blocks.A64DMN` (221 s, with warnings), `Blocks.ArmDMNanoTop`. 520 jobs OK.
  * Failure: `Nano/Run/JArmStepA.lean:128:16: (kernel) deterministic timeout` (the `private theorem e40_2 ... := rfl` after e37_22), then
    `JArmStepA.lean:234:8: (kernel) unknown constant '_private.Nano.Run.JArmStepA.0.JT.e40_2'` (consequence). Everything importing `Nano.Run.JArmStepA`, hence
    `Blocks.ExprDM`, is not built. A kernel `rfl` that 4.34.1 finishes is now over the kernel's deterministic-timeout limit (kernel unfolding/defeq cost change
    in rc3, or a heartbeat-like default). Not attempted: raising the limit or splitting the lemma (nano source, small fix to try next).
* **Sail ARM**: `Arm/model` (committed, hash 8f79d6b2... 35 files, matches MODEL_PROVENANCE) partitioned with `Arm/gen/partition.py` into `/home/user/armv9-lean`
  (only that copy's `lean-toolchain` set to 4.35.0-rc3; text of the model unchanged; lean-sail `v10` via lake). `lake build Armv9Core`: **builds**, 32 jobs, 0 errors.
  The full `Armv9` parts (V8Base.P00-P11 etc.) and `ArmSail.ExprSail` were NOT built, so "ArmSail.ExprSail builds" is unmeasured; it also imports `Nano.Expr.SelfSrc`
  (built fine in the RISC-V run) and `ArmSail.TopN`, whose chain may hit the same `JArmStepA` problem (not checked).
* Net for the one-theorem composition: the ARM side is closer than RISC-V. DeepMind's semantics and the Sail ARM core both compile on 4.35.0-rc3; what blocks is one
  nano lemma (JArmStepA e40_2 kernel timeout). RISC-V (Sail) is blocked by the model's `instruction` constructor-tag limit (section above).

## Constructor-tag limit: where it comes from and the options (S5, third measurement; no network beyond elan toolchain installs, nothing edited in trusted models)

### (1) The exact limit
* **Rule**: a constructor that carries data (`isRef`: any object/usize/scalar field) must have `cidx <= maxCtorTag = 243`. Fieldless constructors are boxed scalars and
  have NO limit. `lean.h`: `#define LeanMaxCtorTag 243` (244 and up are reserved object kinds: `LeanClosure 245`, `LeanArray 246`, ...); `Lean/Runtime.lean`:
  `maxCtorTag := getMaxCtorTag ()`.
* **Enforced** in two places (src is in the toolchain: `~/.elan/toolchains/*/src/lean`):
  `Lean/Compiler/LCNF/Basic.lean` `CtorInfo.checkValid` (`if info.cidx > maxCtorTag && info.isRef then throwError "tag for constructor '..' is too big, this is a
  limitation of the current runtime"`), called from `LCNF/ToImpureType.lean` `setCtorLayout`, which `compileInductives` runs for EVERY constructor when the
  inductive is declared; and `Lean/Compiler/IR/Checker.lean:122` (same test on IR `ctor` instructions).
* **What changed 4.34.1 -> 4.35.0-rc3** (repro: `inductive T` with N constructors each `(x : Nat)`, `Testing`-free, in `/tmp`; results):
  | toolchain | N=244 | N=245 / 300 |
  |---|---|---|
  | 4.34.1 | ok | the *inductive* is accepted; error only when compiled code BUILDS a ctor with tag > 243 (`compiler IR check failed at _eval._closed_0 ... tag for constructor 'T.c244' is too big`) |
  | 4.35.0-rc3 | ok | error at the inductive declaration itself (+ `T was not compiled` follow-ons), whether or not anything uses it |
  So the model compiled on 4.34.1 because no compiled definition constructs `instruction.<ctor with idx>243>`; 4.35 checks eagerly at declaration.
  243 fieldful + 100 fieldless constructors is accepted in 4.35 (the Sail ARM `Register` has 1391 fieldless constructors and builds).
* **No option / no newer release lifts it**: 4.35.0-rc3 has no option for it (`compiler.check false`, `noncomputable section`, `unsafe inductive`, `meta inductive`
  all still fail, tested); nightly `4.38.0-nightly-2026-11-29` still has `LeanMaxCtorTag 243` and the same two checks (same repro fails). The new code generator is the
  only one in 4.35 (`Lean/Compiler/Main.lean`), no old-compiler fallback. GitHub release/issue pages for lean4 were not reachable (repo not enabled for this session,
  not worked around), so "is an upstream change planned" is unknown.
* **Our type**: RISC-V `instruction` (`LeanRV64D/Defs.lean:759`) has 353 constructors, ALL with fields, so 109 are above 243. Reordering cannot help; the type must be
  split into <= 244 fielded constructors (fieldless ones may follow). Sail ARM has no such type (largest inductive `Register`, fieldless).

### (2) Regeneration with newer Sail tooling
Generation command (Testing/riscv/gen/PROVENANCE.md): `sail --lean ... --lean-non-beq-type instruction ... --lean-noncomputable-function encdec_* ...`.
The flags known there do not split a union; I could not read Sail's option list (the generator is not installed here, rems-project/sail not fetched), so
"a Sail option that splits unions" is NOT confirmed to exist. Routes:
* R1: change the Sail SOURCE of RISC-V (`scattered union ast` -> two scattered unions `ast`/`ast_ext` plus a wrapper clause, adapting `decode`/`execute`/`assembly`/`encdec`
  clauses): the generated Lean is then not the unmodified upstream model, so MODEL_PROVENANCE needs a new entry (a source patch, regenerated, hash recorded).
* R2: change the Sail Lean BACKEND to emit big unions as nested inductives (OCaml, rems-project/sail): upstream-quality fix, helps everyone, more work.
* Our code does not name `instruction.<CTOR>` anywhere in Nano/ or Spec/ (grep: 0 hits; 38 files import LeanRV64D and go through `execute`/`decode`), so a mechanical split
  should not need edits to our proofs; unverified until rebuilt.

### (3) ARM on 4.35.0-rc3
* DeepMind: with DENOTES-4's `e40_2` fix (origin/keep_round1_lean435 dec02b0) `lake build Blocks.ExprDM` BUILDS here (780/780 jobs, 0 errors; our `Arm/apc/lean-toolchain` = rc3,
  their `arm64` package at b0f729a untouched). The ARM-first one-theorem route has no toolchain blocker on the DeepMind side.
* Sail ARM: `Armv9Core` builds (32 jobs); includes `Armv9.Defs` with `Register` (1391 fieldless constructors): fine. The full `Armv9` parts and `ArmSail.ExprSail` are still
  unmeasured (long build, ARM_FAST.md: no full build completed before).

### Options with effort estimates
| # | option | gives | effort | risk |
|---|---|---|---|---|
| A | ARM-first composition on 4.35 (DeepMind model; Sail ARM as the second model) | one Lean theorem + con-leche `Denotes` in one environment | days (bridge work only; builds already OK) | needs `ExprSail` full-model build (unmeasured) |
| B | Keep RISC-V on 4.34.1, ARM + con-leche on 4.35, compose at the lean4export / con-leche level (both theorems exported, checked together) | acceptance of both, NOT one Lean theorem | 1-2 days with the S5 pipeline | not a single Lean statement |
| C | Split RISC-V `instruction` via a Sail source patch (R1), regenerate, rebuild 4.35 | RISC-V on 4.35 | about 1 week: set up Sail+opam+z3 (PROVENANCE.md), patch union, regenerate, hash, rebuild model (~hours), rebuild 38 importing files | provenance trust (patched source); unknown Sail details |
| D | Same via a Sail backend change (R2) | upstream fix | 1-3 weeks incl. review | needs upstream cooperation |
| E | Port con-leche to 4.34.1 | everything on 4.34.1 | probe (copy, toolchain 4.34.1, `lake build ConLecheBase`): first errors are `Array/Std.HashMap.markLinear` missing (FEnv.lean:185, Scan/Types.lean:382, 4 errors) and one unsolved goal (Verify/Shift.lean:443); stopped after 3 failing jobs of 169, dependents unbuilt so the tail is unknown; guess 1-3 days, and diverges from upstream con-leche | con-leche's main theorem is about THEIR build; a port weakens the citation |
| F | wait for Lean | nothing found: nightly 4.38 identical | unknown | none |
Recommendation: A (ARM first) now; C only if RISC-V is wanted on one toolchain; E is the cheapest fallback to get everything on a single toolchain but touches the verified checker.
