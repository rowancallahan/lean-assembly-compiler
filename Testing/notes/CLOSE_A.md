# CLOSE-A: run con-leche's checker as nano-compiled code (scope, 2026-11-30)

Goal (owner, option (a)): the nano binary checks its own output against con-leche, with the binary's proven
per-machine correctness covering that run.  con-leche pinned at `3b37939f` (bridge/lakefile.toml), Lean 4.35.0-rc3.

## 1. Measured: what of con-leche's run-time path nano accepts today

Run-time path = `Main.lean` → `ConLeche/{Driver,Frontend,Cached,Kernel,Term,Rules}` (the CLI imports `Driver`, which
imports `Verify/*` only for theorems).  The rest (`Verify Model Semantics SetModel SetTheory Complete`, ~200k lines)
is proof and is erased at run time.

| dir | files | lines | def-like | theorems |
|---|---|---|---|---|
| Kernel | 51 | 19650 | 958 | 317 |
| Cached | 8 | 5294 | 261 | 39 |
| Frontend | 16 | 14230 | 376 | 409 |
| Driver | 5 | 2566 | 109 | 8 |
| Term + Rules | 5 | 1204 | 24 | 43 |
| **run-time total** | **85** | **42944** | **1728** | 816 |

Front end as is (`B2.bin`, the self-compiled compiler, run under `run/nanorun.c`; script
`Testing/close_a/try_defs.py`):
* whole files: **0 / 85 accepted** (first token `module` / `public import` is outside the grammar);
* every top-level `def`/`abbrev` alone (comments and attributes/modifiers stripped, `abbrev`→`def`, plus a dummy
  `def m (x : List UInt8) : List UInt8 := put [] 0`): **1 / 1531 accepted** (`Kernel/Expr.lean: satPred`,
  a `UInt64 → UInt64` bit trick).  Dependencies between defs are not even reached.

Feature counts in the run-time dirs (grep, lines matching; indicative):

| feature | count | nano subset today |
|---|---|---|
| `inductive` / `structure` / `class` / `instance` decls | 67 / 89 / 9 / 33 | none (only UInt64, Buf, Nat fuel, tuples) |
| `match` | 966 | none (only `let (a, b) :=` and the 2-arm fuel loop) |
| `fun`/`λ` (closures, higher-order) | 834 | none (first order) |
| `do` blocks (monads: Except 87, Option 353, StateM/ST 18, IO 237) | 835 | none |
| `termination_by` / `decreasing_by` / `partial def` / `mutual` | 77 / 49 / 11 / 4 | only fuel loops, tail self-call |
| `Array` / `ByteArray` / `String` / `HashMap` (Std) | 750 / 444 / 169 / 211 | one Buf type (UInt64 words, capacity κ) |
| `UInt8/16/32` | 398 | UInt64 only |
| `Name` (kernel names) | 676 | — |
| Nat bignum ops (`Nat.mul/div/mod/pow/gcd/land/…`, GMP at run time) | 42 | Nat only as fuel |
| `Task`/`Std.Async`/`Mutex` (parallel driver) | 11 + 3 imports | none |
| `implemented_by` / `extern` at run time | 1 (`withExclusive`, a sharing test) | banned (ROADMAP rule 3) |

Plus the Lean core / Std library code all of this calls (HashMap, Array, String, Nat GMP, IO) would itself have to be
compiled or re-modelled.  The proven input bound is `input.length ≤ 2^20` (Spec/Top.lean `StartCorrect.inputSmall`,
Spec not changeable here); `tinyg.ndjson` is 8.0 MB, 155 804 records (1324 thm, 984 def, 127 inductive, 4 quot).

## 2. Options and estimates (days, one agent)

**A. Extend nano's subset until con-leche compiles as is.**  Needs inductive types + match, closures, typeclass
resolution, structures, monads/do, structural + well-founded recursion, Arrays/ByteArray/String/HashMap with their
Lean semantics, UInt8/16/32, bignum Nat, IO, threads — i.e. most of a Lean elaborator and runtime, each proved.
Code ≈ 43k lines + libraries → several MB of machine code (needs packed output, per-buffer capacities).
Estimate: **> 150 days**.  Not the cheapest.

**B. Rewrite a full kernel checker `nk` in the subset** (all of P ++ S checked by nano code), with a proof
`nk accepts ⇒ con-leche --verified accepts` (or directly ⇒ con-leche's model theorem).
* ndjson reader → name/level/expr tables in Bufs: 2–3
* expr arena, instantiate/abstract/lift, levels (normalize, ≤): 5–7
* whnf / defeq / infer (beta, delta, zeta, iota by recursor rules, proj, Nat literals with limb bignums,
  eta, struct eta, proof irrelevance, unit-like): 15–25
* inductive installation (positivity, universes, recursor + rules generation), quot: 15–20
* code size: ~15–25k subset lines → est. 5–15 MB code: needs the packed output / κ work first: 5–10 (compiler side)
* proof of refinement against con-leche's `Kernel/*` (mirror its algorithms with a buffer ↔ `Expr` relation,
  one simulation lemma per function, ~960 kernel defs): 60–120
* total **≈ 100–185 days**.

**D (recommended first stage). Suffix checker.**  Each per-program export is the FIXED prelude P (tinyg, program
independent) plus a small suffix S (genl: 128–263 records, only `def`/`thm`, no inductives).  `nk-S` checks only S
against the environment of P; P is checked by con-leche (Lean-compiled) once, program independently.
* trust cost: ONE program-independent con-leche run on P (same kind as "the first kernel check of the bootstrap"
  already in the ROADMAP trust list); every per-program check is by nano code.  Stage D is a strict subset of B
  (drop the inductive-installation part), so it is not wasted work.
* input bound: give `nk-S` only the closure of P that S references (+ S): fits 2^20 for the genl programs
  (to be measured), with a weakening lemma (env ⊆ P).
* estimate: reader 2–3, expr ops 5–7, whnf/defeq/infer 15–25, closure tool 2, proof 40–80: **≈ 65–115 days**;
  then B's inductive part (+35–50) removes the one trusted run.

Rewrite (B/D) beats extension (A) by a wide margin.  The dominant cost in every option is the refinement proof,
not the code.  Blockers outside this task: packed output / larger κ (ROADMAP "PACKED OUTPUT"), and the 2^20 input
bound in Spec for any whole-prelude run.

## 3. First slice (step 2): the ndjson reader, compiled by nano, matches con-leche's parse
`Testing/close_a/` (README there).  `ndr.lean` (142 lines of the subset) is compiled by B2 and run on tinyg.ndjson in
12 line-aligned chunks of ≤ 2^20 bytes (tables carried as input); per declaration it emits a structural hash of name,
level params, type and value.  `ConRef.lean` computes the same rows from con-leche's own `Frontend.parseBytes`.
* tinyg: 2443 declarations, rows byte-identical; on QEMU (compile and run) and on nanorun;
* the five genl exports: identical;
* mutation checks: non-vacuous (README).
Not covered: inductive records (tag only), the theorem link (a byte comparison, not a proof), and the chunk glue.

Measured for plan D (`closure.py`): the prelude part a genl suffix reaches (types, def values, inductive records,
transitively; theorem values not followed) is 3354–7699 of 155 804 lines, **199–451 KB**, so closure + suffix fits
the 2^20 input bound with no chunking.  It needs a renumbering of stream ids (or a reader that accepts sparse ids).

## 4. Next steps (plan D)
1. Inductive records in the reader + comparison against con-leche's `indDecl` blocks.
2. A reader that accepts sparse ids (so the closure is a plain subset of P's lines, no renumbering glue).
3. Expr arena in Bufs (nodes, not only hashes) + instantiate / lift / loose-bvar bound, compared with con-leche's
   `Expr.data` bvar field and `instantiate` on the genl suffixes.
4. whnf / defeq / infer for the suffix fragment; then the refinement proof.

## 5. Back-end-only route (owner task 2, measurement only, 2026-11-30)
Target: `ConLeche.Cached.checkDecls` (`Cached/Installed.lean:452`; `model_exists`/`checkDecls_sound` are about it),
compiled through nano's BACK END from Lean's elaborated Exprs.  Its input is an already-parsed `Array Declaration`.

**1. Closure.**  `lean4export ConLeche.Cached.Installed -- ConLeche.Cached.checkDecls` (lean4export v4.35.0-rc3):
667 784 records, 35 MB: **3677 defs**, 3212 theorems, 213 inductive blocks, 5 opaques, 4 quot, 3 axioms (the full
kernel closure, proofs included).  The COMPUTATIONAL closure (`Testing/close_a/Closure.lean`, values of non-Prop,
non-type-former defs; output `closure.out`): **2686 code defs** (1879 `ConLeche.*`, the rest Init/Std), 170
inductive types (57 `ConLeche.*`).

**2. Constructs the back end lacks** (code defs using each; a def can be in several rows):

| construct | defs |
|---|---|
| inductives/structures (ctor / casesOn / proj other than Prod/Bool) | 2049 |
| closures / higher-order (lambda not at the top and not a match alternative) | 826 |
| matcher auxiliaries (`match_N`) | 548 |
| typeclass dictionaries: instances / defs with an instance argument | 220 / 318 |
| structural recursion (`brecOn`) | 221 |
| well-founded recursion (`WellFounded.fix`) | 9 |
| partial defs | **0**: all 11 of con-leche's `partial def`s are in Driver/Frontend (IO) |
| big Nat arithmetic (Nat.add/sub/mul/div/mod/pow/gcd/land/…/decEq) | 296 |
| UInt8/16/32/USize | 110 |
| Array / HashMap-HashSet-TreeSet / ByteArray / String-Char | 113 / 99 / 34 / 41 |
| extern / implemented_by (Lean model compiled instead of the C code) | 114 |
| opaques with NO Lean value | 6: `mixHash`, `String.hash`, `ptrAddrUnsafe`, `isExclusiveUnsafe`, `System.Platform.getNumBits`, `String.Internal.append` |

**3. Expr-fragment acceptance.**  nano has no back-end Expr entry yet (ROADMAP "Expr entry point" is long-term); the
existing Expr side channel is `ExprSpec.X` (bv, const, app, lam, pi, let, nat literal; default binders) with
`Nano/Expr/Eval.lean`'s closed constant table (18 constants: UInt64 ops, `ite`, `Prod`, `Nat.casesOn`, `List.nil`, …).
Raw check of each code def's value (before matcher unfolding / eq_def normalization): **66 / 2686 accepted**.
Rejects: constant outside the table 2605, `Sort` subterms 1319, implicit/inst binders 852, `proj` 486, string
literals 216.

**4. Estimate to extend the back end + its proofs** (days, one agent; confidence):

| piece | days | conf. |
|---|---|---|
| Expr entry (X → back-end IR) for today's fragment, with proof | 10–20 | medium |
| heap data: constructors, casesOn/matchers, proj, structures (170 types) + semantics + back-end proof | 25–40 | low |
| closures / HOF (826 defs): defunctionalization or closure conversion + proof | 15–30 | low |
| typeclass dictionaries (rides on heap data + closures, or Expr-level specialization) | 5–10 | medium |
| general (non-tail) recursion: call stack, structural via `eq_def`, the 9 WF defs via eq_def/fuel surgery | 15–25 | low–medium |
| big Nat on limb buffers, proved against Nat ops | 15–25 | medium |
| UInt8/16/32/USize | 3–5 | high |
| surgery: the 6 value-less opaques replaced by defined functions (mixHashLean port exists), con-leche proofs rebuilt | 3–6 | medium |
| Array/ByteArray/HashMap in-place update (uniqueness/ownership at Expr level; else O(n) copies) | 10–20 | low |
| memory: con-leche allocates freely; nano has a bump allocator, no GC, proven RAM < 4 GiB → GC or reuse + proof | 20–40 | low |
| input: `checkDecls` takes `Array Declaration`; a proven decoder from bytes (the close_a reader is a start) + Spec's 2^20 input bound raised (owner, Spec change) | 10–15 | medium |
| packed output / per-buffer κ: code for ~2700 defs is several MB, above κ = 2^21 bytes | 5–10 | medium |
| scale of the kernel-checked Expr match (C's 338 defs already need chunks of 85 for memory) | 5–10 | medium |
| **total** | **≈ 140–255** | low |

Hardest blocker: heap data + memory management.  Two thirds of the closure (2049 defs) pattern-match on inductive
data, and nano has neither heap objects nor reclamation; adding both with machine-level proofs is the core of a
verified functional-language back end.  Second: proof scale (≈ 2700 defs through the Expr match and the back-end
theorem).

## 6. Can Lean's kernel evaluate `checkDecls`? (owner test, 2026-11-30)
Files: `Testing/close_a/kernel/` (`K0` empty stream, `K2` parse + print, `K3` the 3-decl test, `Stuck.lean` = follow
kernel whnf into stuck matches, `Bench.lean`, `conleche-kernel-surgery.patch`).  No sorry / native_decide.
* **Empty stream works**: `okB (Cached.checkDecls .verified natOpPinSets #[]) = true := by decide +kernel` (`K0`).
* **3-declaration export** (`TinyK.lean`: `def T := Sort 1`, `theorem idP`, `def K`; lean4export → `tinyk.ndjson`;
  con-leche accepts it natively; an `axiom` is declined as non-standard): `decide +kernel` gets stuck.
  1. parsing inside the kernel (`Frontend.parseExportD`) is stuck at once (ByteArray/USize); `ds` is therefore given
     as a term (`repr` of the parsed array).
  2. `checkDecls` was stuck at **`mixHash`** (Name/Level/Expr computed hash fields).  **Surgery** on a local con-leche
     branch `close-a-kernel` (patch committed here): `mixHashK` = mixHash's C body as a Lean def, `strHashK` for
     `String.hash`, `litHashK` for the derived `Literal` hash, binder-meta hash dropped.  With it the checker AND all
     proofs still build: `lake build ConLeche.MainTheorem` succeeds (544 modules, 4 min).
  3. next stuck point: **`System.Platform.getNumBits`** (opaque), reached through `Std.DHashMap` bucket indexing
     (`hash.toUSize % buckets`: `2 ^ numBits` cannot reduce) on the first declaration.  Every `Std.HashMap`/`USize`
     use in the checker has the same problem.  Not fixed in the time box.
* Surgery still needed for (3): replace `Std.HashMap`/`HashSet` (99 code defs in the closure, 16 Kernel/Cached files)
  and the USize loops (`uget`/`usize`, 110 defs with small UInt widths) by Nat-indexed structures, and re-prove the
  HashMap facts the proofs use (≈ 45 lemma references in Kernel + Verify, 60 USize references in Verify).
  Estimate 5–10 days, medium confidence; then `String`/`ByteArray` only matter for the parser, which stays outside.
* **Speed** (`Bench.lean`): the kernel evaluates 20 000 `mixHashK` steps in ≈ 6.4 s, i.e. ≈ 0.3 ms per UInt64 hash
  step, about 10^5–10^6 × native.  con-leche natively checks ≈ 1400–2400 prelude decls in ≈ 0.6–1 s.  Extrapolation,
  LOW confidence (Array updates and HashMap rebalancing may be asymptotically worse in the kernel): tinyg prelude
  (2443 decls) ≈ 1 day to weeks of kernel time per run; the compiler's own proofs (far larger exports) are out of
  reach without a faster kernel evaluator.  Per-decl time not measured (nothing past decl 1 reduces yet).
* Verdict: feasible in principle (the hash surgery keeps every proof building; the remaining opaque is the USize
  platform width), but the kernel's speed makes it a small-export tool only (per-program suffixes, a few hundred
  decls), not a prelude-scale checker.
