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
