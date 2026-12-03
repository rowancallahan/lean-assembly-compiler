# KSW-style kernel: proof export size

Source: rowancallahan/lean-align (shallow clone), toolchain `leanprover/lean4:v4.35.0`, no Mathlib/package deps.

## Kernel and theorem
No file says "ksw". The banded/affine-gap kernel is `band` (`bandDoublingAlign`, band doubling on a Gotoh-style DP):
- `Aligner/kernels/band/AlignmentWavefront.lean:1251` `AlignmentSpec.bandDoublingAlign_equals_getBestAlignment`
  (`bandDoublingAlign sc xs ys = getBestAlignment sc xs ys`, no hypotheses).
- Imports: `AlignmentAlgorithms` (`Aligner/kernels/gotoh`) -> `AlignmentSpec` (`Proofs/core`) -> `Init.Data.List.MinMaxOn`.
- Alternative (not measured): `mapper_band` (`MapperBand*`, `BandScore`), a thresholded banded kernel.

## Build
`lake build AlignmentWavefront`: 7.5 s, succeeded (only deprecation warnings).

## Closure (script: `Testing/notes/ksw_closure.lean`, run with `lake env lean`)
Transitive constants from the theorem through types, values, ctors/inductive `all`, and recursor rules.

| | count |
|---|---|
| total declarations | **2,764** |
| Lean core (Init/Std/Lean) | 2,446 |
| lean-align | 318 |

| kind | core | lean-align |
|---|---|---|
| theorem | 1,162 | 190 |
| def | 956 | 113 |
| ctor | 155 | 8 |
| inductive | 131 | 6 |
| recursor | 34 | 1 |
| axiom (propext, Classical.choice, Quot.sound) | 3 | 0 |
| quot | 3 | 0 |
| opaque | 2 | 0 |

Unique Expr nodes (structural dedupe via hash set, as lean4export dedupes): **196,686**; unique levels: 46.
Names are not counted.

## Size estimate
lean4export emits one NDJSON line per unique name/level/expr plus one per declaration. Assuming 60-100 B per expr line
(not measured; lean4export not run): ~12-20 MB for exprs, plus names, levels and decl lines, so roughly **13-22 MB** total.

## Versus DEPFREE prelude target (2,500 decls, 8 MB)
- Declarations: 2,764 is 1.1x the target. The 318 lean-align decls are about 13% of the closure.
- Bytes: about 1.6-2.7x the 8 MB target.
- Roughly 89% of the closure is Lean core. If DEPFREE's prelude is core `Init`, the kernel-specific increment is
  ~318 decls plus their proof terms, but lean-align's own decls drag in more core than 2,500 suggests (2,446 core decls
  used here), so confirm the prelude covers them.
- The closure is not the whole Init (~40k decls), so the prelude must be chosen to cover this subset.

Caveats: node count includes proof terms of all 1,352 theorems in closure; mdata nodes are counted; byte estimate is an assumption.
