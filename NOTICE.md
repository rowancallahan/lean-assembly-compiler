# Notice and acknowledgements

Copyright 2026 the lean-assembly-compiler authors.

Licensed under the Apache License, Version 2.0 (see LICENSE). Distributed on an "AS IS" BASIS, WITHOUT WARRANTIES
OR CONDITIONS OF ANY KIND. Third-party code included or compiled verbatim keeps its own licence (below).

## Inspiration (no code copied unless stated in the file itself)

- **CompCert** (INRIA and AbsInt Angewandte Informatik GmbH; INRIA Non-Commercial License Agreement, some files
  LGPL 2.1+): the design of the shared IR (RTL/LTL/Linear-style levels, simulation proofs per pass, translation
  validation of register allocation) and other proof strategies are inspired by CompCert. https://compcert.org
- **Certora/clean** (CompCert fork with a Lean 4 Clight semantics; non-commercial): studied for its Lean port of
  the Clight semantics and program logic. https://github.com/Certora/clean

## Trusted base

The processor models (Sail RISC-V, DeepMind's and Sail's ARM, Kraken's x86-64) and the Lean kernel are trusted;
CompCert's proofs and models are not part of the trusted base.

## Third-party work and its licence

Full texts of the BSD and MIT licences: Testing/notes/licenses/. How we handle licences: Testing/notes/LICENSES.md.

| Work | Holder | Licence | How it is used here |
|---|---|---|---|
| RISC-V model, riscv/sail-riscv | its authors, 2017-2025 | BSD-2-Clause | generated Lean copy on branches `*deps-rv-regen*` and in `build-cache` |
| ARM model, rems-project/sail-arm `arm-v9.4-a` | Arm Limited and others, 2023 | BSD-3-Clause-Clear | generated Lean copy on branch `keep_round1_deps-armv9-partitioned` |
| Sail, rems-project/sail | its authors, 2013-2025 | BSD-2-Clause | generates the two models; simulator in `build-cache` |
| lean-sail, rems-project/lean-sail | not stated | no licence file in the repository (one source file says Apache-2.0) | downloaded by lake, not copied into the sources |
| AArch64 model, google-deepmind/code-verification | Google LLC, 2026 | Apache-2.0 | cloned next to the repository, not copied |
| Kraken x86-64 model, AeneasVerif/kraken | AeneasVerif, 2026 | MIT | cloned next to the repository, not copied |
| Lean 4 core, con-leche | their authors | Apache-2.0 | some code compiled verbatim, marked in the file |
| lean-zip | Kim Morrison, 2026 | Apache-2.0 | some code compiled verbatim, marked in the file |
| Functional Programming in Lean | Microsoft Corporation, 2023; Lean FRO, LLC, 2023-2025 | CC BY 4.0 | examples compiled, marked in the file |
| lean-svg | rowancallahan/lean-svg | its LICENSE and NOTICE | some code compiled verbatim, marked in the file |
| JetBrains Mono 2.304, JetBrains/JetBrainsMono | The JetBrains Mono Project Authors, 2020 | SIL OFL 1.1 | letters drawn from it, `Testing/programs/drivers/fonts/*.pgm`, licence next to them |
