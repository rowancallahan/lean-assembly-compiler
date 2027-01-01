# sail-x86 in Lean

Generated from https://github.com/shina-lab/sail-x86 at 328aa164cd13e139e47d78732d42175799c89a5c (MIT, see LICENSE; author Rui Ueyama) with
sail 0.20.3: `sail --lean --lean-noncomputable -o X86S --all-modules x86.sail_project`. A model written from Intel's manual, not by Intel.
The first commit is the raw output; the second one holds every change of ours: `git show` it. Scripts: `patches/`.
Build: `lake update && lake build X86S.FetchExecute` (Lean 4.35.0-rc3, lean-sail v10). Decimal arithmetic (`__fpe_*`, `__fpx_*`) is `opaque`: nothing is known of it.
