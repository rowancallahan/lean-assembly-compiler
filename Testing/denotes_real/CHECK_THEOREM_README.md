# joint_check.sh — con-leche as a second checker of `Joint.joint_close`
Run `joint_check.sh` (Lean v4.35.0-rc3 toolchain on PATH, `lake build Joint` and `lake build con-leche:exe` done in Main/).
It exports `Joint.joint_close` with the toolchain's `leanexport` (lean4export 3.1.0) and runs `con-leche --verified` on it.
Result 2026-11-30 (4 cores): 11,687,208 lines / 641 MB export, con-leche accepted 35,025 declarations,
~60 s wall, peak RSS 0.89 GiB. `#print axioms Joint.joint_close`: propext, Classical.choice, Quot.sound.
`check_prelude.sh` is separate: the one con-leche acceptance of the fixed prelude (accepted 2835 constants).
