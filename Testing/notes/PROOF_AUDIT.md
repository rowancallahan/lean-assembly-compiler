# PROOF_AUDIT (in progress)

Read-only audit of the proof tree at keep_round1_final-green (a6ec7029). Nothing in this branch changes a `.lean`
file, a lakefile or a script; this note is the only file written. Work in progress: partial results, committed so they
survive; the ranked table and the "do first" list come at the end of the session.

Found so far (details to follow):
- `Nano/Base/Riscv/Steps/Regs.lean` (1,351 lines): `xval_insert_x1..x31` are 31 copies of a 35-line proof, used only
  by `xval_xset` in the same file. A table `xr : Fin 32 → Register` plus `xval_eq` / `xset_eq` gives every theorem of
  the file in ~225 lines. Checked on a mock `Register` type (not the Sail model): compiles, 1.3 s.
- Five fuel inductions over the parser (`OwnWF`, `SelfOKP`, `MainTyP`, `DBPar`, `ParSerLen`, ~1,250 lines of `q*_step`)
  repeat one skeleton.
- Static dead declarations: ~626 declarations / ~5.6k lines with no reference anywhere in the repo (conservative).
