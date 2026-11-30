# TRUST — what must be believed for the main theorem

## The one check (run once, outside Lean)
`Testing/denotes_real/check_prelude.sh` runs `con-leche --verified` (+ `natOpPinSets`) on the fixed prelude `pre`
= `tinyg.ndjson` minus `m`/`m_eq`, plus `Bridge.Close.preludeX` — the `pre` that `accPre` in `Main/Joint.lean` names.
It prints the accepted count, the sha256 of the inputs and the con-leche commit; it exits nonzero on rejection.
Acceptance + con-leche's soundness gives the model in which `Denotes` is defined. This is the only check not done by Lean's kernel.

## What Lean's kernel checks
All proofs, including `Joint.joint_close` (no other axioms beyond what `#print axioms joint_close` lists).

## Optional second opinions
- con-leche re-checking the exported proof of `joint_close` (Testing/denotes_real/joint_check.sh, if present).
- `lean4checker` on the `Joint` module.

## Trusted tools
Lean kernel, elaborator and compiler; `lean4export`; the con-leche binary (run once, above); the Sail ARM model and the
DeepMind ARM model (machine semantics the compiler theorems are stated against).

## Final theorem, in words
If the program `e` passes the back-end entry check `chkD e` and the generator check on a prelude that con-leche accepted,
then there is a con-leche model of that prelude such that, whenever `e`'s `main` evaluates (`Ev`) to `v` on input `inp`, the
machine code compiled from `e` writes `v`, and `v` is what `Denotes` gives for the emitted `main` at the input's encoding.
