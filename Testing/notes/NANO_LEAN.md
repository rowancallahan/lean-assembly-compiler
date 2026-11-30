# nano_correct_lean: "same declarations ⇒ Lean's main" (PAUSED, design + findings)

Status: paused by the coordinator (2026-11-30 ~09:35Z). Nothing is built. This note records the design the owner chose,
the feasibility findings and what to measure next.

## Owner's decision
- No serializer and no parse∘serialize round-trip proof.
- `hsame` is stated at the Declaration level, like `PreludeOk` on `pre : Array Declaration`:
  `hsame : leanDecls = emittedDecls o`, where `leanDecls` are the declarations con-leche parsed from Lean's export of
  the program. The bytes→Declaration parse stays inside the trusted con-leche run, as it does for the prelude.
- No con-leche acceptance hypothesis on Lean's export.

## Design (to do)
1. `emittedDecls o : Array Declaration`: the emitted program as con-leche Declarations. Names must be what a Lean
   export would carry: the original `f`, not `nanoProg.f` (`Close.renameProg`). So either compare modulo the
   `nanoProg.` prefix, or keep the original names here and relate them to `renameProg` by `renN`.
2. The corollary is a conditional; `hsame` IS the trust boundary (Lean's elaborator output = nano's emitted decls),
   measured, not proved. Conclude about `EmittedModel`'s env (`Close.envClose envPre kf (renameProg o)`). Use
   `hsame` only to identify its `m` (and the other defs) with the Lean-exported ones. Do NOT state `Denotes` in "the
   env parsed from leanBytes": a merely parsed decl list has no model unless acceptance is assumed (REVIEWER).
3. Compare the program part only, with an explicit normalisation: name modulo prefix, levelParams, type, value, each
   after the same `resetMeta` (and `zeta` if used) that `PreOk` / `hdB` use.

## Feasibility findings
Our emitted Exprs equal Lean's only after the normalisation of `Testing/notes/EXPR.md` §3
(`Testing/nano/expr/lean_expr.lean`):
- N1 recursive defs (every fuel loop): read through the RHS of Lean's `f.eq_def`, not the kernel value. The kernel
  value Lean exports is `Nat.brecOn`/`below`-compiled; ours (`Gen.genDef`) is a `Nat.casesOn`/`Nat.rec`
  translation.
- N2 matcher applications (`| 0 / | n+1`, `let (a, b)`) are delta-unfolded and β-reduced. lean4export exports the
  `match_i` auxiliaries and their applications.
- N4 binder names are dropped. The export carries binder names (and binder infos).
- Also: the bridge's `tr` writes `let` as `app (lam …)` with placeholder binder info, not `letE` (REVIEWER). Raw
  Expr equality fails on every `let` unless the comparison accounts for it.
- Literal byte equality with a lean4export file is out: the export contains the transitive closure of referenced
  constants with its own name/level/expr table numbering.

Consequence: without accepting Lean's export, declaration-level `hsame` can hold only for programs with no loop and
no `match` / pair-`let`, and then only if `tr`'s `let` encoding and the binder names agree.

## Options (sent to the coordinator; the owner decides)
1. Restrict the corollary to loop-free, match-free programs. True, but it excludes most programs (loops are the
   subset's only iteration), so as a headline it misleads.
2. Use Lean's exported `f.eq_def` theorems: if con-leche accepts Lean's export, Lean's `f` satisfies our equations in
   the model, and uniqueness of the fuel recursion gives Lean-f = emitted-f. This is a proof, not a comparison. It
   costs one con-leche acceptance per program (changes the "one external check" story).
3. Keep the boundary at the expression level, as `nano_correct`'s docstring states now (fuzzed by lean_expr.lean).
Recommendation (ENTRY-SRC, REVIEWER concurs technically): 3 now, 2 as the real follow-up.
DECIDED (coordinator, 2026-11-30 ~09:35Z): option 3 for now; the headline stays at the expression level (`nano_correct`).

## Measurement (not done)
- lean4export v4.35.0-rc3 builds from github.com/leanprover/lean4export (tag v4.35.0-rc3) with `lake build`;
  `lake env <bin> <Module> -- <decl names>`.
- Useful numbers (REVIEWER): run the existing normalised comparison (`Testing/nano/expr/run_check.py`) over the
  corpus and report, per program, which normalisations (N1/N2/N4, `let` encoding) it needed, split loop / non-loop,
  with corpus and toolchain named (bridge 4.35.0-rc3; NumSpec cites 4.34.1). The declaration-level match rate is
  then the share needing none.
- Other mismatch causes to tabulate: `Prod.casesOn` vs `match_n` for `let (a, b)`, `ite` and its `Decidable`
  instance term, `OfNat` literal shape, instance arguments of `HAdd` etc.
