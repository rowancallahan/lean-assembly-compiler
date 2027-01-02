# CLOSE-B-ITE: the `ite` pieces of the checker-free route

Branch `keep_round1_close-b-ite`, off `keep_round1_close-b` @aedb971. New file `bridge/Bridge/Close/Ite.lean`
(imports `Close.DefThm`, so `NTr` can import it). Std axioms only, no sorry. CLOSE-B's files are unchanged; the
change `ntr` / `pdef_step` need is `Testing/notes/CLOSE_B_ITE.patch` (built locally with it applied: `ntr` and
`pdef_step` compile, std axioms).

## 1. `==` instances
- `deqThms = [deqUT, deqNT]`: `preludeX`'s `deq_u64_eq` / `deq_nat_eq` as engine `Thm`s (`deqUT_stmt`: `rfl`).
- `DeqOk ds tab eqs`: both records are in `ds`, and the engine types `S : Sort 1`, `lhs : S`, `rhs : S`.
  `Thm.ok` / `Conv.inst` do not apply, because `S = Decidable (a == b = true)` is not closed. The proof uses
  `etransfer` directly.
  - The tab needs two heads `fragTab` does not have: `Decidable` (`[Sort 0] ⊢ Sort 1`) and `instDecidableEqBool`
    (`[Bool, Bool] ⊢ Decidable (Eq.{1} Bool #1 #0)`). With them, `infer` types all three at fuel 50 (#eval).
- `deqU_iff` / `deqN_iff`: `deq.u64 a b` and `instDecidableEqBool (a == b) true` denote the same value, for
  engine-typed `a`, `b` in any context.
- `decOk tab eqs Γ K nc nd`: `decOf nc nd = nd` (the `<` nodes) or `deqOk` (a `==` node: `nd` is
  `instDecidableEqBool` on the condition's own `BEq.beq` term, operands typed at `u64C` / `natC`).
  `dec_tr`: `decOk → Denotes (decOf nc nd) Z → Denotes nd Z`. On the N-forms of an emitted `==` node (UInt64 and
  Nat) `decOk` evaluates to `true` with `fragTab []` (#eval).
- The patch: `nok`'s ite line uses `decOk`; `ntr` and `pdef_step` take `acc : Stores ds env` and
  `DeqOk ds tab eqs`; `pdef_step` uses `stores_keep` for the extended env.

## 2. the per-shape records `iteThms s`
- `thm_step`: a fresh theorem record with a true statement extends the model (the theorem half of
  `defthm_step`). `thms_step`: the fold over a list, env `extThms env L`.
- `iteLtGen`, `iteLtNGen`, `iteBeqGen`, `iteBeqNGen`, `condTGen`, `condFGen`: the statements of the prelude's
  `*_gen` theorems, binder data reset. `Testing/denotes_real/CheckIteGen.lean` compares them with tinyg.ndjson
  (`ok 6`; #eval, not a proof).
- `GenStored env`: the six are stored (`find?` + `resetMeta`, the `hfM`/`hrmM` style of `pcases_mk`).
- `gen4_at` / `gen2_at`: the generic at `α := S`, by `const_mem`, `mem_app` and `den_substD`.
- `iteThm_true`: every `t ∈ iteThms s` has `∀ φ ρ, Inhab M φ ρ t.stmt`. Hypotheses: `Stores`, `DeqOk`,
  `GenStored`, `tab UInt64.ofNat = ⟨[], [natC], u64C⟩`, `HasTy tab eqs [] (trS s) (.sort L1)`.
  The `ite_beq*` records carry `deq.*` where the generic carries `instDecidableEqBool`; `inhab_dec` + `deq*_iff`
  swap the instance.
- `iteThms_step`: the six records `iteRecs s` extend the model, given fresh distinct names and the usual
  `wfk` / `ecl` / `noC` side conditions per record.

## Not done
- `GenStored` and `DeqOk` are hypotheses: deriving them from the prelude `Stores` (and keeping `GenStored` along
  extensions by `find_ext_ne`) is assembly work.
- The side conditions of `iteThms_step` are not packaged as one Bool.
- `deqOk` requires the emitted instance's argument to be syntactically the condition's `BEq.beq` term.
