# PRELUDE-OK spike files (2026-11-30)

Notes: `Testing/notes/PRELUDE_OK.md`. Everything here is measurement harness, not part of any build target.

Setup (Lean 4.35.0-rc3, con-leche @3b37939 + `conleche-prelude-ok-surgery.patch`):

    git clone https://github.com/dwijayuda/con-leche && cd con-leche
    git checkout 3b37939f0d9d37bfd86299dc92d9a97fbacba29e
    git apply ../lean-assembly-compiler/Testing/prelude_ok/conleche-prelude-ok-surgery.patch
    lake build ConLeche.MainTheorem          # 544 jobs, still green with the surgery
    # this directory is a Lake package that requires ../con-leche by path (lakefile.toml); copy it next to con-leche
    lake build Quote Stuck H H2 Chain
    ulimit -s unlimited; export LEAN_PATH=$(lake env printenv LEAN_PATH)
    lean --tstack=4000000 P60.lean           # the 60-record end-to-end theorem, ~37 s

Files:
* `Quote.lean`: `ToExpr` for con-leche's data (`PropWhen` through its public API).
* `Stuck.lean`: CLOSE-A's stuck-term tracer (follows kernel whnf to the head that does not reduce).
* `H.lean`: `step env d := checkDecl .verified (fueledOps .verified F) natOpPinSets env d`, `kadd` (kernel add, timed),
  `run` (first n records, env from the interpreted pure fold).
* `H2.lean`: `run2` (shared env literals, sampling), `loadDs`.
* `Chain.lean`: `runChain`: one `Eq.refl` theorem per record, chained into
  `checkDeclsPure .verified (fueledOps .verified F) natOpPinSets L0 = .ok En`.
* `P60.lean`: `P60.ok`, `P60.model` (first 60 records of tinyg), with `#print axioms`.
* `H3.lean`: dependency closure over the stream; `run3` (env literals sliced from the cached native run).
* `T7.lean`: closure sizes. `T8.lean`: kernel check of the whole shrunk-floor stream. `T4/T5/T6`: pin-record timings.
* `Scan.lean`: constants in the checker's closure that the kernel cannot unfold.
