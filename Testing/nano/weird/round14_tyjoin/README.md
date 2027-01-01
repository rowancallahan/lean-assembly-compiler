# Round fourteen harness: `Ty.join` exhaustive audit

See `WEIRD.md`'s "Round fourteen" section for the write-up. Two independent machine-generated
harnesses, run by two separate agents on `keep_round1_nat4` head `b6a67c3fa`:

- `a/`: `Ty.join`'s own two direct call sites (binary operators, comparison operands, if-branches).
  `harness.py` transcribes `Ty.join`/`isU`/`isNum`/`binTy` into Python to predict accept/refuse,
  then generates and runs the real programs. `results.json` is the full 100-case table.
  `sample/` is 3 of the ~100 generated `.lean` sources, for a look at the shape (the rest, plus
  their matching `lean/` reference copies and compiled `.bin`s, were not kept — regenerate with
  `harness.py` from this commit if needed).
- `b/`: loop accumulator, match arms, list elements, and the Bool/Option/struct/enum scoping
  question. `both.py`/`gen_cases*.py` are the generator scripts; `results_all2.json`/`results_b.json`
  are the two result batches (43 + 12 cases).

Both harnesses cross-check every case against a freshly-invoked real `lean` (4.35.0-rc3) process,
not a cached/batched one — batching many `#eval`s in one file produced spurious `sorry`-axiom
failures from well-founded-recursion heartbeat exhaustion in one agent's early attempt, not a real
Lean/nano divergence; worth knowing if reusing this harness.

0 wrong accepts, 0 wrong values across both (155 total programs). Full detail in `WEIRD.md`.
