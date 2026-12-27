# Tests behind Testing/notes/NAT_NATIVE.md (test data only; nothing here is built or trusted)

* `python3 nat_u64.py SEED BATCHES DEPTH` (in an empty folder; `lean` on PATH): 45 random defs per batch over `UInt64` and `Nat`, simple inference and the local
  rule against Lean, verdicts and values. The note's rule numbers: `20000 260 3` and `30000 100 4` (about 1.5 minutes together).
* `python3 nat_int.py SEED BATCHES DEPTH`: the same over `Int`, `Nat`, `UInt64`. The note's: `50000 260 3`, `60000 180 4`.
* `timing.lean`: `f1` and `f2`, where elaboration order changes an `Int` value.
* `rule.lean`: the local rule on nano's tree. `lean --run rule.lean FILES` prints per file: nano's number rule today, and the local rule. It needs `Nano.Expr.ExprSpec` built.
