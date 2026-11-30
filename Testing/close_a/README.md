# close_a: con-leche's ndjson reader as nano code (CLOSE-A first slice)

Scope and plan: `Testing/notes/CLOSE_A.md`.  Nothing here is proved; the claim is a byte comparison.

| file | what |
|---|---|
| `ndr.lean` | the reader, in nano's subset (142 lines, 21 defs). Input: 3 LE u32 counts + name/level/expr hash tables (u32) + ndjson text. Output: one row per declaration (tag; H(name), H(levelParams), H(type), H(value) as LE u64), then the tables, then the 3 counts |
| `ConRef.lean` | comparison side: con-leche's own `Frontend.parseBytes` (pin `3b37939f`) + the same H over its `Name`/`Level`/`Expr` (memo by address). Test glue |
| `run_chunks.py` | runs the reader over a file of any size in line-aligned chunks with every input ≤ 2^20 bytes (the proven bound), carrying the tables. `QEMU=1` runs on qemu-system-riscv64 (`../nano/v2self/selfrun.py`), else nanorun. Moves bytes only |
| `closure.py` | plan-D sizing: how much of the prelude P a program suffix S reaches |
| `bisect.py` | B2 rejects without a message: finds the first def that makes a program rejected |
| `try_defs.py`, `try_defs.out` | step-1 measurement: con-leche's run-time defs fed to B2 one by one |
| `RESULTS.txt` | hashes of the code and of the rows, closure sizes |

H: `mx h v = (h * 1099511628211 + v) &&& (2^32 - 1)`; names `1723` / `mx (mx 1 Hp) Hs` / `mx (mx 2 Hp) i`; strings
fold `mx` over the UTF-8 bytes from 5381; levels zero 1, succ 3, max 5, imax 7, param 11; exprs bvar 13, sort 17,
const 19 (+ levels), app 23 (fn, arg), lam 29 / forallE 31 (type, body), letE 37, natVal 41 (decimal digits),
strVal 43, proj 47 (typeName, idx, struct). Binder names and binder info are not hashed (con-leche's `Expr` drops them).
Inductive blocks give only the tag 6 (con-leche rebuilds them; comparing them is the next step).

## Run
```
S=<scratch>; cc -O2 ../nano/v2self/run/nanorun.c -o $S/nanorun
$S/nanorun ../nano/v2self/B2.bin ndr.lean $S/ndr.bin                       # compile with B2
python3 run_chunks.py $S/ndr.bin $S/nanorun ../denotes_real/tinyg.ndjson $S/t.nano $S
(cd <con-leche checkout> && lake env lean --run <repo>/Testing/close_a/ConRef.lean <repo>/Testing/denotes_real/tinyg.ndjson $S/t.ref)
cmp $S/t.nano $S/t.ref
```

## Result (2026-11-30)
* tinyg.ndjson (8.0 MB, 155 804 lines, 12 chunks): 2443 declarations, 76 555 bytes, **identical** to con-leche's,
  under nanorun and under QEMU (code compiled by B2 on QEMU = code compiled under nanorun).
* the five `genl` exports (beq frag1 loopl pair rdite): identical.
* non-vacuity: two input mutations (a bvar index, a name byte) change both sides' rows and they stay equal; a reader
  mutant (app's fn/arg swapped) differs from con-leche.

## Subset notes found on the way (B2 gives no diagnostics)
* the FIRST `List UInt8` parameter of every def is the input: a helper that appends to an output list needs a dummy
  `x : List UInt8` first;
* `[]` is a `List UInt8`; an empty `Buf` is `bnew`;
* a def whose body returns a `Buf` parameter unchanged is rejected (inside an `if` arm it is accepted);
* `let (a, b) := …` inside the value of another `let` (in an `if` arm) is rejected: hoist it.
