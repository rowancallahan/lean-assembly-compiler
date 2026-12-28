# SHRINK: making the compiler smaller, measured, not built

Measured on `keep_round1_enumall` b3ffaba42 (731,184 B, 2026-12-28) on whole self-compiled compilers (fixpoint each time).

`bpush` and `bget` are written out at every use (48 and 40 bytes); the desugaring stages (`t…`) use them 497 and 544 times. With a one-line def in between
(`def p (o : Buf) (a : UInt64) : Buf := bpush o a`) and calls of it in those stages:

| in the `t` defs | size | self-compile |
|---|--:|--:|
| **`bpush`** (decided) | **−21.2 KB** | **+0.9 %** |
| `bpush`, and `bget` in defs over 800 bytes | −35.4 KB | +2.5 % |
| `bpush` and `bget` | −40.2 KB | +11 % |
| `bpush`, also in the families `l`, `v`, `o`, `g` | −30.2 KB | +1.4 % |

* The programs that nano compiles do not change, so they stay as fast. The rules do not change, so the accepted set stays.
* The `bget` rows are only for the case that size forces it.
* Do it after the buffer fields, as both change `Typ.lean`. It is a mechanical rewrite of the text.
* **Not known:** how much of the proofs has to change. An idea to try first: `attribute [reducible]` on the new def, so that `simp` still sees `bpush`.
* Where the bytes are: 131 defs are new since green 0fdf1c30, 136.5 KB; the largest are `t343` 5.9, `t161` 5.0, `t253` 4.8, `t228` 4.7 KB. Repeated expressions in the parser
  (`bget x (d11 + bget x 3 + 0)`, 35 times) would give about 3 KB each at most, but touch its proofs.
