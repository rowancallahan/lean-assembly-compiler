# STRUCT_BUF: structures with `Buf` and `List UInt8` fields (design and rules; nothing in the compiler yet)

Branch `keep_round1_structbuf`, from `keep_round1_struct2` @ 899df99c, 2026-12-28. **M** = measured, **E** = my estimate.
Measured with a prototype of the *rules* only (a changed copy of `TypSpec.lean`, about 25 lines); its lowered text went through today's compiler. The programs are in
`Testing/nano/structnative/bufcases.py`.

## Recommendation

1. **Allow the field types `Buf` and `List UInt8` now, with today's ownership check.** No change to ownership, code generator or memory.
2. **Then let a def that only reads a structure borrow it** (a change in `OwnSpec`). Without it `rdo o 0` and later `rdo o 3` is refused, and that is ordinary code.

## What the parser gets

    structure Out where
      buf : Buf
      n : UInt64
    def push (o : Out) (a : UInt64) : Out := { o with buf := bpush o.buf a, n := o.n + 1 }

    def push (o : (Buf × UInt64)) (a : UInt64) : (Buf × UInt64) := let (o.buf, o.n) := o; (bpush o.buf a, o.n + 1)

It is the lowering that `UInt64` fields have now. What is new:

* **Field types get codes:** 1 `UInt64`, 2 `Buf`, 3 `List UInt8`; structures come after them.
* **A field's value in a `let` is checked for its own type**, as for `UInt64` since 899df99c: it goes through an identity def with a `Buf` or `List UInt8` parameter.
  The `List` one takes a pair, because nano reads a lone `List UInt8` parameter as the program's input.
* **Layout:** `List UInt8` as a field's type is refused by the layout rules today (they expect one word). One rule changes there.

## Can a wrong VALUE come out?

Two ways to get one, and what stands against each:

* **An in-place write seen through an old name.** `compiler_correctG` covers the lowered program, with its in-place writes, for everything the ownership check accepts. The lowering makes each
  field an ordinary variable, so the check sees every buffer. It needs to know nothing about structures.
* **A wrong lowering**, e.g. two fields exchanged. This is the trusted part, as for `UInt64` fields. Tests: the grid, and `prove.py` (Lean's kernel proves per program that the lowered text has the same `m`).

**Attack list (M)**, on 3 inputs each, against Lean:

| | programs | valid in Lean | accepted | wrong value |
|---|--:|--:|--:|--:|
| ordinary uses | 30 | 30 | 25 | 0 |
| an old version used after a write | 28 | 28 | 2 | 0 |
| a value of the wrong type | 15 | 6 | 0 | 0 |

**Control (M):** the same compiler with the ownership check taken out accepts 26 of the 28 in the middle row and gives a wrong value for 19 of them. So the list does test the danger.

| program (`o.buf` starts with `a`, input 3) | Lean | without the check | nano |
|---|--:|--:|---|
| `let p := push o 7; bsize o.buf * 10 + bsize p.buf` | 12 | 22 | refused |
| `let p : Out := { o with buf := bset o.buf 0 99 }; bget o.buf 0 + bget p.buf 0` | 102 | 198 | refused |
| `let p := o; let q : Out := { p with buf := bset p.buf 0 55 }; bget o.buf 0 + bget q.buf 0` | 58 | 110 | refused |
| `let t : Two := ⟨b, b⟩; let u : Two := { t with a := bset t.a 0 50 }; bget u.a 0 + bget u.b 0` | 53 | 100 | refused |
| `{ o with buf := bpush o.buf 1, n := bsize o.buf }`, then `p.n * 10 + bsize p.buf` | 12 | 22 | refused |
| `g o o`, where `g` writes into the first | 43 | 80 | refused |
| loop: `g k p { p with buf := bset p.buf 0 … }` | 34 | 66 | refused |
| loop: `g k q { p with buf := bset p.buf 0 … }` (both used once) | 35 | 35 | accepted, 35 |

`{ o with n := 1 }` twice from one `o` is refused too, although no write follows: both copies would own the same buffer.

## What is lost (valid Lean, refused)

| | example | way out |
|---|---|---|
| **a def that only reads a structure, called twice** | `rdo o 0`, later `rdo o 3` or `push o …` | pass the fields: `rdo o.buf o.n 0` works; or step 2 |
| the first field order that writes before it reads | `{ o with buf := bpush o.buf 1, n := bsize o.buf }` | `let k := bsize o.buf;` first |
| two copies of one structure | `let p := o;` and both used | none, on purpose |
| `[]` for a `Buf` | `⟨[], a⟩` | `bnew` |
| the program's input in a field | `⟨i, 0⟩` | pass the input as a parameter |
| a structure with a `List UInt8` as its only field | `structure W where o : List UInt8` | add a field (nano takes the parameter for the input) |

The first row is not special to structures: `def rdo (o : Buf × UInt64) … := let (b, n) := o; …` has the same limit today (M). A structure makes it visible, because every parameter is split by a `let`,
and a `let` takes a buffer over.

**Step 2, borrow:** `OwnSpec` may let a `let` that only renames a read-only parameter be read-only itself. The buffer is never written under either name, so this should be safe; I have not proved anything.
It touches `OwnSpec.chk`, the search in `Own.lean` and their proofs (the ownership folder has 5,800 lines). That is another session's area (`OWN_PASS.md`), so it needs their agreement.

## Cost

| | rules | code | proof | `B2.bin` |
|---|--:|--:|--:|--:|
| step 1 (E) | 40 lines | 60 | 300–600 | +3 to 5 KB |
| step 2 (E, weak: I have not written any of it) | 15 | 40 | 300–1,000 | +1 to 3 KB |

`B2.bin` is at +83 KB over the batch without structures; the limit for structures and enums together is 110 KB, and enums still need their part.

Run time of a loop that pushes 1,000 numbers (M):

| | instructions per step |
|---|--:|
| buffer and counter as two loop states, by hand | 37 |
| `g k { o with buf := bpush o.buf o.n, n := o.n + 1 }` | 51 |
| the same through `push o o.n` | 90 |
| `let p : Out := { o with … }; g k p` | 111 |

34 of the 111 are the two type checks in the `let`. Exact codes for the types of all variables would remove most of them, but every type comparison in the stage and its proof changes. I would not do it now.

## Test plan

`bufcases.py` is in the gate step already (all refused today, so it cannot fail yet for a wrong value). With the code: `Buf` and `List` fields in `typeplace.py` and `fldty.py`; a random generator for
structures with buffers that uses variables twice on purpose; the control above as a self-test (the compiler without the ownership check must fail).

## Stop if

* one accepted program gives a value other than Lean's and the cause is not a simple mistake in the lowering;
* step 1 needs more than 8 KB.

## The rules (2026-12-28), from `ctrstruct` @ 2e6e23df and the type records

**The rules are written, the code and the proofs are not: this branch does not build** (`TypSpec.lean`, `LaySpec.lean` changed; `Typ.lean`, `Lay.lean` and the proofs not).

* **`TypSpec` (+32 lines):** `Buf` and `List UInt8` are the first two rows of the structure table, rows without fields (`base`), so no type code moves. The stage treats the three plain types as one
  (`norm`); `opn` picks the identity def by the field's type. Enums on `keep_round1_enumeq` are rows without fields too, so the proofs need the same change once, not twice.
* **`LaySpec` (+1 line):** `UInt8` is never a field's name, so in `o : List UInt8` it is an argument.
* **Tests of the rules alone** (`RULES=1`: the lowered text goes through the compiler as it is; `ROOTMOD=Lowr build.sh`):

| test | programs | Lean accepts | accepted | wrong |
|---|--:|--:|--:|--:|
| `buffuzz.py` (new): random structures with buffers, old copies used again on purpose | 1,200 | 1,200 | 827 | 0 |
| the same without the ownership check (control) | 200 | 200 | 197 | **13** |
| `typeplace.py 7`, now with `Buf`, `List` fields and a structure with one field | 2,414 | 469 | 308 | 0 |
| `grid.py 121`, `names.py 7`, `cmp.py 23`, `fldty.py 61` | 3,362 | 2,139 | 1,338 | 0 |

`grid.py 121` accepts the same number of programs as before the change (498), so programs without buffer fields lose nothing there.

**Next, on the combined final tree:** code (`Typ.lean`, one line in `Lay.lean`), proofs, `FieldTy` in `TypeRec` gets `buf` and `list`.
