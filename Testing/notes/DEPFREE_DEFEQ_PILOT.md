# Defeq pilot (FABLE)

Branch `keep_round1_depfree-defeq` (from `keep_round1_depfree`), 2026-12-03. Session FABLE-DEFEQ.
Scope: the defeq part of con-leche's `coreKnotI` (`Cached/CoreC.lean`: `defeqBodyI`, `quickDefEqI`,
`lazyDeltaReductionI`, `lazyDeltaStepI`), piloted in the k48 (B) style on a small slice.

## Status

| item | state |
|---|---|
| nk code `e60` (`bridge/Depfree/DefeqB.lean`, 38 lines, ops 0–4) | done |
| refinement, quick part (`e60_quick`, DefeqBPf.lean) | PROVED, against any knot record |
| refinement, whole slice (`e60_ok`, DefeqBPf2.lean) | PROVED, under ONE stated assumption (`LIP`, below) |
| the same at the knot's `defeq` on a `defeqC` miss (`e60_knot`) | PROVED (same assumption) |
| axioms of `e60_quick`, `e60_loop`, `e60_ok`, `e60_knot` | propext, Classical.choice, Quot.sound |
| `sorry` / `native_decide` in DefeqB*.lean | none |
| differential test vs con-leche (`DiffDefeq.lean`) | 0 differ (numbers below) |
| `emitXs` (`DefeqSubsetCheck.lean`) | ACCEPTED, all defs through `k48, e60, m` |
| ownership, B2 under qemu-riscv64 on nk + `e60` + stub `m` | status 0 (311,472 output bytes) |

Not done: `e60` is not in `NK_FILES` / `extract_nk.py` / the `nk_fe.sh` certificate (those files belong to the
other session). No file under `Testing/depfree/pilot/` was needed: nothing is left with `sorry`.

Files (all new, except 5 lines appended to `bridge/lakefile.toml` for a separate lib `DepfreeDefeq`; the `Depfree`
roots line is untouched):

| file | lines | content |
|---|---|---|
| `bridge/Depfree/DefeqB.lean` | 68 | `e60` |
| `bridge/Depfree/DefeqBPf.lean` | 173 | `LI`, `Frm`, `isEquivLM_ok`, `KR.frame`, `body_refl`, `body_sort`, `ResD`, `e60_quick` |
| `bridge/Depfree/DefeqBPf2.lean` | 355 | `TL`, `ldr_step`, `K0`, `body_unfold`, `DC`, `LIP`, `cval_okL`, `e60_loop`, `e60_ok`, `defeq_miss`, `e60_knot` |
| `bridge/Depfree/DiffDefeq.lean` | 485 | diff test (generators copied from DiffKnot.lean) |
| `bridge/Depfree/DefeqSubsetCheck.lean` | 24 | SubsetCheck.lean + DefeqB.lean |

Build: `cd bridge && lake build DepfreeDefeq` (74 jobs; the two proof files take about 1.5 s each).
Checks: `lake env lean Depfree/DefeqSubsetCheck.lean` (3 s), `lake env lean Depfree/DiffDefeq.lean`.

## The slice

`defeq a b` with `b` a SORT, `a` arbitrary. `e60 n et cb vb pt c op l f d x y (mt, s, ht, na, v)`; the answer is
the word `v`: 1 defeq, 0 not, `U` give-up.

* op 0 BODY (`defeqBodyI .verified (coreKnotI .verified fe l) fe d a b`):
  - same node → 1 (hash-consing: `ExIn_det` one way, `node_inj` the other);
  - `b` not a sort → `U`;
  - `a` a sort → `q17` on the two level nodes (`quickDefEqI`'s sort arm, `isEquivLM`);
  - else `a' ← whnfCore true a`, `b' ← whnfCore true b` (two `k48` op-0 calls with `q = 1`), then the loop.
    Proof irrelevance is off on this slice (`notProofFast (sort _) = true`, lemma `propIrrel_sort`), and so is the
    Bool.true shortcut (`isBoolTrue (sort _) = false`).
* ops 1, 2: the second `whnfCore` call and a swap (continuation ops, as in k48).
* op 3 DLOOP (`TL`: `quickDefEqI`, then `lazyDeltaReductionI f`, then the rest of the body):
  quick as above; then ONE lazy-delta step when `a` is a bare constant with a stored definition and the right level
  count (`unfoldableHeadC`, the `(true, false)` arm of `lazyDeltaStepI`): `c40`, budget `f - 1`, op 4.
* op 4: `whnfCore true` of the unfolded term (`k48`), back to op 3 (= `deltaQuickI` and the next round).

Everything else is `U`: literals, offsets, applications (`reduceNatI`, spines), ∀/λ congruence, both sides
unfoldable, eta, struct-eta, unit, the stuck paths, proof irrelevance.

## What is proved

`e60_ok`: if `e60 (n+1) … 0 l 2^62 d x y a` answers (`≠ U`), then
`(defeqBodyI .verified (coreKnotI .verified fe l) fe d ea eb).run st = .ok (answer == 1, st')`,
`KR … st'` holds for nk's result state, and the arena only grew. Hypotheses: `ExIn` for both nodes, `KR`, `LI st`,
`k48_ok`'s size hypotheses, `nms.length < 2^64 - 1` (`q17_sound`'s bound; `Glob` has `< 2^64`), and `LIP`.

`e60_knot`: the same for `((coreKnotI .verified fe (l+1)).defeq d ea eb).run st` when `st.defeqC[(ea, eb)]? = none`.

`e60_quick`: op 0 on the quick part (same node, or `a` a sort), against ANY record `r` (no knot call), with the
frame `Frm st st'` (the seven `CState` fields `KR` reads are unchanged). No `LIP`.

Structure of the proof (reusable for the full defeq):
* con-leche side, pure program equalities, no state:
  - `body_unfold`: on `a` not a sort, `defeqBodyI a (sort w) = whnfCore a >>= whnfCore b >>= TL K0 defeqLoopFuel`;
  - `ldr_step`: `lazyDeltaReductionI (F+1) (const c us) (sort w) >>= K =
    unfoldDefinitionI … >>= whnfCore true >>= TL K F`, for ANY continuation `K` with `K (.verdict v) = pure v`.
    Both are `simp` with the definitions plus `congr; funext; cases`.
* nk side: `e60_loop`, induction on nk's fuel, one case per op (`DC`, the analogue of `KC`). Knot calls compose
  through `k48_ok` (`Res`), unfolding through `c40_ok` + `cval_ok` + `unf_some` (all existing lemmas).

### The assumption `LIP`

`LIP fe l := ∀ ch D e st x st', ((coreKnotI .verified fe l).whnfCore ch D e).run st = .ok (x, st') → LI st → LI st'`.

`LI st` is the level-memo invariant (entries of `lsimpC` and `eqvC` are the pure functions' values; con-leche's
`CSOKF` minus `lnz`). `isEquivLM` returns `Level.isEquiv` only under `LI` (`isEquivLM_ok`). `KR` does not contain
`LI`, and `k48_ok`'s `Res` gives no frame, so after a `k48` call the proof cannot know `LI` still holds. `LIP` is true
of con-leche (its `CSOK` tower proves more) but is NOT proved here. `constValAtM` is covered (`cval_okL`).
Also open: `isEquivLM_ok` proves the value and the frame, not `LI st'`, so the sort/sort answer does not hand `LI`
on. The loop never continues after that answer, so `e60_ok` does not need it.

## Numbers

Differential test (`DiffDefeq.lean`): con-leche's own `(coreKnotI .verified fe 100000).defeq d a b` by `#eval`
against `e60 … 0 99999 2^62 …`; random acyclic environments (8 constants, half of the definitions with a leaf
value), sessions of 10 queries sharing state on both sides; `a` is a sort / a bare constant / a random leaf / a
random term of depth 3; `b` one of 6 sorts (`0`, `1`, `max 0 0`, `param u`, `imax u 0`, `max u 1`).

300 sessions, 3,000 queries (about 6 min):

| outcome | queries |
|---|---|
| agree, verdict true | 419 |
| agree, verdict false | 882 |
| DIFFER (including nk answering where con-leche throws) | 0 |
| nk gave up, con-leche answered | 279 |
| both failed | 1,420 |
| memo-table mismatches (after agreed queries) | 0 |
| of the agreements: `a` a constant ≠ `b` (the delta loop) | 155 |
| of the agreements: `a` a sort ≠ `b` (level `isEquiv`) | 954 |
| of the agreements: `a` = `b` | 191 |

A first run of 30 sessions on the code before the ownership fix gave 123 agree, 0 differ (37 s).

"both failed" is large because random terms are mostly ill-typed and con-leche throws; nk gives up there too.
The memo check compares `whnfCoreC`, `whnfC`, `inferC`, `whnfCoreCheapC` with nk's table after every agreed query.

Code and proof size:

| | lines |
|---|---|
| nk code `e60` (the def) | 38 |
| proof file 1: level memo, frame, `e60_quick` | 173 |
| proof file 2: loop and whole slice | 355 |
| proof : code | 528 : 38, about 14 : 1 on this slice (5 ops) |
| per op arm in `e60_loop` | op 1: 14, op 2: 3, op 4: 14, op 3: 88 (quick 33, delta step 55) |

Wall clock (container `date -u`): 22:43 start, 22:52 first push (code, `e60_quick`, diff), 22:55 ownership fix,
22:59 `e60_ok` pushed, 23:00 `e60_knot`.

## Findings

1. **`q17` consumes its arena.** B2's ownership stage rejects `q17 s na x y` followed by any use of `s`
   (bisected: the two `q17` sites were the only rejected sub-expressions). `e60` therefore calls
   `q17 (b17 4294967296 s 0 bnew) …` (a copy, already used inside `q17`) under the guard `bsize s < 2^32`. That is
   O(arena) per sort comparison and caps the arena at 2^32 words for defeq. `emitXs` alone did not catch it.
2. **`KR` needs the level-memo invariant.** See `LIP`. Every sort/sort comparison after a knot call needs it.
3. **`Res` is typed for `Expr` results.** Defeq ops return `Bool` (and internally `Option Bool`, `DeltaStep`,
   `LazyRes`). The pilot uses a second claim (`ResD`/`ResL`) and a second op relation (`DC`).
4. **A continuation parameter keeps the con-leche side small.** `TL … K …` and `ldr_step` are stated for an
   arbitrary tail `K`; the 8-line tail of `defeqBodyI` (`K0`) is never unfolded in the loop proof.
5. **`c40_ok` already implies "is a definition".** The nk-side `bget cb o == 1` test is redundant for soundness;
   only the level-count test is needed for `unfoldDefinitionI`'s guard.
6. The arena bound in `AJ` (`na ≤ 2^40 + 1`, so `3·(2^40+1)` words) is above `q17_sound`'s `2^41`; here the `2^32`
   guard closes the gap.

## Recommended design for the full defeq (M3f)

1. **Put the defeq ops into `k48`'s op word, do not keep a second def.** `e60` calls `k48 4294967296 …` with a
   literal fuel, which is only possible because this slice is not mutually recursive. In con-leche, `whnfCore`
   (proj and β certificates), `infer` and `defeq` call each other, so it must be one def with self-calls `k48 n`.
   `e60`'s arms move over unchanged (replace `k48 4294967296` by `k48 n`, renumber the ops), and `e60_loop`'s cases
   become cases of `k48_ok`.
2. **Generalise `KC`/`Res` over the result type** before adding arms: `Res α (enc : α → Buf → UInt64 → Prop)`, with
   `ExIn` for `Expr` and `v = 1/0` for `Bool`; give `Option Bool` a third word (2 = none) so that `quickDefEqI` can be
   its own op instead of being inlined in each caller as here.
3. **Add `LI` (better: all of `CSOKF`) to `KR`** and prove it per arm. Existing arms keep it by the frame, except
   where level memos are called. Then `LIP` disappears and `isEquivLM_ok` should also return `LI st'` (about 20
   lines: the four `lsimpC` cases with `Std.HashMap.getElem?_insert`).
4. **`defeqC` memo**: key `(4, x, y)` in the existing table (keys are already 3 words), value 0/1, relation
   `DRel` for `Std.HashMap (Expr × Expr) Bool` next to `MRel`; exact hit/miss by `node_inj` on both components.
   `defeq_miss` is the con-leche half of the miss case.
5. **Give `q17` a non-consuming interface** (return the grown arena, or take a scratch buffer) before defeq is
   used at scale; the same for the level-list comparison (`isEquivListLM`) that `defeqSpineI` needs.
6. **Order of the remaining arms**, by what they depend on:
   - quick: `lit/lit` (distinct nodes ⇒ distinct literals by `node_inj`, so the answer is 0 with no table);
     `forallE`/`lam` congruence (`inst1M` = `x34` with one value, two self-calls, the `pw` comparison);
   - the other `lazyDeltaStepI` arms: hint comparison needs the `ReducibilityHint` in `cb`; `defeqSpineI` is a
     loop of self-calls; applied heads need the `b47` rebuild exactly as k48's op 10;
   - offsets and `reduceNatI`: need DEPFREE-10's literal kind buffer and the global name words (`gw`);
     the Bool.true shortcut needs one more name word;
   - `defeqProjPairI`, `defeqStuckI` (eta, struct-eta, unit): need `infer` and the proj certificates;
   - proof irrelevance: needs `inferIO` (the `ioGate` memo split) and `proofPW` (a syntactic read of `cb`).
7. **Keep the proof split used here**: (i) pure monadic equalities on the con-leche side with the tail as a
   parameter, (ii) one case per op on the nk side. Each nested knot call cost about 12 lines here; a `nest48`-style lemma
   for `ResL` would bring it to 4–6 as in k48.

## Handoff

* Next step if this is continued: items 3 and 2 above (both touch `KnotBPf2/3`, so coordinate with DEPFREE-10),
  then move `e60` into `k48`.
* `e60` joins `NK_FILES`, `extract_nk.py`'s `MAIN`, SubsetCheck's `m` and `nk_fe.sh` only when merged; until then
  `DefeqSubsetCheck.lean` and the scratch B2 run are the checks. The B2 run used
  `Testing/depfree/own/b2_nk.sh`'s method with a stub `m` (nk regions + `e60`); it needs `apt-get install qemu-user`.
