# nk's front-end certificate: memory and time (2026-12-03, FABLE-CERT)

Branch `keep_round1_depfree-cert` (from `keep_round1_depfree`). Same theorem, same axioms:
`ExprLeanNK.nk_lean : emitXs src = .ok defs`, `[propext, Classical.choice, Quot.sound]`, no `native_decide`,
no `sorry`. Only the certificate pipeline changed (`nk_fe.sh`, `gen_stages.lean`, generated `NK*.lean`, new
`bridge/Depfree/NKChunk.lean`, one root in `bridge/lakefile.toml`). nk's code and `Spec/` are untouched.

## Result

nk at this commit: 82 defs, 67,005 bytes, 32 chunks, 71,956 words, 21,576 tokens. Machine: 4 cores, 15 GB.
Peak RSS = largest `lean` process (`ru_maxrss` over the build's process tree).

| `lake build Depfree.NKLean`, certificate modules cold | wall | peak RSS |
|---|---|---|
| before (`keep_round1_depfree`) | 793 s (*) | 11.86 GB |
| after | 619 s | 3.78 GB |

(*) the before run also built the Nano import closure (about 30 s) and shared the machine with a few small test
compiles, so its wall time is an upper bound; its peak is not affected.

`nk_fe.sh` end to end after (lean side + generator + NKLean only, other modules cached): 322 s, 2.13 GB.
`nk_fe.sh --check` (everything cached): PASS, 10 s.

Per stage (one `lean` process each, measured alone; "before" memory from the comments in `gen_stages.lean`):

| check | before | after |
|---|---|---|
| `s_tok` (tokens) | 12 GB, 67 s | 1.6 GB, 29 s |
| `s_nonil` (`noNilLet`) | 10 GB, 56 s | 1.25 GB, 18 s |
| `s_len` | 9 GB, 47 s | 1.2 GB, 12 s |
| `s_num` (`numOkP`) | 6 GB, 33 s | 2.2 GB, 32 s |
| `s_em` (`emitAll`) | 6 GB, 35 s | 2.2 GB, 62 s (while sharing the machine) |
| `s_lex` assembly (inside NKLean) | 8.2 GB, 99 s | 0.54 GB, 1 s |
| NKLean in total | 378 s | 305 s, peak 2.1 GB |

(The "after" figures include about 0.7 GB of imports per process.)

After, per module in the cold build (wall; peak RSS): LeanNK 95 s, 2.7 GB; NKStages 99 s, 3.8 GB; NKEmit 58 s,
2.2 GB; NKTok 19 s, 0.95 GB; NKNonil 8.5 s, 0.7 GB; NKNum 29 s, 2.2 GB; NKLen 2.4 s, 0.6 GB; NKLean 305 s, 2.1 GB.
**The peak is now the elaboration of the literal modules (NKStages 3.8 GB), not a kernel check; the largest kernel
check process is 2.2 GB.** Time is now dominated by NKLean: 32 chunk lexings and 82 `pDef` checks, still one after
the other (see 3 below).

## What changed

1. **Every whole-list `decide` that was heavy is now one small `decide` per source chunk or per def, chained by a
   proved composition lemma.** Chunks are the newline-aligned ≥ 2000-byte chunks NKLex already used.
   * `s_tok`: `tokens w{j} = some tk{j}` per chunk, chained by the existing `SrcLink.tokens_app`. `toks` stays one
     literal (the `pDef` checks index into it); `tk0 ++ (tk1 ++ …) = toks` is one cheap `decide`.
   * `s_nonil`: `noNilLet` looks ahead from a `let` past the next token and 5 more words, so it does not compose as
     is. New `nnlS` (NKChunk) = `noNilLet` plus "that lookahead stays inside the list". `nnl_app`:
     `nnlS f a → noNilLet g b → noNilLet (f + g) (a ++ b)`. Chunks 0 … K−2 are checked with `nnlS`, the last with
     `noNilLet`. The generator fails with a message if a chunk ends within 5 words of a `let x`.
   * `s_len`: per-chunk `w{j}.length = n`, then `simp only [List.length_append, …]; omega`.
   * `s_num`: `numOkD KS NR da{j}` per def (`KS`, `NR` = the kind / result-width lists as literals, `hks`, `hnr`),
     chained by `all_cons'`.
   * `s_em`: new `emStep` (one def of `emitAllL`: annotate, emit, flags left) and `emitAllL_step`. Per def the
     kernel checks `emStep … da{j} (SL.drop a, SN.drop b) = some (entry j, (SL.drop a', SN.drop b'))`; `SL`, `SN`
     are the side-flag lists as literals (`hSL`, `hSN`), `E0 = defs` by `rfl`.
2. **`s_lex`'s assembly was itself an 8 GB, 100 s step**, not a kernel check: `exact lex_fuel c0 …` had to unify
   `ws` (left-nested `w0 ++ w1 ++ …`) with the chain's right-nested form, and the elaborator did it by unfolding
   all 72k words. It is now a rewrite (`simp only [ws, List.append_assoc]`), as was already done for `src`.
3. `set_option Elab.async false` removed from NKLean: no check is large any more. Measured effect on time: none
   visible (NKLean 305 s for about 280 s of checks): `decide +kernel` checks still ran one after the other. To use
   the cores, split the `lx{j}` / `chk{j}` theorems over several modules that lake builds in parallel (next step 2).
4. `nk_fe.sh`: builds `Depfree.NKChunk` before the generator (the generator imports it to run `nnlS`);
   `NK_FE_TARGET` selects the lake target (default `Depfree`, as before).

## What is left, in order of cost

* `LeanNK` (1.6 MB of `X` literals, about 93 s) and `NKStages` (0.9 MB, about 81 s) are elaborated as single
  modules on every source change. This is now the largest fixed cost. It is elaboration, not kernel checking.
* Lexing: 32 chunk checks, about 4 s each. Per-def `pDef` checks: 82, about 2 s each. Sequential, 305 s in all.
* Still whole-list, all small today but linear or quadratic in the source: `tk_eq`, `hSL`, `hSN`, `s_nomatch`,
  `s_dd`, `s_names`, `s_namesB`, and `toks.drop c{j}` inside each `chk{j}` / `ne{j}` (quadratic in total).

## Next steps

1. **Caching unchanged defs.** lake caches per module, and all checks of a kind sit in one module, so any source
   change redoes everything. Split by def: one module per def holding its source bytes, words, tokens, `X`
   literals and its checks, named by a content hash; lake then rebuilds only changed defs. This needs:
   * chunk boundaries = def boundaries (instead of 2000 bytes), so a def's lex / token / `nnlS` checks depend only
     on its own text;
   * `pDef` on the def's own token list instead of `toks.drop c{j}`: a lemma that `pDef F D (a ++ b)` =
     `pDef F D a` with rest `++ b` when `a` is one whole def (the analogue of `step_app`);
   * `chk{j}` depends on `D{j}` (the signatures of all earlier defs) and on `F` (fuel from the total token count):
     make the check monotone in fuel and state it against the signatures it actually uses, or accept that a
     signature change invalidates later defs.
2. Split `LeanNK` / `NKStages` into several modules (by def, or by a fixed number of defs) so that elaborating
   the literals parallelizes and caches; likewise put the `lx{j}` and `chk{j}` checks into 4 or more sibling modules
   (they are independent of each other), now that none needs more than about 1 GB. Expected: NKLean's 305 s
   divided by the core count.
3. Chunk the remaining whole-list checks (`s_nomatch`, `s_dd`, `hSL`/`hSN`: `sideLets`/`sideNils` look ahead one
   token, so they need a boundary condition like `nnlS`).
4. C's own certificate (`Nano/Expr/CLean.lean`) has the same shape and could use the same lemmas.
