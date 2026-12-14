# FE_SPEED: lexer-side proofs, faster to build and one case per rule (2026-12-10)

Branch `keep_round1_lexspeed`, from `keep_round1_final-green` @ afd07e0a. Area: `Nano/Lexer` except `Lex2Spec`, `Lex2`,
`Lex2Sound` (not edited on this branch; suggestions for them are in §5). No statement, no C source
(`Lex2`, `Lay`, `Dsg`), no Spec/ file, no generated file and no lakefile changed; only proofs, new helper lemmas and
this note. `Testing/scripts/generated.py --check` passes unchanged.

## 1. Profile at afd07e0a

Method: per-module time from a cold `lake build` of the lexer closure (4 cores, `--threads=2` per module as in the
lakefile); per declaration from `lake env lean -Dtrace.profiler=true -Dtrace.profiler.threshold=100 FILE`
(`[Elab.async] … elaborating proof of X`); categories from `-Dprofiler=true`.

| module | cold build (s) | where the time was |
|---|--:|---|
| Lex2Sound | 33 | `simp` 30.8 CPU-s: `s20_sound` 15.2, `s3'_eq` 12.8, `s18_sound` 8.6, `s9_sound` 4.4, `s4'_eq` 3.4 |
| DsSound | 19 | `t12_01` 9.8, `go_len` 3.0–3.5, `t12_sound` 2.4, `t9_sound` 2.2, `t16_sound` 1.2 |
| LaySound2 | 6.7 | `l6_eq` 4.6, `l13_eq` 1.4 |
| MainTokWF | 4.5 | `step_tok` 3.7 |
| LaySound | 3.7 | `l9_eq` 3.7 (one 280-line proof) |
| DsTok | 2.8 | `go_tok` 3.2 |
| LaySound3 | 2.7 | `l18_eq` 1.2, `l19_eq` 1.0 |
| LaySound1 | 1.0 | — |
| Lex2, Lay, Dsg, LaySpec, Lex2Spec, DsSpec, ParTokWF | ≤ 1.2 each | — |

Three causes cover almost all of it:
1. **`split at h` on a long `if` chain.** `split` simplifies the whole hypothesis at every level, so a chain of k
   tests costs k passes over a term that shrinks only by half (`go_len`: 1.4 + 0.75 + 0.35 + … s; `step_tok`: 1.6 s
   for the first split; `s20_sound`: 7.6 + 3.8 + 2.1 + 1.2 s).
2. **A failing `exact .inl rfl` on a long `if` chain** (`t12_01`: `repeat' split; all_goals first | exact .inl rfl | …`):
   each failed `rfl` runs the unifier into the chain (1.2 s per attempt).
3. **`repeat' split` on slot tables** (`if n = 9 + 4 * k then … else if n = 10 + 4 * k …` on both sides of an
   equation): 2^k goals, each closed by `rfl`/`omega` (`l6_eq`: 1.3 s, four times).

## 2. What changed

| file | change | effect on the declaration |
|---|---|---|
| DsSound | `ite01` (a 0/1 flag stays one through an `if`); `t12_01`, `t21_01`: `refine ite01 ?_ ?_` is tried before `rfl` | `t12_01` 9.8 → 0.1 s, `t21_01` 0.5 → < 0.1 s |
| DsSound | `go_len`: `by_cases` on the named test + `rw [if_pos …] at h` instead of `split at h`, one block per branch of `DsSpec.go` | 3.0 → 0.75 s |
| MainTokWF | `if_some` (the two cases of an `if` that returns `some`, no `simp`), `guard_nil`, `num_tok`; `step_tok`: one bullet per branch of `LexSpec.step` | `step_tok` 3.7 → 0.2 s |
| DsTok | `go_tok`: `rcases NanoMain.if_some h` instead of `split at h` | 3.2 → 0.5 s |
| LaySound2 | `l6_eq`, the frame goals of `l13_eq`/`l16_eq`: `grind` on the slot tables instead of `repeat' split` | `l6_eq` 4.6 → 1.9 s, `l13_eq` 1.4 → 1.0 s |
| LaySound3 | `if_and`; `l18_eq`: the conjunction is nested (`simp only [if_and]`) instead of 32 + 16 `by_cases` goals | 1.2 → 0.5 s |
| LaySound | `l9_eq` is the induction plus a table "byte → case lemma"; the 17 cases are named lemmas (`step_nl`, `step_sp`, `step_op`, `step_op1`, `step_line`, `step_doc`, `step_mdoc`, `step_blk`, `step_bar`, `step_attr`, `step_lp`, `step_rp`, `step_tok`, `step_semi`, `step_word`, `step_other`; `blk_C`) over `Next n x` (the induction hypothesis) and `At x i h s` (where the scan is; `at_facts` names its facts) | `l9_eq` 3.7 → 1.0 s, the cases 0.1–0.25 s each, elaborated in parallel; the module costs +0.4 CPU-s (see §3) |

Kept: every existing theorem name and statement (`l9_eq`, `l10_eq`, `l10_sound`, `step_tok`, `lexes_tokWF`,
`go_len`, `go_tok`, `t12_01`, …). New names only: `DsSpec.ite01`; `NanoMain.if_some`, `guard_nil`, `num_tok`;
`LaySpec.if_and`, `Next`, `At` (+ `At.i1 … At.Bm`, `At.col`), `blk_C`, `step_*`. `grind` is already used in
Nano/Parser; `#print axioms` of the touched theorems is unchanged (§4).

Not done, and why: the rest of DsSound (`t9_sound`, `t12_sound`, `t16_sound`, about 6 s together) has no step above
0.2 s; it is thousands of small `simp only`/`rw`/`omega` steps along one long case analysis. It would only get faster
by splitting each proof per branch into lemmas (as done for `l9_eq`), which costs statement text for every branch
and was not worth it for ~2 s of wall.

## 3. Before / after

Per module, built alone (`lake env lean`, wall seconds, 2 threads; mean of 2):

| module | before | after | Δ s | Δ % |
|---|--:|--:|--:|--:|
| DsSound | 13.6 | 9.5 | −4.2 | −31 % |
| MainTokWF | 3.3 | 0.6 | −2.7 | −82 % |
| DsTok | 2.4 | 1.2 | −1.3 | −52 % |
| LaySound2 | 5.3 | 4.1 | −1.1 | −22 % |
| LaySound3 | 2.2 | 2.0 | −0.2 | −10 % |
| LaySound1 | 1.8 | 1.8 | 0.0 | (not edited) |
| LaySound | 3.2 | 3.3 | +0.1 | +4 % |
| ParTokWF | 0.5 | 0.5 | 0.0 | (not edited) |
| **sum** | **32.3** | **22.9** | **−9.3** | **−29 %** |

LaySound is the one module that did not get faster: the split of `l9_eq` costs about +0.4 CPU-s (each case lemma
restates its branch and re-derives the shared facts), which 2 threads turn into +0.1 s of wall; with 4 threads it is
3.2 s. It was split for the "one case per rule" form, not for time.

The same modules inside the cold root build (lake's per-module times, 4 jobs in parallel, so each is slower than alone):

| module | A1 | A2 | B1 | B2 |
|---|--:|--:|--:|--:|
| DsSound | 27.0 | 30.0 | 20.0 | 19.0 |
| LaySound2 | 12.0 | 10.0 | 6.9 | 7.7 |
| LaySound | 6.3 | 5.8 | 5.9 | 4.6 |
| LaySound3 | 4.7 | 4.3 | 2.6 | 2.7 |
| MainTokWF | 4.5 | 3.9 | 1.0 | 0.8 |
| DsTok | 4.0 | 3.9 | 1.5 | 1.6 |
| LaySound1 | 2.8 | 3.2 | 3.1 | 3.0 |
| the 12 modules of this branch's area | 64.8 | 66.2 | 46.2 | 44.2 |
| Lex2Sound (not edited) | 48.0 | 51.0 | 48.0 | 50.0 |

Mean 65.5 → 45.2 s (−20.3 s, −31 %) for the area; with Lex2*, the lexer folder 117.6 → 96.9 s.

Cold root `lake build` (4 cores, 15 GB, `../deps` prebuilt, `.lake/build` removed before each run, runs interleaved,
after one warm-up build):

| run | A = afd07e0a | B = this branch |
|---|--:|--:|
| 1 | 1227 s | 1145 s |
| 2 | 1139 s | 1093 s |
| mean | **1183 s** | **1119 s** |
| sum of module times (1, 2) | 4249, 4150 s | 4151, 3962 s |

Order of the runs: warm-up (B, 1561 s with the Sail package, not counted), A1, B1, A2, B2. The means differ by 64 s
(−5.4 %), but the two A runs differ by 88 s from each other, and the branch removes only about 20 s of module time
(about 5–10 s of wall on 4 cores). So: **no measurable change of the cold build outside the noise; not slower.**

The lexer proofs are about 2 % of the build's CPU time and LaySound*/DsTok are leaves, so the whole-build wall time
moves by less than the run-to-run noise; the gain is in the lexer closure itself and in rebuilds after a lexer edit.

## 4. Checks

`ROOT=1 X86=1 Testing/scripts/main_checks.sh` on the branch head (this container: 4 cores, 15 GB, Lean 4.35.0-rc3,
`../deps/sail-riscv-lean-435` @ dc3e7a5e, `../deps/kraken` @ 120924f9): **exit 0**.

| check | result | time | last line |
|---|---|--:|---|
| generated | PASS | 0s | generated files: 221 inputs/outputs as recorded |
| joint | PASS | 790s | Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound] |
| leanchecker | PASS | 833s | leanchecker --fresh Joint, JointLean: exit 0 |
| nocap | PASS | 2s | ExprSpec.noCap_iff builds; axioms [propext, Classical.choice, Quot.sound] |
| bridge | PASS | 308s | bridge/: lake build BridgeReal: exit 0 |
| close_e2e | PASS | 27s | CloseE2E: 16/16 fragments all true; PreOk true (prelude, closePre) |
| arm | SKIP |  | JointCloseDM + ApcSrc/BlocksSrc + leanchecker --fresh JointCloseDM: S5 (Main/lakefile-arm.toml); set ARM=1 to run here |
| x86 | PASS | 773s | image_check: jx86_x86.bin: 27939 instructions, 0 mismatches |
| root | PASS | 264s | OK: 8 theorems, axioms as pinned |
| selfhost | PASS | 101s | SELFHOST GATE PASSED |
| fuzz_lean | PASS | 152s | widen_probe: 25 probes, 0 FAIL, 3 narrow |
| fuzz_qemu | PASS | 45s | qfuzz seed 20261203 n 150 nin 3: OK=200 REJ=79 RESOURCE=13 |
| fuzz_j | PASS | 26s | PASS remu: 344 pairs (RISC-V = translated A64 = model) |
| mathlib | PASS | 113s | math_diff seed 20261203: 728 cases (681 checked against Lean's own definitions), 4 examples; RISC-V = ARM = Sem = Lean #eval = Python model: OK |
| leanc | PASS | 264s | LeanC regenerates identically; CLean (C_lean_all) builds |
| nk_lean | SKIP |  | nk_lean: DEPFREE's checker, not in this tree |

Also:
* root `lake build` on the branch: exit 0 (three cold runs).
* `#print axioms` of `LaySpec.l10_eq`, `l10_sound`, `l9_eq`, `l6_eq`, `l13_eq`, `l18_eq`, `NanoMain.step_tok`,
  `lexes_tokWF`, `DsSpec.go_len`, `go_tok`, `t12_01`, `t21_01`: the same lists as at afd07e0a (a subset of `propext`,
  `Classical.choice`, `Quot.sound`). One list grew inside the standard three: `LaySpec.l16_eq` was
  `[propext, Quot.sound]` and now also has `Classical.choice` (from `grind`); `l10_eq`, which uses it, already had all three.
* No `sorry`, `admit`, `native_decide`, `axiom` in Nano/Lexer; Spec/ has no diff; `generated.py --check` passes.
* Line delta (`git diff --shortstat afd07e0 -- Nano`): 7 files, +528 −336 (net +192: LaySound +142 for the 17 case
  lemmas' statements, DsSound +28, MainTokWF +24, LaySound2 −6, LaySound3 +1, README +3).

## 5. Lex2Spec / Lex2 / Lex2Sound: suggestions (not edited here)

**Status (2026-12-10): open work, no owner.** None of the six suggestions in the table is applied: the tree has no
`ite_eq_cases`, and `s20_sound` still has its `maxHeartbeats 2000000` override (Nano/Lexer/Lex2Sound.lean). The
paragraph "Extensibility of the spec" below is superseded where it describes the numeral branch: see the note there.

Measured in a scratch copy of Lex2Sound.lean (not committed):

| # | where | now | suggestion | measured |
|---|---|--:|---|---|
| 1 | `s20_sound`, 4 × `split at h <;> try (cases h)` | 15.2 s | the `if_some`-style lemma for `(if p then a else b) = c` (`rcases ite_eq_cases h with ⟨c1, h⟩ \| ⟨c1, h⟩ <;> try (cases h)`, 4 lines, text below) | **15.2 → 0.7 s**; module 29.5 → 23.8 s wall, 54.9 → 41.3 CPU-s |
| 2 | `s18_sound`, `split at e7 <;> simp_all` with `e0 … e6`, `g` in context | 8.6 s | `clear e0 e1 e2 e3 e4 e5 e6 g` first; better: `simp only` with the two lemmas it needs | 8.6 → 5.2 s with the `clear` alone |
| 3 | `s3'_eq`: per word length, `simp [kwX, kwTable, tu2, List.lookup]` then `(repeat' split) <;> simp_all` | 12.8 s | not solved by `grind` (tried: 3 lengths stay open). Structural fix: one lemma per keyword TEST (`if d == n then if c == k₀ then … then tag else r`, i.e. "this row of `s3` is `if w = key then tag else r`"), then `s3'_eq` is a fold over `kwX`; a new keyword is then one row and no new case | not measured |
| 4 | `s4'_eq`: 24 × `subst; simp [s4', opTable, List.find?, List.isPrefixOf, tu2, isD_iff, s0_eq, bcomm]` | 3.4 s | `simp only` with that set once into a local `have`, or `decide`-table over the 24 first bytes (Nano/Base/Enum `enum_cases`) | not measured |
| 5 | `s9_sound`: 2.2 s of "process pre-definitions" (structural recursion over a ~300-line body) | 4.4 s | same shape as `l9_eq` here: step lemmas over a `Next`-style induction hypothesis, the recursion keeps only the table | not measured |
| 6 | `kind_spec` 1.5 s, `s16'_eq` 1.7 s, `s15_sound` 1.6 s | | many `split at h`; as #1 | not measured |

```lean
theorem ite_eq_cases {α : Type} {p : Prop} [Decidable p] {a b c : α} (h : (if p then a else b) = c) :
    (p ∧ (a = c)) ∨ ((¬ p) ∧ (b = c)) := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact .inl ⟨hp, h⟩
  · rw [if_neg hp] at h; exact .inr ⟨hp, h⟩
-- s20_sound, replacing the four `split at h <;> try (cases h)` / `rename_i cK` lines:
  rcases ite_eq_cases h with ⟨c1, h⟩ | ⟨c1, h⟩ <;> try (cases h)
  rcases ite_eq_cases h with ⟨c2, h⟩ | ⟨c2, h⟩ <;> try (cases h)
  rcases ite_eq_cases h with ⟨c3, h⟩ | ⟨c3, h⟩ <;> try (cases h)
  rcases ite_eq_cases h with ⟨c4, h⟩ | ⟨c4, h⟩ <;> try (cases h)
```

Extensibility of the spec. The first bullet is superseded: the spec has no `hexLit` / `hexN`. Current
(Nano/Lexer/Lex2Spec.lean): `step` first takes a plain decimal (`w.all isD ∧ numN w < 2 ^ 64`, value `numVal w`), else
`numLit w : Bool` with value `numV w`; the base comes from `radix` (`0x`, `0b`, `0o`, else decimal), digits and `_`
separators from `sepOk` / `sepN`. A new base is one row of `radix`.
* `LexSpec.step`'s numeral branch is `if w.all isD ∧ numN w < 2 ^ 64 then some (5 :: le8 (numVal w), rest) else if
  hexLit w then some (5 :: le8 (hexN (w.drop 2)), rest) else none`. With `def numLit (w : List UInt8) : Option Nat`
  (first form that matches: `[(decOk, numVal), (hexLit, hexN ∘ drop 2), …]`) the branch is
  `(numLit w).map fun n => (5 :: le8 n, rest)`: a new form is one row, and every consumer (`MainTokWF.step_tok`,
  `Lex2Sound`'s numeral case, `ParSpec`) sees only "`5` and the 8 bytes of some `n`". On this branch `step_tok`
  already treats every form by the one line `cases h; exact num_tok _ ht`.
* `Lex2Sound.kwX` repeats `kwTable` plus the trivia words, and `s3'` is a hand copy of `s3`'s body: a new keyword
  is edited in four places (`Lex2.s3`, `Lex2Spec.kwTable`, `kwX`, `s3'`). Suggestion 3 removes the copy.
* `MainTokWF.op_tags` / `kw_tags` and `Lex2Sound.and255'` are `decide` over the tables: new rows need no proof edit.

## 6. Checklists

### A new layout rule or token class in the layout check
1. Spec: its branch in `LaySpec.go` (Nano/Lexer/LaySpec.lean; owner review: this file is trusted), using the state
   steps `tok` / `opTok` / `hdrTok` / `scopeTok` / `bar` or a new one.
2. Code: the same branch, at the same place in the `if` chain, in `C.l9` (Nano/Lexer/Lay.lean); regenerate the
   generated files (`Testing/scripts/generated.py --list`: Lay.lean is an input of `self-s`).
3. If it uses a new state step `f`: `Enc (lNN h …) (f s …)` next to `l13_eq … l16_eq` (LaySound2; the scalar slots
   close by `slots` or `grind`), `len_lNN`, and `Bnd_f` (LaySound3).
4. One case lemma in LaySound.lean: `theorem step_X (K : Next n x) (A : At x i h s) (the byte tests as hypotheses) :
   l9 n x … = bv (go n x … )`, the two sides copied from the branch; proof `at_facts` then
   `exact K _ _ _ _ (position) (by omega) (Enc …) (Bnd …) (length)`. `step_tok` (a one-byte token), `step_op`
   (an operator of m bytes) and `step_op1` cover most new bytes without a new lemma.
5. One entry in `l9_eq`'s table: `by_cases cNN : (byte x i.toNat == NN) = true`, `· rw [if_pos cNN, if_pos cNN];
   exact step_X K A`, `rw [if_neg cNN, if_neg cNN]`.
A new keyword of the layout check (as `if`, `then`, `else`, `with`): `LaySpec.word`, `C.l20`, one `tNN` lemma
(LaySound3, `kw_tag … (by decide) (by decide) (by decide)`, added to `l19_eq`'s `simp only` set), and its outcome in
`l19_eq` (one of the six `O_*` outcomes there, or a new one).

### A new operator or keyword token
1. `LexSpec.opTable` / `kwTable` (Lex2Spec; longest operator first), tag below 256 and not 5 or 14.
2. `C.s4` / `C.s3` (Lex2.lean) and the Lex2Sound copies (`kwX`, `s3'`; §5).
3. `ParSpec.okTag` accepts the tag; then `MainTokWF.op_tags` / `kw_tags` (`decide`) and `step_tok` need no edit.
4. If the token matters to the desugaring: `DsSpec.go` and `C.t9`; `go_len` (DsSound) and `go_tok` (DsTok) have one
   block per branch of `go`, in its order.

### A new numeral form
1. A new base prefix: one row of `LexSpec.radix` (Nano/Lexer/Lex2Spec.lean); `numLit` / `numV` read it. A form that
   is not "prefix + digits of a base": one more `else if form w then some (5 :: le8 (value w), rest)` in `LexSpec.step`.
2. The numeral case of C's lexer (Lex2.lean: `s4`'s digit test with `s2`, then the value in the scan) and its Lex2Sound case.
3. `MainTokWF.step_tok`, bullet "numeral": one more `rcases if_some h with ⟨-, h⟩ | ⟨-, h⟩` /
   `· cases h; exact num_tok _ ht`.
Nothing in ParTokWF, DsSound, DsTok, LaySound* changes: they see a numeral only as `5 :: bs` with 8 byte words.

### Proof style that keeps these files fast
* Case analysis of `h : (if … then … else …) = some _`: `rcases if_some h with ⟨c, h⟩ | ⟨c, h⟩`, or `by_cases` +
  `rw [if_pos c] at h`. `split at h` only for a `match`, and only once `h` is small.
* A 0/1-valued function: `refine ite01 ?_ ?_` before any `rfl`.
* Tables of slots (`if n = a then … else if n = b then …` on both sides): `grind`.
* A long scan: an induction that only dispatches, one lemma per branch over the induction hypothesis as a `def`
  (`Next`), so Lean elaborates the branches in parallel and an edit re-checks one lemma.
