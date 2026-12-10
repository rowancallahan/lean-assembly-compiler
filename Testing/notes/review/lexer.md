# Review: Nano/Lexer (read-only, 2026-12-10)

Base: `keep_round1_integ2` @ 46e2b4b7. Area: `Nano/Lexer` (15 `.lean` files + `README.md`, 8,632 Lean lines) and
`Testing/notes/FE_SPEED.md`. Nothing was edited except this file.

Method and limits:
* Static only. This container has no `lean` / `lake`, so nothing was built; section 2 lists what `grep` shows, not
  real compiler warnings. Unused variables and hypotheses could not be checked.
* Read in full: all file headers, `Lex2Spec.lean` lines 1-235, `Lexer/README.md`, FE_SPEED.md sections 1, 2, 4, 5, 6.
* Not read line by line: the proof bodies of `Lex2Sound`, `DsSound`, `DsTok`, `LaySound*`; the bodies of
  `Dsg.lean`, `Lay.lean`, `DsSpec.go`, `LaySpec.go`. Rows about them come from `grep` and name counts.
* "Unused" = the name occurs once in all `.lean` files under Nano, Main, bridge, Arm, Testing, Spec (word count).

## 1. Things that are wrong or do not make sense

| # | where | what | fix |
|--:|---|---|---|
| 1 | Nano/Lexer/README.md:1 | Title is `# Proof/Lex`, a folder that no longer exists. | Retitle `Nano/Lexer`. |
| 2 | Nano/Lexer/README.md:15 | "first two stages of `mC x = g41 x (o41 (y16 (t10 (s10 x))))`": `u10` and the layout gate `l10` are missing. Actual: Nano/Main/Sem.lean:24. | Copy the line from Sem.lean:24. |
| 3 | Nano/Lexer/README.md:8 | Says `MainTokWF` proves `Lexes x ts → TokWF ts`. It proves `Lexes x ts → TokLM ts` (MainTokWF.lean:114); `TokWF` only comes after the desugar (`ds_tokWF`, DsTok.lean:341). | Say `TokLM` (token buffer with scope markers). |
| 4 | Nano/Lexer/README.md:19 | "Limit: inputs shorter than 2^32 bytes" is only the theorem hypothesis. The lexer loop has fuel 2^24 (Lex2.lean:332; fuel 0 returns the empty Buf, Lex2.lean:295) and the desugar proof needs < 2^24 words (DsSound.lean:2071). So a text needing more than 2^24 lexer steps is rejected. | State both limits. |
| 5 | Nano/Lexer/README.md:18 | "Check: `lake build Nano.Lexer.MainTokWF`" builds neither the desugar nor the layout proofs. | Name `DsTok` and `LaySound` too. |
| 6 | README.md (root) driver row; Nano/README.md:12 | Both give the driver / Lexer row without `l10`, `Lay.lean`, `LaySpec.lean`. Lay.lean:3 and build_self_S.py:18 have the layout gate. Outside my area, listed because the Lexer row is wrong. | Add Lay / LaySpec and the `if l10 x == 1` gate. |
| 7 | Lex2.lean:1, Lex2.lean:5, Lex2Spec.lean:8, Lex2Spec.lean:91, DsSpec.lean:2, DsSpec.lean:134, Dsg.lean:2 | Point to `Testing/notes/NANO_V2_CHECKPOINT.md` and `Testing/notes/SYNTAX_EXP.md`; both are now in `Testing/notes/archive/`. Three of these are in trusted spec files. | Add `archive/` (comment-only; spec files need the owner). |
| 8 | Lex2Spec.lean:165 | Cites "LEAN_RULES M2"; no file named `LEAN_RULES*` exists in the tree. | Give the real location or drop the citation. |
| 9 | Lex2Spec.lean:92 | `nsName`'s safety argument ("the only root names of this shape in Lean 4.34.1 are Int8 … Float32") names 4.34.1; the toolchain is 4.35.0-rc3. | Re-run the check on 4.35.0-rc3 and update the number (see 4.2). |
| 10 | Lex2.lean:2-3 | The tag list has "Int64 4", and the same sentence says "no … Int64". No table has tag 4 (Lex2Spec.lean:35-54; `okTag` in Parser/ParSpec.lean:30 rejects 4). | Delete "Int64 4". |
| 11 | Lex2Sound.lean:298 | `kwX` doc: "92: skip the line, 93: drop". 92 is `namespace`, which now emits a scope marker (Lex2.lean:5-6); 97 / 98 / 0 are not explained. | Rewrite from the Lex2.lean header. |
| 12 | ParTokWF.lean:1-2, MainTokWF.lean:2, Main/Sem.lean:37 | Team words with no meaning in the code: "parser lead", "box C", "D derives it", "boxes B/C", "F:". | Replace with file or theorem names. |
| 13 | Lexer/README.md:22 "syntax-1"; Lex2Spec.lean:8, DsSpec.lean:1, Dsg.lean:1 "exp-syntax"; Lex2.lean:1 "self-language S" | Project-history labels a new reader cannot resolve. | One sentence each, or drop. |
| 14 | Lex2Sound.lean:1 | The only file in the folder with no header comment; it is the largest (2,796 lines). | Add a header: main theorems `s9_sound` (:2433), `s10_sound` (:2785), and the section order. |
| 15 | FE_SPEED.md:170-176, :208 | Section 5 quotes `hexLit` / `hexN` and proposes `numLit : Option Nat`. The code has no `hexLit` / `hexN`; `numLit` is a `Bool` with `numV` (Lex2Spec.lean:184-192). The "new numeral form" checklist says "one more `else if form w`", but a new base is now a row in `radix` (Lex2Spec.lean:176). | Update section 5 and checklist step 1. |
| 16 | FE_SPEED.md:3-4, :150-155 | "session LEX-SMALL edits those" is session talk. The six suggestions for `Lex2Sound` are not applied: no `ite_eq_cases` in the tree, `s20_sound` still has its 2,000,000 heartbeat override (Lex2Sound.lean:1404). | Mark section 5 as open work with an owner, or apply it. |
| 17 | Lay.lean:5 vs LaySpec.lean:98 | Slot 4: code header says "previous token is a declaration modifier"; the spec says "modifier or `def`". | Align the Lay.lean header. |
| 18 | TRUST_READ.md:1101-1102, :510 | Gives Lex2 233, Dsg 175, Lex2Spec 195 lines; `wc -l` gives 334, 216, 235. May be a different count (code lines only), but the note does not say. Outside my area. | Say what is counted, or regenerate. |

No `TODO`, `FIXME`, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial` or `implemented_by` in the folder.

## 2. Build warnings and hints (static)

| # | where | what | fix |
|--:|---|---|---|
| 1 | Lex2Sound.lean:340, :518 (4,000,000), :1404 (2,000,000) | `maxHeartbeats` overrides on `s3'_eq`, `s16'_eq`, `s20_sound`. | FE_SPEED.md:150-153 has measured fixes (`s20_sound` 15.2 s to 0.7 s in a scratch copy). Apply, then delete the overrides one at a time. |
| 2 | DsSound.lean:425 (1,000,000), :532 (2,000,000), :873 (4,000,000) | Overrides on `t8_sound`, `t7_sound`, `t9_sound`. | Split per branch as was done for `l9_eq` (FE_SPEED.md:52-55 says this was skipped). Try lowering each first; the FE_SPEED speedups may already make some unnecessary (not tested). |
| 3 | LaySound.lean:47 | `set_option hygiene false in` on the `at_facts` macro, which introduces fixed names `hx a hl E Bd`. Intended, but it silently shadows any caller hypothesis with those names. | Keep; say so in the macro's docstring. |
| 4 | LaySound2.lean:102-103 vs :331-332 | `bv1` / `bv0` and `bvb1` / `bvb0` are the same two statements. `bv1`, `bv0` are unused. | Delete `bv1`, `bv0`. |
| 5 | LaySound2.lean:329, :333; LaySound3.lean:122-123; LaySound1.lean:33 | `bv_ite`, `bv_nat`, `bv_f`, `bv_t`, `len_eq` are unused. | Delete. |
| 6 | LaySound.lean:443 | `l10_sound` is unused; see 4.1. | Use it or state why it is kept. |
| 7 | Lex2Sound.lean (60 uses), DsTok.lean (4), DsSound.lean (3) | Old `(config := {decide := true})` syntax. Not a warning on 4.35 as far as I know (estimate). | `simp +decide` when the files are next touched. |
| 8 | Lex2Sound.lean:2791 | One `example` (non-vacuity of `Lexes`). Not noise; no `#eval` / `#print` / `#check` anywhere in the folder. | None. |
| 9 | Lex2Sound.lean (49), DsSound.lean (26), DsTok.lean (22) | `split at h` counts. FE_SPEED.md:27-29 identifies this as the main cost on long `if` chains. | `NanoMain.if_some` (already in MainTokWF) per FE_SPEED.md:216-217. |

Imports: every import in the folder is used by name in the importing file, except that DsSpec.lean:10 imports
`Nano.Main.Prelude`, which Lex2Spec.lean:17 (imported on the next line) already brings in. Harmless; drop when
the owner next edits the spec.

## 3. Organization and extensibility

| # | what | evidence | kind |
|--:|---|---|---|
| 1 | Folder cycle Lexer ↔ Parser. `ParTokWF.lean` lives in Lexer, is in namespace `ParSpec`, imports `Nano.Parser.ParSpec`, and is imported by Parser files. Parser also imports `Lexer.Lex2Spec`. No module cycle, but neither folder can be read alone. | ParTokWF.lean:4-5; Parser/ParRunObl.lean:4; Parser/ParInvInit.lean:4; Parser/ParSpec.lean:23 | safe mechanical: move `ParTokWF` to `Nano/Parser` (4 import lines + the lakefile roots list at lakefile.toml:47) |
| 2 | File name and namespace disagree: `Lex2Spec.lean` and `Lex2Sound.lean` are `LexSpec`; `MainTokWF.lean` is `NanoMain`; `Dsg.lean` is `C` while its proofs are `DsSpec`. The "2" in `Lex2` is history. | Lex2Spec.lean:18; MainTokWF.lean:6; Dsg.lean:16 | needs design (renames touch generated files and `Testing/scripts`) |
| 3 | `DsSound.lean` is 11 back-to-back `namespace DsSpec … end DsSpec` blocks, `DsTok.lean` is 3: former separate files pasted together. | DsSound.lean:5, 343, 411, 519, 634, 758, 848, 1085, 1463, 1655; DsTok.lean:5, 61, 349 | safe mechanical: one namespace per file, or split into `DsSound1..n` with a header each, as `LaySound1..3` |
| 4 | `Lex2Sound.lean`: 2,796 lines, one namespace, no sections. | whole file | safe mechanical split: byte / UInt64 helpers (:1-300), keyword tables (`kwX`, `s3'`, `s16'`: :298-520), trivia scanners, numerals, `s9_sound` / `s10_sound` |
| 5 | Same lemma under two names. `flat2_len'` = `flat2_len`. `lookup_mem` in two namespaces with different statements. `lt_len` / `lt_len'`, `inc_toNat` / `inc1`, and `len_toNat` wrapped as `len_eq`. | ParTokWF.lean:7 vs Parser/ParInvInit.lean:14; Lex2Sound.lean:948 vs MainTokWF.lean:19; Lex2Sound.lean:55, :112 vs LaySound1.lean:35, :42, :33 | safe mechanical: one `Nano/Lexer/U64.lean` (or Nano/Base) for the UInt64 / `len` / `rd` facts; drop the primed copies |
| 6 | Short names collide across the namespaces that are opened together. `LaySpec.t1`, `t2` (theorems) vs `C.t1`, `C.t2` (Dsg code) under `open C`; `step_tok` in `NanoMain` and `LaySpec`; `scopeTok` in `LexSpec` and `LaySpec`; `go` in `DsSpec` and `LaySpec`. | LaySound3.lean:80, :90 vs Dsg.lean:18, :28; MainTokWF.lean / LaySound.lean `step_tok`; Lex2Spec.lean:158 vs LaySpec.lean | safe mechanical for the theorems (`kw_def`, `kw_let`, …); needs owner for the spec names |
| 7 | A new keyword is edited in four places, two of them hand copies: `C.s3`, `LexSpec.kwTable`, `kwX`, and `s3'` (a 25-line retyped copy of `s3`'s body). The layout check has a further per-keyword lemma (`t1`, `t2`, `t32`, … ). | Lex2.lean:31-60; Lex2Spec.lean:35; Lex2Sound.lean:299, :304-331; LaySound3.lean:80-96; FE_SPEED.md:177-178 | needs design: FE_SPEED.md:152 proposes one lemma per keyword row and a fold over `kwX` |
| 8 | The trusted lexer spec has two branches for decimal numerals. `step` first tests `w.all isD ∧ numN w < 2^64` (value `numVal w`), then `numLit w` (value `numV w`). By my reading a plain decimal also passes `numLit` (`radix w = (10, w)`) with the same value, so the first branch, `numVal` and `numN` could go. Not proved here. | Lex2Spec.lean:163-167, :176-192, :217-218 | needs design + owner (trusted file); prove `numLit`/`numV` agree on all-digit words first |
| 9 | `dropKw = [[112, …, 101]]` and `PRIV` are the same byte list, defined twice in the trusted spec. | Lex2Spec.lean:64, :144 | needs owner: `dropKw := [PRIV]` |
| 10 | `attrOnce` counts the byte `b` to detect a second `reducible`. Correct only while no other accepted attribute name contains `b`; the C side (`s40`) does the same. Adding an attribute name can break it without any proof failing in an obvious place. | Lex2Spec.lean:136-139; Lex2.lean:289-290 | needs design: count the name, or add a `decide` lemma "each `attrNames` entry has `b` iff it is `reducible`" |
| 11 | Comments on the code. `Lay.lean` has a line per function. `Lex2.lean` has them only for the numeral helpers (:135-170) and `s40`; `Dsg.lean` has none; both depend on one dense header paragraph. Function numbers are not in file order (`s6, s28, s33, …, s7`; `t8, t7, t9, t14, t13`). | Lex2.lean:1-9; Dsg.lean:1-14; def order from `grep '^def'` | safe mechanical for comments (regenerate `self_S.lean`; comments are trivia to the lexer); renumbering needs design |
| 12 | Three stage results with three shapes: lexer `s10_sound` (soundness, `≠ []`), desugar `t10_sound` (soundness, `≠ []`), layout `l10_eq` (equality with the spec). README gives the reason only for the lexer. | Lex2Sound.lean:2785; DsSound.lean:2071; LaySound.lean:435; Lexer/README.md:16-18 | doc only: one table "stage / theorem / direction / size limit" in the README |

## 4. Soundness and trust risks

| # | risk | evidence | note |
|--:|---|---|---|
| 1 | `l10_eq` (and `l10_sound`) is not used by any theorem outside `Nano/Lexer`. The 1,644 lines of `LaySound*` prove that C's check equals `layOk`, but no headline, test or gate consumes that. `mC_ne` only extracts `C.l10 x = 1`; the headline gets `layOk` from `emitXs` itself. | `grep l10_eq` over all `.lean`, `.sh`, `.py`, `.txt`, `.toml`: hits only in Nano/Lexer and the lakefile roots list. Main/Sem.lean:27-32; Expr/ExprSpec.lean:424; Expr/ChkEmit.lean:66-68 | Not a soundness hole (C only rejects more). But Testing/TRUST.md:112 says "`C.l10 = LaySpec.layOk`, proved", which reads as part of a chain. Either connect it (e.g. "`mC x ≠ []` implies `layOk x`" next to `mC_ne`) or state that it is a stand-alone agreement result. |
| 2 | The scope-name rule rests on a check of Lean's root names done on 4.34.1, not on the pinned toolchain. If 4.35 added a root name of the shape capital + small letters + digits other than `Int…` / `Float…`, a nano `namespace` could meet it. | Lex2Spec.lean:91-94; `lean-toolchain` is 4.35.0-rc3 (README.md) | I did not re-run the check (no Lean here). Cheap to re-run; this is in a trusted spec comment. |
| 3 | Statement-level specs in this folder: `Lex2Spec.lean` (235 lines), `DsSpec.lean` (184), `LaySpec.lean` (228). All three define what a source text means (`pOf`, `emitXs`). They are not under `Spec/` and not covered by `Spec/FROZEN.sha256` as far as the README says. | README.md folder table (`Spec/` frozen); TRUST_READ.md:203, :255, :510 | Not checked whether another gate pins them. If none does, a hash list for these three files would close the gap. |
| 4 | Soundness only, both lexer and desugar: an input `s10` or `t10` rejects is outside every theorem, including rejection by fuel (2^24 steps). No theorem says the lexer accepts what the spec accepts. | Lex2Sound.lean:2785; DsSound.lean:2071; Lex2.lean:295, :332; Lexer/README.md:18 | Known and stated in the README, except the fuel limit (1.4). |
| 5 | Axioms: FE_SPEED.md:136-140 reports only `propext`, `Classical.choice`, `Quot.sound` for the layout and token theorems, with `l16_eq` gaining `Classical.choice` from `grind`. | FE_SPEED.md:136-140 | Not re-checked (no Lean here). |

## Not covered

* No build, so no real warning list and no unused-hypothesis check.
* Proof bodies were not read; `Dsg.lean`, `Lay.lean`, `DsSpec.go` and `LaySpec.go` were not compared line by line
  with their header comments (only the state-slot layout of `Lay.lean` against `LaySpec.St` and `Enc`: consistent
  except row 1.17).
* FE_SPEED.md section 3 (before / after timings) was not read.
