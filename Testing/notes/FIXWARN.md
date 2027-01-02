# FIXWARN: build warnings removed (branch `keep_round1_fixwarn`, base `keep_round1_reviews` @ 85425ee1)

Lean 4.35.0-rc3, 4 cores / 15 GB. Input: `Testing/notes/review/warnings-main.md`, `warnings-root.md`.
Proof-only changes; no `sorry`/`admit`/`native_decide`/axiom added; `Spec/` and all generated files untouched
(`spec_check.sh`, `generated.py --check` pass); `Nano/Main/REVIEW.lean` and `Main/Joint*.lean` have no diff.

## Counts (distinct file:line:col, measured on this machine, full builds)

| build | before | after |
|---|--:|--:|
| Main (`cd Main && lake build Joint JointLean`) | 5,034 | 462 |
| root (`lake build`, with `../deps/sail-riscv-lean-435`) | 7,545 | 522 |
| bridge (`cd bridge && lake build`) | 1,765 | 438 |
| union of the three | 8,043 | 546 |

| kind (union) | before | after |
|---|--:|--:|
| deprecated name | 4,662 | 0 |
| unusedSimpArgs | 2,698 | 0 |
| unusedVariables | 623 | 506 (474 in compiler-source files, 32 hypotheses listed below) |
| unusedSectionVars | 52 | 37 |
| unnecessarySimpa | 6 | 1 |
| unused name (`extract_lets`) | 2 | 2 |

Cold Main build (fresh worktree, nothing else running): 704 s before, 707 s after. No change: con-leche and the
proofs themselves dominate; the removed simp arguments do not show in the time. (The review's 16m15s was a different box.)

## What changed

1. Deprecated names: `if_pos/if_neg/if_true/if_false/dif_pos/dif_neg/List.take_succ/List.Sublist.cons₂` →
   `ite_eq_left/ite_eq_right/ite_true/ite_false/dite_eq_left/dite_eq_right/List.take_add_one/List.Sublist.cons_cons`
   in Nano, bridge, Main, Testing/denotes_real. Same statements (`#check`). One continuation line re-indented
   (Nano/Lexer/Lex2Sound.lean). The rename also made 96 "unused simp argument" warnings disappear by itself.
2. Unused simp arguments: 764 (Main closure) + 1,838 (root only; 1,637 in Nano/Run/SafeRun.lean) deleted at the
   linter's positions. No proof broke. Per-module times before/after are within noise.
3. Proof side: 39 unused local binders → `_`; 85 unused hypotheses of 73 lemmas deleted together with the argument
   at each call site; `omit … in` for 22 theorems with unused section variables (callers updated); 5 `simpa` → `simp`.
4. Compiler-source files: not touched (see below).

## Left, and why

* **Compiler-source files, 474 unusedVariables** (NumC 120, Par1 98, Own 77, Lex2 43, Dsg 41, JArm 30, Gen 22,
  GenArm 19, Lib/Math 14, Lay 8, JArmTop 2). A file-level `set_option linter.unusedVariables false` is NOT accepted
  by their extractors: `build_self_S.py`, `build_self_A.py`, `build_jarm.py`, `build_jx86.py` drop only
  `import` / `namespace` / `end C` lines, so the line would go into `self_S.lean` and the nano texts. Only
  `Testing/nano/expr/build_E.py` drops `set_option` (hence Emit.lean and Dec.lean have it). To silence them, add
  `"set_option"` to the dropped prefixes in those four scripts (self_S.lean stays byte-identical; `generated.sha256`
  must be re-recorded because the scripts and the source files are inputs). Owner decision.
* **Unused hypotheses, 32 in 25 lemmas**, kept because a caller uses named arguments, the hypothesis fixes an
  implicit argument, the lemma is in a `mutual` block / feeds a structure field, or it is a binder inside the
  statement:
  o3_eq (hg hn hd ha hb'), tab1 (hr), m_close (hdd), fin_idx (hc), hashRep_snoc (hl), rep_cur (hl), tok_kw (hts),
  si_argName (he), si_mkLoop (he), o7_eq (hv), push_run (hr0), finCap_of (hP), I_inj (hx hx'), local1_run (hp hk),
  cgT_val (hS), bpush_srun (hx0), bset_srun (hx0), slotAddr_lt (hk), arg_buf (hd), let_envI (hfr),
  cases_step (hnC hnM; bridge/Bridge/Close/DefThm.lean, its shape is a structure field used in Close/Kinds.lean),
  prog_ok / prog_both / prog_fail / prog_three (`∀ i (hi : i < n), …` inside the statement).
  Note: `slotAddr_eq`'s remaining hypothesis `8 * (nl - p) ≤ S0` does not mention anything in the conclusion
  (`nl` is free), so it is vacuous; not changed.
* **Unused section variables, 37 theorems**: in `mutual` blocks (lstA_view, svL_sh, soundArgs, convL_sound,
  argsTy_mono2, convL_mono2, evl_ren, evL_sh, args_ann), needed to fix an implicit (noNC_renX), many positional
  callers across files (bridge/Bridge/GenIte.lean, 8), or newly reported after the first round (GenOps bin_add /
  bin_mul / bin_sub, pushAll_envList, encL_len, args_sk); root-only, not attempted: Nano/Run/JArmCore 6, JArmPass 4,
  ArmNat 2, JArmCand 1.
* `simpa` at Nano/Parser/ParRunDef.lean:239 (the hint `simp` fails on one of the `cases` goals) and the two
  "unused name" at Nano/Codegen/GenTop.lean:311 (`extract_lets w m`; `w` is used on the next line, replacing by `_` fails).
* **Not built here, not edited**: Arm/apc (needs the DeepMind model; 11 uses of the deprecated names, static count)
  and Testing/x86 (needs Kraken; 128). The same rename applies there; build before committing it.
* Spec/: 0 warnings.

## Checks (`ROOT=1 Testing/scripts/main_checks.sh`, on a5fa127 = the code of this branch)

generated PASS, joint PASS (8 finals, 3 standard axioms), leanchecker PASS, nocap PASS, bridge PASS, close_e2e PASS,
root PASS (review_axioms: 8 theorems, axioms as pinned), selfhost PASS (fixpoints), fuzz_lean PASS, fuzz_qemu PASS,
fuzz_j PASS, mathlib PASS, leanc PASS; arm SKIP (no DeepMind model), x86 SKIP (no Kraken), nk_lean SKIP (not in tree).
`spec_check.sh`: Spec/ matches FROZEN.sha256.

## Exception: Testing/denotes_real (reverted after merge)
TinyA..TinyT.lean and genl/*.lean keep the deprecated names (if_pos/if_neg/...). They are the source of the pinned
prelude export tinyg.ndjson (EXP_TINYG in check_prelude.sh); renaming lemmas changes the exported terms, so
`REEXPORT=1 check_prelude.sh` failed on the sha pin. Re-pinning would mean re-running the con-leche acceptance; the
warnings are not worth that.
