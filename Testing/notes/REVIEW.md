# REVIEW — adversarial audit of `Joint.nano_close` (round 1)

Reviewed: close-b @ `aa75962` (`Main/Joint.lean`, `JointCloseDM.lean`, `JointCloseSail.lean`,
`bridge/Bridge/Close/{Final,Gen,Prelude,Rename}.lean`, `Spec/{Top,Alloc,Loader}.lean`, `Nano/Expr/{Chk,Entry}.lean`),
`Testing/TRUST.md` + `check_prelude.sh` @ `origin/keep_round1_second-opinion`, ARM back-ends @ `origin/keep_round1_main-dm`.

**Limits of this review.** Reading audit only: no Lean toolchain here, nothing was built, no `#print axioms` was run.
con-leche's sources were NOT readable (attaching the repo was denied), so everything about `Denotes`/`Model`/
`checkDecls` is from this repo's uses and notes. Items marked [me] I read myself; [sub] come from a Sonnet subagent's
reading and were not all re-checked.

**Verdict.** I found no unsoundness. The statement is weaker than the claim "for every source the compiler accepts …
the machine code produced by nano writes output whose meaning is `Denotes` of main" in six ways (R1–R6). All are
statement/trust-story gaps, none needs a new idea to state honestly; R1, R2, R4 look cheap to fix.

---

## A. Real problems (the statement does not say what is claimed)

**R1. The source `src` is not connected to anything.** [me] `_hemit : emitXs src = .ok o` is unused (underscore) in
`nano_close` and `nano_close_loaded`. The theorem is about an arbitrary table `o` with `chkD o` and `ProgCkN`. The
machine code is `compile ⟨decText o⟩` — the code for the *decoder's re-print* of `o`, not for `src`. No theorem relates
`emitXs src = .ok o` to `InSlice o src`, to `chkD o`, or `compile ⟨src⟩` to `compile ⟨decText o⟩` [sub; only tests:
`Testing/nano/expr/chk_test.lean`, `dec_ref.lean`]. Note `emitXs` is lex→tokens→parse, `chkText` is
lex→`DsSpec.ds`→tokens→parse, and the name checks differ (`reserved` vs `namesB`/`fragNames`), so `chkD o` can be false
for an accepted source. *Fix:* either drop `src`/`_hemit` and say "for every table `o` with `chkD o`, the code compiled
from `decText o`", or prove `emitXs src = .ok o → InSlice o src` and state `compile ⟨src⟩` (then `chkD`/`decText`
disappear from the statement — `entry_correct` already takes any `t` with `InSlice e t`).

**R2. The machine clause is nearly empty as stated.** [me] The conclusion keeps only
`∃ finishState, Runs … ∧ readMemory … outputAddress v.length = some v`. `Runs` is reflexive (`Runs.stop`), so for
`v = []` it holds with `finishState = startState`; for any `v` it holds at any intermediate state, or at the start if
the output block already contains `v`. `entry_correct` throws away what `CompileCorrect` gives: PC = `returnAddress`,
status ≠ `oomFlag`, output-length register = `v.length`, frame, kept registers, `configured`. Without the length
register the caller cannot even know `v.length`. *Fix:* carry the full `CompileCorrect` conclusion through
`entry_correct`/`entryD`/`nano_close`.

**R3. `ProgCkN K kf o = true` is an unproved per-program hypothesis.** [me] So the theorem is not "∀ accepted source".
It is false (theorem silent, not unsound) for: any def whose shape `defRecs` does not handle (non-fuel-loop recursion,
fuel not the first param, `sigTy`/`strip` failing), anything outside `progOkB`/`sigFlatB`, and a def named like one of
`Rename.builtins` that `emitXs` does not reserve (`UInt64`, `Nat`, `Eq`, `LT.lt`, …) [sub]. No lemma about `ProgCk`
exists besides `close_frag`/`close_prog`. Evidence of non-vacuity is `#eval` on 14 programs (CloseE2E, K=100000,
kf=1000), no stored output. The docstring says so ("hypothesis until EXPR-1"); TRUST.md and the CLAIM do not.

**R4. `check_prelude.sh` does not check `PreOk`, and is stale.** [me, verified on the branch]
`CheckPrelude.lean` does `IO.println s!"ok (PreOk pre): {PreOk pre}"` — prints, never fails. Only parse failure and
`checkDecls` rejection give non-zero exit. The sha256 of `tinyg.ndjson` and the con-leche commit are printed, not
compared to a pin. The script/TRUST.md are for the old 3-field `PreludeOk tinyg pre envPre` and the old prelude
(8,010,577 bytes, `5a05ac04…`, "2836 constants"); HEAD has 2 fields and `42c7672b…` (verified here). *Fix:* `unless
PreOk pre do throw`, compare both hashes against constants, re-run on HEAD, update TRUST.md.

**R5. Nothing in the statement ties `pre` to the real prelude; `PreOk` pins types and equations, not values.** [sub]
With the `parse` field gone, `hpre` is "some accepted `pre` passing `PreOk`". `hasDefn` pins name/levels/type,
`hasThm` name/statement; `UInt8`/`UInt64` are pinned as `Type` with an empty constructor list. So what `UInt64.add`,
`rd`, `Buf`… *are* in `envPre` is fixed only by (a) the pinned equation statements and (b) the unverifiable-in-Lean
fact that `pre = closePre tinyg` for the real file. This is acceptable ("any such list will do" is true and stronger),
but then the *meaning* of the conclusion for a reader depends on believing tinyg.ndjson is the lean4export of Lean
core + TinyG.lean, which no script checks (the export command is a comment; cited branch `tinyg-v4 @840de28`).
`PreludeOk` itself is never proved in Lean — it is an `#eval` (interpreted) fact; if con-leche's `Cached.*` uses
`implemented_by`/`extern`, interpreted ≠ logical (could not check).

**R6. The δ clause for fuel loops is not the source's value.** [sub, consistent with the docstring] For a loop,
`(genDef …).val` is the `Nat.rec` term, not the emitted `Nat.casesOn` + self-call. "ORIGINAL value" in
Final.lean/LoopGroup.lean headers is wrong for loops. No Lean theorem says the Lean structural-recursion def equals
this `Nat.rec` term (only `NanoTest.lp` with `lp_zero/lp_succ` in TinyG). So "each emitted def's model value is the
Denotes of its emitted value" holds for non-loops only; for loops it is "of nano's `Nat.rec` translation".

## B. Needs clarification

**C1. `Ev` is a premise, not a conclusion.** [me] Everything is "whenever `Ev (progOf o) [.l inp] mainX (.l v)`".
If `Ev` has no derivation the theorem says nothing. `Ev` is nano's untyped big-step relation (ignores levels, types,
instances). The pieces to discharge it exist (`ev_sem`, `eval_emit`, `sem_not_stuck`, `Ev_det`) but no exported
"NoCap → ∃ v, Ev …" [sub]. State it, or say plainly that `v` is defined by `Ev`.

**C2. The model existential: not vacuous, but weaker than it reads.** [me]
* `Model` (con-leche, per DENOTES_SPIKE.md) has `mem`, `eq_equality`, `false_empty` — it does not pin def values.
  The δ clause does pin every program def (`∀ d ∈ renameProg o`; `ProgCk` checks `defIn` for all of `o`), fine.
* `DenotesMain` is `∀ Y, Denotes (encL v) Y → Denotes (tr mainX) Y`: conditional. Not vacuous in fact (`encL` is
  typed, `hty_encL`), but the statement does not say `encL v` denotes. Prefer `∃ Y, Denotes (encL v) Y ∧ …`.
* Nothing says distinct byte lists have distinct denotations in `M`. Since `Denotes` is functional, "main denotes
  ⟦encL v⟧" only identifies `v` if `⟦encL ·⟧` is injective in `M`. True in the constructed model presumably, but not
  stated; a reader gets "∃ some model in which main = v". Add an injectivity conjunct, or state for all models
  satisfying δ (the proof only uses stored equations, which hold in every `Model`).
* `[SetTheory V]` is an instance argument: if no `V` satisfies it everything is vacuous. It belongs in the trust base
  (con-leche's set-theoretic assumption). TRUST.md omits it.
* Is `Denotes` con-leche's own? In `Joint`'s import closure yes as far as I can see: the only local look-alikes are
  `Bridge.Mini.Model`/`D` and `Bridge.Skel.push`, in namespaces `Joint` does not open. Not confirmable without a build.

**C3. Hidden quantitative assumptions.** [me + sub]
* `StartCorrect.inputSmall : input.length ≤ 2^20` — inputs ≤ 1 MiB. `inp.length < 2^64` is redundant.
* `compileGen` returns `none` for source text > 2^20 bytes; RAM window `0x80000000..0xC0000000` (1 GiB) for both ARM
  machines; alignments; disjoint blocks; output/work `Present`.
* `NoCap (decText o) inp`: no buffer reaches `κC = 2^21` words in the reference semantics `Sem`. No theorem derives it
  from sizes; the user must run `Sem` (and `pOf` is `Classical.choose`).
* `memoryNeeded` = `spaceC`, defined through a noncomputable search (`thr := lfind (GoodU …)`); only an existential
  bound. A user cannot compute how much work memory to supply.
* DeepMind: `LoaderMaps` (code executable, data R/W). No witness state for `StartCorrect armDM` in the repo. Sail:
  `configured` pins ~30 system registers at an EL3 state "not shown to be reached from reset" (Arm/sail/NOTES.md);
  `wst_configured` shows it satisfiable; `observe` reads sp as 0.

**C4. Renaming and `m`.** [me] Harmless for the run: `ev_ren` is proved (one direction, which is the one used);
`renN` is injective; `ren mainX = mainX`. `m` staying `m` is safe: `PreOk` forbids any prelude name that is a
`closeName` (roots `m`, `nanoProg`, `k`, `kb`, `ite_*.p_*`), `ProgCk` requires all record names to be `closeName` and
`Nodup`. Two notes: (i) the δ clause and the env speak about `renameProg o`, so a reader must know `nanoProg.f` is the
source's `f`; (ii) for arbitrary `o` (R1) a reference to a non-program name `"nanoProg.f"` is captured by the renamed
`f` — irrelevant when `Ev` of `o` holds, and impossible for `emitXs` output (no dots). `dropNames` is a no-op on the
current tinyg (no `m`/`m_eq` records) [sub]; docs stale.

**C5. Lean-vs-nano semantics (what fuzz would not catch).** [sub] `binV` and the prims are Lean's own `UInt64`/`List`
operations, and TinyG's `rd/len/put/Buf…` are real defs textually equal to `Nano/Main/Prelude.lean`; preludeX records
carry `Eq.refl` proofs con-leche checks. No div/mod/xor, no Nat arithmetic in `Ev`. The untested link is *source text
→ `o`*: nano's own lexer/parser/emitter and `NumSpec.numOkP` (TRUSTED, cites Lean 4.34.1 while the bridge is on
4.35.0-rc3) stand in for Lean's elaborator; nothing proves `o` is what Lean elaborates from the same text. Edge cases
random small-program fuzz likely misses: shift amounts ≥ 64, indices ≥ length and wrapped (`i - 1` at 0), values
≥ 2^63 in unsigned compare, `put` of values > 255, high bits of `*`, lengths near 2^32.

**C6. Build/axiom evidence.** `JointCloseDM`/`JointCloseSail` are not roots on close-b (only on main-dm's lakefile,
on a 4.35 rebuild of the ARM models — a provenance step beyond MODEL_PROVENANCE.md's 4.34.1). No recorded
`#print axioms` output for `joint_close_dm`/`joint_close_sail` or the two `C_correct_native_release_*` (only
"Expected:" comments) [sub]. Sail model: `partial def Reduce__1` (opaque), `decreasing_trivial … | sorry` fallback.
grep finds no `sorry`/`axiom`/`native_decide` in Spec, Nano, Main, bridge Close/Gen, Arm proofs [sub + me].

## C. Cosmetic

* Joint.lean header: "those lines cannot be checked in this rc3 environment" is stale (main-dm builds them).
* JointCloseDM docstring says `ProgCk`; the hypothesis is `ProgCkN`.
* Prelude.lean lists 5 preludeX records, there are 6 (`deceq_bool`); "with `m`/`m_eq` dropped" is a no-op.
* `preName`/`preNameRoots` (PreNames.lean) dead and stale.
* TRUST.md: "model of the prelude" (it is of the prelude env extended by the program); "con-leche binary run once on
  the prelude" (it is the Lean library under `#eval`); no mention of `ProgCkN`, `Ev`, `NoCap`, `SetTheory V`.
* `K`, `kf` are unexplained free parameters in the statement.

---

## D. Draft docstring / README section (states what is proved today)

> **Theorem (`Joint.nano_close`, per machine `joint_close_dm` / `joint_close_sail`).**
> Let `o` be a program table (name, type, value per def) such that
> 1. `chkD o`: nano's reference front end, run on the canonical text `decText o`, yields `o` again;
> 2. `ProgCkN K kf o` for some `K`, `kf`: a computable check that `o` is in the fragment the bridge handles
>    (run per program; not yet proved for all programs);
> and let `pre` be a declaration list that con-leche accepts (`.verified`) and that contains the required
> definitions and equations (`PreludeOk pre envPre`).
> Then there is a con-leche model `M` of `envPre` extended with `o`'s definitions (renamed into `nanoProg.`, the entry
> `m` keeps its name) such that
> * every def's interpretation in `M` is the `Denotes` of its value (for a fuel loop: of its `Nat.rec` form);
> * for every input `inp` (≤ 2^20 bytes) and `v` with `Ev o m inp = v` (nano's big-step semantics), if the
>   reference semantics does not hit the 2^21-word buffer cap (`NoCap`):
>   - on a correctly loaded machine with enough output and work memory, running the code compiled from `decText o`
>     reaches a state whose output block holds `v`;
>   - in `M`, `m` applied to the encoding of `inp` denotes what the encoding of `v` denotes.
>
> **Trusted:** Lean's kernel (checks all proofs; axioms propext, Classical.choice, Quot.sound); the statement's
> definitions (`Spec/`, `Ev`, `tr`, `encL`, `PreOk`, `ProgCkN`); con-leche's `Denotes`/`Model` definitions and a
> `SetTheory V`; the Sail / DeepMind ARM models and that the real CPU and loader match them (`StartCorrect`,
> `LoaderMaps`); that nano's parse of a source text is what Lean means by it.
>
> **The one external check:** `Testing/denotes_real/check_prelude.sh` evaluates, on `closePre` of `tinyg.ndjson`
> (sha256 `42c7672b…`), that con-leche accepts it and `PreOk` holds. This is a run, not a kernel proof.
>
> **Not claimed:** anything about `compile src` for the original text; termination/return of the machine code,
> the output length register, or untouched memory (the back-end theorem has these, the joint statement drops them);
> inputs with no `Ev` value.

---

# Round 2 — `keep_round1_final` @ `7cfe4cf` (reading only; tip build is PENDING per FINAL_STATUS.md)

**Status of round-1 items on the final branch**

| item | now |
|---|---|
| R1 | Half done. `emitXs` now runs `DsSpec.ds`, `isMain`, `namesB`, main-sig; `ChkEmit.emitXs_chk` / `emitXs_slice : emitXs src = .ok o → InSlice o src` exist. But `nano_close` still states `compile ⟨decText o⟩`, `NoCap (decText o)` and takes `hchk : chkD o`. `chkD o` (= `chkText (decText o) o`) does NOT follow from `emitXs_chk` (= `chkText src o`). Use `entry_correct … (emitXs_slice hemit)` with `t := src`; then `hchk`/`decText` go. (ENTRY-SRC, not merged.) |
| R2 | Unchanged: conclusion is still `∃ finishState, Runs … ∧ readMemory … = some v`. |
| R3 | `hemit` is now used (`ProgAll.emitXs_renDom` gives the builtins conjunct). Three hypotheses remain: `ProgCk' K kf (renameProg o) = true`, `FullOk`, `DFOrder`. See N1. |
| R3 correction | **Retracted:** "non-fuel-loop recursion" is not an accepted class. The parser resolves a callee by `findDef cx.defs n` where `defs` holds only EARLIER defs (`pDefs … (defs ++ [di])` after the def), and a self-call is accepted only in tail position of a loop's step arm with the resolved fuel binder (ParSpec.lean header l.10–17, `cx.self := none` for kind-0 defs and for the zero arm). The emitter repeats it (`.cont`: `cx.loop = false → none`; `.loop` only at the top of a def whose first param is fuel). So every accepted def is non-recursive or a top-level fuel loop — exactly `defRecs`' two cases. No counterexample exists by reading; none constructed (no toolchain). "Builtin-named def" is also closed (`reserved` extended). |
| R4, R5 | Not on this branch (no `check_prelude.sh` / `CheckPrelude.lean` / `Testing/TRUST.md` in the tree). |
| R6, C1–C3 | Unchanged. The `nano_close` docstring already says "for a fuel loop its `Nat.rec` translation"; Final.lean/LoopGroup.lean headers still say ORIGINAL. |

**New on the final branch**

* **N1 (needs clarification). The program hypotheses became less checkable.** `ProgCkN` was one Bool a user could
  `#eval`. Now `FullOk` is a `Prop` (finite ∀, decidable in principle, no `Decidable` instance stated) and `DFOrder`
  is `∃ ext : Name → Prop, DF … ∧ …` — not evaluable. As an intermediate step toward discharging them this is fine;
  as a shipped statement it is worse than round 1. Until the ∀-program lemmas land, keep a corollary that takes the
  single Bool `ProgCkN K kf o = true` (it is still what `close_prog` consumes, via `progCkN_of`), so a per-program
  check stays one `#eval`.
* **N2 (cosmetic).** Docstring: "`ProgCk'` … (no stream, no prefix tables)" and "All three are hypotheses"; `hchk` is
  a fourth, and `K kf` are still free. JointCloseDM docstring still says `ProgCk`.
* **N3 (process).** FINAL_STATUS says the tip build is PENDING and lists `#print axioms` as a check to run; I have no
  build either. Nothing in this section is build-confirmed.
* **Checked OK [me]:** `emitXs_chk` mirrors `chkText` step for step (lex, ds, tokens, pDefs, isMain, numOkP, emitAll,
  Nodup from `eraseDups` length, `namesB`, main signature); `progCk_of_allSuf` only re-associates the conjuncts and
  inserts `allSuf`; `close_frag` now derives `defIn`/heads/`m ∈ recNames`/`thmIn` (`orig_rec`, `heads_rec`,
  `m_progHead`, `stored_rec`) instead of assuming them, with `shapeB` as the new Bool. The δ clause still ranges over
  every `d ∈ renameProg o`.
