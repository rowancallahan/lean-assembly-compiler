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

---

# §Halting — what the Spec says about final states, and a proposed addition

Read on `keep_round1_final` @ `7cfe4cf` (Spec/ is identical on main-dm) and the back-end theorems on
`keep_round1_main-dm`. Reading only. The ARM/RISC-V model sources outside the repo were not read, so the per-machine
effort figures below are estimates from the proof interfaces, not measurements. **Nothing in Spec/ was edited.**

## 1. What exists today

**No notion of halting anywhere in Spec/.** grep for halt/stop/final/terminate/stuck finds nothing. The only run
relation is `Runs` (Spec/Top.lean:22): zero or more successful `step`s — reflexive, no step count, no "last state".
`Machine.step : State → Option State`; `none` means "the model did not step", which mixes fault and stop:
* `riscv`: `none` unless `try_step` retires an instruction (`Retire_Success`); a trap, `ecall`, illegal instruction or
  model error all give `none`. `Cfg` pins `htif_tohost_base = none`, so there is no HTIF exit.
* `armDM`: `none` when `status ≠ .Running` or fetch fails; `armDMProgram = Program.ofSvc noSyscalls`.
* `armSail`: `none` when the Sail step returns `.error`; `ArmSailPins.emu` pins `__emulator_termination_opcode = none`,
  so the model's own "stop the emulator" opcode is switched off.

**The convention is a callee, not a program.** The code is entered with `ra`/`x30 = call.returnAddress` and the
statements say it gets back there. What the caller's code at `returnAddress` does is outside the statement; the
machine keeps stepping (or not) from there. `StartCorrect.returnOutsideCode` says the return address is not inside
the code block, so "PC = returnAddress" does mean control left the compiled code.

**What the back-end theorems guarantee about the final state** (all three machines have both; RISC-V
`C_correctLO`/`C_runsO`, DeepMind `C_correct/_runs_native_release_armDM`, Sail `…_armSail`):

| clause | `CompileCorrect` (enough memory) | `CompileRuns` (any work size) |
|---|---|---|
| `Runs start finish` | yes | yes |
| `PC finish = call.returnAddress` | yes | yes |
| status register | `≠ oomFlag` | `= oomFlag ↔ OutOfMemory` |
| output block = `encodeOutput (f a)` | yes | no |
| output-length register | yes | no |
| memory unchanged outside output prefix + work block | yes | yes |
| `KeptRegisters` (callee-saved) | yes | yes |
| `configured finish` | yes | yes |

Both need `Computes program f …`, i.e. the reference semantics returns `some`. For an input where `Sem` stops at the
capacity (`.error .cap`, so `srcRun = none`) NEITHER statement applies: nothing is said about whether the code returns.

**Not guaranteed anywhere:** that `finish` is the FIRST state with PC = returnAddress; that the PC stays inside the
code block until then; a step count or bound; anything about caller-saved registers; that the machine stops.
The proofs cannot give the "stays inside" part as they stand: every target law in `Proven.Mach.Machine`
(Nano/Base/Compiler/Iface.lean: `law_mov` … `law_ret`) is `runsTo s P` — existential over the intermediate states,
with no information about them.

**What `entry_correct` / `nano_close` discard** (Nano/Expr/Entry.lean: `obtain ⟨fs, hrun, -, -, hmem, -⟩`): of the
eight `CompileCorrect` conjuncts it keeps two (`Runs`, output bytes) and drops six: PC = returnAddress,
status ≠ oomFlag, output-length register, the memory frame, `KeptRegisters`, `configured finish`. `CompileRuns` is not
used at all, so the joint theorem says nothing for runs with too little work memory.

## 2. Proposed addition (for owner approval; three steps, cheapest first)

**Step 0 — no Spec change: stop discarding.** State the joint conclusion with a named bundle instead of the bare
existential (this can live outside Spec/, next to `EntryCorrect`):

```lean
/-- the callee is back at the caller with result `out` -/
structure Returned (machine : Machine) (start finish : machine.State) (call : Call) (out : List UInt8) : Prop where
  pc        : (machine.observe finish).programCounter = call.returnAddress
  noOom     : (machine.observe finish).register machine.mapping.status ≠ oomFlag
  output    : readMemory (machine.observe finish) call.outputAddress out.length = some out
  length    : (machine.observe finish).register machine.mapping.outputLength = out.length.toUInt64
  frame     : ∀ a, Outside a (call.outputAddress, out.length) → Outside a (call.workAddress, call.workLength) →
                (machine.observe finish).memory a = (machine.observe start).memory a
  kept      : KeptRegisters machine start finish
  configured : machine.configured finish
```
Conclusion: `∃ finish, Runs machine start finish ∧ Returned machine start finish call v`. Proof work: none per
machine — it is `CompileCorrect`'s conclusion verbatim; change the `obtain` in `entry_correct(_loaded)` and the
statements of `EntryCorrect`, `entryD`, `nano_close*`. This alone answers R2.

**Step 1 — Spec addition: "returns, and that is the first time control leaves the code".**

```lean
/-- exactly `n` steps -/
def RunsN (machine : Machine) : Nat → machine.State → machine.State → Prop
  | 0, s, t => t = s
  | n + 1, s, t => ∃ m, machine.step s = some m ∧ RunsN machine n m t

/-- the PC is inside the code block -/
def InCode (pc codeStart : UInt64) (codeLength : Nat) : Prop := ¬ Outside pc (codeStart, codeLength)

/-- `finish` is the state at which the callee returns: reached in `n` steps, at the return address, and every
earlier state of the run is still inside the code -/
def ReturnsAt (machine : Machine) (start finish : machine.State) (call : Call) (codeLength : Nat) : Prop :=
  ∃ n, RunsN machine n start finish ∧
    (machine.observe finish).programCounter = call.returnAddress ∧
    ∀ k < n, ∀ mid, RunsN machine k start mid →
      InCode (machine.observe mid).programCounter (machine.observe start).programCounter codeLength
```
and `CompileCorrect'` / `CompileRuns'` = today's statements with `Runs … ∧ PC = returnAddress` replaced by
`ReturnsAt … compiled.code.length`. Because `step` is a function and `returnOutsideCode` holds, `ReturnsAt` determines
`finish` uniquely (worth a 10-line lemma `returnsAt_unique`), which is what makes "THE final state" meaningful.
`ReturnsAt → Runs ∧ PC = ra`, so nothing weakens.

Proof work: the target interface must change. Each of the ~9 laws becomes "`runsTo` and every intermediate PC lies in
the op's own words `[pc, pc + len)`"; the generic compiler proof (`C_correct_on` / `C_runs_on`, written once over
`JTarget`) must thread "the op's words are inside the code block" — it already has `At s pc (enc o)` with the words
in the code, so this is bookkeeping, but it touches every composition lemma (`runsTo` transitivity → a counted,
PC-tracking version). Per machine, each law must be re-proved with the extra conjunct:
* DeepMind ARM: the model is a small-step function and ops are 1–few instructions; smallest of the three.
* RISC-V (Sail): laws go through `Retires`/`Steps n`, which already count; intermediate PCs are `pc + 4k`. Medium.
* Sail ARM: same shape as RISC-V but each step lemma is the expensive one. Largest.
I cannot give day counts without building; my guess is the generic layer is the larger share and the per-machine
part is mechanical once one law is done. A cheaper variant drops the "inside the code" clause and keeps only
`∃ n, RunsN n …` — that needs no law change (count the existing steps) but then `finish` is not pinned as the first
return.

**Step 2 — optional: the machine actually stops.**

```lean
def Halted (machine : Machine) (s : machine.State) : Prop := machine.step s = none
```
"Compiled code reaches a halted state" is false for a callee: what happens at `returnAddress` belongs to the caller.
It becomes true only for a whole-program convention: a loader premise that a stop instruction sits at
`returnAddress`, plus per machine a lemma that the model does not step on it. Today `step = none` cannot tell stop
from fault, and both Sail configurations switch their exit mechanism off (`htif_tohost_base = none`,
`__emulator_termination_opcode = none`), so this needs (a) a `Machine` field such as `halted : State → Prop` or an
`Outcome` (stopped / faulted), (b) un-pinning or re-pinning those registers, i.e. changing `Cfg` /
`ArmSailConfigured`, and (c) one new model lemma per machine for the stop instruction. That is a change to the frozen
machine definitions and to every proof that uses `configured`. I would not do it now: Step 1 gives a precise final
state without it, and a one-line corollary covers the bare-metal case
(`ReturnsAt … finish → Halted machine finish → …`, with `Halted finish` as the user's loader premise).

**Also worth stating (independent of the above).** Export `CompileRuns` through the joint theorem (returns with
`oomFlag` iff out of memory), and say explicitly that the capacity case (`NoCap` false) has no guarantee of return.

**Recommendation.** Do Step 0 now (no Spec change, no per-machine work). Put Step 1 to the owner as the Spec
addition. Leave Step 2 as a documented non-goal.

## 3. Addendum: is a "non-evolving final state" defined in Spec/? ENTRY-SRC's `Finishes`

Asked to locate the Spec definition of a final state as "a machine state that does not evolve further" and to check
`Finishes` (keep_round1_entry-src2 @ `cb690b2`, Nano/Expr/EntrySrc.lean:12) against it.

**I cannot find such a definition. As far as I can read, it is not in Spec/.** Searched Spec/ on
keep_round1_final, keep_round1_entry-src2 and main (the 16 files of `Spec/FROZEN.sha256`; Spec/ is identical on the
first two) for every use of `step` and for none/halt/final/finish/fixed/stuck/stop. `step` occurs exactly here:
* Spec/Top.lean:15 — the field `step : State → Option State`;
* Spec/Top.lean:22–26 — `Runs` (`stop`: reflexive; `step`: one successful step then `Runs`);
* Spec/RiscvMachine.lean:38, Spec/ARM/DeepMind.lean:29, Spec/ARM/Sail.lean:87 — the three instances.
No statement of the form `machine.step s = none`, no fixed-point predicate, no `Final`/`Halted` in Spec/. (The only
`Halted` in the repo is the Sail ARM model's own debug-state function, Arm/model/Armv9/V8Base.lean:24424, unrelated.)
`Runs.stop` is a constructor name meaning "zero steps", not a property of the state. If the owner has a specific
definition in mind, I need the file/branch; it may be on a branch I have not fetched.

**`Finishes` vs `CompileCorrect`: exact match.** `Finishes machine start call v finish` is the conclusion of
`CompileCorrect` (Spec/Alloc.lean:130–147) under the `∃ finishState`, conjunct for conjunct and in the same order, with
`encodeOutput (f argument)` instantiated to `v`: `Runs`, PC = `returnAddress`, status ≠ `oomFlag`, output bytes,
output-length register, memory frame, `KeptRegisters`, `configured`. The proof is `exact ⟨fs, h⟩`, i.e. it is the
same proposition up to unfolding. `entrySrc` also compiles `⟨src⟩` (no `decText`, no `chkD`), which is the R1 fix,
and nothing is discarded, which is the R2 fix. (Read only; not built here.)

**Neither states that the reached state does not evolve.** Both say `Runs start finish ∧ PC finish = returnAddress ∧
… ∧ configured finish`. That is "reaches a state", not "reaches a state with no successor". It also cannot be derived:
whether `machine.step finish = none` depends on what is at `returnAddress`, which belongs to the caller
(`StartCorrect` only says the return address is 4-aligned and outside the code block). If caller code is there, the
machine steps on. `configured finish` points the same way (on `armDM` it is `status = .Running`).

**The lemma that would connect them** (does not exist today):

```lean
/-- per machine: at a configured state whose PC holds no executable instruction, the model does not step -/
theorem step_none_of_noFetch (s : machine.State) :
    machine.configured s → NoInstructionAt s (machine.observe s).programCounter → machine.step s = none
```
with a new loader premise on the START state that `returnAddress` is such an address, and its preservation to
`finish` (the frame clause of `Finishes` gives unchanged memory outside output/work; for `armDM` page permissions are
not part of `observe`, so their preservation needs a separate fact). Then
`Finishes … finish → machine.step finish = none`. Per machine, `NoInstructionAt` would be:
* `armDM`: `¬ ArmDMExecutable s ra` — `armDMStep` is `fetchMem … |>.map …`, so a failed fetch gives `none`
  directly. Small.
* `riscv`: the 4 bytes at `ra` absent from `s.mem` (or outside the PMA region) — needs a Sail lemma that the fetch
  faults and the step is not `Retire_Success`. Medium.
* `armSail`: bytes at `ra` absent — needs a lemma that `__TopLevel` returns `.error` rather than taking an exception
  to a vector (the model may well take the abort and keep stepping; I could not check). Largest, possibly false as
  configured.
This is Step 2 of §2 in concrete form. It is a new premise plus a new clause, so it would be a Spec change.

---

# §Degenerate models — can `∃ M` make the Denotes half uninformative?

Question (from ALT-A's `DecodeL.lean` header): a con-leche `Model` fixes no constructor values, so could the `M` of
`nano_correct` / `nano_close` collapse `UInt8` (or `List UInt8`) to a point, making `DenotesMainV M inp v` true for
every `v`? Reading only (green @802b8dd, TinyG.lean, tinyg.ndjson names); con-leche's sources not readable; nothing
below is proved in Lean.

**What is not at risk.** The machine half is exact and independent of `M`: the code writes the `Ev` value `v`, and `Ev`
is deterministic. A degenerate `M` cannot make the theorem assert anything false; it can only make the clause "this
`v`'s encoding denotes what main denotes" carry no information.

**(a) Which `M` do we get, and can it be degenerate?**
`close_prog` → `close_frag` takes `M0` from `model_exists'` (bridge/Bridge/ModelExists2.lean), which is
`obtain ⟨m⟩ := Cached.checkDecls_sound …; Model.ofEnvModelM m`, then extends it record by record (`Model.extend`,
`rec_fold`). `m` comes out of an existential, so `M0` cannot be named as a term, and Lean knows only the `Model`
fields about it (`mem`, `eq_equality`, `false_empty`) plus `CvalParams`. Whether con-leche's internal `EnvModel`
interprets inductives standardly I could not check; even if it does, that fact is not exported. So in the statement,
`M` is "some model", and nothing in the repo proves it non-degenerate.
But "a collapse looks consistent with the stored equations" is too pessimistic. Every `Model` of `envPre` satisfies
every stored theorem (`mem` + `eq_equality`), and the prelude's equations propagate a collapse all the way down:
* `u8_u64 : (UInt8.ofNat n).toUInt64 = UInt64.ofNat (n % 256)` — two equal `UInt8` literals give two equal `UInt64`
  literals;
* `ite_lt.nat` + `ble_z/ble_sz/ble_ss` + `cond_t.nat/cond_f.nat` — if `⟦UInt64.ofNat a⟧ = ⟦UInt64.ofNat b⟧` with
  `a < b < 2^64`, then `ite (a < b) t e` and `ite (b < b) t e` have the same denotation, i.e. `⟦t⟧ = ⟦e⟧` for ALL
  `t e : Nat`; so `Nat` collapses;
* `beq_zz`, `beq_zs` — then `⟦Bool.true⟧ = ⟦Bool.false⟧`;
* lists: `len'`/`lenN_cons` (Nat-valued) separates lengths, `rd_cons_z`/`rd_cons_s` + `u8_u64` separate contents.
So a collapse of byte lists forces `true = false` in `M`. The only missing link is ONE stored theorem that refutes
that (`… → False`, then `false_empty`). The real tinyg.ndjson does contain such names in its closure
(`Nat.succ_ne_zero`, `Nat.lt_irrefl`, `Nat.not_succ_le_zero`, `UInt64.toNat_inj`, `…toNat_ofNat`, `noConfusion`;
counted in the name table, statements not inspected). Hence: for the real prelude a degenerate model is ruled out
mathematically, but (i) this is not proved in the bridge, and (ii) `PreOk` does not require any such theorem, so for
"any `pre` with `PreOk`" it is not even true in general.

**(b) Would `∀ M` (every model of the extended env satisfying the per-def clause) be provable?**
Plausibly, with restructuring: the bridge reads `M` only through stored constants and stored theorems, which hold in
every `Model`; but `rec_fold` threads invariants along the EXTENSION of `M0`, so a `∀ M` version needs the
restriction direction (Close/Restrict.lean has part of it) at every step. Not a same-day change. And it does not
answer this question: `∀ M` says main = `⟦encL v⟧` in every model, but if a degenerate model existed that would still
be uninformative there. Uniqueness of `v` needs separation, not a stronger quantifier. (`∀ M` is worth having for a
different reason: it removes "which model?" from the reading.)

**(c) A separating theorem in the prelude — yes, this is the fix.** Concretely:
1. Add to `PreOk` one separating statement, checked like the other pinned theorems. Smallest that closes the chain
   above: `bool_sep : (false = true) → False` (or `Nat.succ_ne_zero`). Put it in `preludeX` with a one-step proof so
   it does not depend on what the export happens to contain.
2. Prove in the bridge `encL_sep : Denotes M.cval env φ ρ (encL v) Y → Denotes M.cval env φ ρ (encL v') Y → v = v'`
   for any `Model` of an env that stores (1) and the equations already in `PreOk`
   (`u8_u64`, `ite_lt.nat`, `ble_*`, `beq_*`, `cond_*.nat`, `lenN_*`, `rd_cons_*`). The steps are the bullets in (a);
   the only new semantic ingredient is "a stored `P → False` with `⟦P⟧` inhabited contradicts `mem`" (a Π into the
   empty set over a non-empty domain is empty), which needs con-leche's Π facts for the Prop regime.
3. Expose it: a field `sep` of `EmittedModel` (or a conjunct), and then the docstring can say "`v` is THE byte list
   whose encoding denotes what main denotes".
Cost: (1) is small and re-runs `check_prelude`; (2) is the work — my guess is several hours for someone who knows the
`Denotes` inversion lemmas, mostly the Π/`False` step and the list induction; it reuses `decodeL_encL` not at all
(that is syntactic) but ALT-A's file is the right place for it.

**Recommendation.** Do (c). Until it lands, keep the wording honest (already in `nano_close_ck`'s docstring: "It is
NOT stated that distinct byte lists denote distinct sets in `M`") and copy that sentence next to the trust-boundary
line of `nano_correct`. Do not spend tonight on (b). Naming `M0` instead of `∃` is not available.

---

# §SetTheory instance — can the headline name a standard set theory?

Owner: the headline should use a standard set theory, not an arbitrary `V`. Facts below are INTEGRATOR's greps of
con-leche @3b37939f (I cannot read it); the assessment is mine.

**What con-leche has.**
* `class SetTheory (V : Type u)` (ConLeche/SetTheory/Core.lean:100): membership with extensionality, pairing, union,
  power set, regularity, `image` (replacement), and `univChain : Nat → V` with `univChain n ∈ univChain (n+1)` and each
  `univChain n` a Tarski–Grothendieck universe. I.e. ZF plus an ω-chain of universes (ω inaccessibles).
* No instance anywhere in the ConLeche libraries. Its own headline `model_exists` is stated for
  `(V : Type w) [SetTheory V]`, as ours is. con-leche has no dependencies.
* A separate Lake package inside the con-leche repo, `bridge/lean4lean-model` (needs Mathlib v4.35.0-rc3, not a
  dependency of anything we build), has `setTheoryOfCarneiro (h : OmegaInaccessibles.{u}) : ConLeche.SetTheory ZFSet.{u}`
  — a def with a hypothesis, not an instance.

**Tonight (done):** headline keeps `∀ V [SetTheory V]`; `nano_theorem`'s docstring says which theory that is.

**Can an unconditional instance be built? No — not in Lean, by any amount of work.**
* Peano arithmetic is not enough: the class needs power sets, replacement and universes; types are interpreted as
  sets of functions, which arithmetic cannot do.
* Mathlib's `ZFSet.{u}` gives every field except `univChain`. A Grothendieck universe inside `ZFSet.{u}` is an
  inaccessible cardinal in `Cardinal.{u}`. Lean's universe tower provides them one per level: in `Cardinal.{n}` one can
  prove about `n` inaccessibles (the lifted `#(Type k)`, `k < n`), never infinitely many, because there is no
  universe level ω. So `OmegaInaccessibles.{u}` is not provable for any `u`.
* This is not an accident of the construction: Lean's strength is ZFC + "n inaccessibles for each n" (Carneiro), and
  a model of ALL of Lean's universes needs ω of them. An unconditional instance plus con-leche's soundness would
  amount to Lean proving the consistency of the fragment con-leche checks.
So the overnight task cannot be "build the instance". What it can be:

**Plan for an overnight task (owner to pick one).**
1. **Conditional corollary at ZFSet (recommended).** New, separate Lake target (so `Joint` stays Mathlib-free):
   `theorem nano_theorem_zf (h : OmegaInaccessibles.{u}) … : ∃ S : EmittedModel ZFSet.{u} envPre o, …`, obtained by
   `letI := setTheoryOfCarneiro h` and one application of `nano_theorem`. This names the standard set theory
   (Mathlib's ZFSet) and states the one set-theoretic assumption explicitly instead of as a type class.
   * Size: ~15 lines of Lean plus build plumbing.
   * Dependency impact: Main gains a second lakefile/target requiring Mathlib v4.35.0-rc3 and con-leche's
     `bridge/lean4lean-model` package (path dependency into the con-leche checkout). Mathlib's cache is several GB;
     without the cache a from-source build is hours. The trusted statement then also depends on Mathlib's
     definitions of `ZFSet` and `IsInaccessible`, and on `setTheoryOfCarneiro` being what it says (read it).
   * Risk: universe unification (`ZFSet.{u} : Type (u+1)` vs our `V : Type w`), and whether lean4lean-model builds on
     the same toolchain as the bridge (INTEGRATOR says it targets v4.35.0-rc3).
2. **Finite-universe instance, unconditional.** If the checked prelude and programs only use universe levels below
   some fixed `N`, a `SetTheory`-like structure with a chain of length `N` IS constructible from `ZFSet.{N+k}` and
   Lean's own universes, with no hypothesis. But `univChain : Nat → V` is baked into con-leche's class, so this needs
   a con-leche change (a class with a bounded chain and soundness re-proved against it). Large, upstream, not ours.
3. **Leave as is.** `∀ V [SetTheory V]` is the strongest form and yields (1) by one application whenever wanted.

Recommendation: (1) as the overnight task, built and checked as its own target; keep `nano_theorem` (∀ V) as the
Mathlib-free headline. In TRUST.md list "a `SetTheory V` exists (equivalently: ω inaccessible cardinals)" as an
explicit assumption either way.
