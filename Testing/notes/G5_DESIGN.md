# G5 — non-tail self-recursion on fuel (design, before coding)

Branch keep_round1_g5 from green faf8704b. Owner decision 2026-12-03: G5 next; memory work after it.

## 0. Summary

- **What G5 adds.** A fuel loop's step arm may call itself anywhere an expression may appear, not only in tail position:
  `| n + 1, x, a => f n x a + f n x (a + 1)`. Plain defs still cannot recurse, and mutual recursion stays out.
- **No Spec/ change.** The statements' text is unchanged.
  - `memoryNeeded` is compiler-defined (`spaceC` = `Msp`, the least work size with which main never runs out of
    room), so deeper stacks only raise it.
  - Three trusted definitions are extended conservatively. Each gives the same value on every program accepted
    today (§4, §9 D4):
    - `ParSpec`/`emitXs` (the front end) accept more programs.
    - `NanoMain.Sem`, read by the `NoCap` hypothesis, gets a meaning for the new call form.
    - `OwnSpec` (internal) admits it.
- **Probe result: the "hard part" holds.** The X Lean's `eq_def` gives for a non-tail def, translated by the bridge's
  existing `Gen.genDef` (`Nat.rec`, self-call ↦ `ih`, already position-independent), passes:
  - every CloseE2E conjunct;
  - `GenOkF`;
  - `con-leche --verified` (§3).

  No new con-leche mechanism is needed.
- **The machine level needs no new J instruction.** A non-tail self-call is an ordinary CALL (`jal ra` to the def's own
  start), so the RV and DeepMind-ARM step proofs are untouched (§7).
- **The work is in three places:**
  - the depth-indexed self meaning in `Sem` and in the template semantics `semAt`;
  - the inductions that become (def, fuel)-lexicographic: `eval_emit`, the program run theorem, `main_room`;
  - the front end (ParSpec, Par1 + `parserSound`, `emitXs`) and the bridge's ∀-program lemmas.

## 1. Surface syntax and what the front end accepts

Accepted (new):
- In the step arm of a fuel loop `f : Nat → S… → R`, the application `f n e1 … ek` may appear in ANY expression
  position: operand, `if` condition operand, `let` value, tuple field, call/prim argument. `n` must be the fuel
  binder of that arm, i.e. the predecessor; the arity and shapes are those of `f`'s parameters.
- Several self-calls per expression are allowed (`fb n (a-1) + fb n (a-2)`).

Unchanged:
- A tail self-call is still CONTINUE, so it runs in the same frame with no stack growth.
- The zero arm cannot call `f`: there is no predecessor binder there.
- Rejected, with `#guard`s added to ParSpec's reject list:
  - a self-call whose first argument is not the fuel binder (`f (n+1) …`, `f 3 …`, `f k …`);
  - a self-call in a plain (non-loop) def;
  - a call to a later def (mutual recursion);
  - a fuel binder used as data.

IR (no new tag): a non-tail self-call becomes `CALL k (LOCAL 0 1, e1', …)`.
- `k` is the current def's own id, and `LOCAL 0 1` is the fuel slot, which already holds the predecessor.
- The input argument is dropped as for every call.
- The arity check "Σ args = callee npw" holds as is.
- The tail case keeps producing CONTINUE.

## 2. Lean elaboration and the Expr channel

- **Lean.** Checked with `lean_side.sh` on rc3 for `lr` (two self-calls in a `+`) and `fb` (`if … else fb n (a-1) +
  fb n (a-2)`).
  - Both are structural recursion on the first Nat argument (brecOn).
  - `getUnfoldEqnFor? (nonRec := false)` gives exactly today's loop form:
    `λ Nat S…, Nat.casesOn (λ Nat, R) #k Z (λ Nat, S)`, with the self-calls `f #0 args` in operand position.
  - No well-founded recursion and no extra fuel parameter.
- **Emitter (`ExprSpec.emitXs`).** The CONTINUE case already emits `apps (.c f) (.bv fuel :: args)`. The new case
  emits the same X from `.call k (loc 0 1 :: as)` when `k` is the current def. It has shape `some cx.res` (a value)
  instead of `none`. Changes:
  - `Cx` knows the self id;
  - `args` maps `loc 0 1` against the fuel parameter to `.bv fi`.
- **X form.** For the probe's v2 the X equals Lean's `eq_def` term exactly: the same term apart from whitespace and quote
  escaping, compared by printing both.
- **`LeanC`.** It changes only if C's own source uses G5; C will not (§8).

## 3. con-leche `Denotes` (probed first)

`Testing/denotes_real/G5Probe.lean` (run from bridge/) takes the emitted `loop` program and rewrites `lr`'s step
body by hand:
- v1: `lr n x a + 1`;
- v2: `lr n x a + lr n x 1` (Lean's term, §2).

Results (rc3, green faf8704b):

| check | v1 | v2 |
|---|---|---|
| `loopCkB` (the Bool hypotheses of `loop_def_step`/`loop_eqs_step`) | true | true |
| CloseE2E: deqB, orig, hd, allSuf, thmOk, kb, `ProgCkN`, `ProgCkE` | all true | all true |
| `GenOkF`, `progOkB` | true | true |
| `con-leche --verified` on the written stream (`lr`, `m`, `lr.zero`, `lr.succ`, `m.eq`) | accepted 2493 | accepted 2493 |

Why it works:
- `Close/Loop` stores a loop as `Nat.rec (λ _. Π ps, R) z' (λ k ih ps. s') fuel ps`, with `Gen.remap` turning every
  self-call `n k` into `ih`.
- `ih : Π ps, R`, so a self-call is well typed at any position.
- `loop_def_step`/`loop_eqs_step` are proved over abstract minor bodies, and the generic hypotheses (`hwz`, `hws`: no
  fuel in the bodies; `SuccTyped`) do not mention tail position.

What remains is proof-level: the ∀-program lemmas that derive these Bools for EVERY `emitXs` output must accept a
self-call node in value position (§9 B-tasks).

## 4. Ev / Sem

- **`Ev` (Nano/Expr/Correct.lean): no change.** `Ev.call` looks the callee up by name in the whole program (`P.lookup n`)
  and is inductive, so a def can already call itself. A self-call's value is the def at the smaller fuel.
- **`Sem` (Nano/Main/Sem.lean): extended conservatively.** `Ctx.defs` gets a self entry. Self-calls are answered at a
  depth bounded by the fuel, so everything stays a total structural definition:

  ```lean
  def defMeanR (inp κ) (ms : List (List W → Except Stop (List W))) (d : DefA) :
      Nat → List W → Except Stop (List W)
    | 0     => defMean inp κ (ms ++ [fun _ => .error .cap]) d
    | j + 1 => defMean inp κ (ms ++ [defMeanR inp κ ms d j]) d
  def depthOf : List W → Nat | .w n :: _ => n.toNat + 1 | _ => 0
  def depthD (d : DefA) (ps : List W) : Nat := match d.body with | .loop _ _ => depthOf ps | _ => 0
  def defMeanX inp κ ms d : List W → Except Stop (List W) := fun ps => defMeanR inp κ ms d (depthD d ps) ps
  -- means: ms ++ [defMeanX inp κ ms d]   (was defMean)
  ```

  - **Stability.** If every self-call in `d` is `call |ms| (loc 0 1 :: _)` inside the step arm of `d`'s root loop
    (`SelfOK`), then `defMeanR j ps` is the same for every `j ≥ depthOf ps`. Inside the step arm at loop fuel `f+1`,
    slot 0 holds `f < depthOf ps - 1`; CONTINUE iterations only lower it.
  - **Conservativity.** If `d` has no self-call, `defMeanX … d = defMean … d`, because `ev` never reads `cx.defs`
    beyond the called ids. All of today's programs and lemmas therefore keep their values.
  - `NoCap` (a hypothesis of the headline theorems) reads `Sem`. Its meaning is unchanged on today's programs and
    extended to the new ones. This is a trusted-definition extension, not a Spec/ change; recorded in TRUST.md.

## 5. Ownership (OwnSpec / Own o41)

- `chk`'s CALL rule reads the callee's parameter/result kinds from `c.ps[i]`/`c.rs[i]`, which cover earlier defs only.
- For `i =` self:
  - parameter kinds = `K.take npw`, known;
  - result kinds = the zero arm's `z1.2`, computed first (the zero arm cannot recurse).
- `defOk` (as implemented): the step arm's result kinds must be `[]` or equal `z1.2`, and the def's kinds are `z1.2`.
  (The first draft kept `join`; then a self-call's result contract `z1.2` could differ from the def's `R`, and the
  bridge contract `DefR` is not monotone in `R`: 0 means "a word", 1 "a fresh or owned buffer".) No fixpoint is
  needed. C's Own pass (A6) implements the same rule.
- Implementation notes (B): the bridge works over the self-free view `{ps ++ [K.take npw], rs ++ [z1.2]}`
  (`OwnSelf.chk_view`); each def's contracts are proved at every self-call depth; the failure / capacity contracts
  hold only for arguments of depth ≤ j, handled by guarded self entries (`MainSelfGuard`, guard irrelevance on both
  sides from `SemStable.loopRun_self` / `SemXSelf.loopGoF_self`, which need `SelfOK`, proved for parsed programs in
  `Parser/SelfOKP.refParse_selfOK`).
- Consumption/borrow rules for the arguments are those of any CALL. `defOk`'s loop branch threads `Rz` into `Cx` (one
  new field).
- The soundness proof (LinearK ⇒ in-place updates preserve `Sem`) gets the self case. It is the CALL case with the
  fuel induction of §6.

## 6. Codegen, calling convention, room

- **Calling convention: unchanged** (NANO_V2_CG.md).
  - The caller pushes the args, first deepest; here that is fuel then states. Then it does `jal ra, start(k)`.
  - The callee pushes ra and s0, sets s0, reserves `nslots - npw` words, and checks room in the prologue (`defS`).
  - The epilogue copies the `nres` result words over the args and restores s0, then `jalr ra`.
  - Each recursion level costs `8·(2 + nslots + live expression stack)` bytes below the caller's frame.
  - Running out of room is Gen's existing checked failure: the OOM flag. `Sem` has no room limit (`Msp` covers it).
- **Gen (C) / GenArm.** A CALL whose id is the current def must resolve to the current def's start word. To check: Gen's
  def table, the width pre-pass (callee npw/nres for id = current) and GenArm's label table, i.e. whether the current
  def's entry is registered before its body is emitted. If it is, C's codegen needs no change. If not, one change each,
  moving the registration before the body.
- **Template semantics (Nano/Run/NdProg.lean).** `semAt P ds k` gives def `k` callees `n < k` only (`termination_by
  k`). New, mirroring §4:
  - `semAtR P ds k : Nat → SemD`, where depth `j+1` answers callee `k` with depth `j`, and depth 0 answers it with
    `dflt`;
  - `semAt P ds k := fun args … => semAtR P ds k (depthOf args) args …`;
  - `scAt` sets `nd := k + 1` for loop defs.

  `sv`'s CALL case (`callS (npwOf id) (svL as) (fs id)`) is unchanged.
- **Run theorem.** `progRunO` (CapProg.lean) and the per-def node theorem are by induction on `k`. They become
  lexicographic (`k`, then fuel): the CALL node lemma is used with the callee's run fact, which for `id = k` is the
  induction hypothesis at the smaller fuel. `DefOK`'s fields are unchanged.
- **Room.**
  - `main_room`/`main_capR` (`gen_R`) take the room bound `R` from the actual run (`Sem = .ok y`), not from a static
    depth, so they extend by the same induction.
  - `Msp`/`Msp_le` are generic (`lfind` over `GoodU`): no change.
  - The 2^32 address-space cap (`thr ≤ 2^32`) bounds how deep a run can recurse before it reports OOM. That is
    correct behaviour, not a theorem gap.

## 7. RISC-V and DeepMind-ARM

- **No new instruction kinds.**
  - A self-call is `jal ra` + `sd`/`ld`/`addi` + `jalr`, the instructions of every CALL today. They are covered by
    `SimW` on Sail RV and by the existing ARM CALL path on DeepMind.
  - The one new property is a BACKWARD `jal ra` target (today's calls go to earlier defs, also backward), so expected
    nothing new. To confirm while doing A6: rv2arm's and JArm's offset range for `jal ra`, by reading the code, and
    with the C1 tests.
  - `CompileCorrect`'s RV/ARM instances therefore follow from the J-level run theorem as today.
- **Nothing to re-prove** in `Riscv/Steps`, `RvTarget`, `Arm/apc` or JointCloseDM beyond rebuilding them.
- **Native ARM.** The ARM compiler `compileNano` translates J CALL to `bl`; a backward target is fine.
- **Tests.** Native-ARM tests (test_native, cross matrix) gain recursive sources.

## 8. Self-host impact

- **C's source changes:** Par1 (accept, emit CALL k), Own (self kinds), possibly Gen/GenArm (table order, §6).
  - C does not use G5 itself (no non-tail recursion in C), so `LeanC`/`CData` change only through C's new code.
  - Everything is regenerated: self_S, B1/B2/B3 fixed point, Cert, SrcLink, CData, LeanC, GA_arm, B2_arm. rv2arm.lean is
    unchanged, so CertArm and rv2arm_rv.bin are unchanged.
- **New source-level tests:**
  - examples `fib`, `sumtree` (recursion over a byte buffer), `depth` (deep recursion until OOM: checks the OOM flag on
    QEMU RV and ARM);
  - edge programs (self-call in a `let` value, an `if` condition, a tuple field, a call argument; two self-calls in one
    expression; a buffer-returning recursion);
  - CloseE2E/LoopE2E/GenFragE2E entries;
  - lean_side differential;
  - shim fuzz with recursion.
- **Proof-side regeneration:** Cert proofs (`sem_C`) follow C's new code. `selfhost_gate.sh` (fixed) on every merge.

## 9. Work plan: separable tasks with interfaces

**HALT** marks the design and the hard proofs. **S** marks Sonnet-able work: a precise statement, the files, and facts
that already exist. Each S task gets its own sub-branch `keep_round1_g5-<id>` from the G5 base commit that contains its
definitions. HALT reviews and merges, and runs all gates.

**A. Definitions (HALT, first; everything else depends on them)**
- A1 ParSpec: `Cx.self` carries the def id. In `pApp`, a self-call when `tl = false` → `.call selfId (.loc 0 1 ::
  dropInp sps as)` with result type `.s` of the def's result. Add `#guard` accept/reject tests.
- A2 Sem: `defMeanR`, `depthOf`, `defMeanX`; `means` uses `defMeanX`; `SelfOK d`.
- A3 emitXs: self `.call` case and the fuel argument (§2).
- A4 OwnSpec: `Cx.selfR`, self rule in `chk`, `defOk` threads `Rz`.
- A5 NdProg: `semAtR`, `semAt` via `depthOf`, `scAt.nd`.
- A6 C's code: Par1 + Own (+ Gen/GenArm if needed); build_self_S; `#guard` runs on self_S.

**B. Lemmas**

| id | statement (informal; exact Lean after A) | file | given | who |
|---|---|---|---|---|
| B1 | `ev_defs_ext`: `ev ⟨inp,κ,ms⟩ e env = ev ⟨inp,κ,ms ++ ex⟩ e env` when every `call i` in `e` has `i < ms.length` | Nano/Main/SemExt.lean | `ev`, `evL` mutual; structural on `Nd` | S |
| B2 | `defMeanX_noself`: no self-call in `d` ⇒ `defMeanX … d = defMean … d` | same | B1 | S |
| B3 | `defMeanR_stable`: `SelfOK d → depthOf ps ≤ j → defMeanR … j ps = defMeanR … (depthOf ps) ps` | same | `loopRun` on fuel, B1-style congruence of `ev` in the self entry | S |
| B4 | `means` facts re-proved over `defMeanX` (`means_length`, `getLast`, the existing users) | Sem*/EvalEmit | B2 | S |
| B5 | `refParse` `SelfOK`: every parsed def satisfies `SelfOK` | ParSpec facts | A1 | S |
| B6 | `eval_emit` self case: (def, fuel) induction; the self-call's `Ev.call` from `defMeanR` at depth `j` | Nano/Expr/Correct.lean, EvalEmit | B3, `NodeOK` | HALT |
| B7 | `parserSound` (Par1 = refParse) for the new `pApp` branch | Nano/Parser/ParInv* | A1, A6 | HALT (Opus-grade) |
| B8 | Own: `o41` = OwnSpec on the self rule; LinearK soundness self case | Nano/Ownership/* | A4, B3 | S (o41 part) + HALT (soundness) |
| B9 | `semAtR_stable` (template analogue of B3) and `semAt` unfolding | Nano/Run/NdProgR.lean | A5 | S |
| B10 | run theorem: `progRunO`, node theorem, `main_room`/`main_capR` by (k, fuel) induction | Nano/Run/CapProg, NdTop, SelfHost/Bridge/MainConv* | B9, `call_live` | HALT |
| B11 | Gen/GenArm table order: if A6 changes code, re-prove the Gen reference lemmas (CG/CT/GenRef) for the moved registration | Nano/V2Self/Proof/* | A6 | S |
| B12 | bridge audit: every ∀-program lemma that cases on CONTINUE / tail position. Files: Close/LoopNoC, LoopNoCEmit, LoopParser, LoopNsc, Gen/NoFuel, Prog, NoContZ, EmitScope, Ann, XshOk, Calls, InferN. Output: a list of statements to extend for "self `.call` in value position" | bridge/ | probe §3 | HALT |
| B13 | the B12 extensions, one per lemma, with exact statements written in the audit | bridge/ | B12 | S (several) |
| B14 | Close conclusion: `sufOften_emitXs`, `progCkE_emitXs`, `fullOkEv_emitXs` hold for the extended `emitXs` | bridge/Close/Full* | B13 | HALT |

**C. Tests, regeneration, gates (HALT)**
- C1: tests (§8), QEMU RV + ARM, cross matrix with recursive sources.
- C2: regeneration (§8).
- C3: gates: root build + slot 6 (CLean, SelfIn*, AuditSpace, review_axioms); Main Joint + JointLean, leanchecker;
  bridge BridgeReal + CloseE2E with the new entries; S5 JointCloseDM + leanchecker; check_prelude (unchanged prelude);
  selfhost_gate (fix/gen/arm/cross/subset/ast); test_arm; test_native.

Order: A1–A5 → (B1–B5, B9, B12 in parallel, Sonnet on B1–B5/B9) → A6, B6, B10, B7 → B8, B11, B13 → B14 → C.
Sonnet sessions: at most 4 at once, each one task.

## 10. Decisions to confirm (coordinator/owner)

- D1 IR: reuse CALL (tag 8) with callee = own id and an explicit `LOCAL 0 1` fuel argument (no new tag; C's codegen
  untouched if its table order allows). Alternative: a new RCALL tag; more C changes, no benefit found.
- D2 Scope: self-recursion of fuel loops only, fuel argument = the predecessor binder; no mutual recursion, no
  recursion in plain defs. Tail self-calls stay CONTINUE.
- D3 Semantics: depth-indexed self meaning (§4, §6), equal on today's programs.
- D4 Trusted-definition extensions (no Spec/ change): ParSpec/emitXs accept more; `Sem` (read by `NoCap`) extended
  conservatively; recorded in TRUST.md/FINAL_STATUS before merge. If the owner reads the `Sem` extension as a statement
  change, it needs their OK before merging.
- D5 DEPFREE M3c (option B): which recursive forms does it need? Buffer results, pair results and several self-calls
  are all in scope as designed; anything else (mutual recursion, a non-predecessor fuel) is not.

## 11. Open checks (before or during A)

- Gen/GenArm: is the current def's start/npw/nres registered before its body? (§6)
- InferN / `xsh`: a self-call needs the def's own signature during inference of its body. `sigOf o` holds all defs, so
  it is expected to work; confirm in B12.
- `emitXs_slice` (`emitXs` ↔ `refParse` + `emit`): the self-call shape must agree between the two (A1/A3 together).

## 12. HANDOFF (HALT, 2026-12-03, keep_round1_g5 @ 3ca13847)

### State
- Green on this branch: every module except the A6-blocked ones. That includes Main/ `lake build Joint JointLean`
  apart from `Nano.Parser.ParRunLoop`, `Nano.Parser.ParRunDef` and `Nano.Ownership.OwnP29`.
- Also A6-blocked, in the root build: ParInv, the other OwnP*, Cert.Asm, Tests.SelfInQuiet.
- Main checks (axioms, leanchecker, selfhost gate, fuzz, LeanC regen) NOT run yet: they need the A6-complete build.
- Done in B (all std axioms, no sorry):
  - B1/B2: `Main/SemSelf.Sem_old`.
  - B5: `Parser/SelfOKP.refParse_selfOK`.
  - B6: `Expr/Correct`. `FuelAt` carries the fuel slot word; `call_ok` has the self case; `prog_inv` uses a depth induction.
  - MainTyP: `DT`, the EnvT fuel conjunct, TyN weakening, take (i+1).
  - MainOk: `K.nd = i+1`.
  - OwnWF, MainKeep.
  - B12–14:
    - `Ownership/OwnSelf.chk_view`, giving the self-free view.
    - `def_ok`/`def_ex`/`def_fail`/`def_exc` take `ps0 rs0 hpl hdo hoc`.
    - `prog_ok`, `prog_both` (per depth).
    - `prog_fail`, `prog_three`: bounded per-depth induction with the guarded self entries `gS`/`gE`
      (`Bridge/MainSelfGuard`, `Bridge/SemXSelf`).
    - `semAtF_sh`, `semAt(F)_mo`, `semAt(F)_T` per depth.
  - Bridge `Gen/XshOk.call_case` self branch.

### Definition changes in my scope (see TRUST.md)
- `Sem.defMeanX` uses `depthD` (the fuel depth for loop bodies, 0 otherwise); `NdProg.semAt` uses `depthUD`.
- `OwnSpec.defOk` (loop): the step result kinds must be `[]` or equal to the zero arm's; R = the zero arm's.
- `ExprSpec.emitSelf` (mutual with emit/args): checks `d.params.head? = fuel` and that the fuel arg is
  `LOCAL <fuel binder slot> 1`; it emits `nameS d.name` applied to `bv fi :: args (d.params.drop 1)`.
- Depth-0 self entries: Sem `cap`, E `dflt`/`dfltF` (stuck = no claim; CapProg needs this). The failure and cap
  bridges therefore hold only for depth-bounded args, hence the guards.

### Remaining steps
1. **A6** (C's own nano source, in Testing/nano/v2self …). Mirror the Lean reference exactly:
   - Par1: the non-tail self-call branch of ParSpec.pApp: `call defs.length (LOCAL 0 1 :: dropInp sps args)`,
     shape `cx.sres`, `sres := res` in the step context.
   - Own: OwnSpec.chk's self rule (`i == ps.length`, `selfR`) and the new defOk loop-result rule.
   - Gen/GenArm: CALL of the def's own entry (D1: CALL tag reused).
   - Then regenerate self_S, B2, Cert, SrcLink, CData, LeanC, GA_arm, B2_arm.
2. **B7**: ParRunLoop/ParRunDef/ParInv. `ParSpec.Cx` has a 4th explicit field `self`/`sres` (anonymous ⟨…⟩
   constructors need it), plus the run-vs-spec simulation for the new pApp branch.
3. **B8**: OwnP25/OwnP29…: defOk's loop branch changed (`selfR` for the step arm, the new result rule); OwnP25 still
   quotes the old `join z1.2 s1.2`.
4. Cert/SelfInQuiet after regeneration; then Testing/scripts/main_checks.sh (ROOT=1 on slot 6, ARM=1 on S5).
5. **Owner/coordinator acceptance check** (required): after A6, every current program must still pass Own:
   self_S/self_A, examples/, edge/, the align kernels, DEPFREE nk (nk_fe.sh). Report any rejection BEFORE changing the rule.
6. Tests: recursive programs in the fuzzers and the CloseE2E/LoopE2E entries; QEMU deep recursion (expected OOM → cap).
   Re-run Testing/denotes_real/G5Probe.lean (emitSelf changed since the probe).

### Gotchas
- `emit`'s equation lemmas break on a nested `match` in a do-branch: keep the self branch in `emitSelf`.
- The bridge works over the self-free view; `RsW`/`RsOK` carry `selfR = none`, so the self branches are vacuous there.
- `prog_fail`/`prog_three` need `set_option maxHeartbeats 1000000` and `clear …; clear_value oc low cxf` before the final
  refine (otherwise there is a whnf blowup through the `let`s).
- `simp only [chk]` cannot unfold `chk c (.cont e)` (overlapping equations): use `rw [chk]` after `cases e`.
- Docstrings are not allowed directly before `mutual`.

## 13. HALT-2 status (2026-12-03)

### A6 done (C's nano source; self-hosting holds)
- **Par1** (`Nano/Parser/Par1.lean`):
  - `v104b`: a name that resolves to the current def is a self-call only in a step arm (`h[30] = 1`). In tail position
    it pushes task 46 with a = 0; otherwise a = 1.
  - `v124` (task 46), a = 1 (non-tail): pushes the fuel leaf `LOCAL 0 1` (node `2 0 1`, shape 4), then
    44/47/48 with arity j + 1. The result is `CALL f (LOCAL 0 1, states)` with the def's result shape.
  - `v125` (task 54, end of a TAIL self-call): **lookahead** `v208` checks, after any `)`, whether a binary operator
    (`y8`) or a comma follows. If so, the call is an operand or a tuple field, and ParSpec re-parses it with
    `tl = false`. Par1 then builds the CALL directly: fuel leaf first (two field writes reorder the child chain). It
    rejects when every state is the input (ParSpec's tail parse needs a payload).
  - Deeper pending operands (`(if c then f n x else y) + 1`) keep the pre-G5 rejection (`v101`/`v107`). This is a Par1
    completeness gap only; the parser theorem is soundness-only.
  - Tried first and abandoned: converting a pending operand in the arena (a worklist rewrite). In-place mutation
    changes the arena trees of the node and its ancestors, which Layer 2's tree-valued `arena` cannot track.
- **Own** (`Nano/Ownership/Own.lean`):
  - New destination source 5 (self-call). `o9`: the destinations are `f[o]` = `K.take npw`. `o29`: arity npw.
  - `o31`: `CALL e` with `e = s[13]` is accepted only when frame 0 is a LOOP with its zero arm done (`s[16] = 10`,
    `s[18] = 1`).
  - `o33`: the self result kinds are the zero arm's, `v[s[20], s[22])`, pushed by `o43`.
  - Loop end in verify mode (`o32`, g = 10, c = 1): the step's kinds must be `[]` or equal the zero arm's (`o44`), and
    the result is the zero arm's (`OwnSpec.defOk`). Inference keeps `o28`.
  - Inference (mode 1, heuristic) keeps the zero arm's TAGGED entries (`o45` = `o15`'s effects without the
    stripping). A self-call's result then names its LOCAL sources, so `bpush (f n b a) a` makes `b` a buffer.
  - `o13`: the self-call follows CONTINUE's inference rules on slot `o`.
- **Gen/GenArm: no change.** The def's start (`bpush t h`) and widths (`bpush d p q`) are registered at the header,
  before the body. A self CALL is a backward `jal`/`bl`.
- **Checks:**
  - Fixed point B3 = B2 (559008 bytes, sha256 4614c17f…). test_native: all OK. B2_arm(C) = B2.
  - Regenerated: Cert, SrcLink, CData, LeanC, GA_arm, B2_arm.
  - Par1 vs ParSpec: 45 hand cases. The only 5 differences are the deep pending operands, where Par1 rejects.
  - pardiff, 1500 G5-pargen programs (seed 20261203): 0 soundness-direction disagreements. 103 programs are
    Par1-rejects/spec-accepts; the pre-G5 generator gives 109 of the same class.
  - QEMU: fib, deep, buffer-result and pair-result recursion are correct.
- **Acceptance (coordinator check):** 27 programs compile to IDENTICAL code with the committed pre-G5 B2 and the new
  B1. They are examples, examples_syntax, native_arm/edge, align, the fuzz regressions, and C's new self_S and self_A.
  DEPFREE nk: old ParSpec = new ParSpec = new Par1 (27,514 words). Its o41 rejection predates G5: the committed pre-G5
  B2 rejects it too. defOk's new loop rule rejected nothing.

### B7 (parser proofs): Layer 2 interface fixed; proofs open
- `ParRun.stepF` now mirrors the new Par1:
  - `selfArgs (nt : Bool)`;
  - `mkCont` with `opNext` (= `v208`);
  - `runrun == B1 parse` on all 625 Par1-accepted G5 programs.
- Failing modules (each blocks its dependents): ParRunWF, ParTreeOK, ParInvState, ParInvBuild, ParRunLoop, ParRunDef.
  ParRunLoop and ParRunDef also need `ParSpec.Cx`'s 4th field.
- The refinement for `mkCont`'s CALL branch needs a ParSpec lemma: when `opNext` holds after a tail self-call, the
  enclosing re-parse (`pBin`/`pAtom` with `tl = false`) gives the same CALL.

### B8 (ownership proofs): open
- OwnP2 fails first (`o9`'s source-5 branch). Statement unchanged: `OwnP.o41_sound` / `own_stage`.
- Proposed design:
  - `WCx` gains `sR : Option (List Nat)`, and `WCx.oc` passes it as `selfR`.
  - `dsOf` gives source 5 ↦ `some (W.K.take W.npw)`.
  - Invariant while walking a loop's step arm: frame 0 = ⟨g = 10, c = 1⟩ and `es[vb₀, a₀)` = the zero arm's
    kinds = `W.sR`. Otherwise `W.sR = none`.
  - Mode 1 is a black box apart from its length/shape lemmas: `o45` replaces `o15` in the zero arm.

### G5Probe re-run (HALT-2, after emitSelf; `Testing/denotes_real/G5Probe.lean`, bridge @ 78b0db51+)
X from `emitXs` on the G5 sources themselves (no patching):
- v1 `lr n x a + 1`, v2 `lr n x a + lr n x 1`: `emitXs` equals the hand-patched terms (v2 = Lean's `eq_def`);
- v3 buffer result `bpush (lr n x b (a + 1)) (rd x a)`, v4 pair result `let (u, v) := lr n x (a + 1); (v, u + v)`.
For each: loopCkB, deqB, orig, hd, allSuf, thmOk, kb, ProgCkN, ProgCkE, GenOkF, progOkB all true.
`con-leche --verified` (3b37939f) accepts the written streams: v1 2497, v2 2497, v3 2497, v4 2501 declarations.

### Fuzz (G5 additions)
- fuzz_syntax.py: G5 family (7 recursive templates: tree, deep up to 3000, out of fuel, buffer result with the input,
  pair result, tail + non-tail, self-call in let value / argument / if condition). 80 programs (seed 20261203): all
  accepted, RV == A64; lean_check: Lean `#eval` agrees on all 240 runs.
- nanogen.py (qfuzz, fuzz_jarm FAM=gen): a recursive word def with non-tail self-calls in every program. qfuzz 40
  programs: OK 64, REJ 18, RESOURCE 2 (out of work memory), no ALARM/GAP: compiled code = `NanoMain.Sem`.
- pargen.py (pardiff): non-tail self-calls (G5=0: the old generator).
- examples/fibrec (exp OK, sem OK), native_arm/edge/rec_deep (depth 10^6 correct, 8·10^7 status −1 on RV and A64),
  edge/rec_shapes.

## 14. HANDOFF (HALT-2, 2026-12-03, keep_round1_g5)

### Done and pushed
- A6 (§13): Par1 (lookahead, no arena rewriting), Own (self rule, defOk rule), regenerated binaries and certificates.
  Acceptance: identical code on all 27 corpus programs.
- Proofs green: Cert.Asm/All (`callsAll`), SelfInQuiet, SelfInPath, GenMain, CLean (regenerated LeanC).
- Layer-2 `ParRun.stepF` for the new Par1.
- Fuzz: G5 in fuzz_syntax, nanogen and pargen; examples and edge programs.
- G5Probe re-run, all checks and con-leche accept (§13).
- No trusted-definition change by HALT-2 (ParSpec, OwnSpec, Sem, ExprSpec untouched; HALT's are in TRUST.md).

### Helpers (Sonnet, created by the coordinator; each pushes its own branch off keep_round1_g5)
| helper | session | branch | scope |
|---|---|---|---|
| G5-B8 | session_01MfKuVbei5pMsNUKdTEgpsE | keep_round1_g5-b8 | OwnP2..30, OwnStage (`o41_sound` unchanged) |
| G5-B7L2 | session_01MfKuVajx5DtQ3d8dMb82vM | keep_round1_g5-b7l2 | ParRun*, ParTreeOK (Layer 2 + the re-parse lemma) |
| G5-B7L3 | session_01MfKuVcbGjsctsNHjUkKGV7 | keep_round1_g5-b7l3 | ParInv* up to `ParInv.parserSound` (depends on b7l2) |
| G5-B13b | (requested) | keep_round1_g5-b13b | bridge NoFuel/EmitScope/Ann self branch + downstream |

### Remaining steps
1. Merge the four helper branches into keep_round1_g5 as they go green.
   - Check after each: root `lake build` (all of it builds here; the Sail RV model is at ../deps), Main/
     `lake build Joint JointLean`, and no sorry.
2. `ROOT=1 Testing/scripts/main_checks.sh /tmp/mc` (ARM=1 too if S5's JointCloseDM builds here). Record PASS lines in
   FINAL_STATUS-style notes; then the coordinator merges.
   - Note for main_checks' fuzz step: SEED 20261203. The G5 family runs by default (NG=40).
   - `fuzz_syntax.py` needs B2_main = B2_new for G5 programs (main_checks copies the same B2).
3. Also re-run selfhost_gate.sh (main_checks runs it) after any helper touches C's source. None should: their briefs
   forbid it.
4. After G5 lands: DEPFREE's nk_fe.sh on a depfree+g5 merge (the coordinator schedules it).

### Gotchas found
- Own: C's own walk must pass its own ownership check. Don't reuse a buffer after passing it to a call (o32/o33
  first drafts). Bind `bget` reads before a consuming `bset` in the same argument list.
- Par1: v205 walks sibling links (field 7), valid only after the node is built (v5).
- `fuzz_syntax`: `^^^` is not nano syntax. `let` inside an operand is rejected by Gen (pre-existing).
- A loop's step arm without any self-call is rejected by Gen (pre-existing).
- SelfInPath hard-codes def indices; recompute with the name map (old self_S vs new) after any C change.

## 15. MAIN CHECKS on keep_round1_g5 @ 4a732719 (HALT-2, this container, `ROOT=1 main_checks.sh`)
All helper branches merged (b7l2 via b7l3, b8, b13b). Result:
```
PASS  joint        Joint + JointLean build; 8 finals depend on [propext, Classical.choice, Quot.sound]
PASS  leanchecker  leanchecker --fresh Joint, JointLean: exit 0
SKIP  arm          JointCloseDM + leanchecker --fresh JointCloseDM: S5
PASS  root         full root build; review_axioms OK: 8 theorems, axioms as pinned
PASS  selfhost     SELFHOST GATE PASSED (fix, gen, arm, cross 17x3x2, subset, ast)
PASS  fuzz_lean    8 valid + 40 G5 + 1 accepted mutant, 147 runs, FAIL 0
PASS  fuzz_qemu    qfuzz 150 programs: OK=197 REJ=80 RESOURCE=13, no ALARM/GAP
PASS  fuzz_j       gen 150: 39 ok, 111 rejected, 0 mismatches; divu/remu 344 pairs each
PASS  leanc        LeanC regenerates identically; CLean builds
SKIP  nk_lean      DEPFREE's checker, not in this tree
```
main_checks.sh fixes made while running it (it had never run to the end):
- the axiom step imported `Main.Joint`, which does not exist (the modules are `Joint` / `JointLean`), so the step
  always failed;
- the fuzz_j step never built the J → ARM translator `jarm_rv.bin`, so every case hung or crashed.

fuzz_lean's low `valid` count is pre-existing: 112 of 120 random programs put `let` inside operands, which Gen
rejects. The committed pre-G5 B2 rejects them too.

ARM (S5, keep_round1_g5 @ af046e24; differs from 4a732719 only in main_checks.sh's fuzz_j step, proofs identical).
Clean build (rm -rf Main/.lake/build), rc3, con-leche 3b37939f, no local patches:
- lakefile-arm JointCloseDM: 1383 jobs. joint_close_dm, nano_correct_dm, nano_theorem_dm use only
  [propext, Classical.choice, Quot.sound]. leanchecker --fresh JointCloseDM rc 0.
- Joint: 1045 jobs. leanchecker --fresh Joint and --fresh JointLean rc 0.
- REEXPORT=1 check_prelude.sh: tinyg.ndjson reproduced; PreludeOk ACCEPTED (2892 constants, 2500 declarations);
  PreOk true.
- JointCloseSail: not built (frozen).
=> MAIN CHECKS complete with no FAIL. Still open after merge: nk_fe.sh on a depfree + g5 merge (coordinator).

## 16. LAYOUT strictness: survey and design (WIP, keep_round1_layout, 2026-12-03 HALT-2)
Coordinator task: nano must reject what Lean's offside (layout) rules reject. Base: keep_round1_fuzzfix @ 952af5d5
(the TYPE strictness, which awaits S5 and then merges).

### Survey (Testing/nano/v2self/fuzz/layout_probe.sh: 13 probes, 8 GAPs = nano accepts, Lean rejects)
Two Lean rules, both plain column checks (Lean/Parser: `checkColGt`, `many1Indent` = `withPosition` + `checkColGe`):
- **R1 (colGt against the command)**: inside a def, a token that starts a line at a column ≤ the column of the def's first
  token (`def`, or its `@[…]` / `private` prefix) ends the def's term in Lean wherever an application argument or
  a match alternative's right-hand side continues. GAPs: an application argument (call or prim) at column 0, or at an
  indented def's own column; an arm's right-hand side at column 0; an arm `|` at column 0. Parentheses reset the
  position (`( h\na )` is fine in Lean). Lean accepts `then`, `else`, an infix operator, a let body and a fuel def's
  arms at column 0.
- **R2 (many1Indent of match alternatives)**: every later `|` of a term-level `match` must be at a column ≥ its first
  `|` (also inside parentheses; also an inner match's arms against the inner first `|`). GAPs: `| 1 => 2\n | _ => 3` with
  the second `|` left of the first; nested matches likewise. A `|` right of the first is fine.

### Proposed rules (only reject more)
- **R1' (simple, narrower than Lean)**: in a def, every line's first token (outside comments) is at a column > the def's
  first-token column, except the next def's own header. This also rejects Lean-valid `then` / `else` / operators /
  fuel-def arms at column 0, which no existing program writes: self_S, self_A, examples, edge, align kernels and nk
  (26 files, scanned 2026-12-03) have no line of a def body at or left of the def's column.
- **R2**: per term-level match, the arms' `|` columns are ≥ the first arm's `|` column (match nesting by parentheses
  and by greedy inner matches, exactly as Dsg desugars them).

### Design
- Columns: LexSpec / Lex2 drop trivia today. Plan: a pre-pass on the raw bytes, `layOk : List UInt8 → Bool`
  (trusted spec in a new Nano/Lexer/LaySpec.lean, a conjunct of `LexesD`), and its C twin run before `s10`.
  It tracks the line start and the column of every non-trivia token (skipping `--` and nested `/- -/`), the current
  def's first-token column (a line starting with `def` / `@[` / `private`), the paren depth, and a stack of open
  matches (paren depth, first-`|` column); a `|` belongs to the innermost open match at its depth; `)` closes the
  matches opened inside it. R1': a line-start token at column ≤ the def column that is not a def header → reject.
  R2: a `|` left of its match's first `|` → reject.
- Alternative (smaller trusted surface, larger change): Lex2 emits line-start columns as token annotations and Dsg
  checks R2 where it already matches arms. Rejected for now: it changes the token stream that every parser proof sees.
- Proofs: the C pre-pass against LaySpec (a byte scanner, like Lex2Sound but without tokens); the headline statements
  are unchanged (pOf gains a conjunct, like numOkP).
- Generator: fuzz_syntax already indents after every line break past every `match` / `|` column (first-line prefix
  included since 56b54fd3), so its programs satisfy R1' and R2; add a mutant family that breaks R1'/R2 on purpose.

### State at the 23:55 UTC timebox (handoff)
- Done: the survey (layout_probe.sh) and a REFERENCE spec `Nano/Lexer/LaySpec.lean` (`layOk`, R1' + R2, a byte scanner
  with codepoint columns), NOT wired into `LexesD` / `pOf` and with no C twin yet. Runner:
  `lake env lean --run Testing/nano/v2self/fuzz/laycheck.lean FILES…` (ok / REJ per file).
- Validated: rejects all 8 GAP probes; accepts the 26-file corpus (self_S, self_A, examples, examples_syntax, edge,
  align kernels, nk) and all 149 Lean-valid fuzz_syntax programs of seed 20261203 (main_checks' fuzz_lean set).
  Rejects the Lean-valid probes R1' is meant to narrow (an operator / `else` / `then` / let body / fuel arm / match
  scrutinee / parenthesized continuation at or left of the def's column).
- Lean subtleties the spec encodes (each found on the fuzz set): a doc comment's opener is followed by skipped
  whitespace, `--` lines and plain block comments before its body (`/-- -- x -/ y -/` is ONE comment, as lean_check's
  `strip`); a line-starting doc comment is the def's first token (Lean's declModifiers); only the header token that
  starts its line sets the def column (`@[inline] private def`).
- Next: (1) the C twin of `layOk` as a pre-pass in the driver (`m := … s10 x` gated on it) and its regeneration +
  acceptance; (2) wire `LaySpec.layOk` into `DsSpec.LexesD` (TRUST.md entry: trusted-definition change); (3) the proof
  C pre-pass = `layOk` (a byte scanner like Lex2Sound; `go` is fuel-recursive, one byte per step at least); (4) add
  layout_probe.sh to main_checks' fuzz_lean step (GAP 0) and a mutant family in fuzz_syntax that breaks R1'/R2.
