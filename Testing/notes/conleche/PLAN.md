# Moving to con-leche's current meaning: the plan
**State:** a plan with three small trials, for the owner to decide. Nothing in nano is changed. con-leche here is `leanprover/con-leche` 80cb2127 (2026-12-29, Lean 4.37.0). Ours today: 3b37939f (2026-10-10).

## In short
* The new theorem says more and needs less text. **In every con-leche model of the prelude and the program, `m input` denotes what the output denotes, and the machine writes that output; and such a model exists.** Today it says: there is a model that we built, in which this holds.
* `EmittedModel`, `MainDenotes`, `DenotesMainV`, `CvalParams`, `envClose`, `kf` leave the statement. In their place stand con-leche's own `IsModel` and `Expr.eval`.
* To read the statement one needs 35 modules of con-leche (8,055 lines); the document to read is `ConLeche/IsModel.lean` (298 lines).
* The bridge is redone on `eval`, not proved through the old meaning: the old and the new package cannot be loaded together (same namespace, other Lean version).
* Lean 4.37 is needed: `IsModel` came on 2026-11-19, two days after con-leche had moved to 4.36. No commit with `IsModel` builds on 4.35.

## 1. The statement, old and new
Old (`Main/Joint.lean`, shortened):
```lean
theorem nano_theorem … (h : emitXs src = .ok o ∧ PreludeOk pre envPre) :
  ∃ S : EmittedModel V envPre o, ∀ compiled input startState call, (…run…) →
    ∃ out, S.MainDenotes input out ∧ (out.length ≤ call.outputLength → ∃ finishState, Finishes …)
```
New (proposal; the hypotheses about the run and the machine side stay word for word):
```lean
/-- the prelude's constants and the program's -/
def Consts (pre : Array Declaration) (o : List (String × X × X)) : ConstantInfo → Prop := (· ∈ constantsOf (pre.toList ++ program o))

/-- in `model`, `m input` and the byte list `out` are the same set -/
def MainIs (model : Name → List Nat → V) (input out : List UInt8) : Prop :=
  Expr.eval model φ₀ σ₀ ρ₀ (.app (.const `m []) (bytes input)) = Expr.eval model φ₀ σ₀ ρ₀ (bytes out)

theorem nano_theorem … (h : emitXs src = .ok o ∧ PreludeOk pre) :
  (∃ model, IsModel V model (Consts pre o)) ∧
  ∀ compiled input startState call, (…run…) →
    ∃ out, (∀ model, IsModel V model (Consts pre o) → MainIs model input out) ∧
      (out.length ≤ call.outputLength → ∃ finishState, Finishes …)
```
| Today | Then |
|---|---|
| `EmittedModel.defs`: each def has the value of its body | falls away: `ModelOf`, clause for definitions |
| `EmittedModel.params` (`CvalParams`) | falls away: a model takes the level values, not an assignment of names |
| `EmittedModel.sep`: different outputs denote different sets | not a clause of `IsModel` and not a consequence of it alone. It follows from the prelude's theorem `bool_sep`. It becomes a lemma for every model, `out_unique`, beside the main theorem |
| `EmittedModel.kf`, `envClose` | fall away: the statement names no environment |
| `DenotesMainV`: three `Denotes` with an `∃ x Y` | one equation between two `eval` |
| `encL`: our term for a list of bytes | con-leche has it: `byteLitData b` is `Array.mk` of exactly this list. `bytes` can be defined as that part of it |
| `tr`, 8 lines: nano's term to con-leche's term | stays, one line for each form. The binder data go. A `let` can become con-leche's `letE`; today it is a redex |
| `program o`: a loop on `Nat` as its `Nat.rec` | stays (`Gen.genDef`). It is the largest piece of our own in the statement |

**A decision for the owner:** `h` can ask for "con-leche's checker accepts the prelude" as today, or directly for "the prelude has a model". The first is a fact that one can run. With the second, the statement does not import the checker (230,000 lines) at all.
I propose the second for the main theorem, and the first as a corollary by con-leche's `model_exists`.

## 2. The bridge: 207 files, 41,793 lines
| Part | Lines | What happens |
|---|---|---|
| files that never mention the meaning (names, shapes, loops, types as terms) | 27,090 | reused. 19 of them (3,589 lines) carry binder data: that argument is deleted |
| files that mention it, mostly through a few lemmas | about 8,400 | reused; names and signatures change |
| the core: `Loop`, `NTr`, `Ite`, `Engine`, `Engine2`, `PCases`, `Sep`, `DefThm`, `CasesStep`, `RecFold`, `Transfer`, `Extend`, `Final`, … | about 6,300 | rewritten on `eval`. My guess is that half of it remains: `eval` is a function, so the existence of a value and its uniqueness need no proof any more |
The last two rows are a rough split by how often a file names the meaning.

**Why "every model" is possible.** The whole bridge takes three kinds of facts from a model: `mem` (6 places), `eq_equality` (12), `false_empty` (3). All three follow from `IsModel`: the first is its clause, the other two are con-leche's `IsModel.eq_eqv` and `IsModel.false_empty`. So nothing depends on how the model was built.
Our helper constants (`k.…`, `ite_…`) are added to a given model inside the proof. The values of the old terms do not change by that, so the result holds in the given model.

**Order inside:** first a small layer with the old lemma names over `eval` (`Denotes … e x` as `eval … e = x`), so that the files come over one by one; at the end the layer is removed. The old package is not needed for this.

**Trial 1 (`Steps.lean`, next to this file; 102 lines, no `sorry`, the three usual axioms):** on the current con-leche, adding a def to a model (`IsModel.addDef`), a stored equation in any model (`transfer`), and `let` (`beta`). Today `Extend.lean` and `Transfer.lean` have 332 lines, for more cases.

## 3. Lean 4.37
| Trial 2 and 3: unchanged sources on 4.37.0 | Result |
|---|---|
| nano's language, its rules and `eval_emit` (77 modules, no machine) | builds after 2 changes of one line (`Lex2Sound`, `MainTyP`) |
| con-leche's part for the statement and its lemmas | builds in 77 s |
| ARM model (DeepMind, b0f729a) | builds, 71 s |
| x86-64 model (Kraken, 120924f9) | **does not build**: a proof in `Kraken/Layout.lean`, and one of its test files |
| RISC-V model (Sail) | builds, 253 s |

**Kraken:** the official project is on 4.37.0 since 2026-12-15 (c5bd5ffdd). In the files that we use (12 then, 16 now), 922 lines are new and 404 gone since our pin, 492 of the changes in `X64/Semantics.lean`. So the move brings another x86-64 meaning, and our x86-64 proofs follow it. It is a change of what we trust: the owner decides, and sees the differences first.
Proposal: RISC-V and ARM go first, x86-64 follows as a step of its own. Its theorem is a separate build today, so it can stay on the old version until then.

Not tried: the proofs about the code generator and the machines, the certificates of the compiler's own source, and `Nano.Expr.SrcFacts` (13 GB). The model sources must not be edited by hand: if one does not build, we need a version made for 4.37 or a compiler option, and the owner decides.
One toolchain is needed for all targets, because the theorem for each machine puts con-leche and the machine model into one file.

### Trap in Lean 4.37: `decide` on `∀ c ∈ list` over `UInt64` never ends
The new instance `UInt64.instDecidableForall` tries all 2^64 numbers and wins over the list's instance. Remedy, in the file: `attribute [local instance 2000] List.decidableBAll`.

## 4. The prelude
* `PreludeOk.acc` becomes `(checkDecls cfg natOpPinSets pre).isOk`, with `cfg.mode = .verified` and `cfg.allowAxioms = false`. `closePins` is only our name for con-leche's `natOpPinSets` and can go.
* What the main theorem gives: `model_exists` turns this into `∃ model, IsModel V model (· ∈ constantsOf pre.toList)`. `main_json_model` says the same of a run of the `con-leche` program on a file.
* `PreOk` (a Bool: "the prelude has these definitions and theorems") stays, and gets one more part: `constAvoids`, no constant of the prelude mentions a name of ours.
* `closePre` puts a stream together from an export, minus `m`, plus seven theorems (`preludeX`). Proposal: write the seven into `TinyG.lean` and leave `m` out. Then the prelude is the plain export of one Lean file, and anybody can check it with the original `con-leche` program. The export must be made anew with 4.37 in any case.

## 5. Steps
Each one builds and is a commit of its own.
1. **Lean 4.37, nothing else.** Only what does not import con-leche: `Nano/` and the RISC-V and ARM proofs. The old con-leche is for 4.35, so the main theorem is missing on this branch until step 5.
2. **The prelude as one export with 4.37**, checked by the new `con-leche`; `PreOk` on the new types.
3. **The core on `eval`**: adding constants, stored equations, `ite`, pairs, loops.
4. **The rest of the bridge**, then `close_prog` for every model.
5. **The statements**: `Joint`, `JointAccept`, `JointLean`, `JointTypes`, `CleanStop`, the files for each machine; pins, `headline_statements.txt`; comparison of old and new for the owner.
6. **x86-64** on Kraken's version for 4.37.
7. **Everything else**: `leanchecker`, `lake comparator`, the proof tool, all tests; the old pin is deleted.

**Step 1 is done** on the gate sha de441779a, except for one table (below); the changes are in the tree since this branch took in the work on Lean 4.37.
* **Builds on 4.37:** all of `Nano/`, the certificates of the compiler's own source, the RISC-V proof (root package) and the ARM proof (`lakefile-arm.toml`, on nano's own build). Axioms of the 8 review theorems as pinned, `C_correct_native_release_armDM`: the three usual ones. Models and `Spec/` untouched, no compiler option, no sorry. x86-64 not tried.
* **17 proof files changed**, 38 lines new, 21 gone. Three causes: `simp` closes a goal that a `decide` closed after it (7 files); **a new instance in Lean, `UInt64.instDecidableForall`, decides `∀ c ∈ list` by trying all 2^64 numbers**, so 6 files give the list's instance priority; one loop of 2,049 steps is too deep for the kernel and is two short loops now. The other changes: `BitVec.clz` is defined in another way, a `split`, a `simp`.
* **Time:** 497 modules that both logs have: 14,804 s on 4.35, 13,219 s on 4.37 (sum over modules; the load of the machine was not the same). **Memory:** `Cert.Defs133` 13.0 GB, `CLean` 10.3, `SrcLink.Chk42` 9.0, `CExpr` 8.8, `SrcFacts` 7.8.
* **B2.bin** is the same as before, byte for byte, and reproduces itself. **It must not stay so:** nano knows Lean's own names at the top level, and a program may not define them. Lean 4.37 has 20 new ones, 13 that a program can write (`mixHash32`, `getObjTagNat`, ..). With the old table nano takes `def mixHash32 ..`, and Lean 4.37 refuses it.
  So `names/gen_names.sh` must run with 4.37; that changes the compiler's text, B2 and all certificates. It is best done once, on the version with `UInt8`. Until then the step `generated` fails on this branch (`names:in lean-toolchain`), and it should.

**Step 2, the prelude, is done as a file** (`NanoPrelude.lean`, in the patch): `TinyG.lean` passes Lean 4.37 without a change; the seven theorems of `preludeX` stand behind it as ordinary Lean. The original `con-leche` program accepts it as an export (2,539 declarations, 0.25 s) and also **straight from Lean's compiled file, with no export tool between** (67,532 declarations with Lean's core, 16 s). Open: `PreOk` on the new types; it belongs to step 3.

**A second name that follows the Lean version:** the term check on 4.37 finds 1,232 definitions with another term than nano's, all for one reason: Lean's instance for `==` on `UInt64` was private (`_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`) and is public now (`instLinearOrderPackageUInt64`). One word in `ExprSpec.beqInstU` must change, and the files generated from it.

**Step 3, the core, builds, and with it all of `bridge/`** (on the gate version, without `UInt8`; in the patch). No sorry, no compiler option, con-leche untouched; `close_prog` and `Model.of` use the three usual axioms.
* **How:** `Bridge/Sem.lean` keeps our relation `Denotes` as a thin layer and proves that it is con-leche's `eval` (`Denotes.eval`), and that every con-leche model of a stream that passes the Bool `envOk` is a model for the bridge, with the same values (`Model.of`). So most files changed by a few lines only. Nothing imports the old checker any more.
* **`close_prog` now starts from any model of the prelude** instead of "con-leche accepts it", and says that the prelude's values stay.
* **One argument is new** (`Loop.lean`: `tele_pt`, `out_same`): a function outside its domain is empty, but the proof point if the function is the proof point. The loops need that both sides agree there too.
* **In every model, and there is one** (`Close/Every.lean`, `Close/Order.lean`; only con-leche's own `IsModel` and `Expr.eval` in the statements, no fuel, no `Denotes`). `src` is accepted with the defs `o`, `pre` passes `preludeOkB`:
  * `every_model`: in ANY model of `pre ++ progDecls o`, every run of `o` from `inp` to `out` gives `eval (m inp) = eval (out)`, and different byte lists have different values (one of them shorter than 2^64);
  * `some_model`: ANY model of `pre` becomes a model of `pre ++ progDecls o`, unchanged at every name outside the program.
  * Why it holds: a def has the value of its body, and the stored body mentions only the prelude and EARLIER defs (`genVal_order`, proved for every accepted program).
  * `progDecls` has the STORED value of a loop, a `Nat.rec`, not the source's `Nat.casesOn` with a self-call, as before.
* **`preludeOkB`** (a Bool: `PreOk`, the names that are used exist, and no constant of the prelude mentions a name of the program's kind) **holds on the export of `NanoPrelude.lean`** with the new instance name (a test by evaluation, `PreOk437.lean`, 10 s); it is false for two damaged exports. The test was needed: a first version was false on the real prelude, because Lean's library contains texts, and then the theorems say nothing.
  The new name is a patch of its own (`instance_name437.patch`): with it three bridge files stop, as they should, because the name must also be in `ExprSpec.reserved`, so in the new names table.
* **Gone:** the test route with one prelude and proof per program (`Gen/KDs`, `Gen/KDec`), the old `ModelExists2`, `Close/Prelude`, `Close/Inst`. `Testing/denotes_real/kdec`, `CloseE2E.lean`, `PreRoots.lean`, `check_prelude.sh` and parts of `Main/` still name them: step 5 and 7.
* **Open then, done since:** `UInt8`, the names table with the instance name (step 4 below); the statements in `Main/` (step 5).

**Step 4, the move onto the version with `UInt8` and the list forms (7c6dc6945): done for the meaning half.**
* `bridge/` builds (725 steps), with one change: two new kinds of value in `Order.lean`. `Main/` builds with `lake build` (2,534 steps), on build files for Lean 4.37 and con-leche 80cb2127.
* **Names table** made with Lean 4.37, and everything generated from it. The compiler reproduces itself: B2.bin 719,128 bytes. The instance for `==` on `UInt64` has its public name everywhere, and it is a reserved name (`ExprSpec.reserved`); nano's own table refuses it, which `fixed_bad` proves.
* **nano's terms against Lean 4.37's own** (`terms.py fast`): 2,982 programs, 14,103 definitions, 0 different; 12,735 falsified ones, all noticed. Programs with `UInt8`, structures or `Bool` are not compared (14 programs), because there the terms differ on purpose.
* `preludeOkB` is true on the real export, without the extra patch now.
* **Witnesses:** `Main/JointWitness.lean` (a wrong output is refused in every model; a prelude that contradicts itself is refused; the output is the same in all models). `Testing/startwitness/EndRv.lean`, in the new wording: all conditions of the RISC-V theorem hold together, for every program that nano compiles.
* **The gate needs no extra programs:** the `leanexport` and `con-leche` that come with Lean 4.37 make the same export of the prelude, bit for bit, and accept it.

**Step 5, a draft:** the new statements stand in `Main/` of the patch; old and new side by side: `STATEMENT.md`. Not approved yet, The text for the owner: `STATEMENT.md`.

**Step 6, x86-64 on Kraken's new version: done in the patch**, before step 4. What changed in Kraken's meaning, and what is open: `KRAKEN.md`.

**Base:** the version with `UInt8` (e82e9bbe4), once it is green. It changes 44 bridge files, but only 285 lines, all but a few in the part that is reused.
**Who waits:** steps 1 to 3 disturb nobody. From step 4 on, nobody else should change `bridge/` or `Main/`. Until step 7 is merged, the others go on with the old version; their changes to `Nano/` come over by a normal merge.
**The main risk** is step 1: our proofs about the machines on 4.37, and Kraken's new meaning for x86-64. I would do step 1 first.

## 6. Is it the same meaning?
For what nano writes, yes, with one difference that has no effect. Read off the definitions, not proved.
* **Functions.** Before, a mark at each binder said whether it is about data or proofs; nano always wrote "data". Now the value decides: a function that gives the proof point everywhere is itself the proof point. No type of data contains the proof point, so the two differ only for functions on an empty type. nano has no empty type.
* **A name that is not declared** had no meaning before; now it has whatever the model gives it. So the theorem is about the program only if all names are declared. `PreOk` checks this for the prelude, and `program o` contains the program's. It is worth a lemma: "every name in `m input` and `bytes out` is one of `Consts`".
* **A model gives a set to every name**, also to those outside `Consts`. This is harmless: the theorem speaks of terms in `Consts` only.
* **`let`**, application, numbers and constants read the same. Projections, texts and byte arrays as literals do not occur in nano's terms.
* **What it does not change:** that nano's terms are what Lean makes of the text is still tested, not proved (`TERM_CHECK.md`).

## Decisions for the owner
1. The statement "in every model, and there is one" instead of "there is a model".
2. The prelude hypothesis: "has a model" in the main theorem, "is accepted by con-leche" as the corollary.
3. The prelude as the plain export of one Lean file.
4. x86-64 on Kraken's new version, as a step after the others.
5. The base (with `UInt8`), and that `bridge/` and `Main/` are closed for others from step 4 on.
