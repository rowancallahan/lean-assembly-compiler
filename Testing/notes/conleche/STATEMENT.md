# The main theorem on con-leche's current meaning: old and new
**State 2027-01-01: shown to the owner; the coordinator reports a yes to the wording (00:45 UTC). Points 4 to 6 below were added after that.** The Lean text is copied from the files. To compare with all earlier forms: `Testing/notes/THEOREM_VERSIONS.md` (branch `keep_round1_targets`).

## The question
Is this what you want to have proved? If yes, it becomes `nano_theorem`, and the theorems under "Theorems that go" are dropped. Nothing is dropped before.

## In plain words (RISC-V; ARM and x86-64 are the same with their machine)
| | Old | New |
|---|---|---|
| **Given** | nano accepts the text `src`; `o` is its list of definitions | the same |
| | con-leche's checker accepts the prelude | **the prelude has a model** (that the checker's "yes" gives this is a theorem beside it) |
| | the prelude has what nano's terms need (a yes/no test) | the same |
| **Then** | there is a model that we built | **the prelude and the program have a model**, in con-leche's own sense of the word |
| **For each run** | the compiler gives `compiled`; the start is correct; the work memory is enough | the same, word for word |
| **there is an output** | and in OUR model, `m input` means it | **and in EVERY model, `m input` means it** |
| | if it fits the output block, the machine ends with it there | the same, word for word |

* **"Model"** is con-leche's `IsModel`: each name has a set as its value; the value lies in the set of its type; a definition has the value of its text; recursion follows its rules.
* **Why both halves are needed.** "In every model" alone would be empty if there were none. "There is one" alone would leave open whether it is a strange one.
* **What a model leaves open does not matter for the output:** two models may differ elsewhere, but `m input` is the same byte list in both.

## Side by side
**New**
```lean
theorem nano_theorem_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.riscv startState call out finishState))
```
**Old** (today's green version)
```lean
theorem nano_theorem_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.riscv startState call out finishState))
```
**The new theorem's own words**, all of them:
```lean
def Consts (pre : Array Declaration) (o : List (String × X × X)) : ConstantInfo → Prop := (· ∈ constantsOf (pre.toList ++ Close.progDecls o))

def MainIs {V : Type w} [SetTheory V] (model : Name → List Nat → V) (input out : List UInt8) : Prop :=
  Expr.eval model (Level.assign [] []) σ₀ ρ₀ (.app (.const (nm "m") []) (encL input)) = Expr.eval model (Level.assign [] []) σ₀ ρ₀ (encL out)

structure PreludeOk (V : Type w) [SetTheory V] (pre : Array Declaration) : Prop where
  model : ∃ model : Name → List Nat → V, IsModel V model (· ∈ constantsOf pre.toList)
  ok : Close.preludeOkB pre = true
```
* `Consts`: the constants of the prelude and of the program's definitions.
* `MainIs`: the term "`m` applied to the input bytes" and the term "the output bytes" are the same set.
* `PreludeOk`: the prelude has a model, and the test on it says yes.

**The old theorem's words** that go:
```lean
def DenotesMainV {V : Type w} [SetTheory V] {env : Env} (M : Model V env) (inp v : List UInt8) : Prop :=
  ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x Y, Denotes M.cval env φ ρ (encL inp) x ∧
    Denotes M.cval env φ ρ (encL v) Y ∧ Denotes M.cval env φ (push x ρ) (tr mainX) Y

structure EmittedModel (V : Type w) [SetTheory V] (envPre : Env) (o : List (String × X × X)) where
  kf : Nat
  M : Model V (Close.envClose envPre kf (Close.renameProg o))
  params : CvalParams M
  defs : ∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
    Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val)
      (M.cval (trName d.1) φ)
  sep : ∀ (b b' : List UInt8), b.length < 2 ^ 64 → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V),
    Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (encL b) Y →
    Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (encL b') Y → b = b'

def EmittedModel.MainDenotes {V : Type w} [SetTheory V] {envPre : Env} {o : List (String × X × X)}
    (S : EmittedModel V envPre o) (input out : List UInt8) : Prop := DenotesMainV S.M input out

structure PreludeOk (pre : Array Declaration) (envPre : Env) : Prop where   -- Bridge.Close.PreludeOk
  acc : Cached.checkDecls .verified closePins pre = .ok envPre
  ok : PreOk pre = true
```

## Six things to know
1. **"Different outputs mean different things" stands beside the theorem now, not in it.** It was the field `sep`. The theorem `out_unique` (below) says it for EVERY model. I would leave it beside: with it inside, the theorem has one more line to read.
2. **The machine half changes too, but not by this.** `StartCorrect` and `Finishes` keep their names and get new contents from the repairs in `SPEC_DIFF.md` (the run ends when it first arrives at the return address; that address need not be empty). That is a question of its own.
3. **The general theorem** `nano_theorem` (any machine, any correct compiler) still has the condition `NoCap src input`. For the three processors it is proved away. I propose to read the three, not the general one.
4. **A program with `UInt8`:** the theorem speaks of the program as nano's rules read it, and they read a byte as a `UInt64` below 256. So here `m` is not word for word the `m` that you wrote. That is so in the old form as well; the move does not change it. Input and output are real byte lists in both. What closes this gap is the proof tool, one theorem for each program.
   **To close it in the general theorem** there are two ways (not begun; the hours are a guess of my own working time):
   * *nano's table carries Lean's own `UInt8` terms.* Then `m` is the user's `m`. It needs new rules in nano's evaluation (`Ev`) and for each `UInt8` operation a fact in the prelude and its step in the bridge. 15 to 25 hours.
   * *A theorem "masked reading = `UInt8` reading" for all programs.* `Testing/rflcheck/Typed.lean` (branch `keep_round1_rflcheck`, in work) has this for typed terms. Missing: that every accepted text gives such a typed term. 6 to 10 hours. But its `UInt8` reading is in Lean's types, not in con-leche's sets, so the main theorem would get a second sentence and not a better first one.

   The second is easier, the first closes the gap in this theorem.
5. **Can `MainIs` be true through a meaningless value?** `Expr.eval` gives every term a set, also one without a meaning: as a rule the empty set. So "never" would be too strong; a model may even use the empty set for the empty list. What is proved: no set is the value of two outputs (`value_once`, from `out_unique`), so such a value can stand for one output at most.
   I planted a version of `MainIs` with a meaningless application on both sides: **the main theorem still holds for it, and only `out_unique` refuses it.** So read `out_unique` together with the main theorem.
6. **One assumption stays that nobody can remove:** that there is a set theory `V` at all (`[SetTheory V]`: con-leche's axioms of set theory, with a tower of universes). It follows from no proof in Lean. con-leche makes the same assumption, and so did the old theorem.

## Why change
* **It says more.** Before, one had to trust that the model we built is a sensible one. Now nothing depends on it.
* **It is less text of ours.** con-leche's own words stand where `EmittedModel`, `CvalParams`, `envClose` and `kf` stood.
* **It can be checked from outside.** The prelude is the export of one Lean file, and the original `con-leche` program accepts it.
* **What we pay:** Lean 4.37 for all, and Kraken's new version for x86-64 (`KRAKEN.md`).

## What to read in con-leche
1410 lines in all, 130 of them in the file that matters most. The list is computed from the statement (`Testing/denotes_real/statement_words.lean`), so nothing is left out but Lean's own library.

| File in con-leche (80cb2127) | Lines | What |
|---|---|---|
| `ConLeche/IsModel.lean` | 88-89, 91-93, 97-101, 103-106, 108-112, 116-119, 121-130, 132-136, 138-154, 156-157, 159-160, 162-184, 188-189, 191-198, 200-216, 218-233, 235-239 | **the heart:** `eval`, `constantsOf`, `ModelOf`, `IsModel` |
| `ConLeche/SetModel/Ops.lean` | 39-42, 44-47, 238-241, 244-247, 249-250, 252-253 | the set of a function and of a function type (`lamV`, `piV`) |
| `ConLeche/SetTheory/Core.lean` | 62-74, 76-93, 95-133 | the axioms of the set theory `V` |
| `ConLeche/Kernel/Expr.lean` | 26-45, 51-76, 122-123, 138-144, 146-156, 188-189, 367-495, 893-999, 1338-1340, 1355-1359, 1366 | the terms |
| `ConLeche/Kernel/Name.lean` | 19-39, 45-61, 110-112, 114-115, 117 | names |
| `ConLeche/Kernel/Level.lean` | 22-33, 444-447, 449-464, 488-495 | universe levels and their value |
| `ConLeche/Kernel/Env.lean` | 117-122, 124-156, 158-175, 177-187, 215-218, 220-228, 230-276, 337-361, 363-374, 376-379, 381-417, 476-478, 480 | the kinds of declarations and constants |
| `ConLeche/Kernel/Inductives/IotaEq.lean` | 31-37, 39-46, 48-53, 55-68, 72-75, 77-83, 85-104, 106-111 | the equation of a recursor rule |
| `ConLeche/Kernel/ExprOps.lean` | 24-40, 672-692, 848-851, 853-856, 858-861, 879-885, 1142-1156, 1158-1161, 1167-1168 | operations on terms |
| `ConLeche/Kernel/Basis/Names.lean` | 17-18, 20-21, 23-24, 26-27, 29-30, 32, 34-38, 40-41, 43-44, 46-47, 49-50, 52-53, 62-63, 65-67, 69-70, 91-92, 94-95, 102-103, 109-110, 112-113, 115-116, 118-119, 121-122, 155-156 | fixed names of Lean (`Nat.zero`, `List.cons`, ..) |
| `ConLeche/SetTheory/Derive/` | Empty: 24-28, 30-31; Graphs: 32-34, 73-77, 107-109, 137-141; Pair: 25-26, 55-56; Pt: 44-46, 68-69, 98-99, 108-110, 141-143; Sep: 25-29; Sigma: 35-37, 40-43; Tg: 39-43; TypeU: 57-58, 60-61, 196-198; Univ: 34-35 | small sets built from the axioms: pairs, functions, the proof point, the universes |
| `ConLeche/Kernel/` | Basis: 37-43, 52-54, 56-59, 61-77, 161-163, 165-173, 175-180, 182-187, 189-192; Basis.Builder: 38-39, 41-42, 44-45, 47-48, 50-51, 53-55, 57-58, 60-61, 63-64, 66-67, 69-70, 72-73, 82-85, 87-90, 92-94, 96-98, 100-103, 105-106, 108-109, 111-112, 114-117, 119-121; Basis.Empty: 21-23, 25-32, 34-35; Basis.Eq: 21-26, 28-34, 36-40, 42-59, 61-62; Basis.False: 37-39, 41-48, 50-51; Basis.Nat: 21-22, 24-26, 28-30, 32-34, 36-37, 39-44, 46-65, 67-68; Basis.Quot: 28-30, 32-36, 38-42, 44-45, 47-53, 55-56, 58-64, 66-83, 85-88, 90-94, 96-111, 113-126, 128-129, 131-133; Canon: 31-33 | the shape of Lean's quotients, which a constant of that kind must have |

## What the statement still rests on that is ours
| Part | Lines | Where | If it were wrong |
|---|---|---|---|
| `emitXs`: which text is a program, and its terms | 6095, 2071 of them the list of Lean's names | `Nano/Lexer`, `Nano/Parser`, `Nano/Expr/ExprSpec.lean` | the theorem would speak of another program than the text. That the terms are Lean's is tested, not proved |
| `Close.progDecls`: the program as con-leche definitions, with `tr` (terms, names) and `Gen.genDef` (loops as `Nat.rec`) | 175, with `encL` | `bridge/Bridge/Real/Tr.lean`, `Bridge/Gen/Prog.lean`, `Bridge/Close/Rename.lean`, `Every.lean:24-26` | the same. No theorem says that a loop's `Nat.rec` is what Lean makes of the recursive def; as before |
| `encL`: bytes as a term | 10, with its helpers | `bridge/Bridge/Real/NanoDen.lean:17-37` | input and output would mean something else. It is short: read it |
| `Close.preludeOkB`: the Bool on the prelude | 935 | `bridge/Bridge/Close/PreludeOk.lean` and what it uses | nothing false could be proved: it is only a condition. If it were always false, the theorem would be empty; the test `check_preludeok437.sh` guards that |
| the machine side: `CompileCorrect`, `StartCorrect`, `Finishes`, `NoCap`, .. | 333, and the model of the machine | `Spec/`, `Nano/Main/SemCore.lean` | unchanged by this move |

## What was in the old statement and is not in the new one
| Old | Now |
|---|---|
| `EmittedModel.defs` (each def has the value of its body) | a clause of con-leche's `IsModel` |
| `EmittedModel.sep` (different outputs have different values) | the theorem `out_unique`, for every model |
| `EmittedModel.params`, `kf`, `envClose`, `envPre` | gone |
| "con-leche accepts the prelude" as a condition | the condition is "the prelude has a model"; that acceptance gives it is the theorem `preludeOk_of_accepted` |

```lean
theorem out_unique (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) {model : Name → List Nat → V} (hM : IsModel V model (Consts pre o))
    {input out out' : List UInt8} (hlen : out.length < 2 ^ 64) (h : MainIs model input out) (h' : MainIs model input out') : out = out'

theorem preludeOk_of_accepted (V : Type w) [SetTheory V] {cfg : Cached.Config} (hv : cfg.mode = .verified) (ha : cfg.allowAxioms = false)
    {pins : List NatOpPinSet} {pre : Array Declaration} (acc : (Cached.checkDecls cfg pins pre).isOk) (ok : Bridge.Close.preludeOkB pre = true) :
    PreludeOk V pre
```

## Theorems that go
I propose to drop these; each says no more than a theorem that stays.
| Goes | Stays |
|---|---|
| `nano_close`, `nano_close_loaded` and their forms `…_ck`, `…_ckN` with fuel; `joint_close_dm` | `nano_theorem`, `nano_theorem_loaded`. One thing was only in the old ones: the output is the value `v` of nano's own rules (`Ev`). It is the lemma `out_exists` now |
| `nano_correct`, `nano_correct_loaded`, `nano_correct_dm` | the same theorem in another form: `nano_theorem…` |
| `nano_correct_lean` | is `nano_theorem_lean` |

The others keep their names and get the new wording: `nano_theorem_rv`, `nano_theorem_dm`, `nano_theorem_compiled…`, `nano_theorem_types`, `nano_outcome…`. `nano_stop…` speak of the machine only and do not change.

## How far it is
* Checked by Lean 4.37 on the version before `UInt8` (`lean437.patch`): all these statements with their proofs, for RISC-V, ARM and x86-64. Axioms: the three usual ones, and for RISC-V those of the official Sail model.
* On the version with `UInt8` and the list forms (7c6dc6945): the meaning half (`bridge/`, 725 steps) builds, `Main/` and the processors are in work. The texts above do not change by it; what `emitXs` accepts grows.
* The test on the prelude is true on the real export and false on two damaged ones (`check_preludeok437.sh`).
* Open: the build files of `Main/`, `Main/Side`, `headline_statements.txt`, the gate.
