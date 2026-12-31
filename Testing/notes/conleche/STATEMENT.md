# The main theorem in con-leche's current meaning: old and new
**State: a draft for the owner, not approved.** The text below is copied from the files. The draft is in `lean437.patch` (this folder), on the version without `UInt8`. All its files are checked by Lean 4.37; nothing in `Spec/` is changed.

## In short
* **Old:** there is a model that we built, and in it `m input` means the output.
* **New:** in EVERY con-leche model of the prelude and the program, `m input` means the output; and there is one.
* The conditions about the run and the promise about the machine are the same, word for word.
* The meaning is only con-leche's own: `IsModel` and `Expr.eval` (`ConLeche/IsModel.lean`; the exact list is below).

## New
```lean
def Consts (pre : Array Declaration) (o : List (String × X × X)) : ConstantInfo → Prop := (· ∈ constantsOf (pre.toList ++ Close.progDecls o))

def MainIs {V : Type w} [SetTheory V] (model : Name → List Nat → V) (input out : List UInt8) : Prop :=
  Expr.eval model (Level.assign [] []) σ₀ ρ₀ (.app (.const (nm "m") []) (encL input)) = Expr.eval model (Level.assign [] []) σ₀ ρ₀ (encL out)

structure PreludeOk (V : Type w) [SetTheory V] (pre : Array Declaration) : Prop where
  model : ∃ model : Name → List Nat → V, IsModel V model (· ∈ constantsOf pre.toList)
  ok : Close.preludeOkB pre = true

theorem nano_theorem (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))
```

## Old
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
  /-- **separation**: byte lists shorter than `2^64` whose encodings denote the same set are equal (from the
  prelude's stored `bool_sep : (false = true) → False` and its equations; `Close.encL_sep`) -/
  sep : ∀ (b b' : List UInt8), b.length < 2 ^ 64 → ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V) (Y : V),
    Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (encL b) Y →
    Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (encL b') Y → b = b'

def EmittedModel.MainDenotes {V : Type w} [SetTheory V] {envPre : Env} {o : List (String × X × X)}
    (S : EmittedModel V envPre o) (input out : List UInt8) : Prop := DenotesMainV S.M input out

theorem nano_theorem (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))
```

## Why change
* **It says more.** Before, the reader had to trust that the one model we built is a sensible one. Now nothing depends on our model.
* **It is less text of ours.** `EmittedModel`, `CvalParams`, `envClose` and `kf` are gone; con-leche's own words stand in their place.
* **It can be checked from outside.** The prelude is the export of one Lean file, and the original `con-leche` program accepts it.
* **What we pay:** Lean 4.37 for all, and the proofs for x86-64 must follow Kraken's new version.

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

## Checked
* `Joint`, `JointChecked`, `JointLean`, `CleanStop`, `JointAccept`, `JointTypes`, `AcceptPin`, and the files for RISC-V and ARM (`JointCloseRV`, `JointAcceptRV`, `JointCloseDM`, `JointAcceptDM`). Each file was given to `lean` directly, on the builds of step 1 and of the bridge; the build files of `Main/` are not changed yet.
* `check_preludeok437.sh`: the condition on the prelude is true on the real export and false on two damaged ones. It needs the new instance name (a patch today); it should be a step of the gate.
* Axioms: `propext`, `Classical.choice`, `Quot.sound`; the RISC-V ones have the axioms of the official Sail model besides, the same as the compiler's proof `C_correctLO`.

## Not done
* `UInt8`, and with it the names table and the instance name.
* x86-64 (`JointCloseX86`, `JointAcceptX86`): waits for Kraken's version.
* `Main/Side`, the build files of `Main/`, `headline_statements.txt` and the other pins.
