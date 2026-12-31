# The main theorem in con-leche's current meaning: old and new
**State: a draft for the owner, not approved.** The text below is copied from the files. The draft is in `lean437.patch` (this folder), on the version without `UInt8`. All its files are checked by Lean 4.37; nothing in `Spec/` is changed.

## In short
* **Old:** there is a model that we built, and in it `m input` means the output.
* **New:** in EVERY con-leche model of the prelude and the program, `m input` means the output; and there is one.
* The conditions about the run and the promise about the machine are the same, word for word.
* The meaning is only con-leche's own: `IsModel` and `Expr.eval` (one file to read: `ConLeche/IsModel.lean`, 298 lines).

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

## What a reader must believe or read
| Word | What it is |
|---|---|
| `emitXs src = .ok o` | nano's rules for the source and its terms, as before |
| `Close.progDecls o` | the defs of `o` as con-leche definitions. A term goes over form by form (`tr`, 8 lines). A loop on `Nat` stands there as its `Nat.rec` (`Gen.genDef`), not as the call of itself in the source. As before |
| `Close.preludeOkB pre` | a Bool: the prelude has the definitions and theorems that are used, and none of its terms has a name of a program. True for the export of `NanoPrelude.lean` (by evaluation, with the new name of one instance, PLAN.md step 3) |
| `encL` | a list of bytes as a term, `List.cons UInt8 (UInt8.ofNat b) …`, as before |
| `Level.assign [] []`, `σ₀`, `ρ₀` | where con-leche itself reads closed terms |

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
* Axioms: `propext`, `Classical.choice`, `Quot.sound`; the RISC-V ones have the axioms of the official Sail model besides, the same as the compiler's proof `C_correctLO`.

## Not done
* `UInt8`, and with it the names table and the instance name.
* x86-64 (`JointCloseX86`, `JointAcceptX86`): waits for Kraken's version.
* `Main/Side`, the build files of `Main/`, `headline_statements.txt` and the other pins.
