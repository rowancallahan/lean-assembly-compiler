# Every version of the main theorem

Made from the git history by a script: the statements are copied, not retyped. State: `keep_round1_lists` at 3033d8a40, 2026-12-31. The remarks are mine, from comparing each version with the one before.

## In short
* **`nano_theorem` has had ONE wording since it was written (2026-11-30).** The next one, on the new con-leche, is the first change. It is a draft and waits for you.
* The older names are steps on the way to it: `joint_gen` → `joint_close` (6 versions) → `nano_close` (13) → `nano_correct` (3) → `nano_theorem` (1).
* What DID change under the same wording are definitions that it uses: see part 3. Compare these too.

| Name | Versions | What it was for | After the move |
|---|---|---|---|
| `joint_gen` | 1 | first joint of machine and meaning, with every check as an assumption | already in a side folder |
| `joint_close` | 6 | the same with a proved meaning of the prelude | already in a side folder |
| `nano_close` (`_ck`, `_ckN`, `_suf`: helper forms) | 13 | from the source text; the output `v` is given beforehand | **goes** |
| `nano_correct` | 3 | the output is promised to exist | **goes** |
| `nano_correct_lean` | 1 | the same, plus the assumption that nano reads the text as Lean does | becomes `nano_theorem_lean` |
| `nano_theorem` | 1, and the draft | the one to read | **stays**, new wording |
| `nano_theorem_compiled`, `nano_theorem_types` | 1 each | "accepted" follows from "compiled"; the types of the definitions | stay, new wording |
| `nano_theorem_rv`, `_dm`, `_x86` | 2 each | for one processor; the condition `NoCap` went on 2026-12-30 | stay, new wording |
| `nano_outcome`, `nano_outcome_full` | 3 each (4 per processor) | which way a run can end | stay, new wording |
| `joint_close_dm` | 13 | `nano_close` for ARM | **goes** |

`…_loaded` is each time the same with the loader's page rights (ARM, x86-64). `…_sail` was RISC-V's name until `…_rv`.

## 1. To compare: today's and the next
### Today

*2026-11-30, commit `753030f87`, Main/Joint.lean*
```lean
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

With these definitions:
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
```

### Next (draft, not approved)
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


What is lost from the older forms: `nano_close` says that the output is the value `v` of nano's own rules (`Ev`). After the move this is a lemma, `out_exists`, not part of a main theorem. Everything else in the older forms is also in `nano_theorem`.

## 2. For one processor: before and after 2026-12-30
The only difference is `(NoCap src input)`. RISC-V; the others are alike.

*2026-12-10, commit `c31d97c2b`, Main/JointCloseRV.lean*
```lean
theorem nano_theorem_rv (V : Type w) [SetTheory V]
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : Proven.Top.riscv.State) (call : Call),
        ((compileC (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (StartCorrect Proven.Top.riscv startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) →
            (∃ finishState, Finishes Proven.Top.riscv startState call out finishState))
```

*2026-12-30, commit `4984da8ce`, Main/JointCloseRV.lean*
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

## 3. What changed below, with the wording the same
| When | Definition | Change | Effect |
|---|---|---|---|
| 2026-11-30 | `StartCorrect` | the return address is in RAM and no byte lies there | assumes more; **is being repaired** (approved 2026-12-31) |
| 2026-11-30 | `CompileCorrect`, `Finishes` | the machine has stopped at the end (`Halted`) | promises more |
| 2026-11-30 | `EmittedModel` | different outputs have different values (`sep`) | promises more |
| 2026-12-31 | `StartCorrect` | the length of the output block lies in a register (`outputRoom`) | assumes more; makes status -3 possible |
| next | `StartCorrect`, `CompileCorrect` | `returnOutside`, `RunsTo` in place of the empty return address | assumes less |
| next | `CompileServes` | four programs that must be accepted | promises more, beside the theorem |
| planned | `NoBig` | for programs with `Nat`: no number too big | a new condition, only for those programs (approved) |

Not in this table: what the rules of nano accept (`emitXs`) grew all the time (tables, structures, options, `UInt8` ..). The theorem speaks of more programs with each.

## 4. All older versions, in full

### `joint_gen`

**joint_gen, version 1 of 1**

*2026-11-30, commit `69e12fcbd`, Main/Joint.lean*
```lean
theorem joint_gen (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {K kf : Nat} (hok : Gen.GenOkF K kf e ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

### `joint_close`

**joint_close, version 1 of 6**: first form: the program check takes the prelude too

*2026-11-30, commit `cfcd785f0`, Main/Joint.lean*
```lean
theorem joint_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (accPre : Cached.checkDecls .verified pins pre = .ok envPre) {K kf : Nat}
    (hok : Close.CloseOk K kf e pre = true) :
    ∃ M : Model V (Close.envClose envPre kf e), CvalParams M ∧
      (∀ d ∈ e, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf e) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**joint_close, version 2 of 6**: one more assumption, about one Lean instance

*2026-11-30, commit `9ed1ae01d`, Main/Joint.lean*
```lean
theorem joint_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (accPre : Cached.checkDecls .verified pins pre = .ok envPre) {K kf : Nat}
    (hok : Close.CloseOk K kf e pre = true)
    (hIdeq : ∀ M : Model V envPre, CvalParams M → HeadSem M (Bridge.Real.NanoDen.nm "instDecidableEqBool") Close.ideqHead) :
    ∃ M : Model V (Close.envClose envPre kf e), CvalParams M ∧
      (∀ d ∈ e, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf e) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**joint_close, version 3 of 6**: the check is split: one for the prelude, one for the program

*2026-11-30, commit `b4a467d1c`, Main/Joint.lean*
```lean
theorem joint_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (accPre : Cached.checkDecls .verified pins pre = .ok envPre) (hpreOk : Close.PreOk pre = true) {K kf : Nat}
    (hok : Close.ProgCk K kf e = true)
    (hIdeq : ∀ M : Model V envPre, CvalParams M → HeadSem M (Bridge.Real.NanoDen.nm "instDecidableEqBool") Close.ideqHead) :
    ∃ M : Model V (Close.envClose envPre kf e), CvalParams M ∧
      (∀ d ∈ e, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf e) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**joint_close, version 4 of 6**: only a longer name for the same thing

*2026-11-30, commit `dec1c7cbd`, Main/Joint.lean*
```lean
theorem joint_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (accPre : Cached.checkDecls .verified pins pre = .ok envPre) (hpreOk : Close.PreOk pre = true) {K kf : Nat}
    (hok : Close.ProgCk K kf e = true)
    (hIdeq : ∀ M : Model V envPre, CvalParams M → Bridge.Real.Engine.HeadSem M (Bridge.Real.NanoDen.nm "instDecidableEqBool") Close.ideqHead) :
    ∃ M : Model V (Close.envClose envPre kf e), CvalParams M ∧
      (∀ d ∈ e, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf e) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**joint_close, version 5 of 6**: that extra assumption is gone (proved)

*2026-11-30, commit `b58bfe214`, Main/Joint.lean*
```lean
theorem joint_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (accPre : Cached.checkDecls .verified pins pre = .ok envPre) (hpreOk : Close.PreOk pre = true) {K kf : Nat}
    (hok : Close.ProgCk K kf e = true) :
    ∃ M : Model V (Close.envClose envPre kf e), CvalParams M ∧
      (∀ d ∈ e, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf e) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**joint_close, version 6 of 6**: loops are covered: each definition means its translated form

*2026-11-30, commit `cc57cd12f`, Main/Joint.lean*
```lean
theorem joint_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {pre : Array Declaration} {envPre : Env}
    (accPre : Cached.checkDecls .verified pins pre = .ok envPre) (hpreOk : Close.PreOk pre = true) {K kf : Nat}
    (hok : Close.ProgCk K kf e = true) :
    ∃ M : Model V (Close.envClose envPre kf e), CvalParams M ∧
      (∀ d ∈ e, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf e) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

### `nano_close`

**nano_close, version 1 of 13**: starts from the source text; needs the accepted prelude, its check, a program check, and one assumption about an instance

*2026-11-30, commit `ee7b12981`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {tinyg : ByteArray} {pre : Array Declaration} {envPre : Env} (_hpre : Close.closePre tinyg = .ok pre)
    (accPre : Cached.checkDecls .verified Close.closePins pre = .ok envPre) (hpreOk : Close.PreOk pre = true)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true)
    (hIdeq : ∀ M : Model V envPre, CvalParams M →
      Bridge.Real.Engine.HeadSem M (Bridge.Real.NanoDen.nm "instDecidableEqBool") Close.ideqHead) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 2 of 13**: that assumption is gone (proved)

*2026-11-30, commit `b58bfe214`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {tinyg : ByteArray} {pre : Array Declaration} {envPre : Env} (_hpre : Close.closePre tinyg = .ok pre)
    (accPre : Cached.checkDecls .verified Close.closePins pre = .ok envPre) (hpreOk : Close.PreOk pre = true)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 3 of 13**: the prelude's facts become one: `PreludeOk`

*2026-11-30, commit `cdce74c0e`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {tinyg : ByteArray} {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk tinyg pre envPre)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 4 of 13**: any accepted prelude will do, not one fixed file

*2026-11-30, commit `9974c94c6`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr d.2.2) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 5 of 13**: loops are covered

*2026-11-30, commit `cc57cd12f`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCk K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf o), CvalParams M ∧
      (∀ d ∈ o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf o) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 6 of 13**: the program's names get a space of their own

*2026-11-30, commit `53e463190`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 7 of 13**: compiles the source itself, not a decoded copy; promises everything (`Finishes`), not only the output bytes

*2026-11-30, commit `aa833c117`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMain M inp v
```

**nano_close, version 8 of 13**: also says that the output has a meaning (`DenotesMainV`)

*2026-11-30, commit `f82ecbb72`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v
```

**nano_close, version 9 of 13**: side branch: weaker again for a day, three checks as assumptions

*2026-11-30, commit `82ab4b885`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN' K kf o = true)
    (hfull : Close.FullOk K kf (Close.renameProg o)) (hdf : Close.DFOrder kf (Close.renameProg o)) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 10 of 13**: side branch: one of the three is proved

*2026-11-30, commit `7cfe4cf70`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCk' K kf (Close.renameProg o) = true)
    (hfull : Close.FullOk K kf (Close.renameProg o)) (hdf : Close.DFOrder kf (Close.renameProg o)) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v
```

**nano_close, version 11 of 13**: the branches joined: one program check left, the full promise again

*2026-11-30, commit `afa38bc70`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkE K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v
```

**nano_close, version 12 of 13**: that check becomes `SufOften`

*2026-11-30, commit `555b8bcfb`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    (hsuf : Close.SufOften o) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v
```

**nano_close, version 13 of 13**: **no program check left**: only "accepted" and `PreludeOk`

*2026-11-30, commit `f9ee51296`, Main/Joint.lean*
```lean
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v
```

### `nano_correct`

**nano_correct, version 1 of 3**: the output is no longer given but promised to exist; the model gets a name

*2026-11-30, commit `96019c316`, Main/Joint.lean*
```lean
theorem nano_correct (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    (hsuf : Close.SufOften o) :
    ∃ S : SourceModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → NoCap src inp →
        StartCorrect machine startState call compiled.code inp →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState)
```

**nano_correct, version 2 of 3**: the model is renamed from SourceModel to EmittedModel, which is more honest

*2026-11-30, commit `b0e562c9d`, Main/Joint.lean*
```lean
theorem nano_correct (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    (hsuf : Close.SufOften o) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → NoCap src inp →
        StartCorrect machine startState call compiled.code inp →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState)
```

**nano_correct, version 3 of 3**: `SufOften` is gone (proved)

*2026-11-30, commit `f9ee51296`, Main/Joint.lean*
```lean
theorem nano_correct (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → NoCap src inp →
        StartCorrect machine startState call compiled.code inp →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState)
```

### `nano_correct_lean`

**nano_correct_lean, version 1 of 1**

*2026-11-30, commit `e9d1a5cdf`, Main/JointLean.lean*
```lean
theorem nano_correct_lean (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    {leanDecls : Array Declaration} (hfe : FrontEndOk src o leanDecls)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    (∃ (ty v : X) (k : Nat) (vL : Expr), ("m", ty, v) ∈ o ∧ leanVal leanDecls (trName "m") = some vL ∧
      normF leanDecls k vL = normF leanDecls k (tr v)) ∧
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → NoCap src inp →
        StartCorrect machine startState call compiled.code inp →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState)
```

### `nano_outcome`

**nano_outcome, version 1 of 3**: with a full list at 2^21 numbers

*2026-12-26, commit `74a29c2b4`, Main/CleanStop.lean*
```lean
theorem nano_outcome (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
        ((¬ NoCap src input) ∧ (∃ finishState, StopsWith machine capStatus startState call finishState)) ∨
        (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ 2 ^ 21) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, EndsWith machine startState call out finishState)))
```

**nano_outcome, version 2 of 3**: a list can grow: full only when the work memory is

*2026-12-30, commit `936b44a1f`, Main/CleanStop.lean*
```lean
theorem nano_outcome (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
        ((¬ NoCap src input) ∧ (∃ finishState, StopsWith machine capStatus startState call finishState)) ∨
        (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.workLength / 8) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, EndsWith machine startState call out finishState)))
```

**nano_outcome, version 3 of 3**: new case: the output is longer than its block (status -3)

*2026-12-31, commit `6f24c1214`, Main/CleanStop.lean*
```lean
theorem nano_outcome (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ((call.workLength < memoryNeeded compiled input) ∧
          (∃ finishState, StopsWith machine oomFlag startState call finishState)) ∨
        ((¬ NoCap src input) ∧ (∃ finishState, StopsWith machine capStatus startState call finishState)) ∨
        (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.workLength / 8) ∧
          (((call.outputLength < out.length) ∧ (∃ finishState, StopsWith machine roomStatus startState call finishState)) ∨
            ((out.length ≤ call.outputLength) ∧ (∃ finishState, EndsWith machine startState call out finishState))))
```

### `nano_outcome_full`

**nano_outcome_full, version 1 of 3**: needs a list limit and an output block at least as big as the work memory allows

*2026-12-26, commit `74a29c2b4`, Main/CleanStop.lean*
```lean
theorem nano_outcome_full (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
          (2 ^ 21 ≤ call.outputLength)) →
        ∃ finishState,
          (∃ out : List UInt8, (S.MainDenotes input out) ∧ (EndsWith machine startState call out finishState)) ∨
          (StopsWith machine capStatus startState call finishState) ∨
          (StopsWith machine oomFlag startState call finishState)
```

**nano_outcome_full, version 2 of 3**: the limit follows the work memory

*2026-12-30, commit `936b44a1f`, Main/CleanStop.lean*
```lean
theorem nano_outcome_full (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input) ∧
          (call.workLength / 8 ≤ call.outputLength)) →
        ∃ finishState,
          (∃ out : List UInt8, (S.MainDenotes input out) ∧ (EndsWith machine startState call out finishState)) ∨
          (StopsWith machine capStatus startState call finishState) ∨
          (StopsWith machine oomFlag startState call finishState)
```

**nano_outcome_full, version 3 of 3**: no such condition on the block any more; new case: too long (status -3)

*2026-12-31, commit `6f24c1214`, Main/CleanStop.lean*
```lean
theorem nano_outcome_full (V : Type w) [SetTheory V] (machine : Machine)
    (ld : machine.State → Call → List UInt8 → List UInt8 → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileOutcome machine ld compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧
          (StartCorrect machine startState call compiled.code input) ∧ (ld startState call compiled.code input)) →
        ∃ finishState,
          (∃ out : List UInt8, (S.MainDenotes input out) ∧ (out.length ≤ call.outputLength) ∧ (EndsWith machine startState call out finishState)) ∨
          (∃ out : List UInt8, (S.MainDenotes input out) ∧ (call.outputLength < out.length) ∧ (StopsWith machine roomStatus startState call finishState)) ∨
          (StopsWith machine capStatus startState call finishState) ∨
          (StopsWith machine oomFlag startState call finishState)
```

### `nano_theorem_compiled`

**nano_theorem_compiled, version 1 of 1**

*2026-12-27, commit `2d6388730`, Main/JointAccept.lean*
```lean
theorem nano_theorem_compiled (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile) (hC : Accepts compile)
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration) (envPre : Env)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (Close.PreludeOk pre envPre)) :
    ∃ o : List (String × X × X), (emitXs src = .ok o) ∧
      ∃ S : EmittedModel V envPre o,
        ∀ (input : List UInt8) (startState : machine.State) (call : Call),
          ((NoCap src input) ∧ (StartCorrect machine startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (S.MainDenotes input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))
```

### `nano_theorem_types`

**nano_theorem_types, version 1 of 1**

*2026-12-28, commit `7075522c4`, Main/JointTypes.lean*
```lean
theorem nano_theorem_types (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile) (hC : Accepts compile)
    (src : List UInt8) (compiled : CompiledA) (pre : Array Declaration) (envPre : Env)
    (h : (compile (SrcC.mk src) = some compiled) ∧ (Close.PreludeOk pre envPre)) :
    ∃ (o : List (String × X × X)) (rs : List TypeRec.Rec), (emitXs src = .ok o) ∧
      ((TypeRec.typeRecs src = some rs) ∧ (TypeRec.Describes rs src)) ∧
      ∃ S : EmittedModel V envPre o,
        ∀ (input : List UInt8) (startState : machine.State) (call : Call),
          ((NoCap src input) ∧ (StartCorrect machine startState call compiled.code input) ∧
            (memoryNeeded compiled input ≤ call.workLength)) →
          ∃ out : List UInt8, (S.MainDenotes input out) ∧
            ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState))
```
