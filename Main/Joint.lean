/- Joint: **the end-to-end statement**, machine-generic.

Headline theorems: `nano_theorem` / `nano_correct` / `nano_close` (and their `_loaded` forms, for machines with a loader
contract such as DeepMind ARM). For a source the compiler accepts (`emitXs src = .ok o`) and the one prelude fact
(`Close.PreludeOk`), there is a con-leche model of the emitted program in which main denotes the output, and on every
machine whose compiler-correctness theorem `H` is given, the compiled code writes that output. Per machine:
* RISC-V: `C_correctLO : CompileCorrect riscv compileC` (Nano/Main/RvTop; root package, NOT applied to `H` in any file)
* ARM (DeepMind): `C_correct_native_release_armDM` (CompileCorrectLoaded), applied in Main/JointCloseDM.lean
* x86-64 (Kraken, opt-in build): `X86K.C_correct_release_x86K`, applied in Main/JointCloseX86.lean
Earlier forms (`joint_gen`, `joint_gen_loaded`, `joint_close`): Main/Side/Corollaries/Joint.lean (not in the main line). -/
import Nano.Expr.NatUse
import Nano.Expr.Chk
import Nano.Expr.EntrySrc
import Bridge.Gen.Frag
import Bridge.Close.Final
import Bridge.Close.ProgCkEmit
import Bridge.Close.ProgCkSuf
import Bridge.Close.FullLpMain
import Bridge.Close.Prelude

namespace Joint
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
open Bridge.Real.NanoDen (encL)

universe w

/-- **`DenotesMain`, with the output's denotation stated**: `encL v` denotes `Y`, and main at the input denotes `Y` -/
def DenotesMainV {V : Type w} [SetTheory V] {env : Env} (M : Model V env) (inp v : List UInt8) : Prop :=
  ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x Y, Denotes M.cval env φ ρ (encL inp) x ∧
    Denotes M.cval env φ ρ (encL v) Y ∧ Denotes M.cval env φ (push x ρ) (tr mainX) Y

/-- `DenotesMainV` from the two facts `Close.close_prog` gives: main at the input denotes whatever `encL v` denotes,
and `encL v` denotes something -/
theorem denotesMainV_of {V : Type w} [SetTheory V] {env : Env} {M : Model V env} {inp v : List UInt8}
    (hden : ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x, Denotes M.cval env φ ρ (encL inp) x ∧
      ∀ Y, Denotes M.cval env φ ρ (encL v) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y)
    (henc : ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ Y, Denotes M.cval env φ ρ (encL v) Y) :
    DenotesMainV M inp v := fun φ ρ =>
  let ⟨x, dx, hY⟩ := hden φ ρ
  let ⟨Y, dY⟩ := henc φ ρ
  ⟨x, Y, dx, dY, hY Y dY⟩

/-- `nano_close_ck` (below, its corollary) from the whole program check `Close.ProgCkN K kf o` (the Bool
Testing/denotes_real/CloseE2E.lean evaluates), without using the ∀-program lemmas. -/
theorem nano_close_ckN (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v :=
  by
  obtain ⟨M, hP, hδ, hden, henc, -⟩ := Close.close_prog V o hpre.acc hpre.ok hprog
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hbig hev hst hfit hmem =>
    ⟨entrySrc H hemit hc hin hcap (noBig_of hbig) hev hst hfit hmem, denotesMainV_of (hden inp v hev) (henc v)⟩⟩

/-- **The end-to-end theorem at given fuels `K kf`, from the evaluable check `Close.ProgCkE`** (machine-generic;
`nano_close` below chooses the fuels and needs no program check at all).

* **The one prelude fact** `hpre : Close.PreludeOk pre envPre`: con-leche (`.verified`, `Close.closePins`) accepts the
  prelude declaration list `pre` as `envPre`, and `pre` contains the required definitions (`Close.PreOk`). Any such
  list will do. Testing/denotes_real/check_prelude.sh checks it (a run, not a kernel proof) on `Close.closePre` of
  tinyg.ndjson in that folder (sha256 b3d8d7fac49d10b0…).
* The program: the compiler accepts the source, `emitXs src = .ok o`: the only program hypothesis of the machine
  half (`entrySrc`: emitXs runs the slice check, `emitXs_slice`; no decoder, no `chkD`). In the
  generated env the program's defs live in the namespace `nanoProg` (`Close.renameProg o`; the entry `m` keeps its
  name), so they are fresh against any prelude by construction. `ProgCkE` is the part of the program-only
  Bool `ProgCkN` (reads no stream) not yet proved for every accepted program: `allSuf`, `fragThms` ok, `progOkB`,
  `kbOkB` on the renamed program. The other conjuncts are theorems (`Close.progCkN_of_emit`). `ProgCkE`
  is the one hypothesis beyond the target (Testing/notes/archive/FINAL_STATUS.md); `nano_close_ckN` takes `ProgCkN` whole.

Conclusion: a con-leche model `M` of the prelude's env extended by the program's records, with
* (δ) `M` interprets every emitted def by its EMITTED value (`Gen.genDef`'s: `val` itself, or for a fuel
  loop its `Nat.rec` translation): `Denotes (tr (genDef …).val) (M.cval n)`;
* the machine code compiled from `src` finishes as `CompileCorrect` promises (`Finishes`: returns, reports success
  (status 0), `v` in the output block and its length in the length register, other memory unchanged, kept registers kept,
  configured) whenever `o`'s main has the value `v`;
* `DenotesMainV M inp v`: `encL v` DENOTES some `Y` in `M`, and `tr mainX` at `⟦encL inp⟧` denotes that same `Y`.
  (`Denotes` is functional, so `Y` is THE denotation of `encL v`, `encL_den_unique`; and distinct byte lists shorter
  than `2^64` denote distinct sets in `M`, `close_prog`'s last conjunct, from the stored `bool_sep`.)

Quantitative assumptions carried by the back-end premises (trust statement: Testing/TRUST.md):
* `StartCorrect` includes `input.length ≤ 2^20` (inputs ≤ 1 MiB; the premise `inp.length < 2^64` is then redundant);
* `compile` returns `none` for source text over 2^20 bytes; the ARM machines' RAM window is `0x80000000..0xC0000000`;
* `NoCap src inp`: no buffer reaches `κC = 2^28` words in the reference semantics `Sem` (checked by running
  `Sem`; not derived from sizes);
* `UsesNat src = true → NoBig src inp`: if the source has `+` or `*` on `Nat`s, no number reaches 2^64 on this input; true by computing for any other source;
* `memoryNeeded compiled inp ≤ call.workLength`: `memoryNeeded` is `spaceC`, the least sufficient work size (noncomputable). -/
theorem nano_close_ck (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkE K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v :=
  nano_close_ckN V H src hemit hpre (Close.progCkN_of_emit hemit hprog)

/-- **THE END-TO-END THEOREM**: the program hypotheses are exactly `emitXs src = .ok o` (the
compiler accepts the source) and the one prelude fact `Close.PreludeOk pre envPre`. The fuels are chosen inside: every
conjunct of the program check `ProgCkE` holds for every accepted program at suitable fuels
(`Close.sufOften_emitXs`, `Close.progCkE_of_suf`), and `nano_close_ck` is applied at those. -/
theorem nano_close (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v := by
  obtain ⟨K, kf, hE⟩ := Close.progCkE_of_suf hemit (Close.sufOften_emitXs hemit)
  exact ⟨kf, nano_close_ck V H src hemit hpre hE⟩

/-- `nano_close_loaded_ck` (below, its corollary) from the whole program check `Close.ProgCkN K kf o` (the Bool
Testing/denotes_real/CloseE2E.lean evaluates), without using the ∀-program lemmas. -/
theorem nano_close_loaded_ckN (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v := by
  obtain ⟨M, hP, hδ, hden, henc, -⟩ := Close.close_prog V o hpre.acc hpre.ok hprog
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hbig hev hst hload hfit hmem =>
    ⟨entrySrc_loaded H hemit hc hin hcap (noBig_of hbig) hev hst hload hfit hmem, denotesMainV_of (hden inp v hev) (henc v)⟩⟩

/-- **`nano_close` with a loader contract** (the DeepMind ARM back-end's form, as `joint_gen_loaded`). Same prelude
fact (`PreludeOk`) and the same program-only check; the machine half is `entrySrc_loaded`. -/
theorem nano_close_loaded_ck (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkE K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v :=
  nano_close_loaded_ckN V H src hemit hpre (Close.progCkN_of_emit hemit hprog)

/-- **THE END-TO-END THEOREM with a loader contract**: the program hypotheses are exactly `emitXs src = .ok o` (the
compiler accepts the source) and the one prelude fact `Close.PreludeOk pre envPre`. The fuels are chosen inside: every
conjunct of the program check `ProgCkE` holds for every accepted program at suitable fuels
(`Close.sufOften_emitXs`, `Close.progCkE_of_suf`), and `nano_close_loaded_ck` is applied at those. -/
theorem nano_close_loaded (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ kf : Nat, ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → inp.length < 2 ^ 64 → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Finishes machine startState call v finishState) ∧
        DenotesMainV M inp v := by
  obtain ⟨K, kf, hE⟩ := Close.progCkE_of_suf hemit (Close.sufOften_emitXs hemit)
  exact ⟨kf, nano_close_loaded_ck V H src hemit hpre hE⟩

/-! ## The headline statement (`nano_correct`)

The same theorem as `nano_close`, with the plumbing inside: the fuel, `Ev`, and the per-definition clause are not in
the statement. The per-definition clause is a field of `EmittedModel`. -/

/-- every accepted source has an `Ev` value on every input, unless the reference semantics stops at the capacity or at a `Nat` of 2^64 or more -/
theorem ev_exists {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o) {inp : List UInt8}
    (hin : inp.length < 2 ^ 64) (hc : NoCap src inp) (hb : NoBig src inp) : ∃ v, Ev (progOf o) [.l inp] mainX (.l v) := by
  obtain ⟨p, ds, st, dm, hp, he, hnd, -, hm, hmn, hmp, hmr⟩ := emitXs_slice hemit
  rcases hs : Sem κC p inp with e | out
  · cases e
    · exact absurd hs (hc p hp)
    · exact absurd hs (sem_not_stuck hp κC inp)
    · exact absurd ⟨κC, hs⟩ (hb p hp)
  · exact ⟨out, eval_emit he hnd hin hm hmn hmp hmr hs⟩

/-- **a con-leche model of the EMITTED program**: the prelude's environment extended by the program's emitted
definitions (`o`, what `emitXs src` produces; `Close.envClose`, the defs renamed into `nanoProg`, `m` keeps its name),
each interpreted by its emitted value (`defs`; for a fuel loop, its `Nat.rec` translation). It is a model of the
expressions nano emits, NOT of "Lean's semantics of the source text": nothing here proves that `o` is what Lean's
elaborator produces from `src`. -/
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

/-- in the model, the emitted main applied to the input denotes what the byte list `v` denotes (`DenotesMainV`) -/
def EmittedModel.MainDenotes {V : Type w} [SetTheory V] {envPre : Env} {o : List (String × X × X)}
    (S : EmittedModel V envPre o) (input out : List UInt8) : Prop := DenotesMainV S.M input out

/-- **the output is unique**: at most one byte list shorter than `2^64` is what main denotes at an input -/
theorem EmittedModel.out_unique {V : Type w} [SetTheory V] {envPre : Env} {o : List (String × X × X)}
    (S : EmittedModel V envPre o) {input out out' : List UInt8} (hlen : out.length < 2 ^ 64)
    (h : S.MainDenotes input out) (h' : S.MainDenotes input out') : out = out' := by
  obtain ⟨x, Y, dx, dY, dm⟩ := h (fun _ => 0) (fun _ => SetTheory.empty)
  obtain ⟨x', Y', dx', dY', dm'⟩ := h' (fun _ => 0) (fun _ => SetTheory.empty)
  obtain rfl := Denotes_functional dx dx'
  obtain rfl := Denotes_functional dm dm'
  exact S.sep out out' hlen _ _ Y dY dY'

/-- **THE HEADLINE THEOREM** (machine-generic). For a source the compiler accepts (`emitXs src = .ok o`) and the one
prelude fact (`Close.PreludeOk`), there is a con-leche model `S` of the emitted program such that: on every correctly
started machine (`StartCorrect`) with enough work memory, for every input on which the reference semantics does not
stop at the capacity (`NoCap`) and, if the source adds or multiplies `Nat`s (`UsesNat`), no number reaches 2^64 (`NoBig`), there is a byte list `v` with
* `S.MainDenotes inp v`: the emitted main applied to the input denotes what `v` denotes, and
* if `v` fits the output block, the code compiled from `src` finishes with `v` there (`Finishes`: the full
  `CompileCorrect` conclusion).
TRUST BOUNDARY: the link to Lean is at the expression level only. con-leche gives meaning to the expressions `emitXs`
produces; that they equal what Lean's elaborator produces from the same text is not proved (it is fuzzed).
SEPARATION: distinct byte lists shorter than `2^64` denote distinct sets in the model (`S.sep`, from the prelude's
stored `bool_sep : (false = true) → False`; Testing/notes/archive/SEPARATION.md), so `out` (whose length is at most
`call.outputLength` when it fits) is the ONLY such byte list main denotes at the input (`EmittedModel.out_unique`).
The only hypotheses are `emitXs src = .ok o` and `Close.PreludeOk pre envPre` (see `nano_close`). -/
theorem nano_correct (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (src : List UInt8) {o : List (String × X × X)}
    (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        StartCorrect machine startState call compiled.code inp →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState) := by
  obtain ⟨K, kf, hE⟩ := Close.progCkE_of_suf hemit (Close.sufOften_emitXs hemit)
  obtain ⟨M, hP, hδ, hden, henc, hsep⟩ := Close.close_prog V o hpre.acc hpre.ok (Close.progCkN_of_emit hemit hE)
  refine ⟨⟨kf, M, hP, hδ, hsep⟩, fun compiled inp s call hc hcap hbig hst hmem => ?_⟩
  have hin : inp.length < 2 ^ 64 := Nat.lt_of_le_of_lt hst.inputSmall (by decide)
  obtain ⟨v, hev⟩ := ev_exists hemit hin hcap (noBig_of hbig)
  exact ⟨v, denotesMainV_of (hden inp v hev) (henc v), fun hfit => entrySrc H hemit hc hin hcap (noBig_of hbig) hev hst hfit hmem⟩

/-- **`nano_correct` with a loader contract** (the DeepMind ARM back-end's form): the extra premise is `LoaderMaps`. -/
theorem nano_correct_loaded (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (inp : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨src⟩ = some compiled → NoCap src inp →
        (UsesNat src = true → NoBig src inp) →
        StartCorrect machine startState call compiled.code inp →
        LoaderMaps Xp Wp startState call compiled.code →
        memoryNeeded compiled inp ≤ call.workLength →
        ∃ v : List UInt8, S.MainDenotes inp v ∧
          (v.length ≤ call.outputLength → ∃ finishState, Finishes machine startState call v finishState) := by
  obtain ⟨K, kf, hE⟩ := Close.progCkE_of_suf hemit (Close.sufOften_emitXs hemit)
  obtain ⟨M, hP, hδ, hden, henc, hsep⟩ := Close.close_prog V o hpre.acc hpre.ok (Close.progCkN_of_emit hemit hE)
  refine ⟨⟨kf, M, hP, hδ, hsep⟩, fun compiled inp s call hc hcap hbig hst hload hmem => ?_⟩
  have hin : inp.length < 2 ^ 64 := Nat.lt_of_le_of_lt hst.inputSmall (by decide)
  obtain ⟨v, hev⟩ := ev_exists hemit hin hcap (noBig_of hbig)
  exact ⟨v, denotesMainV_of (hden inp v hev) (henc v), fun hfit => entrySrc_loaded H hemit hc hin hcap (noBig_of hbig) hev hst hload hfit hmem⟩

/-! ## The headline, restated (`nano_theorem`)

`nano_correct` with every binder explicit and the hypotheses grouped: one conjunction for the program and the prelude,
one for the run. Same content; proved from `nano_correct` in two lines. -/

/-- **THE HEADLINE THEOREM, as stated to a reader** (machine-generic; `nano_correct` restated).
If the compiler accepts the source and the prelude fact holds, there is a con-leche model `S` of the emitted program
such that, for every run that is compiled, does not stop at the capacity, reaches no `Nat` of 2^64 (asked only of a program that uses them), starts correctly and has enough work
memory, there is an output `out` with: the emitted main applied to `input` denotes what `out` denotes, and, if `out`
fits the output block, the machine finishes with `out` there.
TRUST BOUNDARY: as for `nano_correct` (the link to Lean is at the level of the emitted expressions).
SET THEORY: `V` is any `SetTheory V` (ZF with an ω-chain of Tarski–Grothendieck universes), exactly as con-leche's own
`model_exists` is stated; con-leche ships no instance, and none can be built in Lean without assuming ω inaccessibles
(Testing/TRUST.md, section "Set theory"; no instance exists in this repository either).
SEPARATION: distinct byte lists shorter than `2^64` denote distinct sets in the model (`S.sep`, from the prelude's
stored `bool_sep : (false = true) → False`; Testing/notes/archive/SEPARATION.md), so `out` (whose length is at most
`call.outputLength` when it fits) is the ONLY such byte list main denotes at the input (`EmittedModel.out_unique`). -/
theorem nano_theorem (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  obtain ⟨S, hS⟩ := nano_correct V H src h.1 h.2
  exact ⟨S, fun compiled input s call hr => hS compiled input s call hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2⟩

/-- **`nano_theorem` with a loader contract** (`nano_correct_loaded` restated): the run premises include `LoaderMaps`. -/
theorem nano_theorem_loaded (V : Type w) [SetTheory V] (machine : Machine) (Xp Wp : machine.State → Nat → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration) (envPre : Env)
    (h : (emitXs src = .ok o) ∧ (Close.PreludeOk pre envPre)) :
    ∃ S : EmittedModel V envPre o,
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (LoaderMaps Xp Wp startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (S.MainDenotes input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  obtain ⟨S, hS⟩ := nano_correct_loaded V H src h.1 h.2
  exact ⟨S, fun compiled input s call hr => hS compiled input s call hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2⟩

end Joint
