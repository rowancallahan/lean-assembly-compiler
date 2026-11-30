/- Joint (keep_round1_main): **the end-to-end statement**, machine-generic.

For an Expr program `e` (the emitter's table) that passes
* the back-end entry check `chkD e` (Nano/Expr/Chk.lean), and
* the bridge's generator check `GenOkF K kf e ds` on a stream `ds` that con-leche accepts as `env`
  (bridge/Bridge/Gen/Frag.lean; `GenOkF` contains the syntactic checks `progOkB`/`sigFlatB`),

there is a con-leche model `M` of `env` such that, on every machine whose compiler-correctness theorem `H` is given:
whenever `e`'s main has the value `v` on input `inp` (`Ev`, the SAME definition in both halves:
Nano/Expr/Correct.lean), the machine code compiled from `decText e` writes `v`, and `v` is what con-leche's `Denotes`
gives for `tr mainX` (the emitted main applied to the input) at the input's encoding.

Per machine (4.34.1 packages; those lines cannot be checked in this rc3 environment):
* RISC-V:          `joint_gen V C_correctLO …`                         (Nano/Main/RvTop)
* ARM (Sail):      `joint_gen V C_correct_native_release_armSail …`     (Arm/sail)
* ARM (DeepMind):  `joint_gen_loaded V <its CompileCorrectLoaded> …`    (Arm/apc, as in `entry_armDM`) -/
import Nano.Expr.Chk
import Bridge.Gen.Frag
import Bridge.Close.Final
import Bridge.Close.ProgCkSplit
import Bridge.Gen.ProgAll
import Bridge.Close.Prelude

namespace Joint
open ConLeche SetTheory Bridge Bridge.Real Bridge.ModelExists2 ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
open Bridge.Real.NanoDen (encL)

universe w

/-- the two `mainX` are the same term -/
theorem mainX_eq : NanoTiny.mainX = ExprSpec.mainX := rfl

/-- what con-leche says `e`'s main computes: `tr mainX` at the input's encoding denotes the output's encoding -/
def DenotesMain {V : Type w} [SetTheory V] {env : Env} (M : Model V env) (inp v : List UInt8) : Prop :=
  ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x, Denotes M.cval env φ ρ (encL inp) x ∧
    ∀ Y, Denotes M.cval env φ ρ (encL v) Y → Denotes M.cval env φ (push x ρ) (tr mainX) Y

/-- **joint theorem** (machine-generic) -/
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
        DenotesMain M inp v := by
  obtain ⟨M, hP, hden⟩ := Gen.general_gen_frag V e accepted hok
  exact ⟨M, hP, fun compiled inp v s call hc hin hcap hev hst hfit hmem =>
    ⟨entryD H hchk hc hin hcap hev hst hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- **joint theorem**, with a loader contract (the DeepMind ARM back-end's form) -/
theorem joint_gen_loaded (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {K kf : Nat} (hok : Gen.GenOkF K kf e ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v := by
  obtain ⟨M, hP, hden⟩ := Gen.general_gen_frag V e accepted hok
  exact ⟨M, hP, fun compiled inp v s call hc hin hcap hev hst hload hfit hmem =>
    ⟨entryD_loaded H hchk hc hin hcap hev hst hload hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- **joint theorem, checker-free per program** (machine-generic): con-leche runs ONCE, on the fixed prelude `pre`
(`accPre`, with the prelude-only check `PreOk pre`); the program takes the program-only check `ProgCk` (reads no
stream). The program's records extend the prelude's env without a checker run (`Close.envClose`), and `M`
interprets every emitted def by its ORIGINAL value (δ). -/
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
        DenotesMain M inp v := by
  obtain ⟨M, hP, hδ, hden⟩ := Close.close_frag V e accPre hpreOk hok
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hev hst hfit hmem =>
    ⟨entryD H hchk hc hin hcap hev hst hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- **THE END-TO-END THEOREM, checker-free per program** (machine-generic).

* **The one prelude fact** `hpre : Close.PreludeOk pre envPre`: con-leche (`.verified`, `Close.closePins`) accepts the
  prelude declaration list `pre` as `envPre`, and `pre` contains the required definitions (`Close.PreOk`). Any such
  list will do. check_prelude.sh checks it on `Close.closePre` of Testing/denotes_real/tinyg.ndjson (sha256
  42c7672b13bd2fb4…).
* The program: the compiler accepts the source (`emitXs src = .ok o`, back-end entry check `chkD o`). In the
  generated env the program's defs live in the namespace `nanoProg` (`Close.renameProg o`; the entry `m` keeps its
  name), so they are fresh against any prelude by construction. `ProgCk'` (of the renamed program) is the
  program-only Bool (no stream, no prefix tables); `FullOk` (every record passes its check at the full program
  table) and `DFOrder` (the records' read-sets are deps-first) replace `ProgCkN`'s `allSuf` (`Close.progCkN_of`);
  `ProgCkN`'s builtins conjunct is `ProgAll.emitXs_renDom`. These three and `chkD o` are the four hypotheses beyond
  the target, until the ∀-program lemmas and ENTRY-SRC's `entrySrc` land (Testing/notes/FINAL_STATUS.md).
  `nano_close_ck` is the same theorem from the single evaluable Bool `ProgCkN`.

Conclusion: a con-leche model `M` of the prelude's env extended by the program's records, with
* (δ) `M` interprets every emitted def by its ORIGINAL emitted value (`Gen.genDef`'s: `val` itself, or for a fuel
  loop its `Nat.rec` translation): `Denotes (tr (genDef …).val) (M.cval n)`;
* the machine code compiled from `o` writes `v` whenever `o`'s main has the value `v`;
* `v` is con-leche's `Denotes` of `tr mainX` at the input's encoding. -/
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
        DenotesMain M inp v :=
  by
  have hN : Close.ProgCkN' K kf o = true := by
    simp only [Close.ProgCkN', Bool.and_eq_true]
    exact ⟨Bridge.Gen.ProgAll.emitXs_renDom hemit, hprog⟩
  obtain ⟨M, hP, hδ, hden⟩ := Close.close_prog V o hpre.acc hpre.ok (Close.progCkN_of hN hfull hdf)
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hev hst hfit hmem =>
    ⟨entryD H hchk hc hin hcap hev hst hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- `nano_close` with the single evaluable Bool `Close.ProgCkN K kf o` (prefix-table form, `#eval`-able:
Testing/denotes_real/CloseE2E.lean) in place of `ProgCk'` + `FullOk` + `DFOrder`, which are not evaluable. Kept until
the ∀-program lemmas land. -/
theorem nano_close_ck (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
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
        DenotesMain M inp v :=
  by
  obtain ⟨M, hP, hδ, hden⟩ := Close.close_prog V o hpre.acc hpre.ok hprog
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hev hst hfit hmem =>
    ⟨entryD H hchk hc hin hcap hev hst hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- **`nano_close` with a loader contract** (the DeepMind ARM back-end's form, as `joint_gen_loaded`). Same prelude
fact (`PreludeOk`) and the same program-only check; the machine half is `entryD_loaded`. -/
theorem nano_close_loaded (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) {o : List (String × X × X)} (hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCk' K kf (Close.renameProg o) = true)
    (hfull : Close.FullOk K kf (Close.renameProg o)) (hdf : Close.DFOrder kf (Close.renameProg o)) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v := by
  have hN : Close.ProgCkN' K kf o = true := by
    simp only [Close.ProgCkN', Bool.and_eq_true]
    exact ⟨Bridge.Gen.ProgAll.emitXs_renDom hemit, hprog⟩
  obtain ⟨M, hP, hδ, hden⟩ := Close.close_prog V o hpre.acc hpre.ok (Close.progCkN_of hN hfull hdf)
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hev hst hload hfit hmem =>
    ⟨entryD_loaded H hchk hc hin hcap hev hst hload hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- `nano_close_loaded` with the single evaluable Bool `Close.ProgCkN K kf o` (prefix-table form, `#eval`-able:
Testing/denotes_real/CloseE2E.lean) in place of `ProgCk'` + `FullOk` + `DFOrder`, which are not evaluable. Kept until
the ∀-program lemmas land. -/
theorem nano_close_loaded_ck (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) {o : List (String × X × X)} (_hemit : emitXs src = .ok o) (hchk : chkD o = true)
    {pre : Array Declaration} {envPre : Env} (hpre : Close.PreludeOk pre envPre)
    {K kf : Nat} (hprog : Close.ProgCkN K kf o = true) :
    ∃ M : Model V (Close.envClose envPre kf (Close.renameProg o)), CvalParams M ∧
      (∀ d ∈ Close.renameProg o, ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V),
        Denotes M.cval (Close.envClose envPre kf (Close.renameProg o)) φ ρ (tr (Gen.genDef d.1 d.2.1 d.2.2).1.val) (M.cval (trName d.1) φ)) ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText o⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText o) inp →
        Ev (progOf o) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, Runs machine startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v := by
  obtain ⟨M, hP, hδ, hden⟩ := Close.close_prog V o hpre.acc hpre.ok hprog
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hev hst hload hfit hmem =>
    ⟨entryD_loaded H hchk hc hin hcap hev hst hload hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

end Joint
