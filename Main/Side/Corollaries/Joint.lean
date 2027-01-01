/- Side corollaries of the headline (Main/Joint.lean): earlier forms of the joint theorem that the main line does not
use, kept because they may help later (owner, 2026-12-04). Built by the `Side` lib (`lake build Side` in Main/); no
headline module imports this file. Pull a theorem back into the main line only when a feature needs it.
* `joint_gen`, `joint_gen_loaded`: the joint theorem with a per-program con-leche run (`GenOkF` on an accepted stream);
* `joint_close`: the checker-free form from `chkD` + `ProgCk` (superseded by `nano_theorem`, which needs only `emitXs`);
* `DenotesMain` (the non-`V` form of `DenotesMainV`), `mainX_eq`, `encL_den_unique`. -/
import Joint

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

/-- the denotation of an encoding is unique (`Denotes` is functional) -/
theorem encL_den_unique {V : Type w} [SetTheory V] {env : Env} (M : Model V env) {φ : LevelParam → Nat}
    {ρ : BVarIdx → V} {bs : List UInt8} {Y Y' : V} (h : Denotes M.cval env φ ρ (encL bs) Y)
    (h' : Denotes M.cval env φ ρ (encL bs) Y') : Y = Y' := Denotes_functional h h'

/-- **joint theorem** (machine-generic) -/
theorem joint_gen (V : Type w) [SetTheory V] {machine : Machine} {compile : SrcC → Option CompiledA}
    (H : CompileCorrect machine compile) (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {K kf : Nat} (hok : Gen.GenOkF K kf e ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        (UsesNat (decText e) = true → NoBig (decText e) inp) →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v := by
  obtain ⟨M, hP, hden⟩ := Gen.general_gen_frag V e accepted hok
  exact ⟨M, hP, fun compiled inp v s call hc hin hcap hbig hev hst hfit hmem =>
    ⟨entryD H hchk hc hin hcap (noBig_of hbig) hev hst hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- **joint theorem**, with a loader contract (the DeepMind ARM back-end's form) -/
theorem joint_gen_loaded (V : Type w) [SetTheory V] {machine : Machine} {Xp Wp : machine.State → Nat → Prop}
    {compile : SrcC → Option CompiledA} (H : CompileCorrectLoaded machine Xp Wp compile)
    (e : List (String × X × X)) (hchk : chkD e = true)
    {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env) {K kf : Nat} (hok : Gen.GenOkF K kf e ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (compiled : CompiledA) (inp v : List UInt8) (startState : machine.State) (call : Call),
        compile ⟨decText e⟩ = some compiled → inp.length < 2 ^ 64 → NoCap (decText e) inp →
        (UsesNat (decText e) = true → NoBig (decText e) inp) →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → LoaderMaps Xp Wp startState call compiled.code →
        v.length ≤ call.outputLength → memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v := by
  obtain ⟨M, hP, hden⟩ := Gen.general_gen_frag V e accepted hok
  exact ⟨M, hP, fun compiled inp v s call hc hin hcap hbig hev hst hload hfit hmem =>
    ⟨entryD_loaded H hchk hc hin hcap (noBig_of hbig) hev hst hload hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

/-- **joint theorem, checker-free per program** (machine-generic): con-leche runs ONCE, on the fixed prelude `pre`
(`accPre`, with the prelude-only check `PreOk pre`); the program takes the program-only check `ProgCk` (reads no
stream). The program's records extend the prelude's env without a checker run (`Close.envClose`), and `M`
interprets every emitted def by its emitted value (δ; for a fuel loop, its `Nat.rec` translation). -/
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
        (UsesNat (decText e) = true → NoBig (decText e) inp) →
        Ev (progOf e) [.l inp] mainX (.l v) →
        StartCorrect machine startState call compiled.code inp → v.length ≤ call.outputLength →
        memoryNeeded compiled inp ≤ call.workLength →
        (∃ finishState, RunsTo machine call.returnAddress startState finishState ∧
          readMemory (machine.observe finishState) call.outputAddress v.length = some v) ∧
        DenotesMain M inp v := by
  obtain ⟨M, hP, hδ, hden, -⟩ := Close.close_frag V e accPre hpreOk hok
  exact ⟨M, hP, hδ, fun compiled inp v s call hc hin hcap hbig hev hst hfit hmem =>
    ⟨entryD H hchk hc hin hcap (noBig_of hbig) hev hst hfit hmem, fun φ ρ => hden inp v hev φ ρ⟩⟩

end Joint
