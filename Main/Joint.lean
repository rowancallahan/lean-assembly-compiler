/- Joint: **the end-to-end statement**, machine-generic.

`nano_theorem` (and `nano_theorem_loaded`, for machines with a loader contract such as DeepMind ARM).  The source is accepted (`emitXs src = .ok o`) and
the prelude is right (`PreludeOk`).  Then in EVERY con-leche model of the prelude and the program, `m input` and the output are the same set, and the
machine writes that output; and there is such a model.  The meaning is con-leche's own: `IsModel` and `Expr.eval` (ConLeche/IsModel.lean).
On every machine whose compiler-correctness theorem `H` is given, the compiled code writes that output. Per machine:
* RISC-V: `C_correctLO : CompileCorrect riscv compileC` (Nano/Main/RvTop), applied in Main/JointCloseRV.lean
* ARM (DeepMind): `C_correct_native_release_armDM` (CompileCorrectLoaded), applied in Main/JointCloseDM.lean
* x86-64 (Kraken, opt-in build): `X86K.C_correct_release_x86K`, applied in Main/JointCloseX86.lean
"con-leche's checker accepts the prelude" gives `PreludeOk.model`: Main/JointChecked.lean.  No statement here names the checker (the proofs import parts of it,
through con-leche's ConLeche/Semantics/IsModelBasis.lean). -/
import Nano.Expr.NatUse
import Nano.Expr.Chk
import Nano.Expr.EntrySrc
import Bridge.Close.Every

namespace Joint
open ConLeche SetTheory Bridge ExprSpec NanoMain ParSpec Proven.Top Proven.Top.Alloc
open Bridge.Real.NanoDen (encL nm)

universe w

/-! ## The words of the statement -/

/-- **the constants of the prelude and of the program**: `Close.progDecls o` is each def of `o` as a con-leche definition, its type and its value
translated by `tr` (one line for each form of a term).  A fuel loop has its stored value, a `Nat.rec` (`Gen.genDef`).  Every def but `m` has its name
in `nanoProg`, so that no def meets a name of the prelude. -/
def Consts (pre : Array Declaration) (o : List (String × X × X)) : ConstantInfo → Prop := (· ∈ constantsOf (pre.toList ++ Close.progDecls o))

/-- **in `model`, `m input` is `out`**: the term `m input` and the byte list `out` are the same set.  `encL` is a byte list as a term of Lean,
`List.cons UInt8 (UInt8.ofNat b) …`.  The terms are closed; `ρ₀`, `σ₀` and `Level.assign [] []` are where con-leche reads closed terms. -/
def MainIs {V : Type w} [SetTheory V] (model : Name → List Nat → V) (input out : List UInt8) : Prop :=
  Expr.eval model (Level.assign [] []) σ₀ ρ₀ (.app (.const (nm "m") []) (encL input)) = Expr.eval model (Level.assign [] []) σ₀ ρ₀ (encL out)

/-- **the one fact about the prelude**: it has a model, and it has the definitions and theorems that nano's terms use (a Bool, `Close.preludeOkB`).
Any such list of declarations will do; ours is the export of Testing/denotes_real/NanoPrelude.lean. -/
structure PreludeOk (V : Type w) [SetTheory V] (pre : Array Declaration) : Prop where
  model : ∃ model : Name → List Nat → V, IsModel V model (· ∈ constantsOf pre.toList)
  ok : Close.preludeOkB pre = true

/-! ## The model side -/

/-- the prelude and the program have a model -/
theorem model_exists (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) : ∃ model : Name → List Nat → V, IsModel V model (Consts pre o) :=
  let ⟨_, h⟩ := hpre.model
  let ⟨M, _, hM⟩ := Close.some_model V hemit hpre.ok h
  ⟨M, hM⟩

/-- **the output is unique**, in every model: at most one byte list shorter than `2^64` is `m input` (from the prelude's theorem
`bool_sep : false = true → False`) -/
theorem out_unique (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) {model : Name → List Nat → V} (hM : IsModel V model (Consts pre o))
    {input out out' : List UInt8} (hlen : out.length < 2 ^ 64) (h : MainIs model input out) (h' : MainIs model input out') : out = out' :=
  (Close.every_model V hemit hpre.ok hM _ _ _).2 out out' hlen (h.symm.trans h')

/-! ## The output -/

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

/-- every accepted source has an output on every input that does not stop at the capacity or at a `Nat` of 2^64 or more, and it is `m input` in every model -/
theorem out_exists (V : Type w) [SetTheory V] {src : List UInt8} {o : List (String × X × X)} (hemit : emitXs src = .ok o)
    {pre : Array Declaration} (hpre : PreludeOk V pre) {inp : List UInt8} (hin : inp.length < 2 ^ 64) (hc : NoCap src inp) (hb : NoBig src inp) :
    ∃ v, Ev (progOf o) [.l inp] mainX (.l v) ∧ ∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model inp v :=
  let ⟨v, hev⟩ := ev_exists hemit hin hc hb
  ⟨v, hev, fun _ hM => (Close.every_model V hemit hpre.ok hM _ _ _).1 inp v hev⟩

/-! ## The headline theorem -/

/-- **THE HEADLINE THEOREM** (machine-generic).
If the compiler accepts the source and the prelude is right, then
* there is a con-leche model of the prelude and the program;
* for every run that is compiled, does not stop at the capacity, reaches no `Nat` of 2^64 (asked only of a program that adds or multiplies `Nat`s), starts correctly and has enough work memory, there is an output `out` with: in
  EVERY model of the prelude and the program, `m input` is `out`; and, if `out` fits the output block, the machine finishes with `out` there.
`out` is the only byte list shorter than `2^64` that is `m input` in any such model (`out_unique`).
TRUST BOUNDARY: the link to Lean is at the level of terms. con-leche gives meaning to the terms `emitXs` produces; that they equal what Lean makes
of the same text is not proved (it is tested: Testing/notes/TERM_CHECK.md).
SET THEORY: `V` is any `SetTheory V`, exactly as con-leche's own `model_exists` is stated; con-leche ships no instance, and none can be built in Lean
without assuming inaccessible cardinals (Testing/TRUST.md, section "Set theory").

Quantitative assumptions carried by the back-end premises (trust statement: Testing/TRUST.md):
* `StartCorrect` includes `input.length ≤ 2^20` (inputs ≤ 1 MiB; the premise `inp.length < 2^64` is then redundant);
* `compile` returns `none` for source text over 2^20 bytes; the ARM machines' RAM window is `0x80000000..0xC0000000`;
* `NoCap src inp`: no buffer reaches `κC = 2^28` words in the reference semantics `Sem` (checked by running
  `Sem`; not derived from sizes);
* `UsesNat src = true → NoBig src input`: if the source has `+` or `*` on `Nat`s, no number reaches 2^64 on this input; true by computing for any other source;
* `memoryNeeded compiled inp ≤ call.workLength`: `memoryNeeded` is `spaceC`, the least sufficient work size (noncomputable). -/
theorem nano_theorem (V : Type w) [SetTheory V] (machine : Machine) (compile : SrcC → Option CompiledA)
    (H : CompileCorrect machine compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  refine ⟨model_exists V h.1 h.2, fun compiled input s call ⟨hc, hcap, hbig, hst, hmem⟩ => ?_⟩
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hst.inputSmall (by decide)
  obtain ⟨v, hev, hv⟩ := out_exists V h.1 h.2 hin hcap (noBig_of hbig)
  exact ⟨v, hv, fun hfit => entrySrc H h.1 hc hin hcap (noBig_of hbig) hev hst hfit hmem⟩

/-- **`nano_theorem` with a loader contract** (the DeepMind ARM back-end's form): the run premises include `LoaderMaps`. -/
theorem nano_theorem_loaded (V : Type w) [SetTheory V] (machine : Machine) (Xp Wp : machine.State → Nat → Prop)
    (compile : SrcC → Option CompiledA) (H : CompileCorrectLoaded machine Xp Wp compile)
    (src : List UInt8) (o : List (String × X × X)) (pre : Array Declaration)
    (h : (emitXs src = .ok o) ∧ (PreludeOk V pre)) :
    (∃ model : Name → List Nat → V, IsModel V model (Consts pre o)) ∧
      ∀ (compiled : CompiledA) (input : List UInt8) (startState : machine.State) (call : Call),
        ((compile (SrcC.mk src) = some compiled) ∧ (NoCap src input) ∧
          (UsesNat src = true → NoBig src input) ∧
          (StartCorrect machine startState call compiled.code input) ∧
          (LoaderMaps Xp Wp startState call compiled.code) ∧
          (memoryNeeded compiled input ≤ call.workLength)) →
        ∃ out : List UInt8, (∀ model : Name → List Nat → V, IsModel V model (Consts pre o) → MainIs model input out) ∧
          ((out.length ≤ call.outputLength) → (∃ finishState, Finishes machine startState call out finishState)) := by
  refine ⟨model_exists V h.1 h.2, fun compiled input s call ⟨hc, hcap, hbig, hst, hload, hmem⟩ => ?_⟩
  have hin : input.length < 2 ^ 64 := Nat.lt_of_le_of_lt hst.inputSmall (by decide)
  obtain ⟨v, hev, hv⟩ := out_exists V h.1 h.2 hin hcap (noBig_of hbig)
  exact ⟨v, hv, fun hfit => entrySrc_loaded H h.1 hc hin hcap (noBig_of hbig) hev hst hload hfit hmem⟩

end Joint
