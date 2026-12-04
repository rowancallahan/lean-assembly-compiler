/-
# Bridge.Main — per-construct nano programs, from their emitted Expr to con-leche's model

Each theorem (`nano_input`, `nano_ite`, `nano_arith`, `nano_calls`, `nano_len`, `nano_let`, `nano_loop`, `nano_pair`,
`nano_sub`) takes one small nano program and ANY stream con-leche accepts that holds its records (Bool checks), and
gives a model of the env in which, whenever nano's `Ev` says main maps `inp` to `out`, `tr mainX` at `encL inp`
denotes what `encL out` denotes. Everything about the env is derived from acceptance with con-leche's own lemmas
(`checkDecls_consts`, `NatLit.natLit_of_accepted`, `IndHeads.indStored_of`). These are demos of the bridge, not
headline theorems; the general form is `Close.close_prog` (Main/Joint.lean).
The first demo, `nano_tiny` on the committed 83k-line export `dsM`, was removed in consolidation (owner F1,
2026-12-04; git history keeps it with Bridge/Real/Data/DsM.lean).

**`nano_input`.** The same for an INPUT-DEPENDENT program, `def m (x : List UInt8) : List UInt8 := put [] (rd x 0 + 1)`
(output: the first input byte plus one, wrapping; `[1]` on the empty input), stated for ANY accepted stream that
holds its records (`recsOkR`), a Nat-pin record (`natPin`) and the three blocks (`indOkBlocks`) — Bool checks.
The actual export (Testing/denotes_real/tinyr.ndjson, accepted, 755 declarations) satisfies all three by `#eval`
(CheckNano.lean, removed with nano_tiny); its parsed literal (30 MB unshared) is too large to keep as a Lean term.

The machine end: `expr_rv` (Nano/Expr/RvExpr.lean, branch keep_round1_armfix, nano's 4.34.1 package) says the
RISC-V code writes `f a` and `Ev (progOf o) [.l (encodeInput a)] mainX (.l (f a))` for the emitted `o`. With
`o = oM`, that `Ev` fact is this theorem's premise. They are not composed into one Lean term: the two packages are
on different toolchains (4.34.1 + Sail vs con-leche's 4.35.0-rc3), and `o = oM` is `#eval emitXs srcM`.
Shapes, side by side:
* `ExprCorrect riscv compileC` (expr_rv) concludes, for the emitted `o`:
  `∃ finishState, Runs … ∧ readMemory … (f a).length = some (f a) ∧ Ev (progOf o) [.l (encodeInput a)] mainX (.l (f a))`
* `nano_input` assumes: `Ev (progOf oR) [.l inp] NanoTiny.mainX (.l out)`, with
  `NanoTiny.mainX` the verbatim copy of `ExprSpec.mainX := .app (.c "m" []) (.bv 0)`; instantiate `inp := encodeInput a`,
  `out := f a` (the bytes the machine wrote).
-/
import Bridge.Real.NanoDen
import Bridge.Real.NatPin
import Bridge.Real.NatLit
import Bridge.Real.NanoRDen
import Bridge.Real.IndHeads
import Bridge.Real.NanoLDen
import Bridge.Real.NanoADen
import Bridge.Real.NanoCDen
import Bridge.Real.NanoNDen
import Bridge.Real.NanoLetDen
import Bridge.Real.NanoFDen
import Bridge.Real.NanoP
import Bridge.Real.LamDemo
import Bridge.Real.NanoSDen

namespace Bridge
open ConLeche ExprSpec Bridge.Real Bridge.Real.NanoDen Bridge.ModelExists2

universe w

/-- **An input-dependent nano program (first byte + 1), end to end at the Expr level, in con-leche's model.** -/
theorem nano_input (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoRDen.recsOkR ds = true) (hpin : natPin ds = true) (hind : IndHeads.indOkBlocks ds = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoR.oR) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_indTypes : IndStored env indHeads := IndHeads.indStored_of V accepted hind
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoR.outR inp] := by have := NanoR.ev_mainR hev; cases this; rfl
  subst hout
  exact NanoRDen.den_mR (stores_of_accepted V accepted) H_natLit H_indTypes hrec M hP φ ρ inp

/-- **Growth step `ite` (UInt64 `<`)**: `def m (x : List UInt8) : List UInt8 := put [] (if rd x 0 < 5 then 1 else 2)`,
same shape. The condition is evaluated IN THE MODEL: `Nat.ble`, small `%` and `+` on literals by induction on the
literal from the stored recursion equations (`NanoLDen.conv_ble`, `conv_mod`, `conv_add`). -/
theorem nano_ite (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoLDen.recsOkL ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoL.oL) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoL.outL inp] := by have := NanoL.ev_mainL hev; cases this; rfl
  subst hout
  exact NanoLDen.den_mL (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `u64 ops`**: `def m (x : List UInt8) : List UInt8 := put [] (rd x 0 * 3 + 7)`, same shape and the
same prelude as `nano_ite`. UInt64 `*` and `+` are computed in the model (`br_mul64`, `br_add64`, then Nat `*`, `+`
and `% 256` on literals by induction). -/
theorem nano_arith (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoADen.recsOkA ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoA.oA) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoA.outA inp] := by have := NanoA.ev_mainA hev; cases this; rfl
  subst hout
  exact NanoADen.den_mA (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `calls`**: `def f (a : UInt64) : UInt64 := a + 1`, `def m (x : List UInt8) : List UInt8 :=
put [] (f (rd x 0) * 2)`, same shape. On the nano side the `call` rule runs `f`'s emitted body; on the con-leche
side `f`'s stored equation (its emitted body) is instantiated at the argument. -/
theorem nano_calls (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoCDen.recsOkC ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoC.oC) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoC.outC inp] := by have := NanoC.ev_mainC hev; cases this; rfl
  subst hout
  exact NanoCDen.den_mC (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `len`** (a prelude op that recurses over the input): `def m (x : List UInt8) : List UInt8 :=
put [] (len x)`, same shape; the length is computed in the model by induction on the input list. -/
theorem nano_len (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoNDen.recsOkN ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoN.oN) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoN.outN inp] := by have := NanoN.ev_mainN hev; cases this; rfl
  subst hout
  exact NanoNDen.den_mN (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `let`**: `def m (x : List UInt8) : List UInt8 := let y := rd x 0; put [] (y * 3 + y)`, same shape.
nano emits a `let` (`.lt`); con-leche stores the statement zeta-inlined, so the model side has no binder. -/
theorem nano_let (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoLetDen.recsOkT ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoLet.oT) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoLet.outT inp] := by have := NanoLet.ev_mainT hev; cases this; rfl
  subst hout
  exact NanoLetDen.den_mT (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `fuel loop`**: a structural loop `lp : Nat → List UInt8 → UInt64 → UInt64` (`lp 0 x a = a`,
`lp (n+1) x a = lp n x (a + 1)`) and `def m (x : List UInt8) : List UInt8 := put [] (lp 3 x (rd x 0))`, same shape.
nano emits `Nat.casesOn` on the fuel; the model runs the stored structural equations, by induction on the fuel. -/
theorem nano_loop (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoFDen.recsOkF ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoF.oF) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoF.outF inp] := by have := NanoF.ev_mainF hev; cases this; rfl
  subst hout
  exact NanoFDen.den_mF (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `pairs`**: `def m (x : List UInt8) : List UInt8 := let (u, v) := (rd x 0, 3); put [] (u * v + u)`,
same shape.  nano emits `Prod.mk` and `Prod.casesOn`; the stored `m_eq` states the body with the pair match reduced
(`m x = put [] (rd x 0 * 3 + rd x 0)`, the same equation as the `let` step, so `NanoLetDen` applies unchanged).
con-leche checks that `rfl` (the match, `Prod.casesOn`'s iota) when it accepts the stream. -/
theorem nano_pair (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoLetDen.recsOkT ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoP.oP) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoLet.outT inp] := by have := NanoP.ev_mainP hev; cases this; rfl
  subst hout
  exact NanoLetDen.den_mT (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

/-- **Growth step `-`**: `def m (x : List UInt8) : List UInt8 := put [] (rd x 0 - 3)`, same prelude as `nano_arith`
plus `br_sub64` and the `Nat.sub` recursion equations (`NanoLDen.thmsP`); UInt64 `-` is computed in the model (`br_sub64`,
then `Nat.sub`, `+` and `% 256` on literals by induction). -/
theorem nano_sub (V : Type w) [SetTheory V] {pins : List NatOpPinSet} {ds : Array Declaration} {env : Env}
    (accepted : Cached.checkDecls .verified pins ds = .ok env)
    (hrec : NanoSDen.recsOkS ds = true) (hpin : natPin ds = true)
    (hind : IndHeads.blocksOk ds NanoLDen.blocksL = true) :
    ∃ M : Model V env, CvalParams M ∧
      ∀ (inp out : List UInt8), Ev (progOf NanoS.oS) [.l inp] NanoTiny.mainX (.l out) →
        ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ x,
          Denotes M.cval env φ ρ (encL inp) x ∧
          ∀ Y, Denotes M.cval env φ ρ (encL out) Y → Denotes M.cval env φ (push x ρ) (tr NanoTiny.mainX) Y := by
  obtain ⟨b, nP, hb, hpin'⟩ := natPin_of hpin
  have H_natLit : natLitSupported env = true := NatLit.natLit_of_accepted V accepted hb hpin'
  have H_ind := IndHeads.indStored_blocks V accepted hind (by decide +kernel)
  obtain ⟨M, hP⟩ := model_exists' V pins ds env accepted
  refine ⟨M, hP, fun inp out hev φ ρ => ?_⟩
  have hout : out = [NanoS.outS inp] := by have := NanoS.ev_mainS hev; cases this; rfl
  subst hout
  exact NanoSDen.den_mS (stores_of_accepted V accepted) H_natLit H_ind hrec M hP φ ρ inp

end Bridge
