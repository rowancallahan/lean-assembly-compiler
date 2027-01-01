-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/- TRIAL, step (c): the write giant, accessor by accessor, for a processor at EL0. -/
import Trial.Keeps
open Lean Meta Elab Tactic Command
open Sail Sail.ConcurrencyInterfaceV1 Armv9 Armv9.Functions

namespace Trial

/-- from EL0, the rights registers stay and the level stays or becomes 1 -/
def K0 {α} (x : SailM α) : Prop := ∀ s, el s = some 0#2 → Post s (x s)
/-- reads only -/
def RO {α} (x : SailM α) : Prop := ∀ s, match x s with | .ok _ t => t = s | .error _ t => t = s

theorem K0_of_K {α} {x : SailM α} (h : K x) : K0 x := fun s _ => h s
theorem RO_pure {α} (a : α) : RO (pure a : SailM α) := fun _ => rfl
theorem RO_throw {α} (e : Error exception) : RO (throw e : SailM α) := fun _ => rfl
theorem RO_readReg (r : Register) : RO (PreSail.readReg r : SailM (RegisterType r)) := by
  intro s
  unfold PreSail.readReg
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.regs.get? r <;> rfl
theorem RO_get : RO (get : SailM (SequentialState RegisterType trivialChoiceSource)) := fun _ => rfl
theorem RO_assert (p : Bool) (m : String) : RO (PreSail.sail_assert p m : SailM Unit) := by
  unfold PreSail.sail_assert; split
  · exact RO_pure _
  · exact RO_throw _
theorem RO_bind {α β} {x : SailM α} {f : α → SailM β} (hx : RO x) (hf : ∀ a, RO (f a)) : RO (x >>= f) := by
  intro s
  have h := hx s
  change match EStateM.bind x f s with | .ok _ t => t = s | .error _ t => t = s
  unfold EStateM.bind
  cases e : x s with
  | ok a t => rw [e] at h; subst h; exact hf _ _
  | error a t => rw [e] at h; exact h
theorem RO_ite {α} {c : Prop} [Decidable c] {x y : SailM α} (hx : RO x) (hy : RO y) : RO (if c then x else y) := by
  split <;> assumption
theorem K0_ro_bind {α β} {x : SailM α} {f : α → SailM β} (hx : RO x) (hf : ∀ a, K0 (f a)) : K0 (x >>= f) := by
  intro s l
  have h := hx s
  change Post s (EStateM.bind x f s)
  unfold EStateM.bind
  cases e : x s with
  | ok a t => rw [e] at h; subst h; exact hf _ _ l
  | error a t => rw [e] at h; subst h; exact Rel.refl _
/-- the level that is read at EL0 is 0 -/
theorem K0_readEL {β} {f : BitVec 2 → SailM β} (h : K0 (f 0#2)) :
    K0 (((PreSail.readReg Register.PSTATE : SailM _) >>= fun p => pure p.EL) >>= f) := by
  intro s l
  have : ∃ p : ProcState, s.regs.get? Register.PSTATE = some p ∧ p.EL = 0#2 := by
    unfold el at l
    cases e : s.regs.get? Register.PSTATE with
    | none => rw [e] at l; simp at l
    | some p => rw [e] at l; exact ⟨p, rfl, by simpa using l⟩
  obtain ⟨p, hp, h0⟩ := this
  have e : (((PreSail.readReg Register.PSTATE : SailM _) >>= fun p => pure p.EL) >>= f) s = f 0#2 s := by
    unfold PreSail.readReg
    simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hp, pure, EStateM.pure, h0]
  rw [e]; exact h s l
theorem K0_throw {α} (e : exception) : K0 (PreSail.sailThrow e : SailM α) := fun s _ => Rel.refl s
theorem K0_if_true {α} {c : Bool} {x y : SailM α} (h : c = true) (hx : K0 x) : K0 (if (c : Prop) then x else y) := by
  rw [if_pos h]; exact hx
theorem K0_if_false {α} {c : Bool} {x y : SailM α} (h : c = false) (hy : K0 y) : K0 (if (c : Prop) then x else y) := by
  rw [if_neg (by simp [h])]; exact hy
theorem K0_ite {α} {c : Prop} [Decidable c] {x y : SailM α} (hx : K0 x) (hy : K0 y) : K0 (if c then x else y) := by
  split <;> assumption
theorem K0_writeReg (r : Register) (v : RegisterType r) (h : r ∉ fixed) (p : Register.PSTATE ≠ r) :
    K0 (PreSail.writeReg r v : SailM PUnit) := K0_of_K (K_writeReg r v h p)

/- One step, chosen by the head of the computation: no rule is ever tried against a goal of
another shape (that made Lean unfold large terms). -/
elab "ro1" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Trial.RO do throwError "not RO"
  let x := t.getAppArgs.back!
  let setComp (x' : Expr) : TacticM Unit := do
    let args := t.getAppArgs
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) x'))]
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  if x.isLet then setComp (x.letBody!.instantiate1 x.letValue!); return
  if x.isHeadBetaTarget then setComp x.headBeta; return
  if let .reduced x' ← reduceMatcher? x then setComp x'.headBeta; return
  -- `get` is left as a projection of an instance
  let some c := x.getAppFn.constName? | evalTactic (← `(tactic| exact RO_get)); return
  if c == ``Bind.bind then run (← `(tactic| refine RO_bind ?_ (fun _ => ?_))); return
  if c == ``MonadState.get || c == ``MonadStateOf.get || c == ``EStateM.get || c == ``getThe then
    run (← `(tactic| exact RO_get)); return
  if c == ``Pure.pure then run (← `(tactic| exact RO_pure _)); return
  if c == ``ite then run (← `(tactic| refine RO_ite ?_ ?_)); return
  if c == ``PreSail.readReg then run (← `(tactic| exact RO_readReg _)); return
  if c == ``PreSail.sail_assert then run (← `(tactic| exact RO_assert _ _)); return
  if c == ``PreSail.sailThrow || c == ``MonadExcept.throw || c == ``EStateM.throw || c == ``throwThe then
    run (← `(tactic| exact RO_throw _)); return
  if (← isMatcher c) || c.toString.endsWith "casesOn" then run (← `(tactic| split)); return
  let some x' ← unfoldDefinition? x | throwError "ro: no rule for {c}"
  setComp x'.headBeta
macro "ro" : tactic => `(tactic| repeat' ro1)
theorem RO_X_read (t : Int) (w : Nat) : RO (X_read t w) := by
  unfold X_read get_R read_gpr; ro

elab "k0step" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Trial.K0 do throwError "not K0"
  let x := t.getAppArgs.back!
  let setComp (x' : Expr) : TacticM Unit := do
    let args := t.getAppArgs
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) x'))]
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  if x.isLet then setComp (x.letBody!.instantiate1 x.letValue!); return
  if x.isHeadBetaTarget then setComp x.headBeta; return
  if let .reduced x' ← reduceMatcher? x then setComp x'.headBeta; return
  let some c := x.getAppFn.constName? | throwError "k0: head {x}"
  if c == ``Bind.bind then
    let first := x.getAppArgs[4]!
    if first.isAppOf ``Bind.bind && (first.getAppArgs[4]!).getAppArgs.any (·.isConstOf ``Register.PSTATE) then
      let st ← saveState
      try run (← `(tactic| refine K0_readEL ?_)); return
      catch _ => restoreState st
    run (← `(tactic| refine K0_ro_bind (by first | exact RO_X_read _ _ | (ro; done)) (fun _ => ?_))); return
  if c == ``ite then
    run (← `(tactic| first
      | refine K0_if_true (by decide) ?_
      | refine K0_if_false (by decide) ?_
      | refine K0_ite ?_ ?_)); return
  if c == ``PreSail.sailThrow then run (← `(tactic| exact K0_throw _)); return
  if c == ``AArch64_SystemAccessTrap then
    run (← `(tactic| exact (by assumption : ∀ a b, K0 (AArch64_SystemAccessTrap a b)) _ _)); return
  if c == ``Pure.pure then run (← `(tactic| exact K0_of_K (K_pure _))); return
  if c == ``PreSail.writeReg then run (← `(tactic| exact K0_writeReg _ _ (by decide) (by decide))); return
  if (← isMatcher c) || c.toString.endsWith "casesOn" then run (← `(tactic| split)); return
  let some x' ← unfoldDefinition? x | throwError "k0: no rule for {c}"
  setComp x'.headBeta

macro "k0" : tactic => `(tactic| repeat' k0step)

/-- a chain of `if`s -/
def chain (l : List (Bool × SailM Unit)) (d : SailM Unit) : SailM Unit :=
  l.foldr (fun p r => if (p.1 : Prop) then p.2 else r) d
inductive All0 : List (Bool × SailM Unit) → Prop where
  | nil : All0 []
  | cons {c x l} : K0 x → All0 l → All0 ((c, x) :: l)
theorem K0_chain {l d} (h : All0 l) (hd : K0 d) : K0 (chain l d) := by
  induction h with
  | nil => exact hd
  | cons hx _ ih => exact K0_ite hx ih


/-- `k0_each [f, ..]`: for each accessor `f`, a theorem `w0.f : K0 (f el ..)`, or a note why not -/
elab "k0_each " "[" ids:ident,* "]" : command => do
  let mut nok : Nat := 0
  let mut bad : Array (Name × String) := #[]
  let t0 ← IO.monoMsNow
  for id in ids.getElems do
    let t1 ← IO.monoMsNow
    let before := bad.size
    let c ← liftCoreM <| realizeGlobalConstNoOverload id
    try
      liftTermElabM <| withTheReader Core.Context (fun k => { k with maxHeartbeats := 200000000, maxRecDepth := 20000 }) <|
        withCurrHeartbeats do
        let info ← getConstInfo c
        -- assumed, to be proved by hand: taking a trap from EL0 keeps the rights registers
        let trapTy ← forallTelescope (← getConstInfo ``AArch64_SystemAccessTrap).type fun ys _ => do
          mkForallFVars ys (← mkAppM ``Trial.K0 #[← mkAppM ``AArch64_SystemAccessTrap ys])
        let type ← withLocalDeclD `htrap trapTy fun h => forallTelescope info.type fun xs _ => do
          mkForallFVars (#[h] ++ xs) (← mkAppM ``Trial.K0 #[mkAppN (mkConst c) xs])
        let mvar ← mkFreshExprSyntheticOpaqueMVar type
        let tac ← `(tactic| (intros; unfold $(mkIdent c):ident; k0; done))
        let before := (← getThe Core.State).messages
        modifyThe Core.State fun st => { st with messages := {} }
        let left ← Term.withoutErrToSorry <| Tactic.run mvar.mvarId! (withoutRecover (evalTactic tac))
        let logged := (← getThe Core.State).messages
        modifyThe Core.State fun st => { st with messages := before }
        if logged.hasErrors then throwError "{(String.intercalate " " (← logged.toList.mapM (·.data.toString))).take 600}"
        unless left.isEmpty do throwError "left {← left.head!.getType}"
        let val ← instantiateMVars mvar
        if val.hasSorry then throwError "sorry"
        addDecl <| .thmDecl { name := `Trial.w0 ++ c, levelParams := [], type, value := val }
      nok := nok + 1
    catch e =>
      bad := bad.push (c, ((← e.toMessageData.toString).take 500).toString)
    let h ← IO.FS.Handle.mk "acc_progress.txt" .append
    let why := if bad.size == before then "ok" else "NOT " ++ (bad.back!.2.replace "\n" " ")
    h.putStrLn s!"{(← IO.monoMsNow) - t1} {c} {why}"
  logInfo m!"k0_each: {ids.getElems.size} accessors, {nok} proved, {bad.size} not, {((← IO.monoMsNow) - t0) / 1000} s"
  for (c, why) in bad do logInfo m!"NOT {c}: {why}"

end Trial
