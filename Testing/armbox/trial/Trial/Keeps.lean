-- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only
/- TRIAL. "This computation leaves the registers that hold rights alone, and PSTATE.EL stays or
becomes 1." `keeps_closure f` proves it for every monadic function that `f` reaches, callees first.
The same method as ../restricted/Restricted/{Keeps,Gen}.lean, cut down. -/
import Armv9.SysregsAutogen          -- for ../slices without SysregsAutogen: Armv9.Instrs64
import Lean
open Lean Meta Elab Tactic Command
open Sail Sail.ConcurrencyInterfaceV1 Armv9 Armv9.Functions

namespace Trial

abbrev St := SequentialState RegisterType trivialChoiceSource

/-- registers that decide what EL0 may do and where an exception goes -/
def fixed : List Register :=
  [.SCTLR_EL1, ._TTBR0_EL1, ._TTBR1_EL1, .TCR_EL1, .MAIR_EL1, .VBAR_EL1, .CPACR_EL1, .CNTKCTL_EL1,
   .MDSCR_EL1, .PMUSERENR_EL0, .HCR_EL2, .SCR_EL3, .SCTLR_EL2, .VBAR_EL2, .VBAR_EL3, .MDCR_EL2,
   .MDCR_EL3, .CPTR_EL2, .CPTR_EL3]

def el (s : St) : Option (BitVec 2) := (s.regs.get? .PSTATE).map (·.EL)

structure Rel (s t : St) : Prop where
  regs : ∀ r ∈ fixed, t.regs.get? r = s.regs.get? r
  level : el t = el s ∨ el t = some 1#2

theorem Rel.refl (s : St) : Rel s s := ⟨fun _ _ => rfl, .inl rfl⟩
theorem Rel.trans {a b c : St} (h : Rel a b) (g : Rel b c) : Rel a c :=
  ⟨fun r m => (g.regs r m).trans (h.regs r m), by
    rcases g.level with e | e
    · rw [e]; exact h.level
    · exact .inr e⟩

def Post {ε α} (s : St) : EStateM.Result ε St α → Prop
  | .ok _ t => Rel s t
  | .error _ t => Rel s t

def K {α} (x : SailM α) : Prop := ∀ s, Post s (x s)

theorem K_pure {α} (a : α) : K (pure a : SailM α) := fun s => Rel.refl s
theorem K_bind {α β} {x : SailM α} {f : α → SailM β} (hx : K x) (hf : ∀ a, K (f a)) : K (x >>= f) := by
  intro s
  have h := hx s
  change Post s (EStateM.bind x f s)
  unfold EStateM.bind
  split <;> rename_i e <;> rw [e] at h
  · rename_i a t
    have g := hf a t
    revert g
    cases f a t <;> exact fun g => h.trans g
  · exact h

theorem K_of_same {α} (x : SailM α) (h : ∀ s, match x s with | .ok _ t => t.regs = s.regs | .error _ t => t.regs = s.regs) : K x := by
  intro s
  have := h s
  revert this
  cases x s <;> intro e <;> exact ⟨fun _ _ => by rw [e], .inl (by unfold el; rw [e])⟩

theorem K_throw {α} (e : Error exception) : K (throw e : SailM α) := fun s => Rel.refl s
theorem K_readReg (r : Register) : K (PreSail.readReg r : SailM (RegisterType r)) := by
  refine K_of_same _ (fun s => ?_)
  unfold PreSail.readReg
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.regs.get? r <;> rfl

theorem K_writeReg (r : Register) (v : RegisterType r) (h : r ∉ fixed) (p : Register.PSTATE ≠ r) :
    K (PreSail.writeReg r v : SailM PUnit) := by
  intro s
  change Rel s _
  refine ⟨fun q m => ?_, .inl ?_⟩
  · have : r ≠ q := fun e => h (e ▸ m)
    change (s.regs.insert r v).get? q = _
    rw [Std.ExtDHashMap.get?_insert]; simp [this]
  · unfold el
    change ((s.regs.insert r v).get? Register.PSTATE).map _ = _
    rw [Std.ExtDHashMap.get?_insert]; simp [Ne.symm p]

theorem readReg_ok {r : Register} {s t : St} {a : RegisterType r}
    (h : (PreSail.readReg r : SailM _) s = .ok a t) : s.regs.get? r = some a ∧ t = s := by
  unfold PreSail.readReg at h
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get] at h
  cases e : s.regs.get? r <;> rw [e] at h <;> cases h
  exact ⟨rfl, rfl⟩

/-- read PSTATE, change anything but EL, write it back -/
theorem K_pstate {β} (g : ProcState → ProcState) (hg : ∀ p, (g p).EL = p.EL) (f : PUnit → SailM β)
    (hf : ∀ u, K (f u)) :
    K ((PreSail.readReg Register.PSTATE : SailM _) >>= fun p => PreSail.writeReg Register.PSTATE (g p) >>= f) := by
  intro s
  change Post s (EStateM.bind _ _ s)
  unfold EStateM.bind
  split <;> rename_i e
  · rename_i a t
    obtain ⟨hr, rfl⟩ := readReg_ok e
    have step : Rel t { t with regs := t.regs.insert Register.PSTATE (g a) } := by
      refine ⟨fun q m => ?_, .inl ?_⟩
      · have : Register.PSTATE ≠ q := fun e => by subst e; revert m; decide
        change (t.regs.insert _ _).get? q = _
        rw [Std.ExtDHashMap.get?_insert]; simp [this]
      · unfold el
        change ((t.regs.insert _ _).get? Register.PSTATE).map _ = _
        rw [Std.ExtDHashMap.get?_insert_self, hr]; simp [hg]
    have h2 := hf ⟨⟩ { t with regs := t.regs.insert Register.PSTATE (g a) }
    change Post t (f ⟨⟩ _)
    revert h2
    cases f ⟨⟩ _ <;> exact fun h => step.trans h
  · have h := K_readReg Register.PSTATE s
    rw [e] at h; exact h

theorem K_pstate0 (g : ProcState → ProcState) (hg : ∀ p, (g p).EL = p.EL) :
    K ((PreSail.readReg Register.PSTATE : SailM _) >>= fun p => PreSail.writeReg Register.PSTATE (g p)) := by
  have h := K_pstate g hg (fun u => pure u) (fun _ => K_pure _)
  simpa using h

theorem K_ite {α} {c : Prop} [Decidable c] {x y : SailM α} (hx : K x) (hy : K y) : K (if c then x else y) := by
  split <;> assumption
theorem K_dite {α} {c : Prop} [Decidable c] {x : c → SailM α} {y : ¬c → SailM α} (hx : ∀ h, K (x h)) (hy : ∀ h, K (y h)) : K (dite c x y) := by
  split
  · exact hx _
  · exact hy _
theorem K_assert (p : Bool) (m : String) : K (PreSail.sail_assert p m : SailM Unit) := by
  unfold PreSail.sail_assert; split
  · exact K_pure _
  · exact K_throw _
theorem K_choose (p : Primitive) : K (PreSail.choose p : SailM p.reflect) := K_of_same _ (fun _ => rfl)
theorem K_lift {ε α} {x : SailM α} (h : K x) : K (ExceptT.run (liftM x : ExceptT ε SailM α)) := by
  show K (x >>= fun a => pure (Except.ok a))
  exact K_bind h (fun _ => K_pure _)
theorem K_run {α} (x : SailME α α) (h : K (ExceptT.run x)) : K (PreSail.PreSailME.run x) := by
  unfold PreSail.PreSailME.run
  refine K_bind h (fun a => ?_)
  rcases a with (e | a) | a
  · exact K_throw _
  · exact K_pure _
  · exact K_pure _
theorem K_bindE {ε α β} {x : ExceptT ε SailM α} {f : α → ExceptT ε SailM β} (hx : K (ExceptT.run x))
    (hf : ∀ a, K (ExceptT.run (f a))) : K (ExceptT.run (x >>= f)) := by
  show K (ExceptT.run x >>= fun r => match r with | .ok a => ExceptT.run (f a) | .error e => pure (Except.error e))
  refine K_bind hx (fun r => ?_)
  cases r
  · exact K_pure _
  · exact hf _
theorem K_pureE {ε α} (a : α) : K (ExceptT.run (pure a : ExceptT ε SailM α)) := K_pure _
theorem K_throwE {α β} (e : α) : K (ExceptT.run (PreSail.PreSailME.throw e : SailME α β)) := K_pure _

initialize missing : IO.Ref NameSet ← IO.mkRef {}
def lemmaName (c : Name) : Name := `Trial.keeps ++ c

elab "kstep" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOf ``Trial.K do
    if t.isForall then evalTactic (← `(tactic| intro _)) else evalTactic (← `(tactic| first | assumption | decide))
    return
  let x := t.getAppArgs.back!
  let setComp (x' : Expr) : TacticM Unit := do
    let args := t.getAppArgs
    replaceMainGoal [← g.replaceTargetDefEq (mkAppN t.getAppFn (args.set! (args.size - 1) x'))]
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  if x.isLet then setComp (x.letBody!.instantiate1 x.letValue!); return
  if x.isHeadBetaTarget then setComp x.headBeta; return
  if x.isAppOf ``letFun then run (← `(tactic| dsimp only [letFun])); return
  if let .reduced x' ← reduceMatcher? x then setComp x'.headBeta; return
  let fn := x.getAppFn
  let some c := fn.constName? | throwError "head is not a constant: {x}"
  -- early return: look at what is inside `ExceptT.run`
  if c == ``ExceptT.run then
    let y := x.getAppArgs.back!
    let yc := y.getAppFn.constName?.getD .anonymous
    let wrap (y' : Expr) : Expr := mkAppN fn (x.getAppArgs.set! (x.getAppArgs.size - 1) y')
    if y.isLet then setComp (wrap (y.letBody!.instantiate1 y.letValue!)); return
    if y.isHeadBetaTarget then setComp (wrap y.headBeta); return
    if let .reduced y' ← reduceMatcher? y then setComp (wrap y'.headBeta); return
    if yc == ``Bind.bind then run (← `(tactic| refine K_bindE ?_ (fun _ => ?_))); return
    if yc == ``Pure.pure then run (← `(tactic| exact K_pureE _)); return
    if yc == ``liftM || yc == ``MonadLiftT.monadLift || yc == ``MonadLift.monadLift then
      run (← `(tactic| apply K_lift)); return
    if yc == ``PreSail.PreSailME.throw || yc == ``Armv9.SailME.throw then run (← `(tactic| exact K_throwE _)); return
    if yc == ``ite then run (← `(tactic| (rw [apply_ite ExceptT.run]; refine K_ite ?_ ?_))); return
    if (← isMatcher yc) || yc.toString.endsWith "casesOn" then run (← `(tactic| split)); return
    let some y' ← unfoldDefinition? y | throwError "no rule inside ExceptT.run for {yc}"
    setComp (wrap y'.headBeta); return
  if c == ``Bind.bind then
    let a := x.getAppArgs
    let first := a[4]!
    let rest := a[5]!
    if first.isAppOf ``Pure.pure then setComp (rest.beta #[first.getAppArgs.back!]); return
    if first.isAppOf ``Bind.bind then run (← `(tactic| rw [bind_assoc])); return
    -- read PSTATE followed by a write of PSTATE
    let isPS (e : Expr) (f : Name) := (e.isAppOf f) && e.getAppArgs.any (·.isConstOf ``Register.PSTATE)
    if (isPS first ``PreSail.readReg || isPS first ``Armv9.readReg) then
      let st ← saveState
      try
        run (← `(tactic| (refine K_pstate (fun p => _) (fun p => ?hg) _ (fun _ => ?_)
          <;> try (exact rfl))))
        return
      catch _ => restoreState st
      try
        run (← `(tactic| (refine K_pstate0 (fun p => _) (fun p => ?hg) <;> try (exact rfl))))
        return
      catch _ => restoreState st
    run (← `(tactic| refine K_bind ?_ (fun _ => ?_))); return
  if c == ``Pure.pure then run (← `(tactic| exact K_pure _)); return
  if c == ``ite then run (← `(tactic| refine K_ite ?_ ?_)); return
  if c == ``dite then run (← `(tactic| refine K_dite (fun _ => ?_) (fun _ => ?_))); return
  if (← isMatcher c) || c.toString.endsWith "casesOn" then
    run (← `(tactic| split)); return
  if c == ``PreSail.writeReg then run (← `(tactic| exact K_writeReg _ _ (by decide) (by decide))); return
  if c == ``PreSail.readReg then run (← `(tactic| exact K_readReg _)); return
  if c == ``PreSail.sail_assert then run (← `(tactic| exact K_assert _ _)); return
  if c == ``PreSail.choose then run (← `(tactic| exact K_choose _)); return
  if c == ``PreSail.PreSailME.run || c == ``Armv9.SailME.run then run (← `(tactic| apply K_run)); return
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``EStateM.throw || c == ``throwThe then
    run (← `(tactic| exact K_throw _)); return
  if (← getEnv).contains (lemmaName c) then
    replaceMainGoal (← g.apply (← mkConstWithFreshMVarLevels (lemmaName c)))
    return
  if (← missing.get).contains c then throwError "callee {c} has no lemma"
  let some x' ← unfoldDefinition? x | throwError "no rule for {c}"
  setComp x'.headBeta

macro "keeps" : tactic => `(tactic| repeat' kstep)

partial def isMonadType (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  match e.getAppFn.constName? with
  | some ``EStateM => return true
  | some ``ExceptT => isMonadType e.getAppArgs[1]!
  | _ => match ← unfoldDefinition? e with
    | some e' => isMonadType e'.headBeta
    | none => return false

partial def closure (root : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    | some i => let m := env.header.moduleNames[i.toNat]!
                (`Armv9).isPrefixOf m && m != `Armv9.SpecializationV1 && m != `Armv9.Defs
    | none => false
  let seen ← IO.mkRef ({} : NameSet)
  let out ← IO.mkRef (#[] : Array Name)
  let rec go (n : Name) : MetaM Unit := do
    if (← seen.get).contains n then return
    seen.modify (·.insert n)
    unless ours n do return
    let info ← getConstInfo n
    if let some v := info.value? (allowOpaque := false) then
      for m in v.getUsedConstants do go m
    if (← forallTelescope info.type fun _ b => isMonadType b) then
      if info matches .defnInfo _ then
        unless n.components.any (fun p => p == `_unary || p == `_mutual) do out.modify (·.push n)
  go root
  out.get

/-- `K (c x y ..)`, for every argument; an argument that is a computation is assumed to keep -/
def statement (c : Name) : MetaM Expr := do
  let info ← getConstInfo c
  forallTelescope info.type fun xs body => do
    let app := mkAppN (mkConst c (info.levelParams.map Level.param)) xs
    let app ← if (← whnfR body).isAppOf ``ExceptT then mkAppM ``ExceptT.run #[app] else pure app
    let mut hyps := #[]
    for x in xs do
      if (← forallTelescope (← inferType x) fun _ b => isMonadType b) then
        hyps := hyps.push (← forallTelescope (← inferType x) fun ys _ => do
          mkForallFVars ys (← mkAppM ``Trial.K #[mkAppN x ys]))
    let concl ← mkAppM ``Trial.K #[app]
    mkForallFVars xs (← hyps.foldrM (fun h acc => mkArrow h acc) concl)

elab "keeps_closure " root:ident : command => do
  let rootName ← liftCoreM <| realizeGlobalConstNoOverload root
  let names ← liftTermElabM <| closure rootName
  let mut nok : Nat := 0
  let mut bad : Array (Name × String) := #[]
  let mut skipped : Nat := 0
  let mut slow : Array (Nat × Name) := #[]
  for c in names do
    if (← getEnv).contains (lemmaName c) then nok := nok + 1; continue
    let t0 ← IO.monoMsNow
    try
      liftTermElabM <|
        withTheReader Core.Context (fun k => { k with maxHeartbeats := 400000000, maxRecDepth := 20000 }) <|
        withCurrHeartbeats do
        let type ← instantiateMVars (← statement c)
        let mvar ← mkFreshExprSyntheticOpaqueMVar type
        let tac ← `(tactic| (intros; unfold $(mkIdent c):ident; keeps; done))
        let before := (← getThe Core.State).messages
        modifyThe Core.State fun st => { st with messages := {} }
        let left ← Term.withoutErrToSorry <| Tactic.run mvar.mvarId! (withoutRecover (evalTactic tac))
        let logged := (← getThe Core.State).messages
        modifyThe Core.State fun st => { st with messages := before }
        if logged.hasErrors then
          throwError "{(String.intercalate " " (← logged.toList.mapM (·.data.toString))).take 600}"
        unless left.isEmpty do throwError "goals left: {← left.head!.getType}"
        let val ← instantiateMVars mvar
        if val.hasSorry then throwError "sorry"
        addDecl <| .thmDecl { name := lemmaName c, levelParams := (← getConstInfo c).levelParams, type, value := val }
      nok := nok + 1
    catch e =>
      let msg ← e.toMessageData.toString
      missing.modify (·.insert c)
      if (msg.splitOn "has no lemma").length > 1 then skipped := skipped + 1
      else bad := bad.push (c, (msg.take 300).toString.replace "\n" " ")
    let dt := (← IO.monoMsNow) - t0
    if dt > 5000 then slow := slow.push (dt / 1000, c)
  logInfo m!"keeps_closure {rootName}: {names.size} monadic functions, {nok} proved, {bad.size} failed, {skipped} blocked by a failed callee; over 5 s: {slow}"
  for (c, msg) in bad do logInfo m!"FAIL {c}: {msg}"

end Trial
