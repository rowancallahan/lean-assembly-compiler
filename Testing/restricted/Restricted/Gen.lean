/- `keeps_closure f`: a theorem `keeps.g` for every monadic function `g` that `f` can reach,
callees first, each proved by the tactic `keeps` from the lemmas of those before it. -/
import Restricted.Prims
import Lean
open Lean Meta Elab Tactic Command
open LeanRV64D LeanRV64D.Functions Sail Sail.ConcurrencyInterfaceV1

namespace Restricted

def lemmaName (c : Name) : Name := `Restricted.keeps ++ c

/-- Is the result type the Sail monad, with or without early return? Abbreviations are unfolded
one at a time (`whnfR` would go on into `EStateM`'s function type). -/
partial def isMonadType (e : Expr) : MetaM Bool := do
  let e := e.consumeMData
  match e.getAppFn.constName? with
  | some ``EStateM => return true
  | some ``ExceptT => isMonadType e.getAppArgs[1]!
  | _ =>
    match ← unfoldDefinition? e with
    | some e' => isMonadType e'.headBeta
    | none => return false

def isMonadic (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ body => isMonadType body

/-- An access width that fits a machine address. -/
def Small (w : Nat) : Prop := w < 2 ^ 64

section
variable [Scope]

theorem K_liftBind {ε α β} [Post ε] [Post β] {s0 : St} {x : SailM α} {g : α → ExceptT ε SailM β}
    (h : KM.K (m := SailM) s0 (x >>= fun a => ExceptT.run (g a))) :
    K s0 ((liftM x : ExceptT ε SailM α) >>= g) := by
  show KM.K (m := SailM) s0 (ExceptT.run _)
  rw [run_lift_bind]; exact h

end

/-- Widths bounded by an assertion of the model. -/
theorem small_le {w k : Int} (h : decide (w ≤ k) = true) (hk : k ≤ 1000) : Small w.toNat := by
  unfold Small
  have := of_decide_eq_true h
  omega

theorem small_ite {c : Prop} [Decidable c] {a b : Int} (ha : Small a.toNat) (hb : Small b.toNat) :
    Small (if c then a else b).toNat := by
  split <;> assumption

theorem small_48 {w : Int} {c : Bool} (h : (w == 4 || c && w == 8) = true) : Small w.toNat := by
  unfold Small
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  omega

/-- The element width of a vector instruction: at most 8 bytes. -/
theorem sew_small {u : Unit} {s t : St} {w : Int} (h : get_sew_bytes u s = .ok w t) :
    Small w.toNat := by
  unfold get_sew_bytes get_sew get_sew_pow at h
  simp only [bind_assoc, pure_bind] at h
  obtain ⟨v, s1, _, h⟩ := bind_ok h
  obtain ⟨_, s2, k, h⟩ := bind_ok h
  have less := of_decide_eq_true (assert_ok k).1
  cases h
  have low : 0 ≤ BitVec.toNatInt (_get_Vtype_vsew v) := Int.natCast_nonneg _
  revert less low
  generalize BitVec.toNatInt (_get_Vtype_vsew v) = n
  intro less low
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  unfold Small
  rcases this with rfl | rfl | rfl | rfl <;> decide

theorem K_sew [Scope] {s0 : St} {β} [Post β] (g : Int → SailM β) (keep : K s0 (get_sew_bytes ()))
    (hg : ∀ w : Int, Small w.toNat → K s0 (g w)) : K s0 (get_sew_bytes () >>= g) :=
  bind_fact (fun w => Small w.toNat) keep (fun _ _ _ _ h => sew_small h) (fun w _ q => hg w q)

theorem K_sewE [Scope] {s0 : St} {ε β} [Post ε] [Post β] (g : Int → ExceptT ε SailM β)
    (keep : K s0 (get_sew_bytes ())) (hg : ∀ w : Int, Small w.toNat → K s0 (g w)) :
    K s0 ((liftM (get_sew_bytes ()) : ExceptT ε SailM _) >>= g) :=
  K_liftBind (K_sew (fun w => ExceptT.run (g w)) keep hg)

macro "post" : tactic => `(tactic| first
  | trivial
  | (exact ⟨trivial, trivial⟩)
  | assumption
  | (intro _; decide)
  | (unfold Small; decide)
  | (unfold Small; split <;> decide)
  | (unfold Small; omega)
  | (exact small_ite (by assumption) (by assumption))
  | (exact small_48 (by assumption))
  | (exact small_le (by assumption) (by decide))
  | (unfold Small LeanRV64D.Functions.vlewidth_pow_forwards; split <;> decide)
  | (exact absurd (by assumption : Scope.par = true) (by assumption))
  | (exact (by assumption : Scope.par = true → Small _) (by assumption))
  | (dsimp only [Post.P]; split <;> trivial)
  | (intro _ _ _ h; cases h <;> rfl))

private def goalComp (g : MVarId) : MetaM (Option (Expr × Expr)) := do
  let t ← instantiateMVars (← g.getType)
  let t := t.consumeMData
  unless t.isAppOf ``KM.K || t.isAppOf ``Restricted.K do return none
  return some (t, t.getAppArgs.back!)

private def evalStr (s : TacticM Unit) : TacticM Bool := do
  let st ← saveState
  try s; return true
  catch _ => restoreState st; return false

initialize missing : IO.Ref NameSet ← IO.mkRef {}

/-- One step on the main goal. -/
elab "keeps_step" : tactic => withMainContext do
  let g ← getMainGoal
  let some (t, x) ← goalComp g
    | -- not a `K` goal: introduce, or a `Post` obligation
      let ty ← whnfR (← g.getType)
      if (ty.find? (·.isConstOf ``Restricted.Scope.on)).isSome then
        evalTactic (← `(tactic| first | assumption | (intro _; decide)))
      else if ty.isForall then evalTactic (← `(tactic| intro _))
      else evalTactic (← `(tactic| post))
      return
  let setComp (x' : Expr) : TacticM Unit := do
    let args := t.getAppArgs
    let t' := mkAppN t.getAppFn (args.set! (args.size - 1) x')
    replaceMainGoal [← g.replaceTargetDefEq t']
  if x.isLet then
    setComp (x.letBody!.instantiate1 x.letValue!); return
  if x.isHeadBetaTarget then
    setComp x.headBeta; return
  if x.isAppOf ``letFun then
    evalTactic (← `(tactic| dsimp only [letFun])); return
  if let .reduced x' ← reduceMatcher? x then
    setComp x'.headBeta; return
  -- a recursor left by unfolding a big match
  if let some (.recInfo r) := (x.getAppFn.constName?.bind (← getEnv).find?) then
    let major := x.getAppArgs[r.getMajorIdx]!
    if major.isFVar then
      replaceMainGoal ((← g.cases major.fvarId!).toList.map (·.mvarId))
    else
      let x' ← whnfCore x
      if x' != x then setComp x'
      else
        let (vars, g') ← g.generalize #[{ expr := major }]
        replaceMainGoal ((← g'.cases vars[0]!).toList.map (·.mvarId))
    return
  let fn := x.getAppFn
  let some c := fn.constName? | throwError "keeps: head is not a constant: {x}"
  let run (stx : TSyntax `tactic) : TacticM Unit := evalTactic stx
  if c == ``Bind.bind then
    let first := x.getAppArgs[4]!
    -- `pure a >>= f`, also behind a match on a known constructor
    let first' ← match ← reduceMatcher? first with
      | .reduced e => pure e.headBeta
      | _ => pure first
    if first'.isAppOf ``Pure.pure then
      setComp (x.getAppArgs[5]!.beta #[first'.getAppArgs.back!]); return
    let isPriv (e : Expr) := (e.isAppOf ``PreSail.readReg || e.isAppOf ``readReg) &&
      e.getAppArgs.back!.isConstOf ``Register.cur_privilege
    let isMstatusWrite (e : Expr) := match e with
      | .lam _ _ body _ =>
        let w := if body.isAppOf ``Bind.bind then body.getAppArgs[4]! else body
        (w.isAppOf ``PreSail.writeReg || w.isAppOf ``LeanRV64D.writeReg) && w.getAppArgs.any (·.isConstOf ``Register.mstatus)
      | _ => false
    if (first.isAppOf ``PreSail.readReg || first.isAppOf ``LeanRV64D.readReg)
        && first.getAppArgs.back!.isConstOf ``Register.mstatus
        && isMstatusWrite x.getAppArgs[5]! then
      run (← `(tactic| (first
        | refine K_mstatus _ _ (fun v => ?_) (fun _ => ?_)
        | refine K_writeMstatus _ (fun v => ?_))))
      run (← `(tactic| (first | exact mstatus_vs _ _ | exact mstatus_fs _ _ | exact mstatus_sd _ _)))
      return
    -- keep the privilege level known for the code that follows: `(priv >>= g) >>= f`
    if first.isAppOf ``Bind.bind then
      let inner := first.getAppArgs[4]!
      if isPriv inner || (inner.isAppOf ``liftM && isPriv inner.getAppArgs.back!) then
        run (← `(tactic| rw [bind_assoc])); return
    if first.isAppOf ``LeanRV64D.Functions.get_sew_bytes then
      run (← `(tactic| refine K_sew _ ?_ (fun _ _ => ?_))); return
    if first.isAppOf ``liftM && first.getAppArgs.back!.isAppOf ``LeanRV64D.Functions.get_sew_bytes then
      run (← `(tactic| refine K_sewE _ ?_ (fun _ _ => ?_))); return
    let isAssert (e : Expr) := e.isAppOf ``PreSail.sail_assert || e.isAppOf ``LeanRV64D.sail_assert
    if isAssert first then
      run (← `(tactic| refine K_assert _ _ _ (fun _ => ?_)))
    else if first.isAppOf ``liftM && isAssert first.getAppArgs.back! then
      run (← `(tactic| refine K_assertE _ _ _ (fun _ => ?_)))
    else if isPriv first then
      run (← `(tactic| apply K_readPriv (Start.user (by assumption))))
    else if first.isAppOf ``liftM && isPriv first.getAppArgs.back! then
      run (← `(tactic| apply K_readPrivE (Start.user (by assumption))))
    else
      run (← `(tactic| refine KM.bind ?_ ?_))
    return
  if c == ``Pure.pure then run (← `(tactic| (refine KM.pure ?_))); return
  if c == ``ite then
    run (← `(tactic| refine K_ite (fun c => ?_) (fun c => ?_)
      <;> try (exact absurd c (by decide))))
    return
  if c == ``dite then run (← `(tactic| refine K_dite (fun _ => ?_) (fun _ => ?_))); return
  if let some info ← getMatcherInfo? c then
    if info.numAlts > 40 then
      let discr := x.getAppArgs[info.getFirstDiscrPos]!
      if info.numDiscrs == 1 && discr.isFVar && !(← inferType discr).isConstOf ``String
          && !(← whnf (← inferType discr)).getAppFn.isConstOf ``BitVec then
        let cases ← g.cases discr.fvarId!
        replaceMainGoal (cases.toList.map (·.mvarId))
        return
      let some x' ← delta? x (· == c) | throwError "keeps: cannot unfold {c}"
      setComp x'.headBeta; return
  if (← isMatcher c) || c.toString.endsWith "casesOn" then
    let st ← saveState
    try
      run (← `(tactic| split))
    catch e =>
      restoreState st
      run (← `(tactic| dsimp only))
      let g' ← getMainGoal
      if (← g'.getType) == (← g.getType) then throw e
    return
  if c == ``PreSail.writeReg then
    run (← `(tactic| refine K_writeReg _ _ (by decide) (by decide))); return
  if c == ``PreSail.readReg then
    let some r := x.getAppArgs.back!.constName? | throwError "keeps: register is not a constant"
    run (← `(tactic| refine K_readReg $(mkIdent r) (fun _ => ?_))); return
  if c == ``List.forM then run (← `(tactic| refine K_listForM _ _ (fun _ => ?_))); return
  if c == ``Eq.rec || c == ``Eq.ndrec || c == ``Eq.mpr then
    run (← `(tactic| (subst_vars; dsimp only))); return
  if c == ``ForIn'.forIn' then run (← `(tactic| refine K_forIn' _ _ _ ?_ ?_)); return
  if c == ``ForIn.forIn then run (← `(tactic| refine K_forIn _ _ _ ?_ ?_)); return
  if c == ``untilFuelM then run (← `(tactic| refine K_untilFuelM _ _ _ _ ?_ ?_ ?_)); return
  if c == ``liftM || c == ``MonadLiftT.monadLift || c == ``MonadLift.monadLift then
    run (← `(tactic| apply K_lift)); return
  if c == ``SailME.run || c == ``PreSail.PreSailME.run then run (← `(tactic| apply K_run)); return
  if c == ``SailME.throw || c == ``PreSail.PreSailME.throw then
    run (← `(tactic| refine K_throwE _ ?_)); return
  if c == ``MonadExcept.throw || c == ``MonadExceptOf.throw || c == ``EStateM.throw
      || c == ``throwThe then
    run (← `(tactic| (first | exact K_errorE _ | exact K_error _)))
    return
  -- `recs`: the lemma being proved by recursion is a local, not yet in the environment
  let recursive := (← getLCtx).any fun d =>
    d.isAuxDecl && c.componentsRev.head? == some d.userName
  if recursive || (← getEnv).contains (lemmaName c) then
    if recursive then
      let id := mkIdent (`keeps ++ c)
      run (← `(tactic| apply $id))
    else
      let lemma ← mkConstWithFreshMVarLevels (lemmaName c)
      let st ← saveState
      try replaceMainGoal (← g.apply lemma)
      catch _ =>
        restoreState st
        run (← `(tactic| (refine K_raw ?_; apply $(mkIdent (lemmaName c)))))
    return
  if (← missing.get).contains c then throwError "keeps: callee {c} has no lemma"
  -- small wrappers: unfold
  let some x' ← unfoldDefinition? x | throwError "keeps: no rule for {c}"
  setComp x'.headBeta

macro "keeps" : tactic => `(tactic| repeat' keeps_step)

/-- Constants of the model (and of Sail) that `root` can reach with a monadic type, callees first. -/
partial def closure (root : Name) : MetaM (Array Name) := do
  let env ← getEnv
  let ours (n : Name) : Bool := match env.getModuleIdxFor? n with
    -- the wrappers in SpecializationV1 are unfolded by `keeps` instead
    | some i => let m := env.header.moduleNames[i.toNat]!
                (`LeanRV64D).isPrefixOf m && m != `LeanRV64D.SpecializationV1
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
    if (← isMonadic info.type) then
      if (info matches .defnInfo _) || (info matches .opaqueInfo _) || (info matches .axiomInfo _) then
        unless n.components.any (fun p => p == `_unary || p == `_mutual) do
          out.modify (·.push n)
  go root
  out.get

/-- The statement for `c`: every argument that is a computation is assumed to keep `s0`. -/
def statement (c : Name) : MetaM Expr := do
  let info ← getConstInfo c
  let us := info.levelParams.map Level.param
  withLocalDecl `sc .instImplicit (mkConst ``Restricted.Scope) fun sc => do
  withLocalDecl `inst .instImplicit (← mkAppOptM ``HooksOk #[some sc]) fun q => do
  withLocalDecl `s0 .implicit (mkConst ``Restricted.St) fun s0 => do
    let hu ← mkAppOptM ``Start #[some sc, some s0]
    withLocalDeclD `h0 hu fun h0 => do
      forallTelescope (info.instantiateTypeLevelParams us) fun xs _ => do
        let app := mkAppN (mkConst c us) xs
        let mut hyps : Array (Name × Expr) := #[]
        for x in xs do
          let ty ← inferType x
          if (← isMonadic ty) then
            let h ← forallTelescopeReducing ty fun ys _ => do
              mkForallFVars ys (← mkAppM ``Restricted.K #[s0, mkAppN x ys])
            hyps := hyps.push (`hx, h)
          else if (ty.find? (·.isConstOf ``ExecutionResult)).isSome && !(← isProp ty) then
            if !(← inferType ty).isProp && !ty.isSort then
              hyps := hyps.push (`hv, ← mkAppM ``Post.P #[x])
        let concl ← mkAppM ``Restricted.K #[s0, app]
        let rec add (i : Nat) (acc : Array Expr) : MetaM Expr := do
          if h : i < hyps.size then
            withLocalDeclD hyps[i].1 hyps[i].2 fun y => add (i + 1) (acc.push y)
          else mkForallFVars (#[sc, q, s0, h0] ++ xs ++ acc) concl
        add 0 #[]

syntax "keeps_closure " ident : command
/-- The same for everything `f` calls, but not `f`: its lemma is written by hand. -/
syntax "keeps_callees " ident : command

/-- They write registers that hold rights, and only dead branches call them in a User run. -/
def byHand : List Name :=
  [-- the way to memory: by hand, in Writes.lean
   ``LeanRV64D.Functions.write_ram, ``LeanRV64D.Functions.checked_mem_write,
   ``LeanRV64D.Functions.mem_write_value_priv_meta, ``LeanRV64D.Functions.mem_write_value_priv,
   ``LeanRV64D.Functions.mem_write_value_meta, ``LeanRV64D.Functions.mem_write_value,
   ``LeanRV64D.Functions.write_pte, ``LeanRV64D.Functions.update_and_write_pte,
   ``LeanRV64D.Functions.translate_TLB_hit, ``LeanRV64D.Functions.translate_TLB_miss,
   ``LeanRV64D.Functions.translate_and_write_value, ``LeanRV64D.Functions.vmem_write_addr,
   ``LeanRV64D.Functions.vmem_write,
   -- the way from memory: by hand, in Reads.lean
   ``LeanRV64D.Functions.read_ram, ``LeanRV64D.Functions.checked_mem_read,
   ``LeanRV64D.Functions.mem_read_priv_meta, ``LeanRV64D.Functions.mem_read_meta,
   ``LeanRV64D.Functions.mem_read_priv, ``LeanRV64D.Functions.mem_read,
   ``LeanRV64D.Functions.read_pte, ``LeanRV64D.Functions.vmem_read_addr,
   ``LeanRV64D.Functions.vmem_read, ``LeanRV64D.Functions.translate_and_read_value,
   -- the devices: by hand, in Devices.lean
   ``LeanRV64D.Functions.mmio_write, ``LeanRV64D.Functions.clint_store,
   ``LeanRV64D.Functions.clint_dispatch, ``LeanRV64D.Functions.sig_store,
   ``LeanRV64D.Functions.htif_store, ``LeanRV64D.Functions.reset_htif,
   ``LeanRV64D.Functions.write_mip, ``LeanRV64D.Functions.write_sip,
   ``LeanRV64D.Functions.set_mtvec, ``LeanRV64D.Functions.set_stvec,
   ``LeanRV64D.Functions.zicfilp_restore_elp_on_xret,
   -- printing; only behind `get_config_print_instr`, which is false
   ``LeanRV64D.Functions.assembly_forwards, ``LeanRV64D.Functions.instruction_to_str,
   ``LeanRV64D.Functions.set_xepc, ``LeanRV64D.Functions.pmpWriteCfgReg, ``LeanRV64D.Functions.pmpWriteAddrReg]

private def run (root : Syntax) (withRoot : Bool) : CommandElabM Unit := do
    let rootName ← liftCoreM <| realizeGlobalConstNoOverload root
    let names ← liftTermElabM <| closure rootName
    let names := names.filter (!byHand.contains ·)
    let names := if withRoot then names else names.filter (· != rootName)
    let mut nOk : Nat := 0
    let mut bad : Array MessageData := #[]
    for c in names do
      if (← getEnv).contains (lemmaName c) then continue
      try
        liftTermElabM <|
          withTheReader Core.Context (fun k => { k with maxHeartbeats := 3000000000, maxRecDepth := 100000 }) <|
          withCurrHeartbeats do
          let type ← instantiateMVars (← statement c)
          let mvar ← mkFreshExprSyntheticOpaqueMVar type
          let unfoldId := mkIdent c
          let tac ← `(tactic| (intros; unfold $unfoldId; keeps; all_goals keeps_step; done))
          let before := (← getThe Core.State).messages
          modifyThe Core.State fun st => { st with messages := {} }
          let left ← Term.withoutErrToSorry <|
            Tactic.run mvar.mvarId! (withoutRecover (evalTactic tac))
          let logged := (← getThe Core.State).messages
          modifyThe Core.State fun st => { st with messages := before }
          if logged.hasErrors then
            let texts ← logged.toList.mapM (·.data.toString)
            throwError "{(String.intercalate "\n" texts).take 1500}"
          unless left.isEmpty do throwError "goals left:\n{goalsToMessageData left}"
          let val ← instantiateMVars mvar
          if val.hasSorry then throwError "proof has sorry"
          let levels := (← getConstInfo c).levelParams
          addDecl <| .thmDecl { name := lemmaName c, levelParams := levels, type, value := val }
        nOk := nOk + 1
      catch e =>
        let msg := m!"{c}: {e.toMessageData}"
        missing.modify (·.insert c)
        bad := bad.push msg
    logInfo m!"keeps_closure {rootName}: {names.size} monadic functions, {nOk} proved, {bad.size} failed"
    unless bad.isEmpty do
      logError (MessageData.joinSep (bad.toList.take 15) "\n\n")

elab_rules : command
  | `(keeps_closure $root) => run root true
  | `(keeps_callees $root) => run root false

end Restricted
