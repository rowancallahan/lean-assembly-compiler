/- LoopsEq.lean: TRIAL tactic `loops_eq`: the user's program with `for`, `break`, `continue`, `return` equals the one with hidden defs that DoTrial.lean writes, for ALL inputs (Testing/notes/FOR_TODAY.md).
Lean's `for` is `loop` (`for_id`); each `loop` becomes the hidden def that stands at its place (`loop_is`, proved once); then only decisions are left, taken one at a time.
Untrusted: it only looks for a proof, the kernel checks it.  It knows the hidden defs by their names (`l0__f`, `j1__f`, `S0__f`).  Used by loops.py with PROVE=1. -/
import Lean
import HiddenLoop
theorem for_id (f : Nat → σ → Id (ForInStep σ)) (a b : Nat) (s : σ) : (forIn (m := Id) [a:b] s f) = loop f 1 (b - a) a s := for_range f a b s
/-- as `hidden_loop`, read from Lean's side: `e` takes nano's result apart into Lean's state -/
theorem loop_is (f : Nat → σ → ForInStep σ) (L : Nat → Nat → σ → τ) (e : τ → σ) (P : σ → Prop) (h0 : ∀ i s, P s → e (L 0 i s) = s)
    (h1 : ∀ n i s, P s → e (L (n + 1) i s) = match f i s with | .done s => s | .yield s => e (L n (i + 1) s)) (hP : ∀ i s s', P s → f i s = .yield s' → P s') :
    ∀ n i s, P s → loop f 1 n i s = e (L n i s)
  | 0, i, s, h => (h0 i s h).symm
  | n + 1, i, s, h => by
    rw [h1 n i s h, loop]; cases hf : f i s with
    | done s' => rfl
    | yield s' => exact loop_is f L e P h0 h1 hP n (i + 1) s' (hP i s s' h hf)
open Lean Meta Elab Tactic
/-- the components of a state `A × B × ..`, without `Unit` -/
partial def leaves (ty v : Expr) : MetaM (List Expr) := do
  match (← whnfR ty).consumeMData with
  | .app (.app (.const ``Prod _) a) b => return (← leaves a (← mkAppM ``Prod.fst #[v])) ++ (← leaves b (← mkAppM ``Prod.snd #[v]))
  | t => if t.isAppOf ``PUnit || t.isConstOf ``Unit then return [] else return [v]
/-- a state from its components -/
partial def fill (ty : Expr) (l : List Expr) : MetaM (Expr × List Expr) := do
  match (← whnfR ty).consumeMData with
  | .app (.app (.const ``Prod _) a) b => let (x, l) ← fill a l; let (y, l) ← fill b l; return (← mkAppM ``Prod.mk #[x, y], l)
  | t => if t.isAppOf ``PUnit || t.isConstOf ``Unit then return (mkConst ``Unit.unit, l) else match l with | x :: l => return (x, l) | [] => throwError "loop_step: a component is missing"
def hid (pre : String) (e : Expr) : Option Nat := do
  let .const (.str _ s) _ := e.getAppFn | none
  guard (s.startsWith pre); let d := (s.drop 1).takeWhile Char.isDigit; guard ((s.drop (1 + d.toString.length)).startsWith "__"); d.toNat?
def isL (e : Expr) : Bool := (hid "l" e).isSome && e.getAppNumArgs ≥ 2
def isLoop (e : Expr) : Bool := e.isAppOfArity ``loop 6
/-- all closed subterms with `p`, outermost first, in the order of the text -/
partial def subsM (p : Expr → Bool) (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return   -- a shared part once: the terms are small as graphs, not as trees
  modify fun (h, o) => (h.insert e, if p e && !e.hasLooseBVars then o.push e else o)
  match e with
  | .app .. => if e.getAppFn.isLambda then subsM p e.getAppFn
               for a in e.getAppArgs do subsM p a
  | .lam _ t b _ | .forallE _ t b _ => subsM p t; subsM p b
  | .letE _ t v b _ => subsM p t; subsM p v; subsM p b
  | .mdata _ b | .proj _ _ b => subsM p b
  | _ => pure ()
def subs (p : Expr → Bool) (e : Expr) (o : Array Expr) : Array Expr := o ++ ((subsM p e).run ({}, #[])).2.2
def inner (p : Expr → Bool) (e : Expr) : Bool := e.getAppArgs.any fun a => (a.find? p).isSome
/-- one loop of Lean's side becomes nano's hidden def (`loop_is`); new goals: the end, a round, `none` stays, `none` at the start -/
elab "loop_step" : tactic => withMainContext do
  let g ← getMainGoal; let t ← instantiateMVars (← g.getType)
  let qs := (subs isLoop t #[]).filter (fun e => !((e.getArg! 5).find? isLoop).isSome && !((e.getArg! 3).find? isLoop).isSome)
  let cs := (subs isL t #[]).filter (fun e => !inner isLoop e)
  -- a loop and a def belong together if the rounds, the first number and the state are the same; the last arguments of the def are the state: with an `Option` for `return` in front it is no argument
  let fit (q c : Expr) : MetaM (Option (Expr × Expr × Nat × Nat × Bool)) := withReducible do
    let as := c.getAppArgs; let st ← leaves (q.getArg! 0) (q.getArg! 5); let k := st.length
    let same (l : List Expr) : MetaM Bool := do if as.size < l.length + 2 then return false else ((as.extract (as.size - l.length) as.size).toList.zip l).allM fun (a, b) => do isDefEq a (← whnfR b)
    if !(← isDefEq as[0]! (q.getArg! 3)) || !(← isDefEq as[1]! (q.getArg! 4)) then return none
    if let x :: r := st then if (← whnfR x).isAppOfArity ``Option.none 1 then if ← same r then return some (q, c, k - 1, k, true)
    if ← same st then return some (q, c, k, k, false) else return none
  let fs ← (qs.toList.flatMap fun q => cs.toList.map fun c => (q, c)).filterMapM fun (q, c) => fit q c
  let some (q, c, m, ls, hasR) := fs.head? | throwError "loop_step: no loop and hidden def that belong together"
  if fs.any fun (q', c', _) => (q' == q) != (c' == c) then throwError "loop_step: two branches have loops that look alike; a decision must come first"
  if inner (·.isAppOf ``ite) c then throwError "loop_step: a parameter of the hidden def still waits for a decision"   -- Lean's loop may already stand in one of its branches
  let #[σ, f, _, n, i, s] := q.getAppArgs | throwError "loop_step: loop"
  let cn := c.getAppFn; let as := c.getAppArgs; let ps := as.extract 2 (as.size - m)
  let L ← withLocalDeclsD #[(`n, fun _ => pure (mkConst ``Nat)), (`i, fun _ => pure (mkConst ``Nat)), (`s, fun _ => pure σ)] fun xs => do
    let l ← leaves σ xs[2]!; mkLambdaFVars xs (mkAppN cn (#[xs[0]!, xs[1]!] ++ ps ++ (if hasR then l.drop 1 else l).toArray))
  let τ ← inferType c
  let e ← withLocalDeclD `q τ fun z => do
    let vs ← match (← whnfR τ).getAppFn with
      | .const T _ => if isStructure (← getEnv) T && (T.getString!.startsWith "S") then (getStructureFields (← getEnv) T).toList.mapM fun x => mkAppM (T ++ x) #[z] else pure [z]
      | _ => pure [z]
    mkLambdaFVars #[z] (← fill σ (if ls == 0 then [] else vs)).1
  let P ← withLocalDeclD `s σ fun z => do if hasR then mkLambdaFVars #[z] (← mkEq (← mkAppM ``Prod.fst #[z]) (← mkAppOptM ``Option.none #[(← whnfR (← inferType (← mkAppM ``Prod.fst #[z]))).appArg!])) else mkLambdaFVars #[z] (mkConst ``True)
  let th ← mkAppM ``loop_is #[f, L, e, P]
  let (ms, _, _) ← forallMetaTelescope (← inferType th)   -- h0 h1 hP n i s hs
  let eq := mkAppN th ms; unless ← isDefEq ms[3]! n <&&> isDefEq ms[4]! i <&&> isDefEq ms[5]! s do throwError "loop_step: {ms}"
  let r ← g.rewrite t eq; let g' ← g.replaceTargetEq r.eNew r.eqProof
  replaceMainGoal [g', ms[0]!.mvarId!, ms[1]!.mvarId!, ms[2]!.mvarId!, ms[6]!.mvarId!]
/-- the hidden defs of the goal are written out (the `j` and, if they start with a successor, the `l`) -/
elab "hid_simp" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let first (e : Expr) : Bool := let n := e.getArg! 0; n.isAppOf ``HAdd.hAdd || n.nat? == some 0 || n.isAppOf ``Nat.succ || n.isRawNatLit   -- not `4 - 0`: simp would unroll it
  let ns := ((subs (fun e => (hid "j" e).isSome || isL e && first e) t #[]).map (·.getAppFn.constName!)).toList.eraseDups
  let ss ← ns.toArray.mapM fun n => `(Parser.Tactic.simpLemma| $(mkIdent (`_root_ ++ n)):ident)
  evalTactic (← `(tactic| simp only [for_id, $[$ss],*]))
/-- a state with an `Option` in front is taken apart, and the `Option` is `none` -/
syntax "st_open " ident ident : tactic
macro_rules | `(tactic| st_open $s $h) => `(tactic| first | (obtain ⟨a, b⟩ : Prod _ _ := $s; (try (simp only at $h:ident; subst $h:ident))) | skip)
/-- a structure or pair, then the `Option` in front, by cases -/
partial def open_ (g : MVarId) (q : FVarId) (k : Nat) : MetaM (List MVarId) := g.withContext do 
  let T := (← whnfR (← q.getType)).getAppFn.constName!; let env ← getEnv
  if k == 0 || !(T == ``Prod || T == ``Option || isStructure env T && T.getString!.startsWith "S") then return [g]
  let r ← g.cases q; let mut o := []
  for a in r do
    if T != ``Option && a.fields.size > 0 then o := o ++ (← open_ a.mvarId a.fields[0]!.fvarId! (k - 1)) else o := o ++ [a.mvarId]
  return o
/-- one decision: the first condition with no other decision in it, or else a `match` on what a loop gives back -/
elab "dec_step" : tactic => withMainContext do
  let g ← getMainGoal; let t ← instantiateMVars (← g.getType); let env ← getEnv
  let dec (e : Expr) : Bool := e.isAppOf ``ite || (e.getAppFn.constName?.any fun n => isMatcherCore env n || isCasesOnRecursor env n)
  let cs := (subs (fun e => e.isAppOf ``ite) t #[]).map (·.getArg! 1)
  if let some c := cs.find? (fun c => (c.find? dec).isNone && !(c.find? isLoop).isSome) then
    let (a, b) ← g.byCases c `hdec; replaceMainGoal [a.mvarId, b.mvarId]
    evalTactic (← `(tactic| all_goals (simp only [$(mkIdent `hdec):ident, if_true, if_false, Bool.false_eq_true, Bool.true_eq_false, reduceCtorEq, false_implies])))
  else
    let ms := subs (fun e => dec e && !e.isAppOf ``ite) t #[]
    let some x := ms.findSome? (fun m => (subs (fun e => isL e || isLoop e) m #[]).find? (fun e => if isLoop e then ((e.getArg! 5).find? fun e => isLoop e || isL e || dec e).isNone else !inner (fun e => isL e || isLoop e || dec e) e)) | throwError "dec_step: nothing to decide"
    let hs := ((← getLCtx).foldl (fun o d => if d.isImplementationDetail then o else o.push d.fvarId) #[])
    let hs ← hs.filterM fun h => do isProp (← h.getType)   -- a decision made before may speak of it
    let (_, q, g) ← g.generalizeHyp #[{ expr := x, xName? := `q }] hs
    replaceMainGoal (← open_ g q[0]! 2)
    evalTactic (← `(tactic| all_goals try simp only [reduceCtorEq, false_implies]))
syntax "loops_hP" : tactic
syntax "loops_fin" : tactic
macro_rules | `(tactic| loops_fin) => `(tactic| first | with_reducible rfl | (dec_step <;> loops_fin) | rfl | (simp_all; done))
macro_rules | `(tactic| loops_hP) => `(tactic| first | (intro g; cases g; rfl) | (intro g; cases g; done) | (dec_step <;> loops_hP) | trivial)
/-- every loop gets a name: for "`none` stays" its value does not matter -/
syntax "loops_gen" : tactic
elab_rules : tactic | `(tactic| loops_gen) => withMainContext do
  let g ← getMainGoal; let t ← instantiateMVars (← g.getType)
  let some x := (subs isLoop t #[]).find? (fun e => ((e.getArg! 5).find? isLoop).isNone) | return
  let (q, g) ← g.generalize #[{ expr := x, xName? := `q }]
  replaceMainGoal (← open_ g q[0]! 2); evalTactic (← `(tactic| all_goals loops_gen))

/-- the whole proof.  A step that fits is kept: a failure behind it is an error there, and nothing is tried again -/
syntax "loops_eq" : tactic
elab_rules : tactic | `(tactic| loops_eq) => do
  evalTactic (← `(tactic| (repeat hid_simp) <;> (try simp only [Id.run, pure, bind])))
  if (← getUnsolvedGoals).isEmpty then return
  let fits (t : TSyntax `tactic) : TacticM Bool := do let s ← saveState; try evalTactic t; pure true catch _ => s.restore; pure false
  if ← fits (← `(tactic| loop_step)) then
    let [g, h0, h1, hP, hS] ← getGoals | throwError "loops_eq: goals"
    let on (g : MVarId) (t : TSyntax `tactic) : TacticM Unit := do setGoals [g]; evalTactic t; unless (← getUnsolvedGoals).isEmpty do throwError "loops_eq: open goals {← getUnsolvedGoals}"
    on g (← `(tactic| loops_eq))
    on h0 (← `(tactic| (intro _ s h; st_open s h; (repeat hid_simp) <;> loops_fin)))
    on h1 (← `(tactic| (intro _ _ s h; st_open s h; loops_eq)))
    on hP (← `(tactic| (intro _ s s' h; first | (intro _; trivial) | (st_open s h; loops_gen <;> loops_hP))))
    on hS (← `(tactic| first | rfl | trivial))
    setGoals []
  else if ← fits (← `(tactic| with_reducible rfl)) then return
  else if ← fits (← `(tactic| dec_step)) then evalTactic (← `(tactic| all_goals loops_eq))
  else evalTactic (← `(tactic| first | rfl | (simp_all; done)))
