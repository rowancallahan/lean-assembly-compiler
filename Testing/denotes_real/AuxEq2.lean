/- DENOTES-3: proof builder for (b′) program equations whose defs have Prod.casesOn (o32/g35/u28 cases). Usage: `aux_eq n.eq : <stmt>` after the defs and their `vdef`s.
Shape: l = l' (congrFun n.vdef, head-β); l' → zeta-normal (one head-ζ Eq.refl per let, plus congruence); for a loop equation one Nat.rec ι step;
rhs → the same term (aux heads via a per-aux lemma c.ueq : ∀ xs, c xs = body checked over variables; recursive self-calls via n.vdef; deq.* via Subsingleton in ite_congr3).
No defeq step ever compares two Prod.casesOn nodes whose sides differ, so the kernel never unfolds casesOn and reduces a fuel-loop scrutinee. Scratch tool, not part of the proof. -/
import Lean
open Lean Elab Command Term Meta

def isAux (n : Name) : Bool := match n with
  | .str (.str .anonymous p) _ => p == "k" || p == "kb" || p == "deq"
  | _ => false

theorem ite_congr3 {α : Sort u} {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {t t' e e' : α}
    (hc : c = c') (ht : t = t') (he : e = e') : @ite α c i t e = @ite α c' i' t' e' := by
  subst hc ht he; rw [Subsingleton.elim i i']

partial def unfoldPure (e : Expr) : MetaM Expr := Core.transform e (pre := fun e => do
  let f := e.getAppFn
  if let some c := f.constName? then
    if isAux c then
      let v ← instantiateValueLevelParams (← getConstInfo c) f.constLevels!
      return .visit (v.beta e.getAppArgs).headBeta
  return .continue)

/-- `c.ueq : ∀ xs, c xs = body` (over variables: cheap), added once -/
def ueqOf (c : Name) : MetaM Name := do
  let nm := c ++ `ueq
  if (← getEnv).contains nm then return nm
  let ci ← getConstInfo c
  let (ty, pf) ← lambdaTelescope ci.value! fun xs b => do
    let l := mkAppN (Lean.mkConst c) xs
    return (← mkForallFVars xs (← mkEq l b), ← mkLambdaFVars xs (← mkEqRefl l))
  addDecl (Declaration.thmDecl { name := nm, levelParams := [], type := ty, value := pf })
  return nm

abbrev M := StateRefT (Std.HashMap Expr (Expr × Option Expr)) MetaM

/-- `e ↦ (e', e = e')`: aux heads (when `aux`) by `c.ueq`, lets by one head-ζ `Eq.refl`, congruence elsewhere -/
partial def auxEq (aux : Bool) (e : Expr) (self : Name := .anonymous) : M (Expr × Option Expr) := do
  if let some r := (← get)[e]? then return r
  let r ← go e
  modify (·.insert e r)
  return r
where
  trans (p1 : Expr) (p2 : Option Expr) : MetaM Expr := match p2 with | none => pure p1 | some p => mkEqTrans p1 p
  go (e : Expr) : M (Expr × Option Expr) := do
  match e with
  | .letE _ _ v b _ =>
    let e1 := b.instantiate1 v
    let p1 ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e1)
    let (e2, p2) ← auxEq aux e1 self
    return (e2, some (← trans p1 p2))
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if let some c := f.constName? then
      if aux && c == self && self != .anonymous then
        let ci ← getConstInfo c
        let n := ci.value!.getNumHeadLambdas
        if args.size ≥ n then
          let p1 ← args.foldlM (fun p a => mkCongrFun p a) (Lean.mkConst (c ++ `vdef))
          let e1 := (ci.value!.beta args).headBeta
          let p1 ← mkExpectedTypeHint p1 (← mkEq e e1)
          let (e2, p2) ← auxEq aux e1 self
          return (e2, some (← trans p1 p2))
      if aux && isAux c then
        let ci ← getConstInfo c
        let n := ci.value!.getNumHeadLambdas
        if args.size ≥ n then
          let p1 := mkAppN (Lean.mkConst (← ueqOf c)) (args.extract 0 n)
          let p1 ← if args.size > n then (args.extract n args.size).foldlM (fun p a => mkCongrFun p a) p1 else pure p1
          let e1 := (ci.value!.beta args).headBeta
          let (e2, p2) ← auxEq aux e1 self
          return (e2, some (← trans p1 p2))
    if f.isConstOf ``ite && args.size == 5 then
      let (c', pc) ← auxEq aux args[1]! self
      let i' ← if aux then unfoldPure args[2]! else pure args[2]!
      let (t', pt) ← auxEq aux args[3]! self
      let (e', pe) ← auxEq aux args[4]! self
      if pc.isNone && pt.isNone && pe.isNone && i' == args[2]! then return (e, none)
      let rf (x : Expr) (p : Option Expr) : MetaM Expr := match p with | some p => pure p | none => mkEqRefl x
      let pf ← mkAppOptM ``ite_congr3 #[args[0]!, args[1]!, c', args[2]!, i', args[3]!, t', args[4]!, e',
        ← rf args[1]! pc, ← rf args[3]! pt, ← rf args[4]! pe]
      return (mkAppN f #[args[0]!, c', i', t', e'], some pf)
    let mut cur := f
    let mut pf : Option Expr := none
    for a in args do
      let (a', pa) ← auxEq aux a self
      match pf, pa with
      | none, none => pure ()
      | some p, none => pf := some (← mkCongrFun p a')
      | none, some q => pf := some (← mkCongrArg cur q)
      | some p, some q => pf := some (← mkCongr p q)
      cur := mkApp cur a'
    return (cur, pf)
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      let (b', pb) ← auxEq aux (b.instantiate1 x) self
      match pb with
      | none => return (e, none)
      | some p => return (← mkLambdaFVars #[x] b', some (← mkFunExt (← mkLambdaFVars #[x] p)))
  | .mdata _ b => auxEq aux b self
  | _ => return (e, none)

elab "aux_eq " nm:ident " : " t:term : command => liftTermElabM do
  let ty ← instantiateMVars (← elabType t)
  let pf ← forallTelescope ty fun xs b => do
    let some (_, l, r) := b.eq? | throwError "not Eq"
    let some c := l.getAppFn.constName? | throwError "lhs"
    -- l = l' : congrFun of `c.vdef` (δ at the bare constant), l' = head-β of the value
    let vd := Lean.mkConst (c ++ `vdef)
    let pv ← l.getAppArgs.foldlM (fun p a => mkCongrFun p a) vd
    let l' := ((← getConstInfo c).value!.beta l.getAppArgs).headBeta
    let pv ← mkExpectedTypeHint pv (← mkEq l l')
    -- a loop equation: one ι step of `Nat.rec` on a constructor major
    let (l', pv) ← do
      let g := l'.getAppFn; let as := l'.getAppArgs
      if g.isConstOf ``Nat.rec && as.size ≥ 4 then
        let (m, z, s, maj) := (as[0]!, as[1]!, as[2]!, as[3]!)
        let rest := as.extract 4 as.size
        let maj ← whnfR maj
        let e1? : Option Expr := if maj.isAppOfArity ``Nat.succ 1 then
            some (mkAppN (mkAppN s #[maj.appArg!, mkAppN g #[m, z, s, maj.appArg!]]) rest).headBeta
          else if maj.isConstOf ``Nat.zero || maj == mkNatLit 0 then some (mkAppN z rest).headBeta else none
        match e1? with
        | some e1 => pure (e1, ← mkEqTrans pv (← mkExpectedTypeHint (← mkEqRefl l') (← mkEq l' e1)))
        | none => pure (l', pv)
      else pure (l', pv)
    let (lv, pl) ← (auxEq false l').run' {}
    let (rv, pr) ← (auxEq true r c).run' {}
    unless lv == rv do throwError "unfolded sides differ"
    let p ← match pl with | none => pure pv | some p => mkEqTrans pv p
    let p ← match pr with | none => pure p | some q => mkEqTrans p (← mkEqSymm q)
    mkLambdaFVars xs p
  addDecl (Declaration.thmDecl { name := nm.getId, levelParams := [], type := ty, value := ← instantiateMVars pf })
