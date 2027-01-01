import Lean
import Main
/-! One JSON line per definition of the project: features read from the term the compiler reads
    (`_unsafe_rec` when there is one), proofs and types erased, `csimp` replacements followed for project definitions. -/
open Lean Meta
set_option maxHeartbeats 0
set_option maxRecDepth 100000

initialize dummy : IO.Ref Nat ← IO.mkRef 0

def stdRoots : List Name := [`Init,`Std,`Lean,`Lake]
def isProj (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !(stdRoots.contains (env.header.moduleNames[i.toNat]!.getRoot))
  | none => false
def user (n : Name) : Name := (privateToUserName? n).getD n
def auxName (n : Name) : Bool := (user n).isInternalDetail

structure S where
  f : Std.HashMap String Nat := {}
  calls : NameSet := {}
  tys : ExprSet := {}
abbrev M := StateRefT S MetaM
def feat (s : String) : M Unit := modify fun st => { st with f := st.f.insert s (st.f.getD s 0 + 1) }

def headOf (a : Expr) : MetaM String := do
  let mut a := a
  for _ in [0:8] do
    if let some a' ← unfoldDefinition? a then
      if let .const c _ := a.getAppFn then
        if let some (.inductInfo _) := (← getEnv).find? c then break
      a := a' 
    else break
  match a.getAppFn with
  | .const c _ => return toString c
  | .fvar _ => return "var"
  | _ => return "?"


partial def tyF (t : Expr) (seen : List Name) (depth : Nat) : M Unit := do
  if depth > 12 then return
  let t := t.consumeMData
  match t with
  | .forallE .. =>
    if ← isProp t then return
    -- function type
    let isSortFn ← forallTelescopeReducing t fun _ b => return b.isSort
    if isSortFn then feat "T:typeconstructor" else feat "T:function"
    return
  | .sort _ => return
  | .fvar _ | .mvar _ => feat "T:var"; return
  | _ => pure ()
  let fn := t.getAppFn
  let args := t.getAppArgs
  match fn with
  | .fvar _ => feat "T:var"
  | .const c _ =>
    let env ← getEnv
    if c == ``Array || c == ``List then
      feat s!"T:{c}<{← headOf args[0]!}>"; tyF args[0]! seen (depth+1); return
    if c == ``Decidable then return
    if [``Prod, ``MProd, ``PProd, ``Option, ``ForInStep, ``Id].contains c then
      unless c == ``Id do feat s!"T:{c}"
      for a in args do tyF a seen (depth+1)
      return
    if isClass env c then return
    match env.find? c with
    | some (.inductInfo ii) =>
      feat s!"T:{c}"
      if isProj env c then
        if seen.contains c then return
        let kind := if ii.numIndices > 0 then "indexed" else if ii.isRec || ii.isNested || ii.all.length > 1 then "recursive" else if isStructure env c then "struct" else if ii.ctors.all (fun k => match env.find? k with | some (.ctorInfo ci) => ci.numFields == 0 | _ => false) then "enum" else "sum"
        feat s!"K:{kind}:{c}"
        if ii.numParams > 0 then feat "K:paramtype"
        for k in ii.ctors do
          let ci ← getConstInfoCtor k
          let kt ← (instantiateForall ci.type (args.extract 0 (min args.size ii.numParams)) : MetaM Expr)
          forallTelescope kt fun xs _ => do
            for x in xs do
              let xt ← inferType x
              if ← isProp xt then feat "K:prooffield"; continue
              if (← isClass? xt).isSome then feat "K:classfield"; continue
              if (← whnfR xt).isForall then feat "K:funfield"
              tyF xt (c :: seen) (depth+1)
      else for a in args do if ← isType a then tyF a seen (depth+1)
    | some (.defnInfo _) | some (.opaqueInfo _) =>
      if let some t' ← unfoldDefinition? t then tyF t'.headBeta seen (depth+1)
      else feat s!"T:{c}"
    | _ => feat s!"T:{c}"
  | .proj .. => let t' ← whnf t; if t' == t then feat "T:var" else tyF t' seen (depth+1)
  | .lam .. | .letE .. => tyF (← whnfCore t) seen (depth+1)
  | _ => feat "T:?"
def addTy (t : Expr) : M Unit := do
  let t ← instantiateMVars t
  if (← get).tys.contains t then return
  modify fun st => { st with tys := st.tys.insert t }
  tyF t [] 0

def noHof : NameSet := NameSet.empty.insertMany #[``Bind.bind, ``Functor.map, ``Seq.seq, ``SeqRight.seqRight, ``SeqLeft.seqLeft,
  ``dite, ``ite, ``letFun, ``Option.bind, ``Except.bind, ``HOrElse.hOrElse, ``OrElse.orElse, ``tryCatch, ``MonadExcept.tryCatch, ``tryCatchThe, ``Id.run, ``Pure.pure, ``ForIn.forIn, ``ForIn'.forIn', ``cond, ``or, ``and,
  ``PSigma.mk, ``Eq.mpr, ``Eq.rec, ``Eq.ndrec, ``namedPattern, ``absurd, ``False.elim, ``HAndThen.hAndThen, ``AndThen.andThen,
  ``GetElem?.getElem?, ``GetElem.getElem, ``decide]

def monadName (m : Expr) : MetaM String := do
  let m := m.consumeMData
  match m.getAppFn with
  | .const c _ => return toString c
  | .fvar _ => return "var"
  | .lam _ _ b _ => if b.isBVar then return "Id" else match b.getAppFn with | .const c _ => return toString c | _ => return "?"
  | _ => return "?"

mutual
partial def lams (e : Expr) : M Unit := do
  lambdaLetTelescope' e
partial def lambdaLetTelescope' (e : Expr) : M Unit := do
  match e with
  | .lam n t b bi =>
    withLocalDecl n bi t fun x => do
      unless (← isProp t) || (← isClass? t).isSome || (← whnfR t).isSort do addTy t
      lambdaLetTelescope' (b.instantiate1 x)
  | .letE n t v b _ =>
    if ← isProp t then return ← withLetDecl n t v fun x => lambdaLetTelescope' (b.instantiate1 x)
    let isT := (← whnfR t).isSort
    unless isT do
      if (← whnfR t).isForall then
        if n.toString.startsWith "__do_jp" then feat "joinpoint" else feat "localfun"
      else addTy t
      lambdaLetTelescope' v
    withLetDecl n t v fun x => lambdaLetTelescope' (b.instantiate1 x)
  | .mdata _ e => lambdaLetTelescope' e
  | _ => visit e
partial def visit (e : Expr) : M Unit := do
  let e := e.consumeMData
  match e with
  | .bvar _ | .mvar _ | .sort _ | .forallE .. => return
  | .fvar _ => return
  | .lit (.strVal _) => feat "T:String"; feat "strlit"; return
  | .lit (.natVal n) => if n ≥ 2^64 then feat "bignum"
  | .lam .. | .letE .. => lambdaLetTelescope' e
  | .proj _ _ s => visit s
  | .mdata _ e => visit e
  | .const .. | .app .. =>
    let ty ← try inferType e catch _ => pure (mkConst ``Nat)
    let ip ← (isProp ty : MetaM Bool)
    if ip then return
    let tyw ← whnfR ty
    if tyw.isSort then return
    let isInst := (← isClass? ty).isSome
    unless isInst || tyw.isForall do addTy ty
    let fn := e.getAppFn
    let args := e.getAppArgs
    match fn with
    | .fvar f =>
      let d ← f.getDecl
      if (← isClass? d.type).isSome then feat "classparamuse"
      else if !(d.userName.toString.startsWith "__do_jp") then
        if d.isLet then feat "calllocalfun" else
          feat "callvar"
      for a in args do discard <| arg a none
    | .const c0 _ =>
      let env ← getEnv
      -- csimp for project definitions
      let c ← if isProj env c0 then
          match (← Compiler.CSimp.replaceConstant? env fn) with | some (.const d _) => pure d | _ => pure c0
        else pure c0
      let c := (Compiler.isUnsafeRecName? c).getD c
      if c != c0 then feat "csimp"
      if let some app ← matchMatcherApp? e (alsoCasesOn := true) then
        if app.discrs.size > 1 && !isCasesOnRecursor env c then
          -- discriminants that some alternative really takes apart
          let mt ← instantiateForall (← inferType fn) (app.params.push app.motive)
          let k ← forallTelescope mt fun xs _ => do
            let nd := app.discrs.size
            let mut used : Array Bool := Array.replicate nd false
            for x in xs[nd:] do
              let u ← forallTelescope (← inferType x) fun _ b => do
                let as := b.getAppArgs
                let as := if b.getAppFn == app.motive || !b.getAppFn.isLambda then as else as
                return as.map fun a => !(a.isFVar)
              for i in [0:nd] do if u.getD i false then used := used.set! i true
            return used
          let mut n := 0
          for i in [0:app.discrs.size] do
            if k.getD i false && !(← isProof app.discrs[i]!) then n := n+1
          if n > 1 then feat "match2"
        feat (if isCasesOnRecursor env c then "casesOn" else "match")
        for d in app.discrs do visit d
        for a in app.alts do lambdaLetTelescope' a
        for a in app.remaining do visit a
        return
      if c == ``List.toArray && args.size == 2 then
        let mut l := args[1]!.consumeMData
        if l.isAppOf ``List.nil || l.isAppOf ``List.cons then
          feat "arrlit"
          for _ in [0:100000] do
            if l.isAppOfArity ``List.cons 3 then
              visit l.appFn!.appArg!
              l := l.appArg!.consumeMData
            else break
          if !l.isAppOf ``List.nil then visit l
          return
      if let some (.opaqueInfo _) := env.find? c then if isProj env c then feat "opaque"
      let proj := isProj env c
      if c == ``ForIn.forIn || c == ``ForIn'.forIn' then
        let (m, coll) := (args[0]!, args[1]!)
        let mn ← monadName m
        let cn := match coll.getAppFn with | .const k _ => toString k | _ => "var"
        feat s!"for:{cn}:{mn}"
      if c == ``Bind.bind || c == ``Pure.pure || c == ``Functor.map || c == ``SeqRight.seqRight || c == ``Id.run then
        let mn ← if c == ``Id.run then pure "Id" else monadName args[0]!
        feat s!"monad:{mn}"
      if c.getPrefix == ``MonadExcept || c.getPrefix == ``MonadState || c == ``MonadExceptOf.throw then feat "monad:Except/State"
      -- constants
      if proj then
        if (env.find? c matches some (.ctorInfo _)) || (env.isProjectionFn c) then
          if env.isProjectionFn c then if let some pi := env.getProjectionFnInfo? c then if pi.fromClass then feat "ownclassmethod"
          for a in args do discard <| arg a none
        else
          if auxName c then
            if let some ci := env.find? c then if let some v := ci.value? then
              let pf ← isProof fn
              if !pf then
                let v := v.instantiateLevelParams ci.levelParams (fn.constLevels!)
                let old := (← get).calls.contains c
                if old then pure () else
                  modify fun st => { st with calls := st.calls.insert c }
                  lambdaLetTelescope' v
          else modify fun st => { st with calls := st.calls.insert c }
          let mut fv := false
          for a in args do fv := (← arg a (some c)) || fv
          if fv then feat s!"hofown:{c}"
      else
        unless isInst || c.isInternalDetail do feat s!"c:{c}"
        if isInst then feat s!"i:{c}"
        let skip := noHof.contains c || c == ``ForIn.forIn || c == ``ForIn'.forIn'
        let mut fv := false
        for a in args do fv := (← arg a (some c)) || fv
        if fv && !skip then feat s!"hoflib:{c}"
        -- arithmetic on Nat/Int
        if [``HMul.hMul, ``HPow.hPow, ``HShiftLeft.hShiftLeft].contains c then
          match args[0]! with
          | .const ``Nat _ => feat s!"big?Nat:{c}"
          | .const ``Int _ => feat s!"big?Int:{c}"
          | _ => pure ()
    | .lam .. => lambdaLetTelescope' (e.headBeta)
    | .letE .. => visit fn; for a in args do discard <| arg a none
    | _ => visit fn; for a in args do discard <| arg a none
/-- true when the argument is a function value -/
partial def arg (a : Expr) (_c : Option Name) : M Bool := do
  let a := a.consumeMData
  if a.isBVar || a.isLit then visit a; return false
  let t ← try inferType a catch _ => return false
  let ip ← (isProp t : MetaM Bool)
  if ip then return false
  let tw ← whnfR t
  if tw.isSort then return false
  if (← isClass? t).isSome then
    visit a; return false
  if tw.isForall then
    -- a type constructor?
    let g ← forallTelescopeReducing tw fun _ b => return b.isSort
    if g then return false
    let g ← forallTelescopeReducing tw fun _ b => isProp b
    if g then return false
    -- Unit → thunks are not function values
    if tw.bindingDomain!.isConstOf ``Unit then lambdaLetTelescope' a; return false
    lambdaLetTelescope' a
    return true
  visit a; return false
end

def countPieces (e : Expr) : Nat := e.sizeWithoutSharing

/-- `return` places: let and lambda and pattern variables -/
partial def binders (e : Expr) : Nat := Id.run do
  match e with
  | .lam _ _ b _ => return 1 + binders b
  | .letE _ _ v b _ => return 1 + binders v + binders b
  | .app f a => return binders f + binders a
  | .mdata _ e => return binders e
  | .proj _ _ e => return binders e
  | _ => return 0

run_meta do
  let env ← getEnv
  let out ← IO.FS.Handle.mk ((← IO.getEnv "OUT").getD "out.jsonl") .write
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if !isProj env n then continue
    if auxName n then continue
    match ci with | .defnInfo _ | .opaqueInfo _ => names := names.push n | _ => pure ()
  let mut cnt := 0
  for (n, ci) in env.constants.map₁.toList do
    if !isProj env n || auxName n then continue
    if let .inductInfo ii := ci then
      if isClass env n then continue
      if ← isProp (ci.type) then continue
      let isP ← forallTelescopeReducing ci.type fun _ b => return b.isProp
      if isP then continue
      let (_, s) ← (forallTelescope ci.type fun xs _ => tyF (mkAppN (mkConst n (ci.levelParams.map mkLevelParam)) xs) [] 0 : M Unit).run {}
      let nf := (← ii.ctors.mapM fun c => do return (← getConstInfoCtor c).numFields).foldl max 0
      out.putStrLn (Json.mkObj [("type", toString n), ("nf", nf), ("nc", ii.ctors.length), ("f", toJson (s.f.toList.map (·.1)))]).compress
  for n in names.qsort Name.lt do
    let some ci := env.find? n | continue
    if (Compiler.isUnsafeRecName? n).isSome then continue
    if env.isProjectionFn n then continue
    if isNoncomputable env n then
      out.putStrLn (Json.mkObj [("n", toString (user n)), ("skip","noncomputable")]).compress; continue
    let r ← findDeclarationRanges? n
    let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    let some di ← Compiler.LCNF.getDeclInfo? n | continue
    let act : MetaM (Option S) := do
      let isT ← forallTelescopeReducing ci.type fun _ b => return b.isSort
      if isT then return none
      if ← isProp ci.type then return none
      let isP ← forallTelescopeReducing ci.type fun _ b => isProp b
      if isP then return none
      let go : M Unit := do
        -- parameters
        forallTelescopeReducing ci.type fun xs b => do
          for x in xs do
            let d ← x.fvarId!.getDecl
            let t := d.type
            if (← isClass? t).isSome then feat "P:class"; continue
            let tw ← whnfR t
            if tw.isSort then feat "P:type"; continue
            if ← isProp t then feat "P:proof"; continue
            if tw.isForall then
              let g ← forallTelescopeReducing tw fun _ b => return b.isSort
              feat (if g then "P:hkt" else "P:fun"); continue
            addTy t
          if !(← whnfR b).isSort then addTy b
          if (← isClass? b).isSome then feat "isinstance"
        if let some v := di.value? (allowOpaque := true) then lams v
        -- recursion
        if let some v := ci.value? (allowOpaque := true) then
          if di.name != ci.name then
            if ci matches .opaqueInfo _ then feat "rec:partial" else
            let us := v.getUsedConstants
            if us.contains ``WellFounded.fix || us.contains ``WellFounded.Nat.fix || us.contains ``WellFounded.extrinsicFix || us.any (fun u => (`WellFounded).isPrefixOf u) then feat "rec:wf"
            else
              let bs := us.filter fun u => u.getString! == "brecOn" || u.getString! == "rec"
              if bs.isEmpty then
                feat "rec:other"
              for b in bs do feat s!"rec:str:{b.getPrefix}"
      let (_, s) ← go.run {}
      return some s
    try
      let s? ← act
      let some s := s? | continue
      let v := (di.value? (allowOpaque := true)).getD (mkConst ``Nat)
      let kind := match ci with | .opaqueInfo _ => "opaque" | _ => "def"
      cnt := cnt + 1
      out.putStrLn (Json.mkObj [("n", toString n), ("u", toString (user n)), ("m", toString mod), ("k", kind),
        ("l", match r with | some r => r.range.pos.line | none => 0), ("e", match r with | some r => r.range.endPos.line | none => 0),
        ("inst", Json.bool (Meta.isInstanceCore env n)), ("unsafe", Json.bool ci.isUnsafe),
        ("size", v.sizeWithoutSharing), ("binders", binders v),
        ("f", Json.mkObj (s.f.toList.map fun (a,b) => (a, (b : Json)))),
        ("calls", toJson (s.calls.toList.map fun c => toString c))]).compress
    catch ex =>
      out.putStrLn (Json.mkObj [("n", toString (user n)), ("skip", "error"), ("err", ← ex.toMessageData.toString)]).compress
  out.flush
  logInfo m!"{names.size} names, {cnt} rows"
