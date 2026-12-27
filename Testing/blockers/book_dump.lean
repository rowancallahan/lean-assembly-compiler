open Lean Meta in
run_meta do
  let env ← getEnv
  let isLocal (n : Name) := (env.getModuleIdxFor? n).isNone
  let mut out : Array String := #[]
  for (n, ci) in env.constants.map₂.toList do
    let isDef := match ci with | .defnInfo _ => true | .opaqueInfo _ => true | _ => false
    if !isDef then continue
    if n.isInternalDetail then continue
    let some r ← findDeclarationRanges? n | continue
    -- constants of the def and of its auxiliary defs
    let mut seen : NameSet := {}
    let mut todo : List Name := [n]
    let mut cs : NameSet := {}
    let mut hof := false
    while !todo.isEmpty do
      let k := todo.head!; todo := todo.tail!
      if seen.contains k then continue
      seen := seen.insert k
      let some c := env.find? k | continue
      let es := [c.type] ++ (match c.value? (allowOpaque := true) with | some v => [v] | none => [])
      for e in es do
        for u in e.getUsedConstants do
          cs := cs.insert u
          if isLocal u && u != n && (n.isPrefixOf u || u.isInternalDetail) then todo := u :: todo
      if k == n then pure ()
    let impl := Name.mkSimple "_unsafe_rec"
    if let some c := env.find? (n ++ impl) then for u in c.type.getUsedConstants do cs := cs.insert u
    let some ci := env.find? n | continue
    -- parameters
    let mut f : Array String := #[]
    let fs ← forallTelescopeReducing ci.type fun xs body => do
      let mut f : Array String := #[]
      let b ← whnf body
      if b.isSort then f := f.push "TYPEVALUED"
      for x in xs do
        let d ← x.fvarId!.getDecl
        let t ← instantiateMVars d.type
        if d.binderInfo.isInstImplicit then f := f.push "classparam"; continue
        let tw ← whnf t
        if tw.isSort then f := f.push (if tw.isProp then "proof" else "poly"); continue
        if ← isProp t then f := f.push "proof"; continue
        if tw.isForall then
          let g ← forallTelescopeReducing tw fun _ b => return (← whnf b).isSort
          f := f.push (if g then "hkt" else "hof"); continue
      return f
    f := f ++ fs
    -- lambdas passed to calls (not to matchers, recursors, binds)
    if let some v := ci.value? (allowOpaque := true) then
      let bad := v.find? fun e => e.isApp && (match e.getAppFn with
        | .const c _ => !(isMatcherCore env c || isCasesOnRecursor env c || isRecCore env c || isBRecOnRecursor env c || c == ``WellFounded.fix || c == ``dite || c == ``ite
            || [``Bind.bind, ``Functor.map, ``Seq.seq, ``SeqRight.seqRight, ``SeqLeft.seqLeft, ``WellFounded.Nat.fix, ``letFun, ``Option.bind, ``Option.map, ``HOrElse.hOrElse, ``OrElse.orElse, ``tryCatch].contains c
            || (`_f).isSuffixOf c || c.isInternalDetail) && e.getAppArgs.any (fun a => a.consumeMData.isLambda && !(a.bindingBody!.isSort) && !(match a.bindingDomain! with | .const ``Unit _ => true | _ => false))
        | _ => false)
      if let some b := bad then f := f.push s!"lam:{b.getAppFn.constName!}"
    for u in cs.toList do
      if let some (.inductInfo ii) := env.find? u then
        if isLocal u then
          let kind := if isClass env u then "class" else if ii.numIndices > 0 then "indexed" else if ii.isRec || ii.isNested then "recursive" else if isStructure env u then "struct" else "enum"
          f := f.push s!"{kind}:{u}"
          for c in ii.ctors do
            if let some cc := env.find? c then for w in cc.type.getUsedConstants do if w != u then f := f.push s!"field:{w}"
          let fnf ← ii.ctors.anyM fun c => do forallTelescope (← getConstInfo c).type fun xs _ => xs.anyM fun x => do
            let t ← whnf (← inferType x); if t.isForall then return !(← isProp t) && !(← forallTelescopeReducing t fun _ b => return (← whnf b).isSort) else return false
          if fnf && kind != "class" then f := f.push "funfield"
      f := f.push s!"c:{u}"
      if isLocal u && !(n.isPrefixOf u) then if let some (.defnInfo d) := env.find? u then for w in d.type.getUsedConstants do f := f.push s!"calls:{w}"
    out := out.push (Json.mkObj [("n", toString n), ("l", r.range.pos.line), ("e", r.range.endPos.line), ("f", toJson f)]).compress
  IO.FS.writeFile "OUTFILE" ("\n".intercalate out.toList)
