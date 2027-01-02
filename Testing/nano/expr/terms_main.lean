/- terms_main.lean: the term check (Testing/notes/TERM_CHECK.md). terms.py puts `import`s, `open Lean Meta`,
`def preDefs := []` and lean_expr.lean's `rhsOf` / `unfoldMatchers` (N1, N2: the ONE copy of the normaliser) in front.
usage: PRELUDE LEMMAS LIST [mutate] [rules=K]; each line of LIST is `NANOSRC` or `NANOSRC<tab>LEANSRC` (the text Lean gets, if another).
Per line i: nano's table = `ExprSpec.emitXs` of the exact bytes; Lean's = the front end of this toolchain on the exact
bytes, in the environment `import Init` + PRELUDE. Compared as `ExprSpec.X` values, per def, type and value.  Output:
  P i nano-rejects WHY | P i lean-rejects MSG | P i ok NDEFS | P i extra NAMES (atomic Lean defs nano has no entry for)
  D i DEF equal | D i DEF KIND nano TERM  lean TERM
    KIND: type / value (different), proved-let / proved-rules / proved-split / proved-lists (different, but the kernel accepted a proof that they are
    equal for all arguments; proved-lists: for all arguments with lists shorter than 2^64), unhandled (outside the fragment), kernel (the normal form is not the def: a tool bug)
  U i -: a pair whose two texts are the same to Lean
  R i DEF TRIED PROVED | r i DEF hidden WHAT | N i DEF computed WHAT  (rules=K: changes of a def shown equal by a rule: `ruleMuts`)
  M i DEF SITES CAUGHT | m i DEF missed WHAT             (mutate: every one-place change of Lean's raw term)
`equal` also means: Lean's KERNEL accepted `∀ xs, f xs = (the normal form) xs` (`kernelOk`), so the normaliser is not
trusted for it.
`L i DEF`: the kernel ran out of the work limit, so for this def the normaliser is trusted. -/

/-- the transcription Expr → X. Drops binder names and `mdata` (editor notes),
and nothing else: anything outside the fragment is an error.
`ren`: the program's own Lean defs (`N1.f`, a private `f`) ↦ nano's entry `f`, one to one (`checkOne`); no other
constant may render as the name of an entry -/
partial def ofExpr (ren : List (Name × String)) (e : Expr) : Except String ExprSpec.X :=
  let ofExpr := ofExpr ren
  match e with
  | .bvar i => .ok (.bv i)
  | .const n ls => do
    let s ← match ren.lookup n with
      | some s => pure s
      | none => if ren.any (·.2 == n.toString) then .error s!"constant {n} is not the program's" else pure n.toString
    .ok (.c s (← ls.mapM fun l => match l.toNat with
      | some k => .ok k | none => .error s!"level {l}"))
  | .app f a => do .ok (.app (← ofExpr f) (← ofExpr a))
  | .lam _ t b .default => do .ok (.lam (← ofExpr t) (← ofExpr b))
  | .forallE _ t b .default => do .ok (.pi (← ofExpr t) (← ofExpr b))
  | .lam .. | .forallE .. => .error "binder info"
  | .letE _ t x b nd => do .ok (.lt nd (← ofExpr t) (← ofExpr x) (← ofExpr b))
  | .lit (.natVal k) => .ok (.nat k)
  | .lit (.strVal _) => .error "string literal"
  | .sort _ => .error "sort"
  | .proj s i _ => .error s!"projection {s}.{i}"
  | .mdata _ x => ofExpr x
  | .fvar _ => .error "fvar"
  | .mvar _ => .error "mvar"

/-- N1-N3 of a raw value -/
def norm (e : Expr) : MetaM Expr := do Core.betaReduce (← unfoldMatchers (← instantiateMVars e))

/-- one kernel check, with a work limit (the kernel substitutes `let`s, so a loop with many of them can take minutes) -/
def kernelAdd (type value : Expr) (limit := 20000) : MetaM (Except Kernel.Exception Kernel.Environment) := do
  let d := Declaration.thmDecl { name := `termCheckTmp, levelParams := [], type, value }
  IO.setNumHeartbeats 0   -- the kernel's limit counts from the thread's start
  return (← getEnv).toKernelEnv.addDecl (maxHeartbeats.set {} limit) d

/-- Lean's kernel accepts `∀ xs, f xs = e xs`, proved by `f.eq_def` (a recursive def) or `rfl`:
`ok`, `limit` (out of work: not checked) or `no` -/
def kernelOk (n : Name) (e : Expr) : MetaM String := do
  let c := mkConst n
  let (st, pf) ← match ← getUnfoldEqnFor? n (nonRec := false) with
    | some eq => forallTelescope (← getConstInfo eq).type fun xs t => do
        let some (_, l, _) := t.eq? | throwError "eq_def shape"
        pure (← mkForallFVars xs (← mkEq l (e.beta xs)), mkConst eq)
    | none => lambdaTelescope e fun xs t => do
        pure (← mkForallFVars xs (← mkEq (mkAppN c xs) t), ← mkLambdaFVars xs (← mkEqRefl (mkAppN c xs)))
  return match ← kernelAdd (← instantiateMVars st) pf with
    | .ok _ => "ok" | .error .deterministicTimeout | .error .deepRecursion => "limit" | .error _ => "no"

/-- Lean's kernel accepts `∀ xs, a xs = b xs` by `rfl` (binders of `b`) -/
def kernelRfl (a b : Expr) : MetaM Bool :=
  lambdaTelescope b fun xs t => do
    let st ← mkForallFVars xs (← mkEq (a.beta xs) t)
    return (← kernelAdd st (← mkLambdaFVars xs (← mkEqRefl t))).toOption.isSome

/-- a constant's name from its rendering (`_private.M.0.f` has a numeric part); `ren` backwards for the program's own -/
def toName (ren : List (Name × String)) (s : String) : Name :=
  match ren.find? (·.2 == s) with
  | some (n, _) => n
  | none => (s.splitOn ".").foldl (fun n c => match c.toNat? with | some k => .num n k | none => .str n c) .anonymous

/-- nano's term as a Lean term (checked to transcribe back to itself) -/
def toExpr (ren : List (Name × String)) : ExprSpec.X → Expr
  | .bv i => .bvar i
  | .c n ls => .const (toName ren n) (ls.map fun k => k.repeat .succ .zero)
  | .app f a => .app (toExpr ren f) (toExpr ren a)
  | .lam t b => .lam `a (toExpr ren t) (toExpr ren b) .default
  | .pi t b => .forallE `a (toExpr ren t) (toExpr ren b) .default
  | .lt nd t x b => .letE `a (toExpr ren t) (toExpr ren x) (toExpr ren b) nd
  | .nat k => .lit (.natVal k)

/-- how two different terms were shown equal by a theorem `∀ xs, a xs = b xs` Lean's kernel accepted (axioms:
the lemmas', the 3 standard ones): `rfl` (lets), or with the rules of terms_lemmas.lean; none: not shown -/
def proveEq (a b : Expr) (limit := 200000) : MetaM (Option String) := do
  for (how, tac) in [("let", "(intros; with_reducible rfl)"), ("rules", "(intros; term_rules)"),
      ("split", "(intros; term_split)"), ("lists", "(intros; term_lists)")] do
    -- built lists: only if one of the terms has a list written out or a copy; a copy is right for lists shorter than 2^64 (`apI_eq`)
    let lists := how == "lists"
    if lists && !(#[a, b].any fun e => (e.find? fun c => c.isConstOf ``List.cons || c.isConstOf `TermCheck.nilO || c.isConstOf `TermCheck.apI || c.isConstOf `TermCheck.apB).isSome) then continue
    let r ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := limit * 1000 }) <|
        tryCatchRuntimeEx (handler := fun _ => pure none) do
        let st ← lambdaTelescope b fun xs t => do
          let mut p ← mkEq (a.beta xs) t
          if lists then for x in xs.reverse do
            if (← inferType x) == mkApp (mkConst ``List [0]) (mkConst ``UInt8) then
              p ← mkArrow (← mkAppM ``LT.lt #[← mkAppM ``List.length #[x], mkRawNatLit (2 ^ 64)]) p
          mkForallFVars xs p
        let g ← mkFreshExprMVar st
        let .ok stx := Parser.runParserCategory (← getEnv) `tactic tac | throwError "tactic syntax"
        let (gs, _) ← Elab.runTactic g.mvarId! stx
        unless gs.isEmpty do throwError "open goals"
        let pf ← instantiateMVars g
        if pf.hasSorry || pf.hasMVar then throwError "sorry"
        let .ok _ ← kernelAdd (← instantiateMVars st) pf 400000 | throwError "kernel"
        pure (some how)
      -- `with_reducible`, the limit: two different fuel loops must not be run
    if r.isSome then return r
  return none

def showX (x : ExprSpec.X) : String := x.ser

/-! ## mutations: one-place changes of Lean's RAW term (before the normaliser) -/
/-- the changes at the root of `e`: (what, new term) -/
def rootMuts (e : Expr) : List (String × Expr) := Id.run do
  let mut out := []
  let f := e.getAppFn; let as := e.getAppArgs
  let swap (i j : Nat) : Expr := mkAppN f ((as.set! i as[j]!).set! j as[i]!)
  match e with
  | .bvar i => out := ("variable", .bvar (i + 1)) :: (if i > 0 then [("variable", .bvar (i - 1))] else [])
  | .letE n t x b nd => out := [("let body replaced", .letE n t x (.bvar 0) nd), ("let flag", .letE n t x b (!nd))]
  | _ => pure ()
  let some c := f.constName? | return out
  if c == ``OfNat.ofNat && as.size == 3 then
    if let (.lit (.natVal k), .app i _) := (as[1]!, as[2]!) then
      for k' in [k + 1, k + 2 ^ 64, 2 * k + 3] do
        out := ("literal", mkAppN f #[as[0]!, mkRawNatLit k', .app i (mkRawNatLit k')]) :: out
  let bins := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor, ``HDiv.hDiv, ``HMod.hMod,
    ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight]
  if bins.contains c && as.size == 6 then
    if as[4]! != as[5]! then out := ("operands swapped", swap 4 5) :: out
    let u := mkConst ``UInt64
    let new := if c == ``HAdd.hAdd then mkAppN (mkConst ``HSub.hSub [0, 0, 0]) #[u, u, u, mkApp2 (mkConst ``instHSub [0]) u (mkConst ``instSubUInt64), as[4]!, as[5]!]
      else mkAppN (mkConst ``HAdd.hAdd [0, 0, 0]) #[u, u, u, mkApp2 (mkConst ``instHAdd [0]) u (mkConst ``instAddUInt64), as[4]!, as[5]!]
    out := ("operand dropped", as[4]!) :: ("operand dropped", as[5]!) :: ("operator", new) :: out
  if c == ``ite && as.size == 5 then
    if as[3]! != as[4]! then out := ("branches swapped", swap 3 4) :: out
    -- the condition's comparison with its operands swapped, in the proposition and in the instance
    if as[1]!.isAppOfArity ``LT.lt 4 then
      let p := as[1]!.getAppArgs; let q := as[2]!.getAppArgs
      if p[2]! != p[3]! && q.size == 2 then
        out := ("comparison swapped", mkAppN f #[as[0]!, mkAppN as[1]!.getAppFn #[p[0]!, p[1]!, p[3]!, p[2]!],
          mkAppN as[2]!.getAppFn #[q[1]!, q[0]!], as[3]!, as[4]!]) :: out
  if !bins.contains c && c != ``OfNat.ofNat && c != ``ite then
    for i in [0:as.size - 1] do
      if as[i]! != as[i+1]! then out := (s!"arguments {i},{i+1} of {c} swapped", swap i (i + 1)) :: out
  return out

/-- every one-place change of `e` -/
partial def muts (e : Expr) : List (String × Expr) :=
  rootMuts e ++ match e with
  | .app f a => (partialSpine f).map (fun (w, f') => (w, .app f' a)) ++ (muts a).map fun (w, a') => (w, .app f a')
  | .lam n t b bi => (muts b).map fun (w, b') => (w, .lam n t b' bi)
  | .letE n t x b nd => (muts x).map (fun (w, x') => (w, .letE n t x' b nd)) ++ (muts b).map fun (w, b') => (w, .letE n t x b' nd)
  | _ => []
where
  /-- a function position: only its arguments (its own root is not a full application) -/
  partialSpine : Expr → List (String × Expr)
    | .app f a => (partialSpine f).map (fun (w, f') => (w, .app f' a)) ++ (muts a).map fun (w, a') => (w, .app f a')
    | _ => []

/-- closed values of an argument type; `ks`: the numbers in the terms -/
def samples (ks : List Nat) (ty : Expr) : Option (Array Expr) :=
  let u (k : Nat) := toExpr [] (ExprSpec.lit .uw (k % 2 ^ 64))
  let us := ([0, 1, 2, 3, 7, 2 ^ 63, 2 ^ 64 - 1] ++ ks ++ ks.map (· + 1)).eraseDups
  let ls (t : Name) (mk : Nat → Expr) (l : List Nat) : Expr :=
    l.foldr (fun k r => mkApp3 (mkConst ``List.cons [0]) (mkConst t) (mk k) r) (mkApp (mkConst ``List.nil [0]) (mkConst t))
  let l8 := [[], [1], [0, 5, 7], [255, 1, 3, 200, 9]].map (ls ``UInt8 fun k => mkApp (mkConst ``UInt8.ofNat) (mkRawNatLit k))
  if ty.isConstOf ``UInt64 then some (us.map u).toArray
  else if ty.isConstOf ``Nat then some #[mkRawNatLit 0, mkRawNatLit 1, mkRawNatLit 3]
  else if ty.isConstOf `Buf then some ([[], [4], [2 ^ 64 - 1, 0, 3]].map (ls ``UInt64 u)).toArray
  else if ty.isAppOf ``List then some l8.toArray else none

/-- do `a` and `b` give different values on some of 60 argument tuples, computed by the kernel? (none: not computable) -/
def differ (a b : Expr) : MetaM (Option Bool) := lambdaTelescope b fun xs t => do
  let ks := (lits b ++ lits a).eraseDups
  let mut vals := #[]
  for x in xs do
    let some s := samples ks (← inferType x) | return none
    vals := vals.push s
  let ty ← inferType t
  let mut seed := 12345
  for _ in [0:60] do
    let mut args := #[]
    for s in vals do
      seed := (seed * 1103515245 + 12345) % 2 ^ 31
      args := args.push s[(seed / 65536) % s.size]!
    let d ← mkDecide (mkApp3 (mkConst ``Eq [1]) ty (a.beta args) (b.beta args))
    match (Kernel.whnf (← getEnv) {} d).toOption with
    | some r => if r.isConstOf ``Bool.false then return some true else if !r.isConstOf ``Bool.true then return none
    | none => return none
  return some false
where
  lits : Expr → List Nat
    | .lit (.natVal k) => [k]
    | .app f a => lits f ++ lits a
    | .lam _ _ b _ => lits b
    | .letE _ _ x b _ => lits x ++ lits b
    | _ => []

/-- run the front end of this toolchain on `s` from the state `st` -/
def elabText (s : String) (st : Elab.Command.State) : IO Elab.Command.State := do
  let r ← Elab.IO.processCommands (Parser.mkInputContext s "<input>") {} { st with messages := {} }
  return r.commandState

/-- names Lean makes up next to a def: `match_1`, `_unsafe_rec`, .. (`f` itself has none of these forms) -/
def isAux (s : String) : Bool := s.startsWith "match_" || ["splitter", "_unsafe_rec", "_f", "_sunfold", "_unary", "brecOn", "below"].contains s

def clip (s : String) (n : Nat) : String := (s.replace "\n" " ").take n |>.toString

/-- the program's own defs in `st`: (user name, name) -/
def ownDefs (st st0 : Elab.Command.State) : List (Name × Name) :=
  st.env.constants.map₂.toList.filterMap fun (n, ci) =>
    let u := (privateToUserName? n).getD n
    if ci.isDefinition && !st0.env.contains n && u.isStr && !isAux u.getString! then some (u, n) else none

/-- nano's entry names ↦ Lean defs, one to one -/
def renOf (new : List (Name × Name)) (o : List String) : List (Name × String) :=
  o.filterMap fun s => match new.filter (·.1.getString! == s) with | [(_, n)] => some (n, s) | _ => none

def inMeta {α : Type} (env : Environment) (x : MetaM α) : IO (Except String α) := do
  let act := (x.run' : CoreM α).toIO { fileName := "<terms>", fileMap := default, options := maxRecDepth.set {} 100000, maxHeartbeats := 0 } { env }
  match ← act.toBaseIO with
  | .ok (r, _) => return .ok r
  | .error e => return .error (toString e)

/-- a condition occurs twice in a term, in the proposition and in its `Decidable` instance: after a change in one, take the
instance of the changed proposition (without this the changed term is ill-typed) -/
def fixInst (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let as := e.getAppArgs
    if (e.isAppOf ``ite || e.isAppOf ``dite) && as.size ≥ 3 then
      return .done (mkAppN e.getAppFn (as.set! 2 (← synthInstance (mkApp (mkConst ``Decidable) as[1]!))))
    if e.isAppOf ``Decidable.decide && as.size == 2 then
      return .done (mkAppN e.getAppFn (as.set! 1 (← synthInstance (mkApp (mkConst ``Decidable) as[0]!))))
    return .done e)

/-- mutations of a def shown equal by a rule: `k` one-place changes of Lean's raw term and `k` of nano's term, spread over
all of them. A changed term must not be provable equal; when it is, the kernel computes both sides on 60 inputs, and a
difference there is a rule that hides something. Prints the R, r and N lines -/
def ruleMuts (i : Nat) (dn : String) (ren : List (Name × String)) (raw e b : Expr) (xv : ExprSpec.X) (k : Nat) : MetaM Unit := do
  let pick (k : Nat) (l : List (String × Expr)) : List (String × Expr) :=
    let a := l.toArray; let n := min k a.size; (List.range n).map fun j => a[(j * a.size + a.size / 2) / n]!
  let mut tried := 0; let mut same := 0
  let fix (m : MetaM Expr) : MetaM (Option Expr) := do try return some (← fixInst (← m)) catch _ => return none
  -- a change that was only in an instance is undone by `fixInst`: leave it out
  let go (l : List (String × Expr)) (f : Expr → MetaM Expr) (orig : Expr) : MetaM (List (String × Expr)) := do
    let some o ← fix (pure orig) | return []
    let all ← (pick (3 * k) l).filterMapM fun (w, m) => return (← fix (f m)).bind fun m => if m == o then none else some (w, m)
    return pick k all
  let ms := (← go (muts raw) norm e).map fun (w, m) => ("Lean: " ++ w, m, b)
  let ns := (← go (muts b) pure b).map fun (w, m) => ("nano: " ++ w, e, m)
  for (w, x, y) in ms ++ ns do
    tried := tried + 1
    let ok ← if (ofExpr ren x).toOption == some xv then pure (some "same") else
      try proveEq x y 20000 catch _ => pure none
    if ok.isSome then
      let d ← try differ x y catch _ => pure none
      if d == some true || (ok == some "same" && (← isTypeCorrect x) && !(← kernelRfl x e)) then IO.println s!"r {i} {dn} hidden {w}"
      else same := same + 1; IO.println s!"N {i} {dn} {if d == none then "not computed" else "computed"} {w}"
  IO.println s!"R {i} {dn} {tried} {same}"

def checkOne (i : Nat) (nsrc lsrc : ByteArray) (st0 : Elab.Command.State) (stL : Elab.Command.State) (mutate : Bool) (rk : Nat) : IO Unit := do
  let o ← match ExprSpec.emitXs nsrc.toList with
    | .ok o => pure o
    | .error w => IO.println s!"P {i} nano-rejects {w}"; return
  let some ls := String.fromUTF8? lsrc | IO.println s!"P {i} lean-rejects not UTF-8"; return
  let st ← elabText ls st0
  if st.messages.hasErrors then
    let m := (← st.messages.toList.filter (·.severity == .error) |>.mapM (·.toString)).headD ""
    IO.println s!"P {i} lean-rejects {clip m 160}"; return
  let new := ownDefs st st0; let ren := renOf new (o.map (·.1))
  if lsrc != nsrc then  -- a self-test pair: do Lean's own terms of the two texts differ, raw or normal?
    let some ns := String.fromUTF8? nsrc | throw (IO.userError "UTF-8")
    let st' ← elabText ns st0
    let ren' := renOf (ownDefs st' st0) (o.map (·.1))
    let terms (env : Environment) (ren : List (Name × String)) := inMeta env do
      ren.mapM fun (n, s) => do
        let raw ← instantiateMVars (← rhsOf n)   -- raw too: a matched value that no arm uses is not in the normal form
        return (s, (ofExpr ren raw).toOption, (ofExpr ren (← norm raw)).toOption)
    if (← terms st.env ren).toOption == (← terms st'.env ren').toOption then IO.println s!"U {i} -"
  -- for a def that needs a proof: the program again, after PRELUDE + terms_lemmas.lean + terms_lists.lean (`stL`), made at most once
  let lemEnv ← IO.mkRef (none : Option Environment)
  let withLemmas (x : MetaM Unit) : IO Unit := do
    if (← lemEnv.get).isNone then lemEnv.set (some (← elabText ls stL).env)
    let some env ← lemEnv.get | return
    match ← inMeta env x with | .ok _ => pure () | .error e => throw (IO.userError e)
  -- the defs `@` and `&` of ascribed lets (AscSpec), and those that copy a list (BldSpec): Lean's side is `TermCheck.idU`, .. (terms_lemmas.lean)
  let ids := [(`TermCheck.idU, "@"), (`TermCheck.idN, "&"), (`TermCheck.cpI, "%l"), (`TermCheck.apI, "%j"), (`TermCheck.cpB, "%k"), (`TermCheck.apB, "%a"), (`TermCheck.nilO, "%e")]
  let ren := ren ++ ids.filter fun d => o.any (·.1 == d.2)
  for (dn, xt, xv) in o do
    if let some (c, _) := ids.find? (·.2 == dn) then
      withLemmas do
        let same := (ofExpr ren (← getConstInfo c).type).toOption == some xt
          && (ofExpr ren (← norm (← rhsOf c))).toOption == some xv
        IO.println (if same then s!"D {i} {dn} equal" else s!"D {i} {dn} value nano {showX xv}\tlean {c}")
      continue
    let some (n, _) := ren.find? (·.2 == dn) | IO.println s!"D {i} {dn} unhandled no such Lean def, or two"
    let step : MetaM (Option (Expr × Expr × String)) := do
      let raw ← rhsOf n
      let e ← norm raw
      let ty := (← getConstInfo n).type
      match ofExpr ren ty, ofExpr ren e with
      | .ok lt, .ok lv =>
        if lt != xt then IO.println s!"D {i} {dn} type nano {showX xt}\tlean {showX lt}"; return none
        let k ← kernelOk n e
        if k == "limit" then IO.println s!"L {i} {dn}"
        if k == "no" then IO.println s!"D {i} {dn} kernel {showX xv}"; return none
        if lv != xv then return some (← instantiateMVars raw, e, showX lv)
        IO.println s!"D {i} {dn} equal"
        if mutate then
          let ms := muts (← instantiateMVars raw)
          let mut c := 0
          for (w, m) in ms do
            let same ← try pure ((ofExpr ren (← norm m)).toOption == some xv) catch _ => pure false
            -- a change Lean's kernel sees as no change of `f` (a matcher's own `c` for the outer `c`) is not a miss,
            -- nor is an ill-typed argument that `f` ignores
            let miss ← if same then (do
              try if ← kernelRfl m e then return false catch _ => pure ()
              isTypeCorrect m) else pure false
            if miss then IO.println s!"m {i} {dn} missed {w}" else c := c + 1
          IO.println s!"M {i} {dn} {ms.length} {c}"
        return none
      | .error w, _ | _, .error w =>
        IO.println s!"D {i} {dn} unhandled {w} nano {showX xv}\tlean {clip (toString e) 3000}"; return none
    match ← inMeta st.env step with
    | .error e => IO.println s!"D {i} {dn} unhandled exception {clip e 300}"
    | .ok none => pure ()
    | .ok (some (raw, e, lv)) => withLemmas do
      let again ← try pure (ofExpr ren (← norm (← rhsOf n))).toOption catch _ => pure none
      unless again == (ofExpr ren e).toOption && again.isSome do throwError "{dn}: another term with terms_lemmas.lean loaded"
      let b := toExpr ren xv
      let how ← if (ofExpr ren b).toOption == some xv then proveEq e b else pure none
      IO.println s!"D {i} {dn} {match how with | some h => s!"proved-{h}" | none => "value"} nano {showX xv}\tlean {lv}"
      if how.isSome && rk > 0 then ruleMuts i dn ren raw e b xv rk
  let extra := new.filterMap fun (u, _) => if !(o.any (·.1 == u.getString!)) then some u.toString else none
  unless extra.isEmpty do IO.println s!"P {i} extra {extra}"
  IO.println s!"P {i} ok {o.length}"

unsafe def termsMain (args : List String) : IO Unit := do
  let pre :: lem :: list :: rest := args | throw (IO.userError "usage: PRELUDE LEMMAS LIST [mutate] [rules=K]")
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} 0 (loadExts := true)
  let st0 ← elabText (← IO.FS.readFile pre) (Elab.Command.mkState env {} {})
  if st0.messages.hasErrors then throw (IO.userError "the prelude has errors")
  let mut stL := st0
  for f in [(lem : System.FilePath), (lem : System.FilePath).withFileName "terms_lists.lean"] do      -- each file is checked: `elabText` forgets the messages before it
    stL ← elabText (← IO.FS.readFile f) stL
    if stL.messages.hasErrors then throw (IO.userError s!"{f} has errors")
  let rk := (rest.findSome? fun a => if a.startsWith "rules=" then (a.drop 6).toString.toNat? else none).getD 0
  for (l, i) in ((← IO.FS.lines list).toList.filter (· ≠ "")).zipIdx do
    let fs := l.splitOn "\t"
    let nf := fs.headD ""
    checkOne i (← IO.FS.readBinFile nf) (← IO.FS.readBinFile (fs.getLastD nf)) st0 stL (rest.contains "mutate") rk
    (← IO.getStdout).flush
