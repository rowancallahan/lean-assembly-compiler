/- terms_main.lean: the term check (Testing/notes/TERM_CHECK.md). terms.py puts `import`s, `open Lean Meta`,
`def preDefs := []` and lean_expr.lean's `rhsOf` / `unfoldMatchers` (N1, N2: the ONE copy of the normaliser) in front.
usage: PRELUDE LIST [mutate]; each line of LIST is `NANOSRC` or `NANOSRC<tab>LEANSRC` (the text Lean gets, if another).
Per line i: nano's table = `ExprSpec.emitXs` of the exact bytes; Lean's = the front end of this toolchain on the exact
bytes, in the environment `import Init` + PRELUDE. Compared as `ExprSpec.X` values, per def, type and value.  Output:
  P i nano-rejects WHY | P i lean-rejects MSG | P i ok NDEFS | P i extra NAMES (atomic Lean defs nano has no entry for)
  D i DEF equal | D i DEF KIND nano TERM  lean TERM
    KIND: type / value (different), proved-let / proved-match (different, but the kernel accepted a proof that they are
    equal for all arguments), unhandled (outside the fragment), kernel (the normal form is not the def: a tool bug)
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

/-- the lemmas for a `match` on a literal (`UInt64`, `Nat`): Lean's `dite` on `s = k` is nano's `if s == k` -/
def litLemma : String := "theorem termCheckLitN {α : Sort u} (s k : Nat) (b r : α) :
    dite (s = k) (Eq.ndrec_symm (motive := fun _ => α) b) (fun _ => r) =
      @ite α ((s == k) = true) (instDecidableEqBool (s == k) true) b r := by
  by_cases h : s = k
  · subst h; simp
  · simp [h]
theorem termCheckLit {α : Sort u} (s k : UInt64) (b r : α) :
    dite (s = k) (Eq.ndrec_symm (motive := fun _ => α) b) (fun _ => r) =
      @ite α ((s == k) = true) (instDecidableEqBool (s == k) true) b r := by
  by_cases h : s = k
  · subst h; simp
  · simp [h]
set_option allowUnsafeReducibility true in  -- `simp` must not compute with them
attribute [irreducible] UInt64.shiftLeft UInt64.shiftRight UInt64.mul UInt64.div UInt64.mod UInt64.add UInt64.sub
  UInt64.land UInt64.lor UInt64.xor
"

/-- how two different terms were shown equal by a theorem `∀ xs, a xs = b xs` Lean's kernel accepted (axioms:
the lemmas', the 3 standard ones): `rfl` (lets), or with `termCheckLit` (a scalar `match`); none: not shown -/
def proveEq (a b : Expr) : MetaM (Option String) := do
  let lits := "set_option simprocs false in simp only [↓termCheckLit, ↓termCheckLitN]"
  for (how, tac) in [("let", "(intros; with_reducible rfl)"), ("match", s!"(intros; {lits})"),
      ("match", s!"(intros; {lits}; with_reducible rfl)")] do
    let r ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 200000000 }) <|
        tryCatchRuntimeEx (handler := fun _ => pure none) do
        let st ← lambdaTelescope b fun xs t => do mkForallFVars xs (← mkEq (a.beta xs) t)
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
    out := ("operator", new) :: out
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

/-- run the front end of this toolchain on `s` from the state `st` -/
def elabText (s : String) (st : Elab.Command.State) : IO Elab.Command.State := do
  let r ← Elab.IO.processCommands (Parser.mkInputContext s "<input>") {} { st with messages := {} }
  return r.commandState

/-- names Lean makes up next to a def: `match_1`, `_unsafe_rec`, .. (`f` itself has none of these forms) -/
def isAux (s : String) : Bool := s.startsWith "match_" || ["splitter", "_unsafe_rec", "_f", "_sunfold", "_unary", "brecOn", "below"].contains s

def clip (s : String) (n : Nat) : String := (s.replace "\n" " ").take n |>.toString

def checkOne (i : Nat) (nsrc lsrc : ByteArray) (st0 : Elab.Command.State) (mutate : Bool) : IO Unit := do
  let o ← match ExprSpec.emitXs nsrc.toList with
    | .ok o => pure o
    | .error w => IO.println s!"P {i} nano-rejects {w}"; return
  let some ls := String.fromUTF8? lsrc | IO.println s!"P {i} lean-rejects not UTF-8"; return
  let st ← elabText ls st0
  if st.messages.hasErrors then
    let m := (← st.messages.toList.filter (·.severity == .error) |>.mapM (·.toString)).headD ""
    IO.println s!"P {i} lean-rejects {clip m 160}"; return
  let stL ← elabText litLemma (Elab.Command.mkState st.env {} {})
  if stL.messages.hasErrors then throw (IO.userError "the match lemmas have errors")
  let env := stL.env
  -- Lean's atomic def names (private ones by their user name) that the prelude does not have
  let new := env.constants.map₂.toList.filterMap fun (n, ci) =>
    let u := (privateToUserName? n).getD n
    if ci.isDefinition && !st0.env.contains n && u.isStr && !isAux u.getString! then some (u, n) else none
  let find (s : String) : List Name := new.filterMap fun (u, n) => if u.getString! == s then some n else none
  let ren := o.filterMap fun (s, _) => match find s with | [n] => some (n, s) | _ => none
  let ofExpr := ofExpr ren
  let core : CoreM Unit := do
    for (dn, xt, xv) in o do
      match find dn with
      | [n] => MetaM.run' do
        let raw ← rhsOf n
        let e ← norm raw
        let ty := (← getConstInfo n).type
        match ofExpr ty, ofExpr e with
        | .ok lt, .ok lv =>
          if lt != xt then IO.println s!"D {i} {dn} type nano {showX xt}\tlean {showX lt}"
          else
            let k ← kernelOk n e
            if k == "limit" then IO.println s!"L {i} {dn}"
            if k == "no" then IO.println s!"D {i} {dn} kernel {showX xv}"; return
            if lv != xv then
              let b := toExpr ren xv
              let how ← if (ofExpr b).toOption == some xv then proveEq e b else pure none
              IO.println s!"D {i} {dn} {match how with | some h => s!"proved-{h}" | none => "value"} nano {showX xv}\tlean {showX lv}"; return
            IO.println s!"D {i} {dn} equal"
            if mutate then
              let ms := muts (← instantiateMVars raw)
              let mut c := 0
              for (w, m) in ms do
                let same ← try pure ((ofExpr (← norm m)).toOption == some xv) catch _ => pure false
                -- a change Lean's kernel sees as no change of `f` (a matcher's own `c` for the outer `c`) is not a miss,
                -- nor is an ill-typed argument that `f` ignores
                let miss ← if same then (do
                  try if ← kernelRfl m e then return false catch _ => pure ()
                  isTypeCorrect m) else pure false
                if miss then IO.println s!"m {i} {dn} missed {w}" else c := c + 1
              IO.println s!"M {i} {dn} {ms.length} {c}"
        | .error w, _ | _, .error w => IO.println s!"D {i} {dn} unhandled {w} nano {showX xv}\tlean {clip (toString e) 3000}"
      | [] => IO.println s!"D {i} {dn} unhandled no such Lean def"
      | _ => IO.println s!"D {i} {dn} unhandled ambiguous Lean name"
  let act := core.toIO { fileName := "<terms>", fileMap := default, options := maxRecDepth.set {} 100000, maxHeartbeats := 0 } { env }
  match ← act.toBaseIO with
  | .ok _ => pure ()
  | .error e => IO.println s!"D {i} ? unhandled exception {clip (toString e) 300}"
  let extra := new.filterMap fun (u, _) => if !(o.any (·.1 == u.getString!)) then some u.toString else none
  unless extra.isEmpty do IO.println s!"P {i} extra {extra}"
  IO.println s!"P {i} ok {o.length}"

unsafe def main (args : List String) : IO Unit := do
  let pre :: list :: rest := args | throw (IO.userError "usage: PRELUDE LIST [mutate]")
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {} 0 (loadExts := true)
  let st0 ← elabText (← IO.FS.readFile pre) (Elab.Command.mkState env {} {})
  if st0.messages.hasErrors then throw (IO.userError "the prelude has errors")
  for (l, i) in ((← IO.FS.lines list).toList.filter (· ≠ "")).zipIdx do
    let fs := l.splitOn "\t"
    let nf := fs.headD ""
    checkOne i (← IO.FS.readBinFile nf) (← IO.FS.readBinFile (fs.getLastD nf)) st0 (rest.contains "mutate")
    (← IO.getStdout).flush
