import ConLeche.Cached.Installed
/-! CLOSE-A measurement (no building): the COMPUTATIONAL closure of `ConLeche.Cached.checkDecls` (constants reached
through the values of non-Prop, non-type-former defs; theorems, proofs and type formers are not followed), and the
constructs nano's back end / Expr fragment `ExprSpec.X` lack.  usage (con-leche checkout):
  lake env lean <repo>/Testing/close_a/Closure.lean -/
open Lean Meta

/-- the closed constant table of `Nano/Expr/Eval.lean` (what the Expr fragment's evaluator knows) -/
def xTable : List Name := [``BEq.beq, ``Eq, ``HAdd.hAdd, ``HAnd.hAnd, ``HMul.hMul, ``HOr.hOr, ``HShiftLeft.hShiftLeft,
  ``HShiftRight.hShiftRight, ``HSub.hSub, ``LT.lt, ``List.nil, ``Nat, ``Nat.casesOn, ``OfNat.ofNat, ``Prod.casesOn,
  ``Prod.mk, ``UInt64, ``ite]

def valOf : ConstantInfo → Expr
  | .opaqueInfo o => o.value
  | ci => ci.value!

def pre (n : Name) (ps : List String) : Bool := ps.any fun p => (n.toString).startsWith p

/-- leading lambdas stripped: a lambda below counts as a closure unless it is an argument of a matcher / casesOn /
rec (an alternative) -/
partial def innerLams (e : Expr) : MetaM Nat := do
  let rec go (e : Expr) (top : Bool) : MetaM Nat := do
    match e with
    | .lam _ t b _ => return (if top then 0 else 1) + (← go t false) + (← go b top)
    | .app .. =>
      let f := e.getAppFn; let as := e.getAppArgs
      let alt ← match f.constName? with
        | some c => pure ((← isMatcher c) || c.isStr && (c.getString! == "casesOn" || c.getString! == "rec" || c.getString! == "brecOn"))
        | none => pure false
      let mut s ← go f false
      for a in as do s := s + (← go a (alt && a.isLambda))
      return s
    | .letE _ t v b _ => return (← go t false) + (← go v false) + (← go b top)
    | .mdata _ b => go b top
    | .proj _ _ b => go b false
    | .forallE _ t b _ => return (← go t false) + (← go b false)
    | _ => return 0
  go e true

def main' : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[``ConLeche.Cached.checkDecls]
  let mut code : Array Name := #[]
  let mut inds : NameSet := {}
  while h : todo.size > 0 do
    let n := todo.back; todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    match ci with
    | .ctorInfo c => inds := inds.insert c.induct
    | .recInfo r => inds := inds.insert r.getMajorInduct
    | .inductInfo _ => inds := inds.insert n
    | .defnInfo _ | .opaqueInfo _ =>
      let isProp ← (do return (← inferType ci.type).isProp)
      let isTyFormer ← forallTelescope ci.type fun _ b => return b.isSort
      if isProp || isTyFormer then continue
      code := code.push n
      if let some ib := Compiler.getImplementedBy? env n then todo := todo.push ib
      for c in (valOf ci).getUsedConstants do
        if !seen.contains c then todo := todo.push c
    | _ => pure ()
  -- partial defs are opaques implemented by `_unsafe_rec`; collect opaques reached as constants
  let mut stats : Std.HashMap String Nat := {}
  let bump (k : String) (s : Std.HashMap String Nat) := s.insert k (s.getD k 0 + 1)
  let mut partials : Array Name := #[]
  let mut rejX : Std.HashMap String Nat := {}
  let mut outside : NameSet := {}
  for n in seen.toList do
    if let some (.opaqueInfo _) := env.find? n then
      if (Compiler.getImplementedBy? env n).isSome then partials := partials.push n
  for n in code do
    let some ci := env.find? n | continue
    let v := valOf ci
    let cs := v.getUsedConstants
    let s0 := stats
    stats := bump "code defs" stats
    if pre n ["ConLeche."] then stats := bump "  of which ConLeche.*" stats
    if (← isMatcher n) then stats := bump "matcher defs (match compilation aux)" stats
    if ← isInstance n then stats := bump "instances (typeclass dictionaries)" stats
    if (← forallTelescope ci.type fun xs _ => xs.anyM fun x => return (← x.fvarId!.getBinderInfo).isInstImplicit) then
      stats := bump "defs taking an instance argument" stats
    if cs.contains ``WellFounded.fix then stats := bump "well-founded recursion (WellFounded.fix)" stats
    if cs.any (fun c => c.isStr && c.getString! == "brecOn") then stats := bump "structural recursion (brecOn)" stats
    if (← innerLams v) > 0 then stats := bump "closures / higher-order (inner lambdas)" stats
    if cs.any (fun c => match env.find? c with | some (.ctorInfo i) => !(i.induct == ``Prod || i.induct == ``Bool) | _ => false)
      || cs.any (fun c => c.isStr && c.getString! == "casesOn") || (v.find? (·.isProj)).isSome then
      stats := bump "inductives/structures (ctor / casesOn / proj, not Prod/Bool)" stats
    if cs.any (pre · ["Array.", "Subarray."]) then stats := bump "Array" stats
    if cs.any (pre · ["Std.HashMap", "Std.DHashMap", "Std.HashSet", "Std.TreeSet", "Std.TreeMap"]) then stats := bump "HashMap/HashSet/TreeSet" stats
    if cs.any (pre · ["ByteArray."]) then stats := bump "ByteArray" stats
    if cs.any (pre · ["String.", "Substring.", "Char."]) then stats := bump "String/Char" stats
    if cs.any (fun c => [``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.pow, ``Nat.gcd, ``Nat.land, ``Nat.lor, ``Nat.xor,
        ``Nat.shiftLeft, ``Nat.shiftRight, ``Nat.add, ``Nat.sub, ``Nat.ble, ``Nat.beq, ``Nat.decEq, ``Nat.decLt, ``Nat.decLe].contains c) then
      stats := bump "big Nat arithmetic" stats
    if cs.any (pre · ["UInt8", "UInt16", "UInt32", "USize"]) then stats := bump "UInt8/16/32/USize" stats
    if isExtern env n || (Compiler.getImplementedBy? env n).isSome then stats := bump "extern / implemented_by" stats
    if ci matches .opaqueInfo _ then IO.println s!"opaque in closure: {n}"
    -- Expr-fragment acceptance (raw value; ExprSpec.X has bv c app lam pi let nat only, default binders)
    let mut why : List String := []
    if (v.find? (·.isSort)).isSome then why := "Sort" :: why
    if (v.find? (·.isProj)).isSome then why := "proj" :: why
    if (v.find? fun e => match e with | .lit (.strVal _) => true | _ => false).isSome then why := "string literal" :: why
    if (v.find? fun e => match e with | .lam _ _ _ bi | .forallE _ _ _ bi => bi != .default | _ => false).isSome then
      why := "implicit/inst binder" :: why
    let out := cs.filter fun c => !xTable.contains c && !code.contains c
    if !out.isEmpty then why := "constant outside table (not inductive-free code)" :: why
    for c in out do outside := outside.insert c
    if why.isEmpty then rejX := rejX.insert "ACCEPTED (raw)" (rejX.getD "ACCEPTED (raw)" 0 + 1)
    for w in why do rejX := rejX.insert w (rejX.getD w 0 + 1)
    let _ := s0
  IO.println s!"closure: {seen.size} constants reached, {code.size} code defs, {inds.size} inductive types"
  for (k, v) in stats.toList.mergeSort (fun a b => a.2 ≥ b.2) do IO.println s!"  {v}\t{k}"
  IO.println s!"partial defs (opaque + implemented_by) reached: {partials.size}"
  for p in partials do IO.println s!"    {p}"
  IO.println "Expr-fragment (ExprSpec.X) acceptance, per code def (a def can fail for several reasons):"
  for (k, v) in rejX.toList.mergeSort (fun a b => a.2 ≥ b.2) do IO.println s!"  {v}\t{k}"
  IO.println s!"distinct non-code constants used (inductives, ctors, recs, opaques, outside table): {outside.size}"
  IO.println s!"inductive types used: {inds.size}; ConLeche.*: {(inds.toList.filter (pre · ["ConLeche."])).length}"

#eval main'
