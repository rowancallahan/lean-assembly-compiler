/- Nano/Base/Enum: one gadget for proof by enumeration. Core Lean only (two `Lean.Elab` imports, ~0.2 s of load per
importing module); no axioms, no `native_decide`.
Testing/notes/ENUM_GADGET.md has the design and the families it covers.

* `enum_cases x` (tactic): split `x` into its finitely many literal cases. `x : Fin n` (n a literal) gives the n goals
  `x = 0 … n-1` substituted; `x : Nat` with `enum_cases x from a to b` uses `omega` for the range (the hypotheses
  bounding `x` must be in context). Replaces hand `match j with | 0 => t | 1 => t …` and
  `rcases (by omega : j = 0 ∨ j = 1 ∨ …) with rfl | rfl | …`.
* `enum_lemmas P₁ … over [(c₁, …), …] in <command>` (command): one template declaration, instantiated once per row
  of an explicit case list. An identifier equal to a placeholder `Pᵢ` becomes that row's term; inside a longer name, every
  `_`/`.`-separated part equal to `Pᵢ` gets the row's text (`xval_insert_R` → `xval_insert_x1`, `Cfg.R` → `Cfg.x1`). Each instance is
  elaborated on its own, so it works where a single `∀` lemma does not typecheck (e.g. a type family indexed by the
  case, as Sail's `RegisterType`).
* `enum_family pre from thm` (command): `thm : ∀ (c : I) …, P c …` with `I` an inductive type; adds for every
  constructor `C` of `I` with no declaration `pre_C` yet the corollary `pre_C {fields} … : P (I.C fields) …`, proved by
  `thm (I.C fields)`. Per-constructor names that other files use stay, while the proof is one `cases`. -/
import Lean.Elab.Command
import Lean.Elab.Tactic.ElabTerm
open Lean Elab Command Term Meta Tactic

namespace NanoEnum

/-- `enum_cases x` / `enum_cases x from a to b`: one goal per value of `x`, with `x` replaced by the literal. -/
syntax (name := enumCases) "enum_cases " term (" from " num &" to " num)? : tactic

private def orChain (x : Term) (vals : List Nat) : MacroM Term := do
  match vals.reverse with
  | [] => Macro.throwError "enum_cases: empty range"
  | v :: rest =>
    rest.foldlM (init := ← `($x = $(quote v))) fun acc v => `($x = $(quote v) ∨ $acc)

private def rflPat : Nat → MacroM (TSyntax `rcasesPat)
  | 0 | 1 => `(rcasesPat| $(mkIdent `rfl):ident)
  | n + 1 => do `(rcasesPat| ($(mkIdent `rfl):ident | $(← rflPat n)))

macro_rules
  | `(tactic| enum_cases $x from $a to $b) => do
    let (a, b) := (a.getNat, b.getNat)
    if b < a then Macro.throwError "enum_cases: empty range"
    let vals := List.range' a (b + 1 - a)
    let pat ← rflPat vals.length
    `(tactic| obtain $pat:rcasesPat := (by omega : $(← orChain x vals)))

/-- `Fin n`: the values `0 … n-1`, proved by `decide` on the closed statement, then substituted. -/
elab_rules : tactic
  | `(tactic| enum_cases $x) => withMainContext do
    let e ← Tactic.elabTerm x none
    let ty ← whnfR (← inferType e)
    let some n := (match ty with
      | .app (.const ``Fin _) n => some n
      | _ => none) | throwError "enum_cases: {x} is not a `Fin n` (use `enum_cases x from a to b` for `Nat`)"
    let some n ← (Meta.evalNat n).run | throwError "enum_cases: the bound of {ty} is not a literal"
    let y := mkIdent `y
    let chain ← liftMacroM <| orChain y (List.range n)
    let pat ← liftMacroM <| rflPat n
    let nn := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| obtain $pat:rcasesPat := (by decide : ∀ $y:ident : Fin $nn, $chain) $x))

/-- `enum_lemmas R K over [(x1, 1), (x2, 2)] in theorem foo_R … := …` -/
syntax (name := enumLemmas) "enum_lemmas " ident+ " over " "[" term,* "]" " in " command : command

private partial def subst (ph : Array Name) (row : Array Syntax) : Syntax → Syntax
  | stx@(.ident info raw n pre) =>
    match ph.findIdx? (· == n) with
    | some i => row[i]!.setInfo info
    | none =>
      let text (r : Syntax) : String := match r with
        | .ident _ _ m _ => m.toString
        | r => r.isNatLit?.map toString |>.getD (String.ofList ((r.reprint.getD "").toList.filter (!·.isWhitespace)))
      let comps := n.components.map fun c =>
        let parts := (c.toString.splitOn "_").map fun q =>
          match ph.findIdx? (·.toString == q) with
          | some i => text row[i]!
          | none => q
        Name.mkSimple ("_".intercalate parts)
      let n' := comps.foldl (fun acc c => acc ++ c) Name.anonymous
      if n' == n then stx else .ident info raw n' pre
  | .node info k args => .node info k (args.map (subst ph row))
  | stx => stx

@[command_elab enumLemmas] def elabEnumLemmas : CommandElab := fun stx => do
  let ph := stx[1].getArgs.map (·.getId)
  let rows := stx[4].getSepArgs
  let tmpl := stx[7]
  for r in rows do
    let cells : Array Syntax :=
      if r.getKind == ``Lean.Parser.Term.tuple then
        #[r[1][0]] ++ r[1][2].getSepArgs
      else if r.getKind == ``Lean.Parser.Term.paren then #[r[1]] else #[r]
    unless cells.size == ph.size do
      throwErrorAt r "enum_lemmas: row has {cells.size} entries, expected {ph.size}"
    elabCommand (subst ph cells tmpl)

/-- `enum_family pre from thm`: per-constructor corollaries `pre_C` of a `∀ (c : I), …` theorem -/
syntax (name := enumFamily) "enum_family " ident " from " ident : command

@[command_elab enumFamily] def elabEnumFamily : CommandElab := fun stx => do
  let pre := (← getCurrNamespace) ++ stx[1].getId   -- generated names live in the current namespace, like `thm`
  let thm ← liftCoreM <| realizeGlobalConstNoOverload stx[3]
  liftTermElabM do
    let ci ← getConstInfo thm
    let lvls := ci.levelParams.map Level.param
    forallBoundedTelescope ci.type (some 1) fun xs _ => do
      let ity ← whnf (← inferType xs[0]!)
      let .const iname ilv := ity.getAppFn | throwError "enum_family: first binder of {thm} is not an inductive"
      let .inductInfo ind ← getConstInfo iname | throwError "enum_family: {iname} is not an inductive"
      let params := ity.getAppArgs
      unless params.size == ind.numParams do throwError "enum_family: indexed families are not supported"
      let mut added := 0
      for c in ind.ctors do
        let nm := pre.appendAfter ("_" ++ c.getString!)
        if (← getEnv).contains nm then continue
        let cty ← instantiateForall (← inferType (mkAppN (.const c ilv) #[])) params
        let ty ← forallTelescope cty fun fs _ => do
          let v := mkAppN (mkAppN (.const c ilv) params) fs
          let body ← instantiateForall ci.type #[v]
          let fs' ← fs.mapM fun f => return (f, BinderInfo.implicit)
          mkForallFVars' fs' body
        let val ← forallTelescope cty fun fs _ => do
          mkLambdaFVars fs (mkApp (.const thm lvls) (mkAppN (mkAppN (.const c ilv) params) fs))
        addDecl <| .thmDecl { name := nm, levelParams := ci.levelParams, type := ty, value := val }
        added := added + 1
      if added == 0 then logWarning m!"enum_family: every `{pre}_C` already exists"
where
  mkForallFVars' (fs : Array (Expr × BinderInfo)) (body : Expr) : MetaM Expr := do
    let e ← mkForallFVars (fs.map (·.1)) body
    return setImplicit e fs.size
  setImplicit : Expr → Nat → Expr
    | .forallE n t b _, k + 1 => .forallE n t (setImplicit b k) .implicit
    | e, _ => e

end NanoEnum
