/- Bridge.Gen.LeanSrc: the generator's Lean-source output (DENOTES_GENERAL §8.15, decision (b′)).
For an emitted program `o`: a Lean file = the general prelude (TinyG.lean) + `gen_vdef` + the program defs with their
ORIGINAL values (fuel loops as the `Nat.rec` translation) + the aux defs (`k`/`kc`/`kb`, lifted values) + every
`allEqs kf o` equation, stated exactly as its `Thm` (fully explicit `@`, levels, raw literals), proved
* program/loop equations: `intro; rw [n.vdef]; simp only [aux defs, deq.*]` (+ `rfl` when needed), so no kernel
  defeq of an applied program def (the fuel literals are never unfolded);
* aux equations: `rfl` (lifted values: δβ, ι at `Prod.mk`);
* per-shape `ite` equations: instances of the prelude's `*_gen`; `cond_*`: `rfl`.
Lean elaborates and checks it; lean4export + con-leche then give the stream `GenOkF` reads. UNTRUSTED (printer):
`GenOkF` compares the parsed records with the `Thm`s. -/
import Bridge.Gen.Frag

namespace Bridge.Gen
open ConLeche ExprSpec Bridge.Real Bridge.Real.Engine Bridge.GenNorm

/-- a Lean identifier for a name, every component «quoted» -/
def leanName : Name → String
  | .anonymous => "_root_"
  | .str .anonymous s => s!"«{s}»"
  | .str p s => leanName p ++ s!".«{s}»"
  | .num p k => leanName p ++ s!".«{k}»"

def leanLevel : Level → String
  | .zero => "0"
  | .succ u =>
    let rec go : Nat → Level → String
      | k, .succ v => go (k + 1) v
      | k, .zero => toString k
      | k, v => s!"({leanLevel v} + {k})"
    go 1 u
  | .max u v => s!"(max {leanLevel u} {leanLevel v})"
  | .imax u v => s!"(imax {leanLevel u} {leanLevel v})"
  | .param n => match n with | .str .anonymous s => s | _ => "u"

def levelsS (us : List Level) : String :=
  if us.isEmpty then "" else ".{" ++ ", ".intercalate (us.map leanLevel) ++ "}"

def spineE : Expr → Expr × List Expr
  | .app f a => let (h, as) := spineE f; (h, as ++ [a])
  | e => (e, [])

/-- con-leche `Expr` → Lean source, in a context of binder names (innermost first); application spines flat, a
constant head explicit (`@c.{us} a₁ … aₙ`) -/
partial def leanE (ctx : List String) : Expr → String
  | .bvar i => ctx.getD i s!"BAD_BVAR_{i}"
  | .sort u => s!"(Sort {leanLevel u})"
  | .const n us => s!"@{leanName n}{levelsS us}"
  | e@(.app _ _) =>
    let (h, as) := spineE e
    s!"({leanE ctx h} {" ".intercalate (as.map (leanE ctx))})"
  | .lam t b _ => let x := s!"x{ctx.length}"; s!"(fun ({x} : {leanE ctx t}) => {leanE (x :: ctx) b})"
  | .forallE t b _ => let x := s!"x{ctx.length}"; s!"(({x} : {leanE ctx t}) → {leanE (x :: ctx) b})"
  | .lit (.natVal k) => s!"(nat_lit {k})"
  | .letE t v b => let x := s!"x{ctx.length}"; s!"(let {x} : {leanE ctx t} := {leanE ctx v}; {leanE (x :: ctx) b})"
  | _ => "BAD_EXPR"

/-- emitted `X` → Lean source (via `tr`, except `let`, kept as a Lean `let`) -/
partial def leanX (ctx : List String) : X → String
  | .bv i => ctx.getD i s!"BAD_BVAR_{i}"
  | .c n ls => s!"@{leanName (trName n)}{levelsS (ls.map trLevel)}"
  | e@(.app _ _) =>
    let (h, as) := spine e
    s!"({leanX ctx h} {" ".intercalate (as.map (leanX ctx))})"
  | .lam t b => let x := s!"x{ctx.length}"; s!"(fun ({x} : {leanX ctx t}) => {leanX (x :: ctx) b})"
  | .pi t b => let x := s!"x{ctx.length}"; s!"(({x} : {leanX ctx t}) → {leanX (x :: ctx) b})"
  | .lt _ t v b => let x := s!"x{ctx.length}"; s!"(let {x} : {leanX ctx t} := {leanX ctx v}; {leanX (x :: ctx) b})"
  | .nat k => s!"(nat_lit {k})"

/-- `∀ (x0 : T0) …, body` for a telescope (outermost first); returns (binders source, names innermost first) -/
def teleS (Ts : List Expr) : String × List String :=
  Ts.foldl (fun (acc, ctx) T => let x := s!"x{ctx.length}"; (acc ++ s!" ({x} : {leanE ctx T})", x :: ctx)) ("", [])

def thmStmtS (t : Engine.Thm) : String :=
  let (bs, ctx) := teleS t.Ts
  let eq := s!"(@Eq.{levelsS [t.u] |>.drop 1} {leanE ctx t.S} {leanE ctx t.lhs} {leanE ctx t.rhs})"
  if t.Ts.isEmpty then eq else s!"∀{bs}, {eq}"

def gen_vdefSrc : String :=
  "open Lean Elab Command Meta in
elab \"gen_vdef \" n:ident : command => liftTermElabM do
  let ci ← getConstInfo n.getId
  let c := mkConst ci.name (ci.levelParams.map mkLevelParam)
  let ty ← mkEq c (← instantiateMVars ci.value!)
  let pf ← mkEqRefl c
  let nm := ci.name ++ Name.mkSimple \"vdef\"
  addDecl (Declaration.thmDecl { name := nm, levelParams := ci.levelParams, type := ty, value := pf })
"

/-- the constants of an `Expr` -/
partial def constsE : Expr → List Name
  | .const n _ => [n]
  | .app f a => constsE f ++ constsE a
  | .lam t b _ | .forallE t b _ => constsE t ++ constsE b
  | .letE t v b => constsE t ++ constsE v ++ constsE b
  | _ => []

/-- the aux defs reachable from `e` through the aux values (the `simp only` set of one proof) -/
partial def auxReach (val : Name → Option Expr) (seen : List Name) : List Name → List Name
  | [] => seen
  | n :: rest =>
    if seen.contains n then auxReach val seen rest else
    match val n with
    | some v => auxReach val (n :: seen) (constsE v ++ rest)
    | none => auxReach val seen rest

/-- a fuel loop's equation (`n.zero`/`n.succ`): its rhs calls `n` itself, so `n.vdef` is rewritten again there -/
def isLoopEq : Name → Bool
  | .str _ "zero" | .str _ "succ" => true
  | _ => false

/-- one equation's source -/
def eqSrc (o : List (String × X × X)) (auxMap : Std.HashMap Name Expr) (t : Engine.Thm) : String :=
  let n := leanName t.n
  let (_, ctx) := teleS t.Ts
  let xs := " ".intercalate ctx.reverse
  let deqs := ["«deq».«u64»", "«deq».«nat»"]
  let simpSet := ", ".intercalate ((auxReach (auxMap[·]?) [] (constsE t.rhs)).map leanName ++ deqs)
  let pf : String :=
    match genOf t.n with
    | some g => s!"fun {xs} => @{leanName g} {leanE ctx t.S} {xs}"
    | none =>
      match auxName? t.n with
      | some _ => if t.Ts.isEmpty then "rfl" else s!"fun {xs} => rfl"
      | none =>
        match t.n with
        | .str p _ =>
          if o.any (fun e => trName e.1 == p) then
            s!"by\n  {if t.Ts.isEmpty then "" else s!"intro {xs}\n  "}rw [{leanName p}.«vdef»]\n  try simp only [{simpSet}]\n  {if isLoopEq t.n then s!"try rw [{leanName p}.«vdef»]\n  " else ""}try rfl"
          else if t.Ts.isEmpty then "rfl" else s!"fun {xs} => rfl"
        | _ => "rfl"
  s!"theorem {n} : {thmStmtS t} :=\n  {pf}\n"

/-- per emitted def: its source block (the def + `gen_vdef`, its NEW aux defs, its NEW equations) and the names it
declares; records already in the prelude (`pre`) or emitted by an earlier def are not repeated -/
def genLeanBlocks (pre : List Name) (kf : Nat) (o : List (String × X × X)) : List (String × List String) := Id.run do
  let all := allEqs kf o
  let auxs := dedupN ((all.filterMap auxHead).reverse)
  let auxVal : Name → Option Expr := fun k => (all.find? fun t => auxName? t.n == some k).map auxValue
  let auxMap : Std.HashMap Name Expr := auxs.foldl (fun m (k, _) => match auxVal k with
    | some v => m.insert k v | none => m) {}
  let mut seen : Std.HashSet Name := pre.foldl (·.insert ·) {}
  let mut out := []
  for e in o do
    let d := (genDef e.1 e.2.1 e.2.2).1
    let n := leanName (trName d.name)
    let mut src := s!"def {n} : {leanX [] d.ty} :=\n  {leanX [] d.val}\ngen_vdef {n}\n"
    let mut names := [n, n ++ ".«vdef»"]
    let es := defEqs (sigOf o) kf e
    for (k, h) in dedupN ((es.filterMap auxHead).reverse) do
      if !seen.contains k then
        seen := seen.insert k
        src := src ++ s!"def {leanName k} : {leanE [] (piV h.Ts h.B)} :=\n  {leanE [] ((auxMap[k]?).getD (.bvar 0))}\n"
        names := names ++ [leanName k]
    for t in es do
      if !seen.contains t.n then
        seen := seen.insert t.n
        src := src ++ eqSrc o auxMap t
        names := names ++ [leanName t.n]
    out := out ++ [(src, names)]
  return out

/-- the generated part as one file -/
def genLean (pre : List Name) (kf : Nat) (o : List (String × X × X)) : String × List String :=
  let bs := genLeanBlocks pre kf o
  (gen_vdefSrc ++ String.join (bs.map (·.1)), bs.flatMap (·.2))

end Bridge.Gen
