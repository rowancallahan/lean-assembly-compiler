/- TRIAL: nano text with the user's names. `ExprSpec.decProg` names every binder by its depth (`zzzz3`); this printer takes the names from the
Lean program, one `let` per line, parentheses only where nano's grammar needs them. Not trusted and not proved: ProofGen.lean reads the text
back with nano's own front end and requires the same table (and the kernel checks that again). -/
import Nano.Expr.DecSpec
import Lean
namespace Names
open ExprSpec

/-- the binder names of a term, in its shape (`no`: none known below) -/
inductive Nm | no | app (f a : Nm) | lam (s : String) (t b : Nm) | lt (s : String) (t v b : Nm)
  deriving Inhabited

def Nm.mkApp : Nm → Nm → Nm | .no, .no => .no | f, a => .app f a
def Nm.body : Nm → String × Nm | .lam s _ b => (s, b) | _ => ("", .no)
def Nm.spine : Nm → Nat → List Nm
  | .app f a, k + 1 => f.spine k ++ [a]
  | _, k => List.replicate k .no

/-- a Lean name as a nano identifier ("" if nothing of it is legal) -/
def clean (n : Lean.Name) : String :=
  let s := match n.eraseMacroScopes with | .str _ s => s | _ => ""
  let s := String.ofList (s.toList.filter fun c => (c.isAlphanum && c.toNat < 128) || c == '_' || c == '\'')
  let s := String.ofList (s.toList.dropWhile fun c => c == '_' || c == '\'' || c.isDigit)
  let b := s.toUTF8.toList
  if s.isEmpty then "" else if KwRes.reserved b || LexSpec.kwTable.any (·.1 == b) || LexSpec.scopeKw.any (·.1 == b) || LexSpec.dropKw.contains b || b == LexSpec.OPEN then s ++ "_" else s

structure Cx where
  defs : List String
  sc : List String := []      -- the binders in scope, innermost first

/-- a name for a new binder: not a def's, not one in scope -/
def Cx.fresh (c : Cx) (s : String) : String :=
  let s := if s.isEmpty then "v" else s
  let used (s : String) := c.defs.contains s || c.sc.contains s || ["rd", "len", "len'", "put", "bnew", "bsize", "bget", "bset", "bpush"].contains s
  if !used s then s else ((List.range (c.sc.length + c.defs.length + 12)).map fun i => s!"{s}{i + 1}").find? (!used ·) |>.getD s
def Cx.push (c : Cx) (s : String) : Cx := { c with sc := s :: c.sc }

def prec (op : String) : Nat := match op with | "|||" => 55 | "^^^" => 58 | "&&&" => 60 | "+" | "-" => 65 | "*" | "/" | "%" => 70 | _ => 75

def par (b : Bool) (s : String) : String := if b then s!"({s})" else s
def isBlock (e : X) : Bool := match e with | .lt .. => true | _ => match e.spineD with | (.c "ite" _, _) | (.c "Prod.casesOn" _, _) => true | _ => false
def pad (n : Nat) : String := String.ofList (List.replicate n ' ')

mutual
/-- on one line; `p`: the precedence the context needs (0: anything, 1024: an argument) -/
partial def one (c : Cx) (p : Nat) (e : X) (n : Nm) : Option String :=
  match e with
  | .bv i => c.sc[i]?
  | .lt _ _ v b => do
    let (s, nv, nb) := match n with | .lt s _ v b => (s, v, b) | _ => ("", .no, .no)
    let s := c.fresh s
    some (par (p > 0) s!"let {s} := {← one c 0 v nv}; {← one (c.push s) 0 b nb}")
  | e =>
    let (h, as) := e.spineD
    let ns := n.spine as.length
    match h, as, ns with
    | .c "OfNat.ofNat" _, [_, .nat k, _], _ => some s!"{k}"
    | .c "ite" _, [_, q, _, t, el], [_, nq, _, nt, ne] => do some (par (p > 0) s!"if {← cnd c q nq} then {← one c 0 t nt} else {← one c 0 el ne}")
    | .c "Prod.mk" _, [_, _, a, b], [_, _, na, nb] => do some s!"({← one c 0 a na}, {← one c 0 b nb})"
    | .c "Prod.casesOn" _, [_, _, _, v, .lam _ (.lam _ b)], [_, _, _, nv, nf] => do
      let (s, nf) := nf.body; let (s', nb) := nf.body
      let s := c.fresh s; let c1 := c.push s; let s' := c1.fresh s'
      some (par (p > 0) s!"let ({s}, {s'}) := {← one c 0 v nv}; {← one (c1.push s') 0 b nb}")
    | .c "List.nil" _, [_], _ => some "[]"
    | .c f _, as, ns =>
      match binS f, as, ns with
      | some op, [_, _, _, _, a, b], [_, _, _, _, na, nb] => do
        let k := prec op; some (par (p > k) s!"{← one c k a na} {op} {← one c (k + 1) b nb}")
      | _, [], _ => some f
      | _, _, _ => do some (par (p ≥ 1024) s!"{f} {" ".intercalate (← (as.zip ns).mapM fun (a, n) => one c 1024 a n)}")
    | _, _, _ => none
partial def cnd (c : Cx) (q : X) (n : Nm) : Option String :=
  let two (op : String) (a b : X) (na nb : Nm) : Option String := do some s!"{← one c 51 a na} {op} {← one c 51 b nb}"
  match q.spineD, n.spine q.spineD.2.length with
  | (.c "Eq" _, [_, e, _]), [_, ne, _] => match e.spineD, ne.spine e.spineD.2.length with
    | (.c "BEq.beq" _, [_, _, a, b]), [_, _, na, nb] => two "==" a b na nb
    | _, _ => none
  | (.c "LT.lt" _, [_, _, a, b]), [_, _, na, nb] => two "<" a b na nb
  | _, _ => none
end

/-- a body from column `k` on: `let`s one per line, `if`s broken when long -/
partial def blk (c : Cx) (k : Nat) (e : X) (n : Nm) : Option String := do
  let val (v : X) (nv : Nm) : Option String := do
    let s ← one c 0 v nv
    if s.length > 100 && isBlock v then some s!"(\n{pad (k + 4)}{← blk c (k + 4) v nv})" else some s
  match e with
  | .lt _ _ v b =>
    let (s, nv, nb) := match n with | .lt s _ v b => (s, v, b) | _ => ("", .no, .no)
    let s := c.fresh s
    some s!"let {s} := {← val v nv};\n{pad k}{← blk (c.push s) k b nb}"
  | e =>
    let (h, as) := e.spineD
    match h, as, n.spine as.length with
    | .c "Prod.casesOn" _, [_, _, _, v, .lam _ (.lam _ b)], [_, _, _, nv, nf] =>
      let (s, nf) := nf.body; let (s', nb) := nf.body
      let s := c.fresh s; let c1 := c.push s; let s' := c1.fresh s'
      some s!"let ({s}, {s'}) := {← val v nv};\n{pad k}{← blk (c1.push s') k b nb}"
    | .c "ite" _, [_, q, _, t, el], [_, nq, _, nt, ne] =>
      let s ← one c 0 e n
      if s.length ≤ 100 then some s else
      some s!"if {← cnd c q nq} then\n{pad (k + 2)}{← blk c (k + 2) t nt}\n{pad k}else{if isBlock el && !(el.spineD.1 matches .c "ite" _) then s!"\n{pad (k + 2)}" else " "}{← blk c (if (el.spineD.1 matches .c "ite" _) then k else k + 2) el ne}"
    | _, _, _ => one c 0 e n

/-- one def; `n`: the names of its value (the parameters are its leading binders) -/
def defn (defs : List String) (f : String) (ty v : X) (n : Nm) : Option String := do
  let (ps, r) := piParts ty
  let rec go : List X → Nm → Cx → List String → Cx × Nm × List String
    | [], n, c, l => (c, n, l.reverse)
    | _ :: ps, n, c, l => let (s, n') := n.body; let s := c.fresh s; go ps n' (c.push s) (s :: l)
  let (c, nb, names) := go ps n { defs } []
  let body ← stripL ps.length v
  match body.spineD, nb.spine body.spineD.2.length with
  | (.c "Nat.casesOn" _, [_, .bv _, z, .lam _ s]), [_, _, nz, ns] =>
    let sts ← (ps.drop 1).mapM decTy
    let st := ", ".intercalate (names.drop 1)
    let (k, ns) := ns.body; let k := c.fresh (if k.isEmpty then "n" else k)
    let sep := if st.isEmpty then "" else ", "
    let arm (l : String) (c : Cx) (e : X) (n : Nm) : Option String := do
      let s ← one c 0 e n
      if isBlock e && (s.length > 80 || (e matches .lt ..)) then some s!"  | {l}{sep}{st} =>\n    {← blk c 4 e n}" else some s!"  | {l}{sep}{st} => {s}"
    some s!"def {f} : Nat → {" → ".intercalate (sts ++ [← decTy r])}\n{← arm "0" c z nz}\n{← arm s!"{k} + 1" (c.push k) s ns}"
  | _, _ =>
    let pts ← ps.mapM decTy
    let strip (s : String) := if s.startsWith "(" then ((s.drop 1).dropEnd 1).toString else s
    some s!"def {f}{String.join ((names.zip pts).map fun (x, t) => s!" ({x} : {strip t})")} : {strip (← decTy r)} :=\n  {← blk c 2 body nb}"

def prog (o : List (String × X × X)) (ns : List Nm) : Option String := do
  let ls ← (o.zip ns).mapM fun ((f, t, v), n) => defn (o.map (·.1)) f t v n
  some ("\n\n".intercalate ls ++ "\n")
end Names
