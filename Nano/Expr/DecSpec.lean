/- Nano/Expr/DecSpec: the reference DECODER (entry point step 3, EXPR.md §9): an Expr table in the fragment `X`
(name, type, value per def, as `emitXs` produces) → nano source text. Binders are named by depth (`v0`, `v1`, ..),
every compound term is parenthesized, a def whose value is `λ.. Nat.casesOn` is printed as a fuel loop. `none`: the
term is outside the decodable slice. Tested by Testing/nano/expr/dec_ref.lean: emitSpec (dec (emitSpec s)) =
emitSpec s on C, E, the examples and fuzz. -/
import Nano.Expr.ExprSpec
namespace ExprSpec

def X.spineD : X → X × List X
  | .app f a => let (h, as) := X.spineD f; (h, as ++ [a])
  | e => (e, [])

/-- a type: UInt64, Buf, List UInt8, Nat, a product -/
def decTy : X → Option String
  | .c "UInt64" [] => some "UInt64"
  | .c "Buf" [] => some "Buf"
  | .c "Nat" [] => some "Nat"
  | .app (.c "List" [0]) (.c "UInt8" []) => some "List UInt8"
  | .app (.app (.c "Prod" [0, 0]) a) b => do some s!"({← decTy a} × {← decTy b})"
  | _ => none

def binS (n : String) : Option String :=
  match n with
  | "HAdd.hAdd" => some "+" | "HSub.hSub" => some "-" | "HMul.hMul" => some "*" | "HAnd.hAnd" => some "&&&"
  | "HOr.hOr" => some "|||" | "HShiftLeft.hShiftLeft" => some "<<<" | "HShiftRight.hShiftRight" => some ">>>"
  | "HXor.hXor" => some "^^^" | "HDiv.hDiv" => some "/" | "HMod.hMod" => some "%"
  | _ => none

/-- binder names: a prefix of `z`s longer than every def name, then the depth (no binder equals a def name) -/
def vnP (pre : String) (d : Nat) : String := s!"{pre}{d}"

/-- a term at binder depth `d` (bvar `i` is `v(d-1-i)`) -/
partial def decE (pre : String) (d : Nat) (e : X) : Option String :=
  match e with
  | .bv i => if i < d then some (vnP pre (d - 1 - i)) else none
  | .lt _ _ v b => do some s!"(let {vnP pre d} := {← decE pre d v}; {← decE pre (d + 1) b})"
  | e =>
    match X.spineD e with
    | (.c "OfNat.ofNat" _, [_, .nat k, _]) => some s!"{k}"
    | (.c "ite" _, [_, c, _, t, el]) => do
      let cs ← match X.spineD c with
        | (.c "Eq" _, [_, q, _]) => match X.spineD q with
          | (.c "BEq.beq" _, [_, _, a, b]) => do some s!"{← decE pre d a} == {← decE pre d b}"
          | _ => none
        | (.c "LT.lt" _, [_, _, a, b]) => do some s!"{← decE pre d a} < {← decE pre d b}"
        | _ => none
      some s!"(if {cs} then {← decE pre d t} else {← decE pre d el})"
    | (.c "Prod.mk" _, [_, _, a, b]) => do some s!"({← decE pre d a}, {← decE pre d b})"
    | (.c "Prod.casesOn" _, [_, _, _, v, .lam _ (.lam _ body)]) => do
      some s!"(let ({vnP pre d}, {vnP pre (d + 1)}) := {← decE pre d v}; {← decE pre (d + 2) body})"
    | (.c "List.nil" _, [_]) => some "[]"
    | (.c "bnew" [], []) => some "bnew"
    | (.c n _, as) =>
      match binS n, as with
      | some op, [_, _, _, _, a, b] => do some s!"({← decE pre d a} {op} {← decE pre d b})"
      | _, [] => some n
      | _, _ => do some s!"({n} {" ".intercalate (← as.mapM (decE pre d))})"
    | _ => none

/-- parameter types of a Π-type, and the result -/
def piParts : X → List X × X
  | .pi t b => let (ps, r) := piParts b; (t :: ps, r)
  | r => ([], r)

/-- strip `k` leading λ -/
def stripL : Nat → X → Option X
  | 0, e => some e
  | k + 1, .lam _ b => stripL k b
  | _, _ => none

/-- one def -/
def decDef (pre : String) (n : String) (ty v : X) : Option String := do
  let (ps, r) := piParts ty
  let rs ← decTy r
  let body ← stripL ps.length v
  let k := ps.length
  match X.spineD body with
  | (.c "Nat.casesOn" _, [_, .bv _, z, .lam _ s]) =>
    -- a fuel loop: params 1.. are the states (v1 .. v(k-1)); the predecessor is v(k)
    let sts ← (ps.drop 1).mapM decTy
    let st := (List.range (k - 1)).map fun i => vnP pre (i + 1)
    let zs ← decE pre k z
    let ss ← decE pre (k + 1) s
    some s!"def {n} : Nat → {" → ".intercalate (sts ++ [rs])}\n  | 0, {", ".intercalate st} => {zs}\n  | {vnP pre k} + 1, {", ".intercalate st} => {ss}"
  | _ =>
    let pts ← ps.mapM decTy
    let groups := (pts.zipIdx).map fun (t, i) => s!" ({vnP pre i} : {t})"
    some s!"def {n}{String.join groups} : {rs} := {← decE pre k body}"

def decProg (o : List (String × X × X)) : Option String := do
  let pre := String.ofList (List.replicate ((o.map (·.1.length)).foldl max 0 + 1) 'z')
  let ls ← o.mapM fun (n, t, v) => decDef pre n t v
  some ("\n\n".intercalate ls ++ "\n")

end ExprSpec
