import Nano.Expr.ExprSpec
open ParSpec NumSpec
def parse (src : List UInt8) : Option (List DefA) := do
  let ws ← ExprSpec.lexN src; let ts ← DsSpec.ds ws; let toks ← tokens ts
  let (_, as) ← pDefs (8 * toks.length + 8) (toks.length + 1) [] toks; pure as
def F := 100000
def set (en : List Bool) (s : Nat) (vs : List Bool) := setW en s vs
/-- (ok, settled per word). `ws`: result widths; `nat s`: slot s is a Nat number -/
partial def rl' (ws : List Nat) (nat : Nat → Bool) (en : List Bool) (exp : Bool) (e : Nd) : Bool × List Bool :=
  let atom : Nd → Bool | .const _ => true | .loc .. => true | .call .. => true | .prim .. => true | _ => false
  let rec isC : Nd → Bool
    | .const _ => true
    | .bin op a b => !isShift op && isC a && isC b
    | .ite _ _ _ t e => isC t && isC e
    | _ => false
  let rec inner : Nd → Bool   -- the comparisons inside a number-only value
    | .bin _ a b => inner a && inner b
    | .ite c a b t e => (rl' ws nat en true (.ite c a b (.const 0) (.const 0))).1 && inner t && inner e
    | _ => true
  let group (ls : List Nd) : Bool × Bool :=
    let rs := ls.map fun l => if isC l then (inner l, false) else let r := rl' ws nat en false l; (r.1, r.2.all id)
    if ls.all fun | .loc s _ => nat s | l => isC l then (rs.all (·.1), false) else
    let anchor := (ls.zip rs).any fun (_, r) => r.2
    -- a number needs a settled operand, and no shift, let or match in an operand to its right
    let late := (List.range ls.length).any fun j => isC (ls.getD j (.const 0)) && (ls.drop (j + 1)).any (reach F)
    (rs.all (·.1) && (ls.zip rs).all (fun (l, r) => isC l || r.2) && (anchor && !late || !ls.any isC), anchor)
  match e with
  | .const _ => (exp, [false])
  | .loc s w => let x := (List.range w).map fun i => en.getD (s + i) true || nat (s + i); (exp || x.all id, x)
  | .bin op a b =>
    if isShift op then
      let (o1, s1) := rl' ws nat en false a
      let o2 := (isC b && inner b) || (let r := rl' ws nat en false b; r.1 && r.2.all id)
      (o1 && s1.all id && o2, s1)
    else let (o, s) := group (leaves F e); (o, [s])
  | .ite _ a b t el =>
    let oc := (group (leaves F a ++ leaves F b)).1
    let (o1, s1) := rl' ws nat en exp t; let (o2, s2) := rl' ws nat en exp el
    (oc && o1 && o2 && (exp || (s1 ++ s2).all id), List.zipWith (· && ·) s1 s2)
  | .letE s w v b =>
    let nv := (List.range w).map fun i => nat (s + i)
    let (o, sv) := match v with
      | .pair cs => let rs : List (Bool × List Bool) := cs.map (fun c => if isC c then (true, [false]) else rl' ws nat en false c); (rs.all (fun r : Bool × List Bool => r.1), rs.flatMap (fun r : Bool × List Bool => r.2))
      | .const _ => (true, [false])
      | v => rl' ws nat en false v
    let sv := (List.range w).map fun i => sv.getD i false || nv.getD i false
    let (o2, s2) := rl' ws nat (set (en ++ List.replicate (s + w - en.length) true) s sv) exp b
    ((o || nv.all id) && sv.all id && o2, s2.map fun _ => false)
  | .pair cs => let rs : List (Bool × List Bool) := cs.map (rl' ws nat en exp); (rs.all (fun r : Bool × List Bool => r.1), rs.flatMap (fun r : Bool × List Bool => r.2))
  | .call i as => (as.all fun a => (rl' ws nat en true a).1, List.replicate (ws.getD i 1) true)
  | .prim _ as => (as.all fun a => (rl' ws nat en true a).1, [true])
  | .loop z s => ((rl' ws nat en true z).1 && (rl' ws nat en true s).1, [true])
  | .cont e => ((rl' ws nat en true e).1, [true])
def main (fs : List String) : IO Unit := do
  for f in fs do
    match parse (← IO.FS.readBinFile f).toList with
    | none => IO.println s!"{f} noparse x"
    | some p =>
      let ks := p.map (·.kind); let ws := p.map (·.nres)
      let r := p.all fun d => let n := slotNat ks ws d; (rl' ws n (List.replicate d.npw true) true d.body).1
      IO.println s!"{f} {if numOkP p then "ok" else "num"} {r}"
