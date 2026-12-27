/- PROTOTYPE, test only (Testing/notes/STRUCT_NATIVE.md): the flattening stage.  It runs after the desugar stages, on the core
grammar: a structure variable `p` is split into variables named `p.x`, `p.y` where it is bound, so `p.x` stays one name for the
parser; a structure type becomes nested pairs; a one-word type code per name and per def signature gives nominal typing. -/
import StructSpec
import Nano.Expr.ExprSpec
namespace Flat
open ParSpec (Tok)
abbrev Nm := List Nat
def s2n (s : String) : Nm := s.toUTF8.toList.map (·.toNat)
def DOTc : Nat := 46
structure SI where
  name : Nm
  flds : List (Nm × Nat)      -- field, type code (0 plain, k+1 structure k)
  low : List Tok              -- the pair type
  deriving Inhabited
structure DI where
  name : Nm
  ps : List Nat
  res : Nat
inductive Fr
  | dbody
  | letv (x : Nm) | letp (x y : Nm)
  | cond | thn | els (t : Nat)
  | par
  | args (rest : List Nat) (res : Nat) (ctor : Bool)
  | flds (k i : Nat) (named : Bool)
  | wth (k i : Nat) (p : Nm)
structure Fm where
  fr : Fr
  exp : Option Nat             -- saved expected type of the outer level
  env : List (Nm × Nat)
structure St where
  ss : List SI
  ds : List DI
  env : List (Nm × Nat) := []
  stk : List Fm := []
  exp : Option Nat := none
  cur : Option Nat := none
  out : List Tok := []         -- reversed
def St.emit (s : St) (l : List Tok) : St := { s with out := l.reverse ++ s.out }
def comma : List (List Tok) → List Tok
  | [] => [] | [a] => a | a :: r => a ++ .k 15 :: comma r
def splitDots (n : Nm) : List Nm := (String.ofList (n.map Char.ofNat)).splitOn "." |>.map s2n
def rebuild : Nat → List SI → Nm → Nat → List Tok
  | 0, _, _, _ => []
  | f + 1, ss, p, c => if c = 0 then [.id p] else
    .k 6 :: comma ((ss.getD (c - 1) default).flds.map fun (x, t) => rebuild f ss (p ++ DOTc :: x) t) ++ [.k 7]
/-- `let`s that split variable `p` of structure `c` into its fields -/
def destr : Nat → List SI → Nm → Nat → List Tok
  | 0, _, _, _ => []
  | f + 1, ss, p, c => if c = 0 then [] else
    let fs := (ss.getD (c - 1) default).flds
    let rec go (cur : Nm) (j : Nat) : List (Nm × Nat) → List Tok
      | [] => []
      | [(x, _)] => [.k 2, .id (p ++ DOTc :: x), .k 9, .id cur, .k 13]
      | [(x, _), (y, _)] => [.k 2, .k 6, .id (p ++ DOTc :: x), .k 15, .id (p ++ DOTc :: y), .k 7, .k 9, .id cur, .k 13]
      | (x, _) :: r => let R := p ++ s2n s!".${j}"
          [.k 2, .k 6, .id (p ++ DOTc :: x), .k 15, .id R, .k 7, .k 9, .id cur, .k 13] ++ go R (j + 1) r
    go p 0 fs ++ (fs.map fun (x, t) => destr f ss (p ++ DOTc :: x) t).flatten
def D := 60
def lookE (e : List (Nm × Nat)) (n : Nm) : Option Nat := (e.find? (·.1 == n)).map (·.2)
def findS (ss : List SI) (n : Nm) : Option Nat := ss.findIdx? (·.name == n)
def isNumW (n : Nm) : Bool := n != [] && n.all fun b => 48 ≤ b && b ≤ 57
def numV (n : Nm) : Nat := n.foldl (fun a b => a * 10 + (b - 48)) 0
/-- walk a field path -/
def walk (ss : List SI) : Nm → Nat → List Nm → Option (Nm × Nat)
  | p, c, [] => some (p, c)
  | p, c, x :: r => if c = 0 then none else
    let fs := (ss.getD (c - 1) default).flds
    if isNumW x then (if numV x = 0 then none else (fs[numV x - 1]?).bind fun (y, t) => walk ss (p ++ DOTc :: y) t r)
    else (fs.find? (·.1 == x)).bind fun (y, t) => walk ss (p ++ DOTc :: y) t r
def okVar (ss : List SI) (n : Nm) : Bool := (findS ss n).isNone && !n.contains DOTc
def UU : Tok := .id (s2n "$u")
/-- the typed empty list and buffer -/
def BB : Tok := .id (s2n "$b")
def NN : Tok := .id (s2n "$n")
/-- an operand of type `t` is complete -/
def St.setCur (s : St) (t : Nat) : Option St :=
  if (match s.exp with | some e => e == t | none => true) then some { s with cur := some t } else none
/-- an atom of type `t` (output done) in argument or head position -/
def fin (s : St) (t : Nat) : Option St :=
  match s.stk with
  | ⟨.args (p :: ps) res c, e, env⟩ :: r =>
    if p != t then none else
    if ps = [] then
      let s := if c then s.emit [.k 7] else s
      { s with stk := r, exp := e, env }.setCur res
    else
      let s := if c then s.emit [.k 15] else s
      some { s with stk := ⟨.args ps res c, e, env⟩ :: r, exp := none, cur := none }
  | _ => s.setCur t
def argE (s : St) : Option Nat := match s.stk with | ⟨.args (p :: _) _ _, _, _⟩ :: _ => some p | _ => s.exp
def inArgs (s : St) : Bool := match s.stk with | ⟨.args _ _ _, _, _⟩ :: _ => true | _ => false
def ctorPos (s : St) : Bool := (match s.stk with | ⟨.args _ _ true, _, _⟩ :: _ | ⟨.flds .., _, _⟩ :: _ | ⟨.wth .., _, _⟩ :: _ => true | _ => false) &&
  s.stk.any fun f => match f.fr with | .letv _ | .letp _ _ => true | _ => false
/-- the finished `else` branches on top -/
def coll : Nat → St → Option St
  | 0, _ => none
  | f + 1, s => match s.cur, s.stk with
    | some t, ⟨.els t', e, env⟩ :: r => if t = t' then coll f { s with stk := r, exp := e, env } else none
    | some _, _ => some s
    | none, _ => none
def typ (ss : List SI) : Nat → List Tok → Option (Nat × List Tok × List Tok)
  | _, .id n :: r => (findS ss n).map fun k => (k + 1, (ss.getD k default).low, r)
  | f, ts => -- a plain type: tokens of the type grammar, no names
    let rec go : Nat → Nat → List Tok → List Tok → Option (List Tok × List Tok)
      | 0, _, _, _ => none
      | f + 1, d, .k t :: r, acc =>
        if t = 6 then go f (d + 1) r (.k 6 :: acc) else if t = 7 then (if d = 0 then some (acc.reverse, .k 7 :: r) else go f (d - 1) r (.k 7 :: acc))
        else if t = 3 ∨ t = 36 ∨ t = 35 ∨ t = 37 ∨ t = 38 ∨ t = 16 then go f d r (.k t :: acc) else if d = 0 then some (acc.reverse, .k t :: r) else none
      | _, 0, ts, acc => some (acc.reverse, ts)
      | _, _, _, _ => none
    (go f 0 ts []).bind fun (o, r) => if o = [] then none else some (0, o, r)
def LBt := 101
def RBt := 102
def LAt := 103
def RAt := 104
def LWt := 105
/-- emits the fields `i..j-1` of `p` (then `,` each) -/
def fill (ss : List SI) (k : Nat) (p : Nm) (i j : Nat) : List Tok :=
  (((ss.getD k default).flds.drop i).take (j - i)).flatMap fun (x, t) => rebuild D ss (p ++ DOTc :: x) t ++ [.k 15]
def fieldIx (ss : List SI) (k : Nat) (x : Nm) : Option (Nat × Nat) :=
  let fs := (ss.getD k default).flds
  (fs.findIdx? (·.1 == x)).map fun i => (i, (fs.getD i ([], 0)).2)
/-- the expression machine; stops (with the state) at a `|`, `def`, `structure` or the end at the def level -/
def go : Nat → St → List Tok → Option (St × List Tok)
  | 0, _, _ => none
  | f + 1, s, ts =>
    match s.cur with
    | none =>  -- a head (or an argument atom)
      match ts with
      | .k 2 :: .id x :: .k 9 :: r => if inArgs s || !okVar s.ss x then none else
        go f { s.emit [.k 2, .id x, .k 9] with stk := ⟨.letv x, s.exp, s.env⟩ :: s.stk, exp := none } r
      | .k 2 :: .id x :: .k 8 :: .id P :: .k 9 :: r => if inArgs s || !okVar s.ss x then none else
        (findS s.ss P).bind fun k =>
        go f { s.emit [.k 2, .id x, .k 9] with stk := ⟨.letv x, s.exp, s.env⟩ :: s.stk, exp := some (k + 1) } r
      | .k 2 :: .k 6 :: .id x :: .k 15 :: .id y :: .k 7 :: .k 9 :: r => if inArgs s || !okVar s.ss x || !okVar s.ss y then none else
        go f { s.emit [.k 2, .k 6, .id x, .k 15, .id y, .k 7, .k 9] with stk := ⟨.letp x y, s.exp, s.env⟩ :: s.stk, exp := some 0 } r
      | .k 32 :: r => if inArgs s then none else
        go f { s.emit [.k 32] with stk := ⟨.cond, s.exp, s.env⟩ :: s.stk, exp := some 0 } r
      | .num v :: r => (fin (s.emit (if ctorPos s then [.k 6, UU, .num v, .k 7] else [.num v])) 0).bind fun s => go f s r
      | .k 30 :: .k 31 :: r => (fin (s.emit (if ctorPos s then [NN] else [.k 30, .k 31])) 0).bind fun s => go f s r
      | .k 6 :: .k t :: r =>
        if t = LAt ∨ t = LBt then
          match argE s with
          | some (k + 1) =>
            let fs := (s.ss.getD k default).flds
            let s' := { s.emit [.k 6] with stk := ⟨.flds k 0 (t = LBt), s.exp, s.env⟩ :: s.stk, exp := some (fs.getD 0 ([], 0)).2 }
            if t = LAt then go f s' r else
              match r with
              | .id x :: .k 9 :: r' => if x = (fs.getD 0 ([], 0)).1 then go f s' r' else none
              | _ => none
          | _ => none
        else if t = LWt then
          match r with
          | .id p :: .id x :: .k 9 :: r' =>
            match splitDots p with
            | b :: path => (lookE s.env b).bind fun c => (walk s.ss b c path).bind fun (q, c) =>
              match c with
              | 0 => none
              | k + 1 => if (argE s).getD (k + 1) != k + 1 then none else
                (fieldIx s.ss k x).bind fun (i, t) =>
                go f { s.emit (.k 6 :: fill s.ss k q 0 i) with stk := ⟨.wth k i q, s.exp, s.env⟩ :: s.stk, exp := some t } r'
            | _ => none
          | _ => none
        else go f { s.emit [.k 6] with stk := ⟨.par, s.exp, s.env⟩ :: s.stk, exp := argE s } (.k t :: r)
      | .k 6 :: r => go f { s.emit [.k 6] with stk := ⟨.par, s.exp, s.env⟩ :: s.stk, exp := argE s } r
      | .k t :: r =>
        match ParSpec.primSig t with
        | some (_, [], _) => (fin (s.emit (if ctorPos s then [BB] else [.k t])) 0).bind fun s => go f s r
        | some (_, ps, _) => if inArgs s then none else
          go f { s.emit [.k t] with stk := ⟨.args (ps.map fun _ => 0) 0 false, s.exp, s.env⟩ :: s.stk, exp := none } r
        | none => none
      | .id n :: r =>
        match splitDots n with
        | [] => none
        | b :: path =>
          match lookE s.env b with
          | some c => (walk s.ss b c path).bind fun (q, c) => (fin (s.emit (rebuild D s.ss q c)) c).bind fun s => go f s r
          | none =>
            match findS s.ss b with
            | some k => if path != [s2n "mk"] || inArgs s then none else
              go f { s.emit [.k 6] with stk := ⟨.args ((s.ss.getD k default).flds.map (·.2)) (k + 1) true, s.exp, s.env⟩ :: s.stk, exp := none } r
            | none => if path != [] then none else
              (s.ds.find? (·.name == n)).bind fun d =>
                if d.ps = [] then (fin (s.emit [.id n]) d.res).bind fun s => go f s r
                else if inArgs s then none else
                  go f { s.emit [.id n] with stk := ⟨.args d.ps d.res false, s.exp, s.env⟩ :: s.stk, exp := none } r
      | _ => none
    | some t =>
      match ts with
      | .k o :: r =>
        if (ParSpec.opInfo o).isSome then
          (if t != 0 || s.exp.getD 0 != 0 then none else go f { s.emit [.k o] with exp := some 0, cur := none } r)
        else (coll f s).bind fun s =>
          let t := s.cur.getD 0
          match s.stk with
          | [] => none
          | ⟨fr, e, env⟩ :: st =>
            match fr with
            | .dbody => if o = 1 ∨ o = 18 then some (s, ts) else none
            | .letv x => if o != 13 then none else
              go f { s.emit (.k 13 :: destr D s.ss x t) with stk := st, exp := e, env := (x, t) :: env, cur := none } r
            | .letp x y => if o != 13 then none else
              go f { s.emit [.k 13] with stk := st, exp := e, env := (y, 0) :: (x, 0) :: env, cur := none } r
            | .cond =>
              if o = 23 ∨ o = 20 then go f { s.emit [.k o] with cur := none } r
              else if o = 33 then go f { s.emit [.k 33] with stk := ⟨.thn, e, env⟩ :: st, exp := e, env, cur := none } r
              else none
            | .thn => if o != 34 then none else
              go f { s.emit [.k 34] with stk := ⟨.els t, e, env⟩ :: st, exp := e, env, cur := none } r
            | .els _ => none
            | .par =>
              if o = 7 then
                (fin { s.emit [.k 7] with stk := st, exp := e, env, cur := none } t).bind fun s => go f s r
              else if o = 15 then (if t != 0 || s.exp.getD 0 != 0 then none else go f { s.emit [.k 15] with exp := some 0, env, cur := none } r)
              else none
            | .args .. => none
            | .flds k i nm =>
              let fs := (s.ss.getD k default).flds
              if o = 15 then
                (fs[i + 1]?).bind fun (x, t') =>
                  let s' := { s.emit [.k 15] with stk := ⟨.flds k (i + 1) nm, e, env⟩ :: st, exp := some t', env, cur := none }
                  if nm then (match r with | .id y :: .k 9 :: r' => if y = x then go f s' r' else none | _ => none) else go f s' r
              else if o = (if nm then RBt else RAt) ∧ i + 1 = fs.length then
                match r with
                | .k 7 :: r' => (fin { s.emit [.k 7] with stk := st, exp := e, env, cur := none } (k + 1)).bind fun s => go f s r'
                | _ => none
              else none
            | .wth k i p =>
              let n := (s.ss.getD k default).flds.length
              if o = 15 then
                match r with
                | .id y :: .k 9 :: r' => (fieldIx s.ss k y).bind fun (j, t') => if j ≤ i then none else
                    go f { s.emit (.k 15 :: fill s.ss k p (i + 1) j) with stk := ⟨.wth k j p, e, env⟩ :: st, exp := some t', env, cur := none } r'
                | _ => none
              else if o = RBt then
                match r with
                | .k 7 :: r' => (fin { s.emit ((if i + 1 < n then .k 15 :: (fill s.ss k p (i + 1) n).dropLast else []) ++ [.k 7]) with
                    stk := st, exp := e, env, cur := none } (k + 1)).bind fun s => go f s r'
                | _ => none
              else none
      | [] => (coll f s).bind fun s => match s.stk with | [⟨.dbody, _, _⟩] => some (s, []) | _ => none
      | .id n :: _ => if n = s2n "structure" then (coll f s).bind fun s => match s.stk with | [⟨.dbody, _, _⟩] => some (s, ts) | _ => none else none
      | _ => none
/-- a body: destructure the parameters, run the machine -/
def body (f : Nat) (ss : List SI) (ds : List DI) (env : List (Nm × Nat)) (res : Nat) (ts : List Tok) : Option (List Tok × List Tok) :=
  if !env.all (fun e => okVar ss e.1) then none else
  let pre := (env.map fun (x, c) => destr D ss x c).flatten
  (go f { ss, ds, env := env.reverse, stk := [⟨.dbody, none, []⟩], exp := some res } ts).map fun (s, r) => (pre ++ s.out.reverse, r)
def binders (ss : List SI) : Nat → List Tok → Option (List (Nm × Nat) × List Tok × List Tok)
  | 0, _ => none
  | f + 1, .k 6 :: r =>
    let ids := r.takeWhile fun t => match t with | .id _ => true | _ => false
    match r.dropWhile (fun t => match t with | .id _ => true | _ => false) with
    | .k 8 :: r2 => (typ ss f r2).bind fun (c, o, r3) => match r3 with
      | .k 7 :: r4 => (binders ss f r4).map fun (e, o', r5) =>
          ((ids.filterMap fun t => match t with | .id n => some (n, c) | _ => none) ++ e, .k 6 :: ids ++ .k 8 :: o ++ .k 7 :: o', r5)
      | _ => none
    | _ => none
  | _, ts => some ([], [], ts)
def arrows (ss : List SI) : Nat → List Tok → Option (List Nat × List Tok × List Tok)
  | 0, _ => none
  | f + 1, ts => (typ ss f ts).bind fun (c, o, r) => match r with
    | .k 17 :: r => (arrows ss f r).map fun (l, o', r) => (c :: l, o ++ .k 17 :: o', r)
    | _ => some ([c], o, r)
def pats : List Tok → Option (List Nm × List Tok)
  | .k 15 :: .id n :: r => (pats r).map fun (l, r) => (n :: l, r)
  | .k 19 :: r => some ([], r)
  | _ => none
def patO (l : List Nm) : List Tok := (l.flatMap fun n => [.k 15, .id n]) ++ [.k 19]
def fdecls (ss : List SI) : Nat → List Tok → Option (List (Nm × Nat × List Tok) × List Tok)
  | 0, _ => none
  | f + 1, .id x :: .k 8 :: r => (typ ss f r).bind fun (c, o, r) => (fdecls ss f r).map fun (l, r) => ((x, c, o) :: l, r)
  | _, ts => some ([], ts)
def top (f : Nat) : Nat → List SI → List DI → List Tok → Option (List Tok)
  | 0, _, _, _ => none
  | _ + 1, _, _, [] => some []
  | g + 1, ss, ds, .id S :: .id P :: .id W :: r =>
    if S != s2n "structure" || W != s2n "where" || !okVar ss P || ds.any (·.name == P) || StructSpec.badStruct (P.map (·.toUInt8)) then none else
    (fdecls ss f r).bind fun (fs, r) =>
      let ns := fs.map (·.1)
      if fs = [] ∨ ns.eraseDups.length ≠ ns.length ∨ ns.any (fun n => StructSpec.badField (n.map (·.toUInt8)) || n.contains DOTc) then none else
      let low := (match fs with | [(_, _, o)] => .k 6 :: o ++ [.k 7] | _ => .k 6 :: (((fs.map fun x => .k 6 :: x.2.2 ++ [.k 7]).intersperse [.k 16]).flatten) ++ [.k 7])
      top f g (ss ++ [⟨P, fs.map fun x => (x.1, x.2.1), low⟩]) ds r
  | g + 1, ss, ds, .k 1 :: .id n :: .k 8 :: .k 35 :: .k 17 :: r =>
    if !okVar ss n then none else
    (arrows ss f r).bind fun (cs, o, r) =>
      let res := cs.getLast?.getD 0
      let ps := cs.dropLast
      match r with
      | .k 18 :: .num 0 :: r => (pats r).bind fun (zn, r) => if zn.length ≠ ps.length then none else
        (body f ss ds (zn.zip ps) res r).bind fun (bz, r) =>
        match r with
        | .k 18 :: .id nb :: .k 10 :: .num 1 :: r => (pats r).bind fun (sn, r) => if sn.length ≠ ps.length || !okVar ss nb then none else
          let ds' := ds ++ [⟨n, 0 :: ps, res⟩]
          (body f ss ds' ((nb, 0) :: sn.zip ps) res r).bind fun (bs, r) =>
          (top f g ss ds' r).map fun o' => [.k 1, .id n, .k 8, .k 35, .k 17] ++ o ++ [.k 18, .num 0] ++ patO zn ++ bz ++ [.k 18, .id nb, .k 10, .num 1] ++ patO sn ++ bs ++ o'
        | _ => none
      | _ => none
  | g + 1, ss, ds, .k 1 :: .id n :: r =>
    if !okVar ss n then none else
    (binders ss f r).bind fun (env, ob, r) =>
      match r with
      | .k 8 :: r => (typ ss f r).bind fun (res, o, r) => match r with
        | .k 9 :: r => (body f ss ds env res r).bind fun (b, r) =>
          (top f g ss (ds ++ [⟨n, env.map (·.2), res⟩]) r).map fun o' => [.k 1, .id n] ++ ob ++ .k 8 :: o ++ .k 9 :: b ++ o'
        | _ => none
      | _ => none
  | _, _, _, _ => none
/-! ## the text pipeline around it (prototype lexing; the other desugar stages are the real ones) -/
def toW : StructSpec.Tok → List UInt64
  | .k t => [t.toUInt64]
  | .num n => 5 :: (List.range 8).map fun i => ((n >>> (8 * i)) % 256).toUInt64
  | .id n => 14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0]
  | .sc o n => (if o then 48 else 49) :: 14 :: (n.flatMap fun b => [1, b.toUInt64]) ++ [0]
def detok : Nat → List UInt64 → Option (List Tok)
  | 0, _ => none
  | _, [] => some []
  | f + 1, ts => (DsSpec.splitTok ts).bind fun (a, r) => (detok f r).map fun o =>
    (match a with
     | 5 :: b => .num (ParSpec.bytesVal (b.map (·.toNat)))
     | 14 :: _ => .id (((ParSpec.idn (a.tail.map (·.toNat))).getD ([], [])).1)
     | k :: _ => .k k.toNat | [] => .k 0) :: o
open StructSpec in
/-- dotted names become one token; braces become `( ⟨'` … `⟩' )`; `{ p with` its own marker -/
def merge : Nat → List StructSpec.PT → List StructSpec.PT
  | 0, _ => []
  | f + 1, a :: b :: c :: r =>
    match a.t, b.t, c.t with
    | .id x, .k 100, .id y => if (y.map (·.toNat)).contains 46 then a :: merge f (b :: c :: r) else merge f ({ a with t := .id (x ++ 46 :: y) } :: r)
    | .id x, .k 100, .num y => merge f ({ a with t := .id (x ++ 46 :: (toString y).toUTF8.toList) } :: r)
    | _, _, _ => a :: merge f (b :: c :: r)
  | _, l => l
open StructSpec in
def norm : Nat → List StructSpec.PT → List StructSpec.PT
  | 0, _ => []
  | _, [] => []
  | f + 1, a :: r => match a.t with
    | .k 101 => (match r with
      | b :: c :: r' => (match b.t with
        | .id _ => if c.t = .id StructSpec.WITH then { a with t := .k 6 } :: { a with t := .k 105 } :: b :: norm f r' else { a with t := .k 6 } :: a :: norm f r
        | _ => { a with t := .k 6 } :: a :: norm f r)
      | _ => { a with t := .k 6 } :: a :: norm f r)
    | .k 103 => { a with t := .k 6 } :: a :: norm f r
    | .k 102 | .k 104 => a :: { a with t := .k 7 } :: norm f r
    | _ => a :: norm f r
/-- offsets: masked text position of each source offset is by column-preserving masking; sites of the masked text -/
def mask2 (bl : List (Nat × Nat)) (src : List UInt8) : List UInt8 × List Nat :=
  let rec go : Nat → List UInt8 → List UInt8 → List Nat → List UInt8 × List Nat
    | _, [], a, o => (a.reverse, o.reverse)
    | i, b :: r, a, o =>
      if bl.any (fun (s, e) => s ≤ i && i < e) then
        (if b = 10 then go (i + 1) r (10 :: a) (i :: o) else if LaySpec.cw b.toNat = 0 then go (i + 1) r a o else go (i + 1) r (32 :: a) (i :: o))
      else if b = 123 then go (i + 1) r (40 :: a) (i :: o)
      else if b = 125 then go (i + 1) r (41 :: a) (i :: o)
      else if b = 46 then go (i + 1) r (95 :: a) (i :: o)
      else if b = 226 ∧ r.take 2 = [159, 168] then go (i + 1) r (40 :: a) (i :: o)
      else if b = 226 ∧ r.take 2 = [159, 169] then go (i + 1) r (41 :: a) (i :: o)
      else if (b = 159 ∧ (r.head? = some 168 ∨ r.head? = some 169)) ∨ ((b = 168 ∨ b = 169)) then go (i + 1) r a o
      else go (i + 1) r (b :: a) (i :: o)
  go 0 src [] []
def withSites (sites : List Nat) (pts : List StructSpec.PT) : List StructSpec.PT :=
  pts.flatMap fun p => if sites.contains p.off then [{ p with t := .k 13 }, p] else [p]
def cnt (pts : List StructSpec.PT) (k : Nat) : Nat := (pts.filter fun p => p.t == .k k).length
def lower (src : List UInt8) : Except String (List Tok) := do
  let some pts := StructSpec.lexS (src.length + 1) src none 0 0 [] | throw "lex"
  let some bl := StructSpec.blocks pts | throw "blocks"
  let (mk, off) := mask2 bl src
  if !LaySpec.layOk mk then throw "layout"
  if !StructSpec.braceOk pts [] then throw "brace"
  let pts := if cnt pts 13 = cnt pts 2 then pts else withSites ((LaySpec.sites mk).map fun i => off.getD i 0) pts
  let pts := norm (2 * pts.length + 2) (merge (pts.length + 2) pts)
  if pts.any (fun p => p.t == .k 100) then throw "dot"
  let some ws := DsSpec.ds (pts.flatMap fun p => toW p.t) | throw "desugar"
  let some toks := detok (ws.length + 1) ws | throw "detok"
  let some o := top (8 * toks.length + 8) (toks.length + 1) [] [] toks | throw "types"
  pure ([.k 1, BB, .k 8, .k 36, .k 9, .k 43, .k 1, NN, .k 8, .k 37, .k 38, .k 9, .k 30, .k 31, .k 1, UU, .k 6, .id [97], .k 8, .k 3, .k 7, .k 8, .k 3, .k 9, .id [97]] ++ o)
def fin2 (toks : List Tok) : Except String Nat := do
  let some (ds, as) := ParSpec.pDefs (8 * toks.length + 8) (toks.length + 1) [] toks | throw "parse"
  unless (match ds.getLast? with | some d => ParSpec.isMain d | none => false) do throw "main"
  if !NumSpec.numOkP as then throw ("num " ++ " ".intercalate ((ds.zip as).filterMap fun (d, a) => if NumSpec.numOkD (as.map (·.kind)) (as.map (·.nres)) a then none else some (ExprSpec.nameS d.name)))
  let some o := ExprSpec.emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (ExprSpec.sideLets toks, ExprSpec.sideNils toks) | throw "emit"
  if (o.map (·.1)).any ExprSpec.reserved || (o.map (·.1)).eraseDups.length != o.length then throw "names"
  pure o.length
/-- printable text of the lowered program: `$` and `.` in names spelled so that Lean and B2 read them -/
def spell (n : Nm) : List UInt8 :=
  if n.any (fun b => b = 36 || b = 46 || b = 35) then "z_".toUTF8.toList ++ n.flatMap fun b => if b = 36 then [100, 95] else if b = 46 then [95, 95] else if b = 35 then [104, 95] else [b.toUInt8] else n.map (·.toUInt8)
def render (ts : List Tok) : List UInt8 := ts.flatMap fun t => match t with
  | .k 1 => "\ndef".toUTF8.toList
  | .k t => 32 :: StructSpec.tokText (.k t)
  | .num n => 32 :: (toString n).toUTF8.toList
  | .id n => 32 :: spell n
end Flat
def main (a : List String) : IO Unit := do
  for d in (← System.FilePath.readDir a[0]!) do
    if d.path.extension == some "src" then
      let src := (← IO.FS.readBinFile d.path).toList
      let n := d.path.fileStem.get!
      match Flat.lower src with
      | .error e => IO.println s!"{n} REJECT {e}"
      | .ok t =>
        IO.FS.writeBinFile (d.path.withExtension "low") ⟨(Flat.render t).toArray⟩
        match Flat.fin2 t with
        | .ok _ => IO.println s!"{n} ACCEPT"
        | .error e => IO.println s!"{n} REJECT2 {e}"
