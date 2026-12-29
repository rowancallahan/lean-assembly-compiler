/- rules.lean: which choice of slot kinds passes the ownership rules, with each proposed change switched on or off. Prototype of the RULES only.
Copy of Nano/Ownership/OwnSpec.lean; every difference is behind a switch of `Sw`.  Changes 1 and 2 (`ren`, `arg`) are in OwnSpec: with these two on and the
others off `defOk` must agree with `OwnSpec.defOk` (asserted by files and fuzz).  `bad` = 1, 2, 3: planted mistakes, which fuzz must find. -/
import Nano.Main.SemDefs
import Nano.Main.SemCore
open ParSpec
instance : Inhabited DefA := ⟨⟨0, 0, 0, 0, 0, .const 0⟩⟩
structure Sw where
  ren : Bool := false   -- 1: a let that renames a read-only name
  arg : Bool := false   -- 2: a pair as an argument is checked word by word
  val : Bool := false   -- 3: a pair as the value of a let, the same
  ifs : Bool := false   -- 4: an if / a let block may give a read-only name (inside the def)
  idc : Bool := false   -- 5: a call of an identity def (the front end's type mark) is its argument
  frz : Bool := false   -- 6: an owned name lent to a read-only let: frozen until the let's body ends
  bad : Nat := 0         -- 1: the new name of a read-only name is owned; 2: a read-only name may be a def's result; 3: a lent name is not looked at again after the other arguments;
                         -- 4: a read-only let slot takes an owned list too, which stays with its owner; 5 (with idc): any call with one argument counts as an identity
  spec : Bool := false  -- compare with the real rules on every choice of kinds tried
  off : Bool := false   -- control: writes and moves of read-only names are not refused
namespace R
open OwnSpec (dest dsP rk stD locE dead consume1 own orF notDeadR)
structure Cx where
  sw : Sw
  ids : List Bool
  ps : List (List Nat)
  rs : List (List Nat)
  K : List Nat
  npw : Nat
  selfR : Option (List Nat) := none
def ok1 (w : Sw) (F : List Bool) (e d : Nat) : Bool :=
  if e < 4 then (e == 0 && d < 4) || (e == 1 && (d == 1 || d == 2)) || (e == 2 && (d == 2 || d == 3 || (w.off && d < 4)))
  else if e % 4 = 0 then d < 4
  else if e % 4 = 1 then (d == 1 || d == 2) && !dead F (e / 4 - 1)
  else if e % 4 = 2 then d == 2 || d == 3 || (w.off && d < 4)
  else false
def okAll (w : Sw) (ds : Option (List Nat)) (F : List Bool) (o : Nat) : List Nat → Bool
  | [] => true
  | e :: r => ok1 w F e (dest ds o) && okAll w ds F (o + 1) r
def strip (w : Sw) (ds : Option (List Nat)) (o : Nat) : List Nat → List Nat
  | [] => []
  | e :: r => (if e < 4 then e else if e % 4 = 2 then (if w.val && dest ds o == 3 then 2 else 1) else min (e % 4) 1) :: strip w ds (o + 1) r
def fin (w : Sw) (ds : Option (List Nat)) (F : List Bool) (es : List Nat) : Option (List Bool × List Nat) :=
  if (match ds with | none => true | some l => es.length == l.length) then
    (OwnSpec.finC ds F 0 es).bind fun F2 => if w.bad == 3 || OwnSpec.finB ds F2 0 es then some (F2, strip w ds 0 es) else none
  else none
/-- `ro`: read-only names may be the value -/
def tr (w : Sw) (ro : Bool) : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: r =>
    if e < 4 then (if e ≤ 1 || (ro && e == 2) then (tr w ro F r).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (tr w ro F r).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (tr w ro F1 r).map fun x => (x.1, 1 :: x.2)
    else if ro then (tr w ro F r).map fun x => (x.1, 2 :: x.2)
    else if w.off || w.bad == 2 then (tr w ro F r).map fun x => (x.1, 1 :: x.2) else none
/-- an owned and a read-only branch do not fit -/
def join (a b : List Nat) : Option (List Nat) :=
  if (a.zip b).any (fun (x, y) => (x == 2) != (y == 2)) then none else OwnSpec.join a b
def two (w : Sw) (a0 b0 : List Bool × List Nat) : Option (List Bool × List Nat) :=
  if okAll w (some [0, 0]) a0.1 0 a0.2 && okAll w (some [0, 0]) b0.1 a0.2.length b0.2 then fin w (some [0, 0]) b0.1 (a0.2 ++ b0.2) else none
/-- the owned slots that a let of kinds `ks` (read-only) borrows, if its value is a name or a pair of names and words -/
def lent (K ks : List Nat) (es : List Nat) : List Nat := (es.zip ks).filterMap fun (e, k) => if own e && k == 2 then some (e / 4 - 1) else none
mutual
partial def flat (c : Cx) : Nd → List Nd
  | .call i as => if c.sw.idc && (c.ids.getD i false || c.sw.bad == 5 && as.length == 1) then as.flatMap (flat c) else [.call i as]
  | .pair cs => cs.flatMap (flat c)
  | n => [n]
partial def chk (c : Cx) : Nd → List Bool → Option (List Bool × List Nat)
  | .const _, F => some (F, [0])
  | .loc s w, F => if s + w ≤ c.K.length then some (F, locE c.K s w) else none
  | .bin _ a b, F => (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 => (two c.sw a0 b0).map fun y => (y.1, [0])
  | .ite _ a b t e, F =>
    (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 => (two c.sw a0 b0).bind fun y =>
    (chk c t y.1).bind fun t0 => (tr c.sw c.sw.ifs t0.1 t0.2).bind fun t1 =>
    (chk c e y.1).bind fun e0 => (tr c.sw c.sw.ifs e0.1 e0.2).bind fun e1 =>
    (join t1.2 e1.2).map fun k => (orF t1.1 e1.1, k)
  | .letE s w v b, F =>
    let ks := (c.K.drop s).take w
    let v := match c.sw.idc, flat c v with | true, [x] => x | true, xs => (match v with | .call _ _ => .pair xs | _ => v) | _, _ => v
    let r0 : Option (List Bool × List Nat × List Nat) :=
      match v with
      | .pair cs =>
        if c.sw.val then
          let ds := ks.map fun k => if k = 2 then 3 else k
          let ds := if c.sw.bad == 4 then ds.map fun k => if k = 3 then 2 else k else ds
          (lstA c cs (some ds) F []).bind fun x => (fin c.sw (some ds) x.1 x.2).map fun y => (y.1, if c.sw.bad == 4 then (y.2.zip ks).map fun (e, k) => if e == 1 && k == 2 then 2 else e else y.2, [])
        else (chk c v F).bind fun v0 => (tr c.sw c.sw.ren v0.1 v0.2).map fun y => (y.1, y.2, [])
      | _ => (chk c v F).bind fun v0 =>
        let ln := if c.sw.frz then (lent c.K ks v0.2).filter (fun q => !dead v0.1 q) else []
        let es := v0.2.map fun e => if own e && ln.contains (e / 4 - 1) then 4 * (e / 4) + 2 else e
        (tr c.sw c.sw.ren v0.1 es).map fun y => (y.1, y.2, ln)
    r0.bind fun (F1, es, ln) =>
    let es := if c.sw.bad == 1 then es.map (min · 1) else es
    if c.npw ≤ s ∧ s + w ≤ c.K.length ∧ es = ks ∧ notDeadR F1 s w = true then
      if ln = [] then (chk c b F1).bind fun b0 => tr c.sw c.sw.ifs b0.1 b0.2
      else
        -- frozen: during the body the lent slots count as read-only (kind 2); after it they are owned again
        let c' := { c with K := ln.foldl (fun K q => K.set q 2) c.K }
        (chk c' b F1).bind fun b0 => tr c.sw false b0.1 b0.2
    else none
  | .pair cs, F => (lstA c cs none F []).bind fun x => fin c.sw none x.1 x.2
  | .call i as, F =>
    match c.ps[i]?, c.rs[i]? with
    | some P, some R => (lstA c as (some P) F []).bind fun x => (fin c.sw (some P) x.1 x.2).map fun y => (y.1, R)
    | _, _ =>
      match i == c.ps.length, c.selfR with
      | true, some R =>
        let P := c.K.take c.npw
        (lstA c as (some P) F []).bind fun x => (fin c.sw (some P) x.1 x.2).map fun y => (y.1, R)
      | _, _ => none
  | .prim p as, F => (lstA c as (some (dsP p)) F []).bind fun x => (fin c.sw (some (dsP p)) x.1 x.2).map fun y => (y.1, [rk p])
  | .loop _ _, _ => none
  | .cont e, F =>
    let D := some (stD c.K c.npw)
    match e with
    | .pair cs => (lstA c cs D F []).bind fun x => (fin c.sw D x.1 x.2).map fun y => (y.1, [])
    | e' => (chk c e' F).bind fun x => if okAll c.sw D x.1 0 x.2 then (fin c.sw D x.1 x.2).map fun y => (y.1, []) else none
partial def lstA (c : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    match c.sw.arg, (if c.sw.idc then (match flat c n with | [x] => x | xs => .pair xs) else n) with
    | true, .pair cs => (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2
    | _, n => (chk c n F).bind fun x => if okAll c.sw ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
end
def isId (d : DefA) : Bool := match d.body with | .loc 0 w => w == d.npw && w == d.nres | _ => false
def defOk (sw : Sw) (ids : List Bool) (ps rs : List (List Nat)) (K : List Nat) (d : DefA) : Option (List Nat) :=
  if K.length = d.nslots ∧ d.npw ≤ d.nslots then
    let c : Cx := { sw, ids, ps, rs, K, npw := d.npw }
    let F0 := List.replicate d.nslots false
    let r := match d.body with
      | .loop z s =>
        (chk c z F0).bind fun z0 => (tr sw false z0.1 z0.2).bind fun z1 =>
        (chk { c with selfR := some z1.2 } s F0).bind fun s0 => (tr sw false s0.1 s0.2).bind fun s1 =>
          if s1.2 = [] ∨ s1.2 = z1.2 then some z1.2 else none
      | b => (chk c b F0).bind fun x => (tr sw false x.1 x.2).map fun (y : List Bool × List Nat) => y.2
    r.bind fun k => if k.length = d.nres then some k else none
  else none
end R
/-- word kinds are forced by the shapes: only slots that can hold a buffer get 1 or 2 -/
partial def allK (B : List Bool) : List (List Nat) := match B with
  | [] => [[]]
  | b :: r => let t := allK r; if b then t.flatMap fun l => [1 :: l, 2 :: l] else t.map (0 :: ·)
/-- does this node give buffers? (Bool per word); `rb`: result words of the defs, `E`: slots known so far -/
partial def bufs (rb : List (List Bool)) (E : Array Bool) : Nd → Array Bool × List Bool
  | .const _ => (E, [false]) | .loc s w => (E, (List.range w).map fun j => E.getD (s + j) false)
  | .bin _ a b => ((bufs rb (bufs rb E a).1 b).1, [false])
  | .ite _ a b t e => let E := (bufs rb (bufs rb E a).1 b).1; let (E, x) := bufs rb E t; let (E, y) := bufs rb E e; (E, if x.isEmpty then y else x)
  | .letE s _ v b => let (E, x) := bufs rb E v; bufs rb ((List.range x.length).foldl (fun E j => E.set! (s + j) (x.getD j false)) E) b
  | .pair cs => cs.foldl (fun (E, l) c => let (E, x) := bufs rb E c; (E, l ++ x)) (E, [])
  | .call i as => ((as.foldl (fun E c => (bufs rb E c).1) E), rb.getD i [])
  | .prim p as => ((as.foldl (fun E c => (bufs rb E c).1) E), [OwnSpec.rk p == 1])
  | .loop z s => let (E, x) := bufs rb E z; ((bufs (rb ++ [x]) E s).1, x)
  | .cont e => ((bufs rb E e).1, [])
/-- slot kinds that pass, def by def; `T`: which parameter words hold buffers -/
partial def search (sw : Sw) (T : List (List Bool)) (ids : List Bool) (ps rs : List (List Nat)) (rb : List (List Bool)) (Ks : List (List Nat)) : List DefA → Option (List (List Nat))
  | [] => some Ks.reverse
  | d :: ds =>
    let P := T.getD ps.length []
    let E0 := (P ++ List.replicate (d.nslots - d.npw) false).toArray
    let (E, r) := bufs rb E0 d.body
    (allK E.toList).findSome? fun K =>
      let q := R.defOk sw ids ps rs K d
      match if sw.spec && q != OwnSpec.defOk ps rs K d then panic! s!"the copy differs from OwnSpec.defOk: {K}" else q with
      | some k => search sw T (ids ++ [R.isId d]) (ps ++ [K.take d.npw]) (rs ++ [k]) (rb ++ [r]) (K :: Ks) ds
      | none => none
/-- buffer words of every def's parameters, from the parsed token stream's own shapes -/
def shB : Sh → List Bool | .p a b => shB a ++ shB b | .bf | .ls => [true] | _ => [false]
def psB : Ps → List Bool | .inp => [] | .fuel => [false] | .sh s => shB s
/-! ## the oracle: buffers written in place, against `NanoMain.ev`, which never writes -/
namespace H
/-- a heap of buffers; `none` = released -/
structure St where
  h : Array (Option (List UInt64)) := #[]
abbrev M := StateT St (Except String)
inductive V | w (x : UInt64) | a (i : Nat) deriving Repr, Inhabited
def buf (i : Nat) : M (List UInt64) := do match (← get).h[i]? with | some (some l) => pure l | _ => throw "read of a released buffer"
def wr (i : Nat) (l : List UInt64) : M Unit := do let _ ← buf i; modify fun s => { h := s.h.set! i (some l) }
def one : List V → M UInt64 | [.w x] => pure x | _ => throw "word expected"
inductive Out | val (l : List V) | cont (l : List V)
partial def ev (inp : List UInt8) (p : Array DefA) (self : Nat) : Nd → Array V → M Out
  | .const x, _ => pure (.val [.w x])
  | .loc s w, e => pure (.val ((List.range w).map fun j => e[s + j]!))
  | .bin o a b, e => do let x ← one (← vl a e); let y ← one (← vl b e); pure (.val [.w ((OpTab.row o).lean x y)])
  | .ite c a b t f, e => do let x ← one (← vl a e); let y ← one (← vl b e); if CmpTab.sem c x y then ev inp p self t e else ev inp p self f e
  | .letE s _ v b, e => do let x ← vl v e; ev inp p self b ((x.zipIdx).foldl (fun e (x, j) => e.set! (s + j) x) e)
  | .pair cs, e => do pure (.val (← args cs e))
  | .call i as, e => do pure (.val (← run i (← args as e)))
  | .cont a, e => do pure (.cont (← vl a e))
  | .loop _ _, _ => throw "loop"
  | .prim q as, e => do
    let top := (← get).h.size
    let xs ← args as e
    match q, xs with
    | 1, [] | 3, [] => pure (.val [.w inp.length.toUInt64])
    | 2, [.w i] => pure (.val [.w (inp.getD i.toNat 0).toUInt64])
    | 5, [] => do let s ← getThe St; set (σ := St) { h := s.h.push (some []) }; pure (.val [.a s.h.size])
    | 6, [.a i] => do let l ← buf i; free as top; pure (.val [.w l.length.toUInt64])
    | 7, [.a i, .w j] => do let l ← buf i; free as top; pure (.val [.w (l.getD j.toNat 0)])
    | 8, [.a i, .w j, .w x] => do let l ← buf i; wr i (l.set j.toNat x); pure (.val [.a i])
    | 4, [.a i, .w x] | 9, [.a i, .w x] => do let l ← buf i; if l.length ≥ 1000 then throw "cap"
                                                        wr i (l ++ [x]); pure (.val [.a i])
    | _, _ => throw "prim"
where
  vl (n : Nd) (e : Array V) : M (List V) := do match ← ev inp p self n e with | .val l => pure l | .cont _ => throw "cont"
  args (l : List Nd) (e : Array V) : M (List V) := do let mut r := []; for n in l do r := r ++ (← vl n e)
                                                      pure r
  /-- `bsize e` / `bget e i` with an operand that is no name: everything made meanwhile is released (Testing/notes/SCALAR_FREE.md) -/
  free (as : List Nd) (top : Nat) : M Unit := match as with
    | .loc _ _ :: _ => pure () | _ => modify fun s => { h := s.h.mapIdx fun j b => if top ≤ j then none else b }
  run (i : Nat) (xs : List V) : M (List V) := do
    let d := p[i]!
    let e := (xs ++ List.replicate (d.nslots - d.npw) (V.w 0)).toArray
    match d.body with
    | .loop z s =>
      let mut e := e
      let mut n := (← one [e[0]!]).toNat
      let mut out := none
      while out.isNone do
        if n = 0 then out := some (← vl z e) else
        n := n - 1; e := e.set! 0 (.w n.toUInt64)
        match ← ev inp p i s e with
        | .val l => out := some l
        | .cont st => e := (st.zipIdx).foldl (fun e (x, j) => e.set! (1 + j) x) e
      pure out.get!
    | b => vl b e
def main (p : List DefA) (inp : List UInt8) : Except String (List UInt64) :=
  (do let r ← ev.run inp p.toArray 0 (p.length - 1) ([] : List V); match r with | [.a i] => buf i | _ => throw "main" : M _).run' {}
end H
