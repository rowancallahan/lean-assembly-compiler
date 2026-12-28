/- borrow_rules.lean FILE.. : does some choice of slot kinds pass the ownership rules?  O: OwnSpec as it is, N: with the two changes of Testing/notes/OWN_BORROW.md, X: N without the check on writes (control).
Prototype of the RULES only.  Texts: borrow_programs.py DIR writes them. -/
import Nano.Main.SemDefs
import Nano.Parser.ParSpec
namespace O
open ParSpec
/-- context of one def: parameter / result kinds of the earlier defs, this def's slot kinds, its parameter width -/
structure Cx where
  ps : List (List Nat)
  rs : List (List Nat)
  K : List Nat
  npw : Nat
  /-- G5: in a loop's step arm, the result kinds of a self-call (`call ps.length …`) = the zero arm's; parameter kinds
  = this def's first `npw` slot kinds -/
  selfR : Option (List Nat) := none

/-- destination kinds: 0 word, 1 owned transfer, 2 borrow, 3 read-only only; anything else (4) = no such argument -/
def dest (ds : Option (List Nat)) (o : Nat) : Nat :=
  match ds with | none => 1 | some l => l.getD o 4

/-- prim argument destinations (Gen's numbering: ISIZE 1, RD 2, LEN 3, PUT 4, BNEW 5, BSIZE 6, BGET 7, BSET 8, BPUSH 9) -/
def dsP : Nat → List Nat
  | 2 => [0] | 4 => [1, 0] | 6 => [2] | 7 => [2, 0] | 8 => [1, 0, 0] | 9 => [1, 0] | _ => []

/-- prim result kind -/
def rk (p : Nat) : Nat := if p = 4 ∨ p = 5 ∨ p = 8 ∨ p = 9 then 1 else 0

/-- CONTINUE destinations: the state kinds (slots 1 .. npw-1), a read-only state takes read-only slots only -/
def stD (K : List Nat) (npw : Nat) : List Nat :=
  ((K.drop 1).take (npw - 1)).map fun k => if k = 2 then 3 else k

/-- the tagged entries of `LOCAL s w` -/
def locE (K : List Nat) (s w : Nat) : List Nat :=
  (List.range w).map fun j => K.getD (s + j) 0 + 4 * (s + j + 1)

def dead (F : List Bool) (s : Nat) : Bool := F.getD s true

/-- one entry reaching destination `d` (checked when its argument is complete) -/
def ok1 (F : List Bool) (e d : Nat) : Bool :=
  if e < 4 then (e == 0 && d < 4) || (e == 1 && (d == 1 || d == 2))
  else if e % 4 = 0 then d < 4
  else if e % 4 = 1 then (d == 1 || d == 2) && !dead F (e / 4 - 1)
  else if e % 4 = 2 then d == 2 || d == 3
  else false

def okAll (ds : Option (List Nat)) (F : List Bool) (o : Nat) : List Nat → Bool
  | [] => true
  | e :: r => ok1 F e (dest ds o) && okAll ds F (o + 1) r

def consume1 (F : List Bool) (s : Nat) : Option (List Bool) :=
  if dead F s then none else some (F.set s true)

/-- an entry is an owned pin -/
def own (e : Nat) : Bool := 4 ≤ e && e % 4 == 1

/-- end of an argument list, pass 1: owned pins at transfer destinations are consumed -/
def finC (ds : Option (List Nat)) : List Bool → Nat → List Nat → Option (List Bool)
  | F, _, [] => some F
  | F, o, e :: r =>
    if own e && dest ds o == 1 then (consume1 F (e / 4 - 1)).bind fun F1 => finC ds F1 (o + 1) r
    else finC ds F (o + 1) r

/-- pass 2: owned pins at borrow destinations are still live -/
def finB (ds : Option (List Nat)) (F : List Bool) : Nat → List Nat → Bool
  | _, [] => true
  | o, e :: r => (!(own e && dest ds o == 2) || !dead F (e / 4 - 1)) && finB ds F (o + 1) r

/-- plain kinds of entries -/
def strip (es : List Nat) : List Nat := es.map fun e => if e < 4 then e else min (e % 4) 1

def fin (ds : Option (List Nat)) (F : List Bool) (es : List Nat) : Option (List Bool × List Nat) :=
  if (match ds with | none => true | some l => es.length == l.length) then
    (finC ds F 0 es).bind fun F2 => if finB ds F2 0 es then some (F2, strip es) else none
  else none

/-- a TRANSFER of a whole value (`let` value, branch / body result): owned LOCAL words are consumed -/
def tr : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: r =>
    if e < 4 then (if e ≤ 1 then (tr F r).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (tr F r).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (tr F1 r).map fun x => (x.1, 1 :: x.2)
    else none

/-- branch join: a CONTINUE (no entries) takes the other side -/
def join (a b : List Nat) : Option (List Nat) :=
  if a = [] then some b else if b = [] then some a
  else if a.length = b.length then some (List.zipWith max a b) else none

def orF (a b : List Bool) : List Bool := List.zipWith (· || ·) a b

def notDeadR (F : List Bool) (s : Nat) : Nat → Bool
  | 0 => true
  | w + 1 => !dead F (s + w) && notDeadR F s w

/-- the two word operands of BIN / an IF condition, as the argument list `[a, b]` (`lstA` unfolded) -/
def two (a0 b0 : List Bool × List Nat) : Option (List Bool × List Nat) :=
  if okAll (some [0, 0]) a0.1 0 a0.2 && okAll (some [0, 0]) b0.1 a0.2.length b0.2 then fin (some [0, 0]) b0.1 (a0.2 ++ b0.2)
  else none

mutual
/-- the walk of one node: flags in, flags and entries out (`none` = rejected) -/
def chk (c : Cx) : Nd → List Bool → Option (List Bool × List Nat)
  | .const _, F => some (F, [0])
  | .loc s w, F => if s + w ≤ c.K.length then some (F, locE c.K s w) else none
  | .bin _ a b, F => (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 =>
    (two a0 b0).map fun y => (y.1, [0])
  | .ite _ a b t e, F =>
    (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 => (two a0 b0).bind fun y =>
    (chk c t y.1).bind fun t0 => (tr t0.1 t0.2).bind fun t1 =>
    (chk c e y.1).bind fun e0 => (tr e0.1 e0.2).bind fun e1 =>
    (join t1.2 e1.2).map fun k => (orF t1.1 e1.1, k)
  | .letE s w v b, F =>
    (chk c v F).bind fun v0 => (tr v0.1 v0.2).bind fun v1 =>
    if c.npw ≤ s ∧ s + w ≤ c.K.length ∧ v1.2 = (c.K.drop s).take w ∧ notDeadR v1.1 s w = true then
      (chk c b v1.1).bind fun b0 => tr b0.1 b0.2
    else none
  | .pair cs, F => (lstA c cs none F []).bind fun x => fin none x.1 x.2
  | .call i as, F =>
    match c.ps[i]?, c.rs[i]? with
    | some P, some R => (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
    | _, _ =>
      match i == c.ps.length, c.selfR with
      | true, some R =>
        let P := c.K.take c.npw
        (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
      | _, _ => none
  | .prim p as, F => (lstA c as (some (dsP p)) F []).bind fun x => (fin (some (dsP p)) x.1 x.2).map fun y => (y.1, [rk p])
  | .loop _ _, _ => none
  | .cont e, F =>
    match e with
    | .pair cs => (lstA c cs (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, [])
    | e' => (chk c e' F).bind fun x =>
      if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none
/-- an argument list: children left to right, each checked against its destinations when complete -/
def lstA (c : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
end

/-- one def with slot kinds `K`: its result kinds -/
def defOk (ps rs : List (List Nat)) (K : List Nat) (d : DefA) : Option (List Nat) :=
  if K.length = d.nslots ∧ d.npw ≤ d.nslots then
    let c : Cx := { ps, rs, K, npw := d.npw }
    let F0 := List.replicate d.nslots false
    let r := match d.body with
      | .loop z s =>
        (chk c z F0).bind fun z0 => (tr z0.1 z0.2).bind fun z1 =>
        (chk { c with selfR := some z1.2 } s F0).bind fun s0 => (tr s0.1 s0.2).bind fun s1 =>
          -- G5: the def's result kinds are the zero arm's (what a self-call was given)
          if s1.2 = [] ∨ s1.2 = z1.2 then some z1.2 else none
      | b => (chk c b F0).bind fun x => (tr x.1 x.2).map fun (y : List Bool × List Nat) => y.2
    r.bind fun k => if k.length = d.nres then some k else none
  else none

/-- the program, defs in order, with per-def slot kinds `Ks` -/
def progOk : List (List Nat) → List (List Nat) → List (List Nat) → List DefA → Bool
  | _, _, [], [] => true
  | ps, rs, K :: Ks, d :: ds =>
    match defOk ps rs K d with
    | some R => progOk (ps ++ [K.take d.npw]) (rs ++ [R]) Ks ds
    | none => false
  | _, _, _, _ => false

/-- some slot kinds make every def pass the walk.  No user: theorems use `NanoMain.LinearK` (this plus kinds ≤ 2) -/
def Linear (p : List DefA) : Prop := ∃ Ks, progOk [] [] Ks p = true


end O
namespace N
open ParSpec
/-- context of one def: parameter / result kinds of the earlier defs, this def's slot kinds, its parameter width -/
structure Cx where
  ps : List (List Nat)
  rs : List (List Nat)
  K : List Nat
  npw : Nat
  /-- G5: in a loop's step arm, the result kinds of a self-call (`call ps.length …`) = the zero arm's; parameter kinds
  = this def's first `npw` slot kinds -/
  selfR : Option (List Nat) := none

/-- destination kinds: 0 word, 1 owned transfer, 2 borrow, 3 read-only only; anything else (4) = no such argument -/
def dest (ds : Option (List Nat)) (o : Nat) : Nat :=
  match ds with | none => 1 | some l => l.getD o 4

/-- prim argument destinations (Gen's numbering: ISIZE 1, RD 2, LEN 3, PUT 4, BNEW 5, BSIZE 6, BGET 7, BSET 8, BPUSH 9) -/
def dsP : Nat → List Nat
  | 2 => [0] | 4 => [1, 0] | 6 => [2] | 7 => [2, 0] | 8 => [1, 0, 0] | 9 => [1, 0] | _ => []

/-- prim result kind -/
def rk (p : Nat) : Nat := if p = 4 ∨ p = 5 ∨ p = 8 ∨ p = 9 then 1 else 0

/-- CONTINUE destinations: the state kinds (slots 1 .. npw-1), a read-only state takes read-only slots only -/
def stD (K : List Nat) (npw : Nat) : List Nat :=
  ((K.drop 1).take (npw - 1)).map fun k => if k = 2 then 3 else k

/-- the tagged entries of `LOCAL s w` -/
def locE (K : List Nat) (s w : Nat) : List Nat :=
  (List.range w).map fun j => K.getD (s + j) 0 + 4 * (s + j + 1)

def dead (F : List Bool) (s : Nat) : Bool := F.getD s true

/-- one entry reaching destination `d` (checked when its argument is complete) -/
def ok1 (F : List Bool) (e d : Nat) : Bool :=
  if e < 4 then (e == 0 && d < 4) || (e == 1 && (d == 1 || d == 2))
  else if e % 4 = 0 then d < 4
  else if e % 4 = 1 then (d == 1 || d == 2) && !dead F (e / 4 - 1)
  else if e % 4 = 2 then d == 2 || d == 3
  else false

def okAll (ds : Option (List Nat)) (F : List Bool) (o : Nat) : List Nat → Bool
  | [] => true
  | e :: r => ok1 F e (dest ds o) && okAll ds F (o + 1) r

def consume1 (F : List Bool) (s : Nat) : Option (List Bool) :=
  if dead F s then none else some (F.set s true)

/-- an entry is an owned pin -/
def own (e : Nat) : Bool := 4 ≤ e && e % 4 == 1

/-- end of an argument list, pass 1: owned pins at transfer destinations are consumed -/
def finC (ds : Option (List Nat)) : List Bool → Nat → List Nat → Option (List Bool)
  | F, _, [] => some F
  | F, o, e :: r =>
    if own e && dest ds o == 1 then (consume1 F (e / 4 - 1)).bind fun F1 => finC ds F1 (o + 1) r
    else finC ds F (o + 1) r

/-- pass 2: owned pins at borrow destinations are still live -/
def finB (ds : Option (List Nat)) (F : List Bool) : Nat → List Nat → Bool
  | _, [] => true
  | o, e :: r => (!(own e && dest ds o == 2) || !dead F (e / 4 - 1)) && finB ds F (o + 1) r

/-- plain kinds of entries -/
def strip (es : List Nat) : List Nat := es.map fun e => if e < 4 then e else min (e % 4) 1

def fin (ds : Option (List Nat)) (F : List Bool) (es : List Nat) : Option (List Bool × List Nat) :=
  if (match ds with | none => true | some l => es.length == l.length) then
    (finC ds F 0 es).bind fun F2 => if finB ds F2 0 es then some (F2, strip es) else none
  else none

/-- a TRANSFER of a whole value (`let` value, branch / body result): owned LOCAL words are consumed -/
def tr : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: r =>
    if e < 4 then (if e ≤ 1 then (tr F r).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (tr F r).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (tr F1 r).map fun x => (x.1, 1 :: x.2)
    else none

/-- a transfer into the slots of a `let`: like `tr`, but a read-only LOCAL word stays read-only -/
def trR : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: r =>
    if e < 4 then (if e ≤ 1 then (trR F r).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (trR F r).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (trR F1 r).map fun x => (x.1, 1 :: x.2)
    else (trR F r).map fun x => (x.1, 2 :: x.2)

/-- branch join: a CONTINUE (no entries) takes the other side -/
def join (a b : List Nat) : Option (List Nat) :=
  if a = [] then some b else if b = [] then some a
  else if a.length = b.length then some (List.zipWith max a b) else none

def orF (a b : List Bool) : List Bool := List.zipWith (· || ·) a b

def notDeadR (F : List Bool) (s : Nat) : Nat → Bool
  | 0 => true
  | w + 1 => !dead F (s + w) && notDeadR F s w

/-- the two word operands of BIN / an IF condition, as the argument list `[a, b]` (`lstA` unfolded) -/
def two (a0 b0 : List Bool × List Nat) : Option (List Bool × List Nat) :=
  if okAll (some [0, 0]) a0.1 0 a0.2 && okAll (some [0, 0]) b0.1 a0.2.length b0.2 then fin (some [0, 0]) b0.1 (a0.2 ++ b0.2)
  else none

mutual
/-- the walk of one node: flags in, flags and entries out (`none` = rejected) -/
def chk (c : Cx) : Nd → List Bool → Option (List Bool × List Nat)
  | .const _, F => some (F, [0])
  | .loc s w, F => if s + w ≤ c.K.length then some (F, locE c.K s w) else none
  | .bin _ a b, F => (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 =>
    (two a0 b0).map fun y => (y.1, [0])
  | .ite _ a b t e, F =>
    (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 => (two a0 b0).bind fun y =>
    (chk c t y.1).bind fun t0 => (tr t0.1 t0.2).bind fun t1 =>
    (chk c e y.1).bind fun e0 => (tr e0.1 e0.2).bind fun e1 =>
    (join t1.2 e1.2).map fun k => (orF t1.1 e1.1, k)
  | .letE s w v b, F =>
    (chk c v F).bind fun v0 => (trR v0.1 v0.2).bind fun v1 =>
    if c.npw ≤ s ∧ s + w ≤ c.K.length ∧ v1.2 = (c.K.drop s).take w ∧ notDeadR v1.1 s w = true then
      (chk c b v1.1).bind fun b0 => tr b0.1 b0.2
    else none
  | .pair cs, F => (lstA c cs none F []).bind fun x => fin none x.1 x.2
  | .call i as, F =>
    match c.ps[i]?, c.rs[i]? with
    | some P, some R => (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
    | _, _ =>
      match i == c.ps.length, c.selfR with
      | true, some R =>
        let P := c.K.take c.npw
        (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
      | _, _ => none
  | .prim p as, F => (lstA c as (some (dsP p)) F []).bind fun x => (fin (some (dsP p)) x.1 x.2).map fun y => (y.1, [rk p])
  | .loop _ _, _ => none
  | .cont e, F =>
    match e with
    | .pair cs => (lstA c cs (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, [])
    | e' => (chk c e' F).bind fun x =>
      if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none
/-- an argument list: children left to right, each checked against its destinations when complete -/
def lstA (c : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    match n with
    | .pair cs => (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2
    | n => (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
end

/-- one def with slot kinds `K`: its result kinds -/
def defOk (ps rs : List (List Nat)) (K : List Nat) (d : DefA) : Option (List Nat) :=
  if K.length = d.nslots ∧ d.npw ≤ d.nslots then
    let c : Cx := { ps, rs, K, npw := d.npw }
    let F0 := List.replicate d.nslots false
    let r := match d.body with
      | .loop z s =>
        (chk c z F0).bind fun z0 => (tr z0.1 z0.2).bind fun z1 =>
        (chk { c with selfR := some z1.2 } s F0).bind fun s0 => (tr s0.1 s0.2).bind fun s1 =>
          -- G5: the def's result kinds are the zero arm's (what a self-call was given)
          if s1.2 = [] ∨ s1.2 = z1.2 then some z1.2 else none
      | b => (chk c b F0).bind fun x => (tr x.1 x.2).map fun (y : List Bool × List Nat) => y.2
    r.bind fun k => if k.length = d.nres then some k else none
  else none

/-- the program, defs in order, with per-def slot kinds `Ks` -/
def progOk : List (List Nat) → List (List Nat) → List (List Nat) → List DefA → Bool
  | _, _, [], [] => true
  | ps, rs, K :: Ks, d :: ds =>
    match defOk ps rs K d with
    | some R => progOk (ps ++ [K.take d.npw]) (rs ++ [R]) Ks ds
    | none => false
  | _, _, _, _ => false

/-- some slot kinds make every def pass the walk.  No user: theorems use `NanoMain.LinearK` (this plus kinds ≤ 2) -/
def Linear (p : List DefA) : Prop := ∃ Ks, progOk [] [] Ks p = true


end N
namespace X
open ParSpec
/-- context of one def: parameter / result kinds of the earlier defs, this def's slot kinds, its parameter width -/
structure Cx where
  ps : List (List Nat)
  rs : List (List Nat)
  K : List Nat
  npw : Nat
  /-- G5: in a loop's step arm, the result kinds of a self-call (`call ps.length …`) = the zero arm's; parameter kinds
  = this def's first `npw` slot kinds -/
  selfR : Option (List Nat) := none

/-- destination kinds: 0 word, 1 owned transfer, 2 borrow, 3 read-only only; anything else (4) = no such argument -/
def dest (ds : Option (List Nat)) (o : Nat) : Nat :=
  match ds with | none => 1 | some l => l.getD o 4

/-- prim argument destinations (Gen's numbering: ISIZE 1, RD 2, LEN 3, PUT 4, BNEW 5, BSIZE 6, BGET 7, BSET 8, BPUSH 9) -/
def dsP : Nat → List Nat
  | 2 => [0] | 4 => [1, 0] | 6 => [2] | 7 => [2, 0] | 8 => [1, 0, 0] | 9 => [1, 0] | _ => []

/-- prim result kind -/
def rk (p : Nat) : Nat := if p = 4 ∨ p = 5 ∨ p = 8 ∨ p = 9 then 1 else 0

/-- CONTINUE destinations: the state kinds (slots 1 .. npw-1), a read-only state takes read-only slots only -/
def stD (K : List Nat) (npw : Nat) : List Nat :=
  ((K.drop 1).take (npw - 1)).map fun k => if k = 2 then 3 else k

/-- the tagged entries of `LOCAL s w` -/
def locE (K : List Nat) (s w : Nat) : List Nat :=
  (List.range w).map fun j => K.getD (s + j) 0 + 4 * (s + j + 1)

def dead (F : List Bool) (s : Nat) : Bool := F.getD s true

/-- one entry reaching destination `d` (checked when its argument is complete) -/
def ok1 (F : List Bool) (e d : Nat) : Bool :=
  if e < 4 then (e == 0 && d < 4) || (e == 1 && (d == 1 || d == 2))
  else if e % 4 = 0 then d < 4
  else if e % 4 = 1 then (d == 1 || d == 2) 
  else if e % 4 = 2 then d == 1 || d == 2 || d == 3
  else false

def okAll (ds : Option (List Nat)) (F : List Bool) (o : Nat) : List Nat → Bool
  | [] => true
  | e :: r => ok1 F e (dest ds o) && okAll ds F (o + 1) r

def consume1 (F : List Bool) (s : Nat) : Option (List Bool) :=
  some F

/-- an entry is an owned pin -/
def own (e : Nat) : Bool := 4 ≤ e && e % 4 == 1

/-- end of an argument list, pass 1: owned pins at transfer destinations are consumed -/
def finC (ds : Option (List Nat)) : List Bool → Nat → List Nat → Option (List Bool)
  | F, _, [] => some F
  | F, o, e :: r =>
    if own e && dest ds o == 1 then (consume1 F (e / 4 - 1)).bind fun F1 => finC ds F1 (o + 1) r
    else finC ds F (o + 1) r

/-- pass 2: owned pins at borrow destinations are still live -/
def finB (ds : Option (List Nat)) (F : List Bool) : Nat → List Nat → Bool
  | _, [] => true
  | o, e :: r => (!(own e && dest ds o == 2) || !dead F (e / 4 - 1)) && finB ds F (o + 1) r

/-- plain kinds of entries -/
def strip (es : List Nat) : List Nat := es.map fun e => if e < 4 then e else min (e % 4) 1

def fin (ds : Option (List Nat)) (F : List Bool) (es : List Nat) : Option (List Bool × List Nat) :=
  if (match ds with | none => true | some l => es.length == l.length) then
    (finC ds F 0 es).bind fun F2 => if finB ds F2 0 es then some (F2, strip es) else none
  else none

/-- a TRANSFER of a whole value (`let` value, branch / body result): owned LOCAL words are consumed -/
def tr : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: r =>
    if e < 4 then (if e ≤ 1 then (tr F r).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (tr F r).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (tr F1 r).map fun x => (x.1, 1 :: x.2)
    else none

/-- a transfer into the slots of a `let`: like `tr`, but a read-only LOCAL word stays read-only -/
def trR : List Bool → List Nat → Option (List Bool × List Nat)
  | F, [] => some (F, [])
  | F, e :: r =>
    if e < 4 then (if e ≤ 1 then (trR F r).map fun x => (x.1, e :: x.2) else none)
    else if e % 4 = 0 then (trR F r).map fun x => (x.1, 0 :: x.2)
    else if e % 4 = 1 then (consume1 F (e / 4 - 1)).bind fun F1 => (trR F1 r).map fun x => (x.1, 1 :: x.2)
    else (trR F r).map fun x => (x.1, 2 :: x.2)

/-- branch join: a CONTINUE (no entries) takes the other side -/
def join (a b : List Nat) : Option (List Nat) :=
  if a = [] then some b else if b = [] then some a
  else if a.length = b.length then some (List.zipWith max a b) else none

def orF (a b : List Bool) : List Bool := List.zipWith (· || ·) a b

def notDeadR (F : List Bool) (s : Nat) : Nat → Bool
  | 0 => true
  | w + 1 => !dead F (s + w) && notDeadR F s w

/-- the two word operands of BIN / an IF condition, as the argument list `[a, b]` (`lstA` unfolded) -/
def two (a0 b0 : List Bool × List Nat) : Option (List Bool × List Nat) :=
  if okAll (some [0, 0]) a0.1 0 a0.2 && okAll (some [0, 0]) b0.1 a0.2.length b0.2 then fin (some [0, 0]) b0.1 (a0.2 ++ b0.2)
  else none

mutual
/-- the walk of one node: flags in, flags and entries out (`none` = rejected) -/
def chk (c : Cx) : Nd → List Bool → Option (List Bool × List Nat)
  | .const _, F => some (F, [0])
  | .loc s w, F => if s + w ≤ c.K.length then some (F, locE c.K s w) else none
  | .bin _ a b, F => (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 =>
    (two a0 b0).map fun y => (y.1, [0])
  | .ite _ a b t e, F =>
    (chk c a F).bind fun a0 => (chk c b a0.1).bind fun b0 => (two a0 b0).bind fun y =>
    (chk c t y.1).bind fun t0 => (tr t0.1 t0.2).bind fun t1 =>
    (chk c e y.1).bind fun e0 => (tr e0.1 e0.2).bind fun e1 =>
    (join t1.2 e1.2).map fun k => (orF t1.1 e1.1, k)
  | .letE s w v b, F =>
    (chk c v F).bind fun v0 => (trR v0.1 v0.2).bind fun v1 =>
    if c.npw ≤ s ∧ s + w ≤ c.K.length ∧ v1.2 = (c.K.drop s).take w ∧ notDeadR v1.1 s w = true then
      (chk c b v1.1).bind fun b0 => tr b0.1 b0.2
    else none
  | .pair cs, F => (lstA c cs none F []).bind fun x => fin none x.1 x.2
  | .call i as, F =>
    match c.ps[i]?, c.rs[i]? with
    | some P, some R => (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
    | _, _ =>
      match i == c.ps.length, c.selfR with
      | true, some R =>
        let P := c.K.take c.npw
        (lstA c as (some P) F []).bind fun x => (fin (some P) x.1 x.2).map fun y => (y.1, R)
      | _, _ => none
  | .prim p as, F => (lstA c as (some (dsP p)) F []).bind fun x => (fin (some (dsP p)) x.1 x.2).map fun y => (y.1, [rk p])
  | .loop _ _, _ => none
  | .cont e, F =>
    match e with
    | .pair cs => (lstA c cs (some (stD c.K c.npw)) F []).bind fun x => (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, [])
    | e' => (chk c e' F).bind fun x =>
      if okAll (some (stD c.K c.npw)) x.1 0 x.2 then (fin (some (stD c.K c.npw)) x.1 x.2).map fun y => (y.1, []) else none
/-- an argument list: children left to right, each checked against its destinations when complete -/
def lstA (c : Cx) : List Nd → Option (List Nat) → List Bool → List Nat → Option (List Bool × List Nat)
  | [], _, F, es => some (F, es)
  | n :: r, ds, F, es =>
    match n with
    | .pair cs => (lstA c cs ds F es).bind fun x => lstA c r ds x.1 x.2
    | n => (chk c n F).bind fun x => if okAll ds x.1 es.length x.2 then lstA c r ds x.1 (es ++ x.2) else none
end

/-- one def with slot kinds `K`: its result kinds -/
def defOk (ps rs : List (List Nat)) (K : List Nat) (d : DefA) : Option (List Nat) :=
  if K.length = d.nslots ∧ d.npw ≤ d.nslots then
    let c : Cx := { ps, rs, K, npw := d.npw }
    let F0 := List.replicate d.nslots false
    let r := match d.body with
      | .loop z s =>
        (chk c z F0).bind fun z0 => (tr z0.1 z0.2).bind fun z1 =>
        (chk { c with selfR := some z1.2 } s F0).bind fun s0 => (tr s0.1 s0.2).bind fun s1 =>
          -- G5: the def's result kinds are the zero arm's (what a self-call was given)
          if s1.2 = [] ∨ s1.2 = z1.2 then some z1.2 else none
      | b => (chk c b F0).bind fun x => (tr x.1 x.2).map fun (y : List Bool × List Nat) => y.2
    r.bind fun k => if k.length = d.nres then some k else none
  else none

/-- the program, defs in order, with per-def slot kinds `Ks` -/
def progOk : List (List Nat) → List (List Nat) → List (List Nat) → List DefA → Bool
  | _, _, [], [] => true
  | ps, rs, K :: Ks, d :: ds =>
    match defOk ps rs K d with
    | some R => progOk (ps ++ [K.take d.npw]) (rs ++ [R]) Ks ds
    | none => false
  | _, _, _, _ => false

/-- some slot kinds make every def pass the walk.  No user: theorems use `NanoMain.LinearK` (this plus kinds ≤ 2) -/
def Linear (p : List DefA) : Prop := ∃ Ks, progOk [] [] Ks p = true


end X
open ParSpec
def allK : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (allK n).flatMap fun l => [0 :: l, 1 :: l, 2 :: l]
/-- declared parameter types of the text's defs, in order: true = Buf -/
def typs (s : String) : List (List Bool) := (s.splitOn "\ndef ").map fun d =>
  let h := ((d.splitOn " :=").headD "").splitOn "\n" |>.headD ""
  if (h.splitOn " : Nat → ").length > 1 then ((h.splitOn " → ").dropLast).map (·  == "Buf") else (((h.splitOn "(").drop 1).map fun q => (q.splitOn ": Buf)").length > 1)
partial def searchO (T : List (List Bool)) (ps rs : List (List Nat)) (Ks : List (List Nat)) : List DefA → Option (List (List Nat))
  | [] => some Ks.reverse
  | d :: ds => ((allK d.nslots).filter fun K => ((T.getD ps.length []).zip K).all fun (b, k) => !b || k != 0).findSome? fun K =>
      match O.defOk ps rs K d with
      | some R => searchO T (ps ++ [K.take d.npw]) (rs ++ [R]) (K :: Ks) ds
      | none => none
partial def searchN (T : List (List Bool)) (ps rs : List (List Nat)) (Ks : List (List Nat)) : List DefA → Option (List (List Nat))
  | [] => some Ks.reverse
  | d :: ds => ((allK d.nslots).filter fun K => ((T.getD ps.length []).zip K).all fun (b, k) => !b || k != 0).findSome? fun K =>
      match N.defOk ps rs K d with
      | some R => searchN T (ps ++ [K.take d.npw]) (rs ++ [R]) (K :: Ks) ds
      | none => none
partial def searchX (T : List (List Bool)) (ps rs : List (List Nat)) (Ks : List (List Nat)) : List DefA → Option (List (List Nat))
  | [] => some Ks.reverse
  | d :: ds => ((allK d.nslots).filter fun K => ((T.getD ps.length []).zip K).all fun (b, k) => !b || k != 0).findSome? fun K =>
      match X.defOk ps rs K d with
      | some R => searchX T (ps ++ [K.take d.npw]) (rs ++ [R]) (K :: Ks) ds
      | none => none
def main (a : List String) : IO UInt32 := do
  for p in a do
    let b ← IO.FS.readBinFile p; let ts := C.t10 (C.s10 b.toList); let n := (p.splitOn "/").getLast!
    match refParse ts with
    | none => IO.println s!"{n}: parser refuses"
    | some q =>
      let T := typs ("\n" ++ String.fromUTF8! b) |>.drop 1; let w (o : Option (List (List Nat))) := if o.isSome then "yes" else "no"
      IO.println s!"{n}: old {w (searchO T [] [] [] q)} new {w (searchN T [] [] [] q)} control {w (searchX T [] [] [] q)}  {(searchN T [] [] [] q).getD []}"
  return 0
