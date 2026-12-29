/-! ## tier 2 in small: every block has a counter; a name's last use hands its reference on, any other use adds one -/
namespace C2
structure St where
  h : Array (Option (Nat × List UInt64)) := #[]
  inc : Nat := 0
  dec : Nat := 0
  chk : Nat := 0
  cpy : Nat := 0
  peak : Nat := 0
  live : Nat := 0
abbrev M := StateT St (Except String)
inductive V | w (x : UInt64) | a (i : Nat) deriving Inhabited
def buf (i : Nat) : M (Nat × List UInt64) := do match (← getThe St).h[i]? with | some (some l) => pure l | _ => throw "use of a freed block"
def put (i : Nat) (x : Option (Nat × List UInt64)) : M Unit := modify fun s => { s with h := s.h.set! i x }
def new (l : List UInt64) : M V := modifyGet fun s => (.a s.h.size, { s with h := s.h.push (some (1, l)), live := s.live + 1, peak := max s.peak (s.live + 1) })
def drop : V → M Unit
  | .w _ => pure ()
  | .a i => do let (n, l) ← buf i; modify fun s => { s with dec := s.dec + 1 }
               if n = 1 then do put i none; modify fun s => { s with live := s.live - 1 } else put i (some (n - 1, l))
def dup : V → M Unit
  | .w _ => pure ()
  | .a i => do let (n, l) ← buf i; modify fun s => { s with inc := s.inc + 1 }; put i (some (n + 1, l))
/-- change a block: in place if nobody else uses it, else in a copy -/
def change (i : Nat) (f : List UInt64 → List UInt64) : M V := do
  let (n, l) ← buf i; modify fun s => { s with chk := s.chk + 1 }
  if n = 1 then do put i (some (1, f l)); pure (.a i) else do modify fun s => { s with cpy := s.cpy + 1 }; put i (some (n - 1, l)); new (f l)
partial def used : Nd → List Nat
  | .const _ => [] | .loc s w => (List.range w).map (s + ·) | .bin _ a b => used a ++ used b | .ite _ a b t e => used a ++ used b ++ used t ++ used e
  | .letE s w v b => used v ++ (used b).filter fun k => k < s || s + w ≤ k
  | .pair cs | .call _ cs | .prim _ cs => cs.flatMap used | .loop z s => used z ++ used s | .cont e => used e
def one : List V → M UInt64 | [.w x] => pure x | _ => throw "word expected"
inductive Out | val (l : List V) | cont (l : List V)
partial def ev (inp : List UInt8) (p : Array DefA) (i : Nat) (la : List Nat) : Nd → Array V → M Out
  | .const x, _ => pure (.val [.w x])
  | .loc s w, e => do for j in List.range w do if la.contains (s + j) then dup e[s + j]!
                      pure (.val ((List.range w).map fun j => e[s + j]!))
  | .bin o a b, e => do let x ← one (← vl (used b ++ la) a e); let y ← one (← vl la b e); pure (.val [.w ((OpTab.row o).lean x y)])
  | .ite c a b t f, e => do
    let l1 := used t ++ used f ++ la
    let x ← one (← vl (used b ++ l1) a e); let y ← one (← vl l1 b e)
    let (g, o) := if CmpTab.sem c x y then (t, f) else (f, t)
    dropAll ((used o).filter fun k => !(used g ++ la).contains k) e; ev inp p i la g e
  | .letE s _ v b, e => do
    let x ← vl (used (.letE s 0 (.const 0) b) ++ la) v e
    let e := (x.zipIdx).foldl (fun e (x, j) => e.set! (s + j) x) e
    dropAll (((List.range x.length).map (s + ·)).filter fun k => !(used b).contains k) e; ev inp p i la b e
  | .pair cs, e => do pure (.val (← args la cs e))
  | .call k as, e => do pure (.val (← run k (← args la as e)))
  | .cont a, e => do pure (.cont (← vl la a e))
  | .loop _ _, _ => throw "loop"
  | .prim q as, e => do
    match q, as with
    | 6, [.loc s 1] | 7, [.loc s 1, _] =>    -- a read of a name: no counting, but its last use drops it
      let j ← match as with | [_, n] => one (← vl (s :: la) n e) | _ => pure 0
      let .a b := e[s]! | throw "read"
      let (_, l) ← buf b
      if !la.contains s then drop e[s]!
      pure (.val [.w (if q = 6 then l.length.toUInt64 else l.getD j.toNat 0)])
    | _, _ =>
    match q, ← args la as e with
    | 1, [] | 3, [] => pure (.val [.w inp.length.toUInt64])
    | 2, [.w i] => pure (.val [.w (inp.getD i.toNat 0).toUInt64])
    | 5, [] => do pure (.val [← new []])
    | 6, [.a i] => do let (_, l) ← buf i; drop (.a i); pure (.val [.w l.length.toUInt64])
    | 7, [.a i, .w j] => do let (_, l) ← buf i; drop (.a i); pure (.val [.w (l.getD j.toNat 0)])
    | 8, [.a i, .w j, .w x] => do pure (.val [← change i fun l => l.set j.toNat x])
    | 4, [.a i, .w x] | 9, [.a i, .w x] => do pure (.val [← change i fun l => l ++ [x]])
    | _, _ => throw "prim"
where
  dropAll (l : List Nat) (e : Array V) : M Unit := do for k in l.eraseDups do drop e[k]!
  vl (la : List Nat) (n : Nd) (e : Array V) : M (List V) := do match ← ev inp p i la n e with | .val l => pure l | .cont _ => throw "cont"
  args (la : List Nat) (l : List Nd) (e : Array V) : M (List V) := do match l with
    | [] => pure [] | n :: r => do let x ← vl (r.flatMap used ++ la) n e; pure (x ++ (← args la r e))
  run (k : Nat) (xs : List V) : M (List V) := do
    let d := p[k]!
    let mut e := (xs ++ List.replicate (d.nslots - d.npw) (V.w 0)).toArray
    match d.body with
    | .loop z s =>
      let ps := (List.range (d.npw - 1)).map (· + 1)
      let mut n := (← one [e[0]!]).toNat
      let mut out := none
      while out.isNone do
        let arm := if n = 0 then z else s
        dropAll (ps.filter fun j => !(used arm).contains j) e
        if n = 0 then
          match ← ev inp p k [] z e with | .val l => out := some l | _ => throw "cont"
        else
          n := n - 1; e := e.set! 0 (.w n.toUInt64)
          match ← ev inp p k [] s e with
          | .val l => out := some l
          | .cont st => e := (st.zipIdx).foldl (fun e (x, j) => e.set! (1 + j) x) e
      pure out.get!
    | b => do dropAll ((List.range d.npw).filter fun j => !(used b).contains j) e; match ← ev inp p k [] b e with | .val l => pure l | _ => throw "cont"
/-- the output, and the state at the end: exactly the result's block must be left -/
def main (p : List DefA) (inp : List UInt8) : Except String (List UInt64 × St) :=
  (do let r ← ev.run inp p.toArray (p.length - 1) ([] : List V)
      match r with
      | [.a i] => do let (n, l) ← buf i; let s ← getThe St; (if s.live != 1 || n != 1 then throw "leak" else pure (l, s))
      | _ => throw "main" : M _).run' {}
end C2
/-- count SEED N: tier 2 on random programs, most of which the ownership rules refuse -/
def main (a : List String) : IO UInt32 := do
  let mut tot := 0; let mut acc := 0; let mut accCpy := 0; let mut noCpy := 0; let mut cpy := 0; let mut chk := 0; let mut inc := 0; let mut dec := 0; let mut bad := 0
  for i in List.range a[1]!.toNat! do
    let (p, T) := (G.prog.run { g := mkStdGen (a[0]!.toNat! * 1000003 + i) }).1
    if p.any (·.nslots > 22) then continue
    let x : List UInt8 := [3, 5]
    let .ok l := NanoMain.Sem 1000 p x | continue
    tot := tot + 1
    let ok := (search { ren := true, arg := true } T [] [] [] [] [] p).isSome
    if ok then acc := acc + 1
    match C2.main p x with
    | .ok (r, s) =>
      if r.map (·.toUInt8) != l then bad := bad + 1; IO.println s!"WRONG VALUE program {i}: {l} {r}"
      if s.cpy = 0 then noCpy := noCpy + 1
      if ok && s.cpy > 0 then accCpy := accCpy + 1
      cpy := cpy + s.cpy; chk := chk + s.chk; inc := inc + s.inc; dec := dec + s.dec
    | .error e => bad := bad + 1; if bad < 5 then IO.println s!"ERROR program {i}: {e}"
  IO.println s!"seed {a[0]!}: {tot} programs, wrong or stopped {bad}; tier 1 accepts {acc}, of these copy {accCpy}; no copy at all {noCpy}; per program: changes {chk.toFloat / tot.toFloat}, copies {cpy.toFloat / tot.toFloat}, counter up {inc.toFloat / tot.toFloat}, down {dec.toFloat / tot.toFloat}"
  return 0
