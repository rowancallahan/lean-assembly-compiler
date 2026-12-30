/- left.lean AST..: programs with frees on real blocks (a freed block is gone): blocks left beside the result / most blocks at once, for four inputs, or what went wrong.
AST = the words that go to the generator (`new own`).  Run: cd Main && lake env lean --run ../Testing/nano/memory/free/left.lean FILE.. -/
import Nano.Main.SemCore
open ParSpec
instance : Inhabited DefA := ⟨⟨0, 0, 0, 0, 0, .const 0⟩⟩
namespace Dr
structure St where
  h : Array (Option (List UInt64)) := #[]
  live : Nat := 0
  peak : Nat := 0
abbrev HM := StateT St (Except String)
inductive V | w (x : UInt64) | a (i : Nat) deriving Repr, Inhabited
def buf (i : Nat) : HM (List UInt64) := do match (← get).h[i]? with | some (some l) => pure l | _ => throw "use of a freed block"
def wr (i : Nat) (l : List UInt64) : HM Unit := do let _ ← buf i; modify fun s => { s with h := s.h.set! i (some l) }
def one : List V → HM UInt64 | [.w x] => pure x | _ => throw "word expected"
inductive Out | val (l : List V) | cont (l : List V)
partial def ev (inp : List UInt8) (p : Array DefA) (self : Nat) : Nd → Array V → HM Out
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
    match q, ← args as e with
    | 1, [] | 3, [] => pure (.val [.w inp.length.toUInt64])
    | 2, [.w i] => pure (.val [.w (inp.getD i.toNat 0).toUInt64])
    | 5, [] => do let s ← getThe St; set (σ := St) { h := s.h.push (some []), live := s.live + 1, peak := max s.peak (s.live + 1) }; pure (.val [.a s.h.size])
    | 6, [.a i] => do let l ← buf i; pure (.val [.w l.length.toUInt64])
    | 7, [.a i, .w j] => do let l ← buf i; pure (.val [.w (l.getD j.toNat 0)])
    | 8, [.a i, .w j, .w x] => do let l ← buf i; wr i (l.set j.toNat x); pure (.val [.a i])
    | 4, [.a i, .w x] | 9, [.a i, .w x] => do let l ← buf i; if l.length ≥ 1000 then throw "cap"
                                              wr i (l ++ [x]); pure (.val [.a i])
    | 11, [.a i] => do let l ← buf i; modify fun s => { s with h := s.h.set! i none, live := s.live - 1 }; pure (.val [.w l.length.toUInt64])
    | 12, [.a i, .w j] => do let l ← buf i; modify fun s => { s with h := s.h.set! i none, live := s.live - 1 }; pure (.val [.w (l.getD j.toNat 0)])
    | 10, [.a i] => do let _ ← buf i; modify fun s => { s with h := s.h.set! i none, live := s.live - 1 }; pure (.val [.w 0])
    | _, _ => throw "prim"
where
  vl (n : Nd) (e : Array V) : HM (List V) := do match ← ev inp p self n e with | .val l => pure l | .cont _ => throw "cont"
  args (l : List Nd) (e : Array V) : HM (List V) := do let mut r := []; for n in l do r := r ++ (← vl n e)
                                                       pure r
  run (i : Nat) (xs : List V) : HM (List V) := do
    let d := p[i]!
    let e0 := (xs ++ List.replicate (d.nslots - d.npw) (V.w 0)).toArray
    match d.body with
    | .loop z s =>
      let mut e := e0; let mut n := (← one [e[0]!]).toNat; let mut out := none
      while out.isNone do
        if n = 0 then out := some (← vl z e) else
        n := n - 1; e := e.set! 0 (.w n.toUInt64)
        match ← ev inp p i s e with
        | .val l => out := some l
        | .cont st => e := (st.zipIdx).foldl (fun e (x, j) => e.set! (1 + j) x) e
      pure out.get!
    | b => vl b e0
/-- the output, blocks left beside it, most blocks at once -/
def main (p : List DefA) (inp : List UInt8) : Except String (List UInt64 × Nat × Nat) :=
  (do let r ← ev.run inp p.toArray 0 (p.length - 1) ([] : List V)
      match r with | [.a i] => do let l ← buf i; let s ← getThe St; pure (l, s.live - 1, s.peak) | _ => throw "main" : HM _).run' {}
end Dr
instance : Inhabited Nd := ⟨.const 0⟩
/-- one node from the AST words -/
partial def rdN (x : Array UInt64) (i : Nat) : Nd × Nat :=
  let w (j : Nat) := x[i + j]!
  let rec many (n i : Nat) (acc : List Nd) : List Nd × Nat := if n = 0 then (acc.reverse, i) else let (a, i) := rdN x i; many (n - 1) i (a :: acc)
  match (w 0).toNat with
  | 1 => (.const (w 1), i + 2) | 2 => (.loc (w 1).toNat (w 2).toNat, i + 3)
  | 3 => let (a, j) := rdN x (i + 2); let (b, j) := rdN x j; (.bin (w 1).toNat a b, j)
  | 4 => let (a, j) := rdN x (i + 2); let (b, j) := rdN x j; let (t, j) := rdN x j; let (e, j) := rdN x j; (.ite (w 1).toNat a b t e, j)
  | 5 => let (a, j) := rdN x (i + 3); let (b, j) := rdN x j; (.letE (w 1).toNat (w 2).toNat a b, j)
  | 6 => let (l, j) := many (w 1).toNat (i + 2) []; (.pair l, j)
  | 8 => let (l, j) := many (w 2).toNat (i + 3) []; (.call (w 1).toNat l, j)
  | 9 => let n := match (w 1).toNat with | 1 | 3 | 5 => 0 | 2 | 6 | 10 | 11 => 1 | 8 => 3 | _ => 2
         let (l, j) := many n (i + 2) []; (.prim (w 1).toNat l, j)
  | 10 => let (a, j) := rdN x (i + 1); let (b, j) := rdN x j; (.loop a b, j)
  | 11 => let (a, j) := rdN x (i + 1); (.cont a, j)
  | t => panic! s!"tag {t} at {i}"
partial def rdP (x : Array UInt64) (i : Nat) (acc : List DefA) : List DefA :=
  if i ≥ x.size then acc.reverse else
  let w (j : Nat) := x[i + j]!.toNat
  let (b, j) := rdN x (i + 6); rdP x (j + 1) ({ id := w 1, npw := w 2, nslots := w 3, kind := w 4, nres := w 5, body := b } :: acc)
def rdF (f : String) : IO (List DefA) := do
  let b ← IO.FS.readBinFile f
  let x := (Array.range (b.size / 8)).map fun i => (List.range 8).foldl (fun v j => v ||| (b.get! (8 * i + j)).toUInt64 <<< (8 * j).toUInt64) 0
  let p := rdP x 1 []; assert! serialize p == x.toList; pure p
/-- leak AST..: value and blocks left of each program on some inputs -/
def main (a : List String) : IO UInt32 := do
  for f in a do
    let p ← rdF f
    let r := [[1, 2], [200, 100], [4, 60, 3], [0, 0]].map fun x => match Dr.main p x with | .ok (_, n, k) => s!"{n}/{k}" | .error e => e
    IO.println s!"{f}\t{" ".intercalate r}"
  return 0
