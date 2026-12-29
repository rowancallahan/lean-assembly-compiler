/-! ## random programs: words and buffers, names used again on purpose -/
namespace G
structure S where
  g : StdGen
  nx : Nat := 0
abbrev M := StateM S
def rnd (n : Nat) : M Nat := modifyGet fun s => let (k, g) := randNat s.g 0 (n - 1); (k, { s with g })
def pick [Inhabited α] (l : List α) : M α := do return l[← rnd l.length]!
structure D where
  ps : List Bool   -- parameter words (a loop: without the fuel)
  rs : List Bool
  loop : Bool
  idd : Bool := false
  deriving Inhabited
instance : Inhabited Nd := ⟨.const 0⟩
/-- slots in scope: (first slot, kinds); the later ones shadow nothing -/
abbrev E := List (Nat × List Bool)
def words (e : E) (b : Bool) : List Nat := e.flatMap fun (s, l) => (l.zipIdx).filterMap fun (k, j) => if k == b then some (s + j) else none
mutual
/-- one word or buffer -/
partial def one (ds : Array D) (e : E) (b : Bool) (n : Nat) : M Nd := do
  let vs := words e b
  if vs ≠ [] ∧ (n = 0 ∨ (← rnd 100) < (if b then 65 else 40)) then return .loc (← pick vs) 1
  if b then
    match ← rnd (if n = 0 then 1 else 7) with
    | 0 => return .prim 9 [.prim 5 [], .const (UInt64.ofNat (← rnd 9))]
    | 1 | 2 => return .prim 9 [← one ds e true (n - 1), ← one ds e false (n - 1)]
    | 3 | 4 => return .prim 8 [← one ds e true (n - 1), .const (UInt64.ofNat (← rnd 2)), ← one ds e false (n - 1)]
    | _ => gen ds e [true] (n - 1)
  else
    match ← rnd (if n = 0 then 1 else 8) with
    | 0 => return .const (UInt64.ofNat (← rnd 7))
    | 1 | 2 => return .bin (← pick [1, 3]) (← one ds e false (n - 1)) (← one ds e false (n - 1))
    | 3 => return .prim 6 [← one ds e true (n - 1)]
    | 4 | 5 => return .prim 7 [← one ds e true (n - 1), .const (UInt64.ofNat (← rnd 2))]
    | _ => gen ds e [false] (n - 1)
/-- an argument list or a pair: the words of `t`, cut into atoms and pairs at random -/
partial def parts (ds : Array D) (e : E) (t : List Bool) (n : Nat) : M (List Nd) := do
  match t with
  | [] => return []
  | b :: r =>
    -- a whole variable that fits
    let fit := e.filter fun (_, l) => l.length > 1 && l.isPrefixOf t
    if fit ≠ [] ∧ (← rnd 100) < 60 then
      let (s, l) ← pick fit
      return .loc s l.length :: (← parts ds e (t.drop l.length) n)
    if r ≠ [] ∧ (← rnd 100) < 45 then
      let k := 2 + (← rnd (r.length))
      return .pair (← parts ds e (t.take k) n) :: (← parts ds e (t.drop k) n)
    -- one word, now and then inside a call of an identity def
    let x ← one ds e b n; let is := (ds.toList.zipIdx).filter fun (d, _) => d.idd && d.ps == [b]
    let x ← if is ≠ [] ∧ (← rnd 100) < 50 then do let (_, i) ← pick is; pure (Nd.call i [x]) else pure x
    return x :: (← parts ds e r n)
/-- any value of the kinds `t` -/
partial def gen (ds : Array D) (e : E) (t : List Bool) (n : Nat) : M Nd := do
  let c ← rnd 10
  if n = 0 ∨ c < 2 then
    let l ← parts ds e t (n - 1); return match l with | [x] => x | l => .pair l
  if c < 6 then
    -- let: a name or a pair of names more often than anything else
    let k ← rnd 10
    let (tv, v) ← do
      if k < 5 ∧ e ≠ [] then
        let (s, l) ← pick e
        if (← rnd 3) = 0 then let j ← rnd l.length; pure ([l[j]!], Nd.loc (s + j) 1) else pure (l, Nd.loc s l.length)
      else
        let tv ← pick [[true], [false], [true, false], [true, true], [false, true]]
        pure (tv, ← gen ds e tv (n - 1))
    let s := (← get).nx
    modify fun x => { x with nx := s + tv.length }
    return .letE s tv.length v (← gen ds ((s, tv) :: e) t n.pred)
  if c < 8 then return .ite (← pick [1, 2]) (← one ds e false 1) (← one ds e false 1) (← gen ds e t (n - 1)) (← gen ds e t (n - 1))
  let cs := (ds.toList.zipIdx).filter fun (d, _) => d.rs == t
  if cs = [] then let l ← parts ds e t (n - 1); return match l with | [x] => x | l => .pair l
  let (d, i) ← pick (cs)
  let k ← rnd 4
  return .call i ((if d.loop then [Nd.const (UInt64.ofNat k)] else []) ++ (← parts ds e d.ps (n - 1)))
end
instance : BEq (D × Nat) := ⟨fun a b => a.2 == b.2⟩
/-- the loop's step: ends in a CONTINUE, a value, or an `if` of them; now and then a self-call inside -/
partial def step (ds : Array D) (e : E) (d : D) (n : Nat) : M Nd := do
  let c ← rnd 10
  if n = 0 ∨ c < 4 then
    let l ← parts ds e d.ps 1; return .cont (match l with | [x] => x | l => .pair l)
  if c < 7 then
    let tv ← pick [[true], [false], d.ps]
    let v ← gen ds e tv 1
    let s := (← get).nx; modify fun x => { x with nx := s + tv.length }
    return .letE s tv.length v (← step ds ((s, tv) :: e) d (n - 1))
  if c < 9 then return .ite 2 (← one ds e false 1) (← one ds e false 1) (← step ds e d (n - 1)) (← step ds e d (n - 1))
  let s := (← get).nx; modify fun x => { x with nx := s + d.rs.length }
  return .letE s d.rs.length (.call ds.size (.loc 0 1 :: (← parts ds e d.ps 1))) (← gen ds ((s, d.rs) :: e) d.rs 1)
/-- split parameter words into variables -/
partial def vars (s : Nat) (t : List Bool) : M E := do
  if t = [] then return []
  let k := 1 + (← rnd t.length)
  return (s, t.take k) :: (← vars (s + k) (t.drop k))
def dfn (ds : Array D) : M (D × DefA) := do
  let id := ds.size
  if (← rnd 6) = 0 then
    let t ← pick [[true], [true], [true, false], [false]]
    return ({ ps := t, rs := t, loop := false, idd := true }, { id, npw := t.length, nslots := t.length, kind := 0, nres := t.length, body := .loc 0 t.length })
  let ps ← pick [[true], [true, false], [true, true], [true, false, true], [true, true, false], [false, true]]
  let rs ← pick [[false], [false], [false], [true], [true, false], [true, true]]
  let loop := (← rnd 3) = 0
  let o := if loop then 1 else 0
  modify fun s => { s with nx := ps.length + o }
  let e ← vars o ps
  let d : D := { ps, rs, loop }
  if loop then
    let z ← gen ds e rs 1; let s ← step ds e d 2
    return (d, { id, npw := ps.length + 1, nslots := (← get).nx, kind := 1, nres := rs.length, body := .loop z s })
  let b ← gen ds e rs 3
  return (d, { id, npw := ps.length, nslots := (← get).nx, kind := 0, nres := rs.length, body := b })
def prog : M (List DefA × List (List Bool)) := do
  let mut ds : Array D := #[]
  let mut p : List DefA := []
  for _ in List.range (2 + (← rnd 2)) do
    let (d, a) ← dfn ds; ds := ds.push d; p := p ++ [a]
  modify fun s => { s with nx := 0 }
  let b0 ← one #[] [] true 1
  modify fun s => { s with nx := 1 }
  -- main: a list, then words from calls that read and write it, all of them printed
  let mut e : E := [(0, [true])]
  let mut ls : List (Nat × List Bool × Nd) := [(0, [true], b0)]
  for _ in List.range 3 do
    let (d, i) ← pick (ds.toList.zipIdx)
    let k ← rnd 4
    let v := Nd.call i ((if d.loop then [Nd.const (UInt64.ofNat k)] else []) ++ (← parts ds e d.ps 1))
    let s := (← get).nx; modify fun x => { x with nx := s + d.rs.length }
    ls := (s, d.rs, v) :: ls; e := (s, d.rs) :: e
  let mut out : Nd := .prim 5 []
  for s in words e false do out := .prim 4 [out, .loc s 1]
  for s in words e true do out := .prim 4 [.prim 4 [out, .prim 7 [.loc s 1, .const 0]], .prim 6 [.loc s 1]]
  let body := ls.foldl (fun b (s, t, v) => Nd.letE s t.length v b) out
  return (p ++ [{ id := p.length, npw := 0, nslots := (← get).nx, kind := 0, nres := 1, body }], (ds.toList.map fun d => (if d.loop then [false] else []) ++ d.ps) ++ [[]])
end G
