/- Bridge.Gen.Prog: an emitted program `o` ↦ the generator's defs and raw stored equations.

* a plain def `n := lamX ps b` is stored with its ORIGINAL value; raw equation `n_eq : ∀ ps, n ps = b`;
* a fuel loop `n := lamX (fuel :: ps) (Nat.casesOn M (bv fuel) z (λ k. s))`, where `s` calls `n k …` itself
  (`emit`'s `.cont`), CANNOT be stored as is (con-leche has no recursive defs). It is stored as the `Nat.rec`
  translation `lamX (fuel :: ps) (Nat.rec (λ _. Π ps, R) (λ ps. z) (λ k ih ps. s[n k ↦ ih]) fuel ps)`, with raw
  equations `n_zero : ∀ ps, n Nat.zero ps = z[fuel := Nat.zero]` and
  `n_succ : ∀ k ps, n (Nat.succ k) ps = s[fuel := Nat.succ k]` — both by `rfl` (iota), checked by con-leche.
A raw equation's rhs may hold `let`s / `Prod.casesOn`; the normalizer `N` (DENOTES-3) lifts those into aux defs.
`liftId` here is the identity normalizer for λ-free right-hand sides. -/
import Bridge.Gen.Gen

namespace Bridge.Gen
open ExprSpec

/-- the λ telescope of a term: (binder types outermost first, body) -/
def lamTele : X → List X × X
  | .lam t b => let (ts, r) := lamTele b; (t :: ts, r)
  | t => ([], t)

/-- no binders at all -/
def lamFree : X → Bool
  | .app f a => lamFree f && lamFree a
  | .lam .. | .pi .. | .lt .. => false
  | _ => true

/-- rename free variables `i ≥ d` (relative to depth `d`) by `f`; `r` rewrites a whole node first (depth-aware) -/
partial def remap (f : Nat → X) (r : Nat → X → Option X) (d : Nat) (e : X) : X :=
  match r d e with
  | some e' => e'
  | none =>
    match e with
    | .bv i => if i < d then .bv i else (f (i - d)).lift d 0
    | .app g a => .app (remap f r d g) (remap f r d a)
    | .lam t b => .lam (remap f r d t) (remap f r (d + 1) b)
    | .pi t b => .pi (remap f r d t) (remap f r (d + 1) b)
    | .lt nd t v b => .lt nd (remap f r d t) (remap f r d v) (remap f r (d + 1) b)
    | e => e

def noRw : Nat → X → Option X := fun _ _ => none

/-- a self-call `n (bv (k+d)) xs` at depth `d` ↦ `ih xs` (ih at index `ihI` outside), args remapped -/
partial def selfRw (n : String) (k ihI : Nat) (f : Nat → X) : Nat → X → Option X := fun d e =>
  match spine e with
  | (.c n' [], .bv j :: xs) =>
    if n' == n && j == k + d then
      some (xs.foldl (fun g x => .app g (remap f (selfRw n k ihI f) d x)) (.bv (ihI + d))) else none
  | _ => none

/-- the loop shape of a def value: (param types with fuel first, result motive, z, s) -/
def loopShape (val : X) : Option (List X × X × X × X) :=
  let (ts, b) := lamTele val
  match spine b with
  | (.c "Nat.casesOn" [1], [.lam _ R, .bv j, z, .lam _ s]) =>
    if j + 1 == ts.length && ts.head? == some (.c "Nat" []) then some (ts, R, z, s) else none
  | _ => none

/-- a raw stored equation: name, ctx (outermost first), result type, lhs, rhs (may hold lets / casesOn) -/
abbrev RawEq := Eqn

def natZ : X := .c "Nat.zero" []
def natS (x : X) : X := .app (.c "Nat.succ" []) x

/-- one emitted def ↦ its stored def and raw equations -/
def genDef (n : String) (ty val : X) : Defn × List RawEq :=
  match loopShape val with
  | some (ts, R, z, s) =>
    let rest := ts.drop 1
    let p := rest.length
    let motive : X := .lam (.c "Nat" []) (piX' rest R)
    -- z: ctx (rest_inner…, fuel) → under λ fuel ps (outer) then λ ps' (minor): rest i ↦ i, fuel ↦ fuel + p
    let z' := remap (fun i => .bv (if i < p then i else i + p)) noRw 0 z
    -- s: ctx (k, rest…, fuel) → under outer (fuel, ps) then minor λ k ih ps':
    --   k ↦ p + 1, rest j (1..p) ↦ j - 1, fuel ↦ 2p + 2; self-calls `n k xs` ↦ `ih xs` (ih at p)
    let fs : Nat → X := fun i => .bv (if i = 0 then p + 1 else if i ≤ p then i - 1 else i + p + 1)
    let s' := remap fs (selfRw n 0 p fs) 0 s
    let zMin := lamX' rest z'
    let sMin := .lam (.c "Nat" []) (.lam (piX' rest R) (lamX' rest s'))
    let body := ((List.range p).foldl (fun g i => .app g (.bv (p - 1 - i)))
      (apps (.c "Nat.rec" [1]) [motive, zMin, sMin, .bv p]))
    let dv : Defn := ⟨n, ty, lamX' ts body⟩
    -- n_zero: ctx rest; z with fuel ↦ Nat.zero
    let zr := remap (fun i => if i < p then .bv i else if i = p then natZ else .bv (i - 1)) noRw 0 z
    -- n_succ: ctx (k, rest) outermost first, i.e. innermost-first (rest…, k): k ↦ p, rest j ↦ j - 1,
    --   fuel ↦ Nat.succ k
    let sr := remap (fun i => if i = 0 then .bv p else if i ≤ p then .bv (i - 1) else if i = p + 1 then natS (.bv p)
      else .bv (i - 1)) noRw 0 s
    let lhsZ := (List.range p).foldl (fun g i => .app g (.bv (p - 1 - i))) (.app (.c n []) natZ)
    let lhsS := (List.range p).foldl (fun g i => .app g (.bv (p - 1 - i))) (.app (.c n []) (natS (.bv p)))
    (dv, [⟨n ++ "_zero", rest, R, lhsZ, zr⟩, ⟨n ++ "_succ", .c "Nat" [] :: rest, R, lhsS, sr⟩])
  | none =>
    let (ts, b) := lamTele val
    let (_, R) := piTele ty
    (⟨n, ty, val⟩, [⟨n ++ "_eq", ts, R, appCtx n ts.length, b⟩])
where
  piX' (ts : List X) (r : X) : X := ts.foldr .pi r
  lamX' (ts : List X) (b : X) : X := ts.foldr .lam b

/-- an aux def produced by the normalizer (DENOTES-3's `N`): stored as `lamX ctx body`, equation `∀ ctx, k ctx = rhs` -/
structure Aux where
  name : String
  ctx : List X
  res : X
  body : X
  rhs : X
  deriving BEq, Repr

def Aux.defn (a : Aux) : Defn := ⟨a.name, a.ctx.foldr .pi a.res, a.ctx.foldr .lam a.body⟩
def Aux.eqn (a : Aux) : Eqn := ⟨a.name ++ "_eq", a.ctx, a.res, appCtx a.name a.ctx.length, a.rhs⟩

/-- a normalizer: (equation name, ctx outermost first, raw rhs) ↦ λ-free rhs + aux defs (none: unsupported) -/
abbrev Norm := String → List X → X → Option (X × List Aux)

/-- the identity normalizer: only λ-free right-hand sides -/
def liftId : Norm := fun _ _ e => if lamFree e then some (e, []) else none

/-- the whole generator output for `o`: stored defs (program defs, then aux defs) and λ-free equations -/
def genProg (N : Norm) (o : List (String × X × X)) : Option (List Defn × List Eqn) := do
  let parts := o.map fun (n, ty, val) => genDef n ty val
  let mut defs := []
  let mut eqns := []
  for (d, raws) in parts do
    defs := defs ++ [d]
    for q in raws do
      let (rhs, auxs) ← N q.name q.ctx q.rhs
      defs := defs ++ auxs.map Aux.defn
      eqns := eqns ++ auxs.map Aux.eqn ++ [{ q with rhs }]
  return (defs, eqns)

end Bridge.Gen
