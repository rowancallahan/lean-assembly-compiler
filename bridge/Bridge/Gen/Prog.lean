/- Bridge.Gen.Prog: an emitted program `o` ↦ the generator's defs and raw stored equations.

* a plain def `n := lamX ps b` is stored with its ORIGINAL value; raw equation `n_eq : ∀ ps, n ps = b`;
* a loop `n := lamX (xs, counter, ys) (Nat.casesOn M (bv counter) z (λ k. s))`, where `s` calls `n xs' k ys'` itself
  (`emit`'s `.cont`), CANNOT be stored as is (con-leche has no recursive defs). It is stored as the `Nat.rec` translation
  `lamX (xs, counter, ys) (Nat.rec (λ _. Π xs ys, R) (λ xs ys. z) (λ k ih xs ys. s[n xs' k ↦ ih xs']) counter xs ys)`, with raw
  equations `n_zero : ∀ xs ys, n xs Nat.zero ys = z[counter := Nat.zero]` and
  `n_succ : ∀ k xs ys, n xs (Nat.succ k) ys = s[counter := Nat.succ k]` — both by `rfl` (iota), checked by con-leche.
  The counter may stand at any place `c` among the parameters (`mv c`, ParSpec.lean: put the head of a list at place `c`).
A raw equation's rhs may hold `let`s / `Prod.casesOn`; the normalizer `N` (DENOTES-3) lifts those into aux defs.
`liftId` here is the identity normalizer for λ-free right-hand sides. -/
import Bridge.Gen.Gen
import Bridge.Gen.Place

namespace Bridge.Gen
open ExprSpec
open ParSpec (mv)

/-- the λ telescope of a term: (binder types outermost first, body) -/
def lamTele : X → List X × X
  | .lam t b => let (ts, r) := lamTele b; (t :: ts, r)
  | t => ([], t)

/-- no binders at all -/
def lamFree : X → Bool
  | .app f a => lamFree f && lamFree a
  | .lam .. | .pi .. | .lt .. => false
  | _ => true

/-- how many arguments a call of `n` has -/
def callArgs (n : String) : X → Option Nat
  | .c n' [] => if n' == n then some 0 else none
  | .app g _ => (callArgs n g).map (· + 1)
  | _ => none

/-- `g a` at depth `d` is a self-call up to its counter: `g = n x₁ … x_c` and `a = bv (k+d)` (`self = (n, k, ih, c)`) -/
def isSelf : Option (String × Nat × Nat × Nat) → Nat → X → X → Bool
  | some (n, k, _, c), d, g, .bv j => callArgs n g == some c && j == k + d
  | _, _, _, _ => false

/-- rename free variables `i ≥ d` (relative to depth `d`) by `f`; with `self = (n, k, ih, c)`, a self-call
`n x₁ … x_c (bv k) y₁ … yₘ` becomes `ih x₁ … x_c y₁ … yₘ`. With `hd = true` the term is `n x₁ … xᵢ`, the front of such a call. Structural. -/
def remapH (self : Option (String × Nat × Nat × Nat)) (f : Nat → X) : Bool → Nat → X → X
  | _, d, .bv i => if i < d then .bv i else (f (i - d)).lift d 0
  | hd, d, .app g a =>
    if hd then .app (remapH self f true d g) (remapH self f false d a)
    else if isSelf self d g a then remapH self f true d g
    else .app (remapH self f false d g) (remapH self f false d a)
  | _, d, .lam t b => .lam (remapH self f false d t) (remapH self f false (d + 1) b)
  | _, d, .pi t b => .pi (remapH self f false d t) (remapH self f false (d + 1) b)
  | _, d, .lt nd t v b => .lt nd (remapH self f false d t) (remapH self f false d v) (remapH self f false (d + 1) b)
  | hd, d, .c n ls => if hd then .bv ((self.map fun s => s.2.2.1).getD 0 + d) else .c n ls
  | _, _, .nat k => .nat k

abbrev remap (self : Option (String × Nat × Nat × Nat)) (f : Nat → X) (d : Nat) (e : X) : X := remapH self f false d e

/-- the loop shape of a def value: (param types in the order of the source, the counter's index `fi`, result motive, z, s) -/
def loopShape (val : X) : Option (List X × Nat × X × X × X) :=
  let (ts, b) := lamTele val
  match spine b with
  | (.c "Nat.casesOn" [1], [.lam _ R, .bv fi, z, .lam _ s]) =>
    if ts.reverse[fi]? == some (.c "Nat" []) then some (ts, fi, R, z, s) else none
  | _ => none

/-- the renaming of the zero minor: from the def's binders (counter at `fi`, `p` others) to the `p` others with the def's binders around them -/
def zIx (fi p i : Nat) : Nat := if i < fi then i else if i = fi then p + fi else i - 1
/-- the renaming of the succ minor: from (predecessor, the def's binders) to (`p` others, `ih`, predecessor) with the def's binders around them -/
def sIx (fi p i : Nat) : Nat := if i = 0 then p + 1 else if i ≤ fi then i - 1 else if i = fi + 1 then p + 2 + fi else i - 2

/-- a raw stored equation: name, ctx (outermost first), result type, lhs, rhs (may hold lets / casesOn) -/
abbrev RawEq := Eqn

def natZ : X := .c "Nat.zero" []
def natS (x : X) : X := .app (.c "Nat.succ" []) x

/-- one emitted def ↦ its stored def and raw equations -/
def genDef (n : String) (ty val : X) : Defn × List RawEq :=
  match loopShape val with
  | some (ts, fi, R, z, s) =>
    let p := ts.length - 1
    let c := p - fi          -- the counter's place among the parameters
    let rest := ts.eraseIdx c
    let vars : List X := (List.range p).map fun i => .bv (p - 1 - i)
    let motive : X := .lam (.c "Nat" []) (piX' rest R)
    let zMin := lamX' rest (remap none (fun i => .bv (zIx fi p i)) 0 z)
    -- self-calls `n xs k ys` ↦ `ih xs ys` (`ih` at `p`)
    let sMin := .lam (.c "Nat" []) (.lam (piX' rest R) (lamX' rest (remap (some (n, 0, p, c)) (fun i => .bv (sIx fi p i)) 0 s)))
    let body := apps (apps (.c "Nat.rec" [1]) [motive, zMin, sMin, .bv fi]) (((List.range (p + 1)).eraseIdx c).map fun i => .bv (p - i))
    let dv : Defn := ⟨n, ty, lamX' ts body⟩
    -- n_zero: ctx rest; z with the counter ↦ Nat.zero
    let zr := remap none (fun i => if i < fi then .bv i else if i = fi then natZ else .bv (i - 1)) 0 z
    -- n_succ: ctx (k, rest) outermost first, i.e. innermost-first (rest…, k): k ↦ p, the counter ↦ Nat.succ k
    let sr := remap none (fun i => if i = 0 then .bv p else if i ≤ fi then .bv (i - 1) else if i = fi + 1 then natS (.bv p)
      else .bv (i - 2)) 0 s
    (dv, [⟨n ++ "_zero", rest, R, apps (.c n []) (mv c (natZ :: vars)), zr⟩,
      ⟨n ++ "_succ", .c "Nat" [] :: rest, R, apps (.c n []) (mv c (natS (.bv p) :: vars)), sr⟩])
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
