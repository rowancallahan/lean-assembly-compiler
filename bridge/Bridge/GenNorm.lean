/- Bridge.GenNorm: the λ-lifting normalizer and the stored equations it needs (DENOTES_GENERAL §5.2, §7).

Shared interface between the proof (DENOTES-3) and the generator (DENOTES-4). All functions are pure:
* `N Γ e`: the λ-free form of an emitted term `e` in a context of shapes `Γ` (innermost first).
  - `let` ↦ a call of the aux def `kname Γ e` on the env variables and the let value;
  - `Prod.casesOn v (λ a b. body)` ↦ a call of `kname Γ e` on the env and `Prod.fst v`, `Prod.snd v`;
  - otherwise the same as `tr`.
* `auxEqs sig k Γ e`: the aux equations reachable in `e`, as engine `Thm`s (`kname_eq : k env x = N (x :: env) b`).
  The shapes come from `VType.xsh` at fuel `k`.
* `defEqs sig k o`: per emitted def, `n_eq : n ps = N ps b`. For a fuel loop (body
  `Nat.casesOn M (bv fuel) z (λ s)`) the two equations `n_zero`/`n_succ` instead.
* `allEqs sig k o`: the def and aux equations of the whole program (`NanoLDen.thmsP` is added by the user).
The generator exports, per `t ∈ allEqs`, `thmDecl ⟨t.n, [], t.stmt⟩ (Eq.refl …)`; per aux name, `defnDecl k [] (piV Ts S)
(lamV Ts rhs)`; per emitted def its ORIGINAL value `defnDecl n [] (tr ty) (tr val)`. -/
import Bridge.Real.VType
import Bridge.Real.Conv
import Bridge.Real.NanoLDen

namespace Bridge.GenNorm
open ConLeche Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType
open Bridge.Real.NanoDen (nm nm2)

/-- the type of a shape's values -/
def trS (s : Sh) : Expr := tr (shTy s)

/-- the env variables, outermost first: `[.bvar (n-1), …, .bvar 0]` -/
def bvarsE : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar n :: bvarsE n

/-- content-addressed aux name (a collision only makes the stream checks fail) -/
def kname (Γ : List Sh) (e : X) : Name :=
  .str (.str .anonymous "k") (toString (hash (toString (repr (Γ, e)))))

/-- the aux def of an `ite` branch (`tag`: then / else) -/
def kbname (Γ : List Sh) (e : X) (tag : Bool) : Name :=
  .str (.str .anonymous "kb") (toString (hash (toString (repr (Γ, e)))) ++ (if tag then "t" else "e"))

def fstC (A B p : Expr) : Expr := apps (.const (nm2 "Prod" "fst") [.zero, .zero]) [A, B, p]
def sndC (A B p : Expr) : Expr := apps (.const (nm2 "Prod" "snd") [.zero, .zero]) [A, B, p]

/-- a `<` instance rebuilt on the normalized condition's operands (the emitter's instance may drop unused `have`s;
Lean's definitional check of the stored equations covers the difference) -/
def decOf (nc nd : Expr) : Expr :=
  match nc, nd with
  | .app (.app (.app (.app (.const _ _) _) _) na) nb, .app (.app h _) _ => .app (.app h na) nb
  -- `==`: the monomorphic stored instance `deq.u64` / `deq.nat` (`:= instDecidableEqBool _ _`), whose type the engine reads
  | .app (.app (.app (.const _ _) _) (.app (.app (.app (.app (.const _ _) T) _) na) nb)) _, _ =>
    .app (.app (.const (nm2 "deq" (if T = .const (nm "Nat") [] then "nat" else "u64")) []) na) nb
  | _, _ => nd

/-- **the normalizer** -/
def N (Γ : List Sh) : X → Expr
  | .bv i => .bvar i
  | .c n ls => .const (trName n) (ls.map trLevel)
  | .nat k => .lit (.natVal k)
  | .lam t b => .lam (tr t) (tr b) ⟨.never⟩
  | .pi t b => .forallE (tr t) (tr b) ⟨.never⟩
  | e@(.lt _ _ v _) => apps (.const (kname Γ e) []) (bvarsE Γ.length ++ [N Γ v])
  | e@(.app (.app (.app (.app (.app (.c "Prod.casesOn" _) A) B) _) v) (.lam _ (.lam _ _))) =>
    apps (.const (kname Γ e) []) (bvarsE Γ.length ++ [fstC (tr A) (tr B) (N Γ v), sndC (tr A) (tr B) (N Γ v)])
  | e@(.app (.app (.app (.app (.app (.c "ite" ls) T) c) d) t) _) =>
    Engine.apps (.const (trName "ite") (ls.map trLevel))
      [tr T, N Γ c, decOf (N Γ c) (N Γ d), Engine.apps (.const (kbname Γ e true) []) (bvarsE Γ.length),
        Engine.apps (.const (kbname Γ e false) []) (bvarsE Γ.length)]
  | .app f a => .app (N Γ f) (N Γ a)

/-- the suffix of a shape's stored equations -/
def shN : Sh → String
  | .uw => "u64" | .nt => "nat" | .ls => "lu8" | .bf => "buf" | .p a b => "p_" ++ shN a ++ "_" ++ shN b

/-- the pair encoding at shapes `l`, `r` -/
def pmkC (l r : Sh) (a b : Expr) : Expr := apps (.const (nm2 "Prod" "mk") [.zero, .zero]) [trS l, trS r, a, b]

/-- `fst_mk.<l>.<r> : ∀ a b, (a, b).1 = a` and `snd_mk.<l>.<r>` (stored per `Prod.casesOn` in `auxEqs`) -/
def fstMkT (l r : Sh) : Thm := ⟨((nm "fst_mk").str (shN l)).str (shN r), [trS l, trS r], AddOne.L1, trS l,
  fstC (trS l) (trS r) (pmkC l r (.bvar 1) (.bvar 0)), .bvar 1⟩
def sndMkT (l r : Sh) : Thm := ⟨((nm "snd_mk").str (shN l)).str (shN r), [trS l, trS r], AddOne.L1, trS r,
  sndC (trS l) (trS r) (pmkC l r (.bvar 1) (.bvar 0)), .bvar 0⟩

/-- an equation `name_eq : ∀ Ts, name (bvars) = rhs` at result type `S` -/
def auxThm (name : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : Thm :=
  ⟨name.str "eq", (Ts.map trS).reverse, AddOne.L1, trS S,
    apps (.const name []) (bvarsE Ts.length), rhs⟩

/-- the aux equations reachable in `e` (shapes by `xsh` at fuel `k`) -/
def auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (Γ : List Sh) : X → List Thm
  | e@(.lt _ _ v b) =>
    auxEqs sig k Γ v ++
    match xsh sig k Γ v with
    | some sv => match xsh sig k (sv :: Γ) b with
      | some sb => auxThm (kname Γ e) (sv :: Γ) sb (N (sv :: Γ) b) :: auxEqs sig k (sv :: Γ) b
      | none => []
    | none => []
  | e@(.app (.app (.app (.app (.app (.c "Prod.casesOn" _) _) _) _) v) (.lam _ (.lam _ body))) =>
    auxEqs sig k Γ v ++
    match xsh sig k Γ v with
    | some (.p l r) => match xsh sig k (r :: l :: Γ) body with
      | some sb => fstMkT l r :: sndMkT l r ::
          auxThm (kname Γ e) (r :: l :: Γ) sb (N (r :: l :: Γ) body) :: auxEqs sig k (r :: l :: Γ) body
      | none => []
    | _ => []
  | e@(.app (.app (.app (.app (.app (.c "ite" _) _) c) d) t) f) =>
    auxEqs sig k Γ c ++ auxEqs sig k Γ d ++
    match xsh sig k Γ t with
    | some s => auxThm (kbname Γ e true) Γ s (N Γ t) :: auxThm (kbname Γ e false) Γ s (N Γ f) ::
        (auxEqs sig k Γ t ++ auxEqs sig k Γ f)
    | none => []
  | .app f a => auxEqs sig k Γ f ++ auxEqs sig k Γ a
  | _ => []

/-- the parameter shapes and result shape of an emitted def type `∀ ps, res` -/
def sigTy : X → Option (List Sh × Sh)
  | .pi a r => do
    let s ← shOf a
    let (ps, res) ← sigTy r
    some (s :: ps, res)
  | x => (fun s => ([], s)) <$> shOf x
where
  /-- the shape a `shTy` type stands for -/
  shOf : X → Option Sh
    | .c "UInt64" [] => some .uw
    | .c "Buf" [] => some .bf
    | .app (.c "List" [0]) (.c "UInt8" []) => some .ls
    | .c "Nat" [] => some .nt
    | .app (.app (.c "Prod" [0, 0]) a) b => do some (.p (← shOf a) (← shOf b))
    | _ => none

/-- the program's signatures -/
def sigOf (o : List (String × X × X)) (n : String) : Option (List Sh × Sh) :=
  (o.lookup n).bind fun p => sigTy p.1

/-- substitute for the fuel loop's discriminant and binder (see `defEqs`) -/
def loopSub (len : Nat) : List Expr :=
  -- the succ minor's body lives in `.nt :: ps.reverse`: bvar 0 = the predecessor, bvar (i+1) = param i (innermost
  -- first), the fuel at bvar len. In `n_succ`'s telescope (pred :: rest), pred = bvar (len-1), rest = bvar (len-2..0).
  .bvar (len - 1) :: ((List.range (len - 1)).map .bvar ++ [.app Tiny.succC (.bvar (len - 1))])

/-- per emitted def: its equation(s) -/
def defEqs (sig : String → Option (List Sh × Sh)) (k : Nat) : String × X × X → List Thm
  | (n, ty, val) =>
    match sigTy ty with
    | none => []
    | some (ps, res) =>
      match strip ps.length val with
      | none => []
      | some b =>
        let name := trName n
        match b with
        | .app (.app (.app (.app (.c "Nat.casesOn" _) _) (.bv fi)) z) (.lam _ s) =>
          if fi + 1 = ps.length ∧ ps.head? = some .nt then
            let rest := ps.tail
            -- n_zero : ∀ rest, n 0 rest = z[fuel := 0]  (the literal `0`, as the value encodings)
            let zSub := (List.range rest.length).map .bvar ++ [.lit (.natVal 0)]
            [⟨name.str "zero", rest.map trS, AddOne.L1, trS res,
                apps (.const name []) (.lit (.natVal 0) :: bvarsE rest.length),
                substB zSub (N ps.reverse z)⟩,
             ⟨name.str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
                apps (.const name []) (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length),
                substB (loopSub ps.length) (N (.nt :: ps.reverse) s)⟩] ++
            auxEqs sig k ps.reverse z ++ auxEqs sig k (.nt :: ps.reverse) s
          else []
        | _ =>
          ⟨name.str "eq", ps.map trS, AddOne.L1, trS res, apps (.const name []) (bvarsE ps.length),
            N ps.reverse b⟩ :: auxEqs sig k ps.reverse b

/-- all the program's def and aux equations -/
def allEqs (k : Nat) (o : List (String × X × X)) : List Thm :=
  o.flatMap (defEqs (sigOf o) k)

end Bridge.GenNorm
