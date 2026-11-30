/- Bridge.GenNorm: the λ-lifting normalizer and the stored equations it needs (DENOTES_GENERAL §5.2, §7).

Shared interface between the proof (DENOTES-3) and the generator (DENOTES-4). All functions are pure:
* `N Γ e`: the λ-free form of an emitted term `e` in a context of shapes `Γ` (innermost first).
  - `let` ↦ a call of the aux def `kname Γ e` on the env variables and the let value;
  - `Prod.casesOn v (λ a b. body)` ↦ a call of `kname Γ e` on the env and `v` (its equation is stated at a
    constructor, `k env (Prod.mk a b) = N body`, so Lean's `rfl` check is ι on a constructor: no scrutinee evaluation);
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

/-! ### a kernel-reducible content hash (structural on `X` / `Sh`; `String.hash` is opaque to the kernel) -/
def hmix (h t : Nat) : Nat := (h * 1099511628211 + t) % 18446744073709551616
def hStr (s : String) : Nat := s.toList.foldl (fun h c => hmix h c.toNat) 5381
def hNats (l : List Nat) : Nat := l.foldl hmix 7
def hSh : Sh → Nat
  | .uw => 11 | .bf => 12 | .ls => 13 | .nt => 14
  | .p a b => hmix (hmix 15 (hSh a)) (hSh b)
def hX : X → Nat
  | .bv i => hmix 1 i
  | .c n ls => hmix (hmix 2 (hStr n)) (hNats ls)
  | .app f a => hmix (hmix 3 (hX f)) (hX a)
  | .lam t b => hmix (hmix 4 (hX t)) (hX b)
  | .pi t b => hmix (hmix 5 (hX t)) (hX b)
  | .lt nd t v b => hmix (hmix (hmix (hmix 6 (if nd then 1 else 0)) (hX t)) (hX v)) (hX b)
  | .nat k => hmix 8 k
def hKey (Γ : List Sh) (e : X) : Nat := hmix (Γ.foldl (fun h s => hmix h (hSh s)) 9) (hX e)

/-- content-addressed aux name (a collision only makes the stream checks fail) -/
def kname (Γ : List Sh) (e : X) : Name :=
  .str (.str .anonymous "k") (toString (hKey Γ e))

/-- the aux def of an `ite` branch (`tag`: then / else) -/
def kbname (Γ : List Sh) (e : X) (tag : Bool) : Name :=
  .str (.str .anonymous "kb") (toString (hKey Γ e) ++ (if tag then "t" else "e"))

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
    apps (.const (kname Γ e) []) (bvarsE Γ.length ++ [N Γ v])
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

/-! ## the stored `ite` equations, per result shape (emitted per `ite` node in `auxEqs`) -/
section ite
open Bridge.Real.NanoLDen (ltC decC bleC natModC litC big u64ofC boolC boolTy)
open Bridge.Real.NanoDen (u64C ofNatNatC)
open Bridge.Real.Tiny (natC)
def iteTC (T c d t e : Expr) : Expr := Engine.apps (.const (nm "ite") [AddOne.L1]) [T, c, d, t, e]
def condTC (T c t e : Expr) : Expr := Engine.apps (.const (nm "cond") [AddOne.L1]) [T, c, t, e]
def iteLtT (s : Sh) : Thm := ⟨(nm "ite_lt").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (ltC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (decC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (.bvar 1) (.bvar 0),
  condTC (trS s) (bleC (natModC (.bvar 2) (ofNatNatC (litC big))) (natModC (.bvar 3) (ofNatNatC (litC big)))) (.bvar 0) (.bvar 1)⟩
def condTT (s : Sh) : Thm := ⟨(nm "cond_t").str (shN s), [trS s, trS s], AddOne.L1, trS s,
  condTC (trS s) (boolC true) (.bvar 1) (.bvar 0), .bvar 1⟩
def condFT (s : Sh) : Thm := ⟨(nm "cond_f").str (shN s), [trS s, trS s], AddOne.L1, trS s,
  condTC (trS s) (boolC false) (.bvar 1) (.bvar 0), .bvar 0⟩
def ltNC (a b : Expr) : Expr := Engine.apps (.const (nm2 "LT" "lt") [.zero]) [natC, .const (nm "instLTNat") [], a, b]
def decNC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "decLt") []) [a, b]
def iteLtNT (s : Sh) : Thm := ⟨(nm "ite_ltN").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (ltNC (.bvar 3) (.bvar 2)) (decNC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0),
  condTC (trS s) (bleC (.bvar 2) (.bvar 3)) (.bvar 0) (.bvar 1)⟩
def eqBC (x : Expr) : Expr := Engine.apps (.const (nm "Eq") [AddOne.L1]) [boolTy, x, boolC true]
def instBC (T : Expr) (dn : String) : Expr :=
  Engine.apps (.const (nm "instBEqOfDecidableEq") [.zero]) [T, .const (nm dn) []]
def beqUC (a b : Expr) : Expr := Engine.apps (.const (nm2 "BEq" "beq") [.zero]) [u64C, instBC u64C "instDecidableEqUInt64", a, b]
def beqNatC (a b : Expr) : Expr := Engine.apps (.const (nm2 "BEq" "beq") [.zero]) [natC, instBC natC "instDecidableEqNat", a, b]
def deqUC (a b : Expr) : Expr := Engine.apps (.const (nm2 "deq" "u64") []) [a, b]
def deqNC (a b : Expr) : Expr := Engine.apps (.const (nm2 "deq" "nat") []) [a, b]
def natBeqC (a b : Expr) : Expr := Engine.apps (.const (nm2 "Nat" "beq") []) [a, b]
def iteBeqT (s : Sh) : Thm := ⟨(nm "ite_beq").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (eqBC (beqUC (u64ofC (.bvar 3)) (u64ofC (.bvar 2)))) (deqUC (u64ofC (.bvar 3)) (u64ofC (.bvar 2))) (.bvar 1) (.bvar 0),
  condTC (trS s) (natBeqC (natModC (.bvar 3) (ofNatNatC (litC big))) (natModC (.bvar 2) (ofNatNatC (litC big)))) (.bvar 1) (.bvar 0)⟩
def iteBeqNT (s : Sh) : Thm := ⟨(nm "ite_beqN").str (shN s), [natC, natC, trS s, trS s], AddOne.L1, trS s,
  iteTC (trS s) (eqBC (beqNatC (.bvar 3) (.bvar 2))) (deqNC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0),
  condTC (trS s) (natBeqC (.bvar 3) (.bvar 2)) (.bvar 1) (.bvar 0)⟩

/-- the `ite` equations at a result shape -/
def iteThms (s : Sh) : List Thm := [iteLtT s, condTT s, condFT s, iteLtNT s, iteBeqT s, iteBeqNT s]
end ite

/-- an equation `name_eq : ∀ Ts, name (bvars) = rhs` at result type `S` -/
def auxThm (name : Name) (Ts : List Sh) (S : Sh) (rhs : Expr) : Thm :=
  ⟨name.str "eq", (Ts.map trS).reverse, AddOne.L1, trS S,
    apps (.const name []) (bvarsE Ts.length), rhs⟩

/-- the env variables shifted past two binders: `[.bvar (n+1), …, .bvar 2]` -/
def bvarsE2 : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar (n + 2) :: bvarsE2 n

/-- a `Prod.casesOn` aux equation, at a constructor: `∀ env a b, name env (Prod.mk a b) = rhs` -/
def casesThm (name : Name) (Γ : List Sh) (l r S : Sh) (rhs : Expr) : Thm :=
  ⟨name.str "eq", ((r :: l :: Γ).map trS).reverse, AddOne.L1, trS S,
    apps (.const name []) (bvarsE2 Γ.length ++ [pmkC l r (.bvar 1) (.bvar 0)]), rhs⟩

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
      | some sb => casesThm (kname Γ e) Γ l r sb (N (r :: l :: Γ) body) :: auxEqs sig k (r :: l :: Γ) body
      | none => []
    | _ => []
  | e@(.app (.app (.app (.app (.app (.c "ite" _) _) c) d) t) f) =>
    auxEqs sig k Γ c ++ auxEqs sig k Γ d ++
    match xsh sig k Γ t with
    | some s => auxThm (kbname Γ e true) Γ s (N Γ t) :: auxThm (kbname Γ e false) Γ s (N Γ f) ::
        (iteThms s ++ auxEqs sig k Γ t ++ auxEqs sig k Γ f)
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
