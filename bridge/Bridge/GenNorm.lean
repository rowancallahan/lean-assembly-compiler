/- Bridge.GenNorm: the λ-lifting normalizer and the stored equations it needs (DENOTES_GENERAL §5.2, §7).

Shared interface between the proof (DENOTES-3) and the generator (DENOTES-4). All functions are pure:
* `N d i Γ e`: the λ-free form of an emitted term `e` at preorder index `i` of def `d`'s body, in a context of
  shapes `Γ` (innermost first). Aux defs are named by position (`kname d i`), so names are distinct by construction.
  - `let` ↦ a call of the aux def `kname d i` on the env variables and the let value;
  - `Prod.casesOn v (λ a b. body)` ↦ a call of `kname d i` on the env and `v` (its equation is stated at a
    constructor, `k env (Prod.mk a b) = N body`, so Lean's `rfl` check is ι on a constructor: no scrutinee evaluation);
  - otherwise the same as `tr`.
* `auxEqs sig k d i Γ e`: the aux equations reachable in `e`, as engine `Thm`s (`kname_eq : k env x = N (x :: env) b`).
  The shapes come from `VType.xsh` at fuel `k`.
* `defEqs sig k o`: per emitted def, `n_eq : n ps = N ps b`. For a fuel loop (body
  `Nat.casesOn M (bv fuel) z (λ s)`) the two equations `n_zero`/`n_succ` instead.
* `allEqs sig k o`: the def and aux equations of the whole program (`NanoLDen.thmsP` is added by the user).
The generator exports, per `t ∈ allEqs`, `thmDecl ⟨t.n, [], t.stmt⟩ (Eq.refl …)`; per aux name, `defnDecl k [] (piV Ts S)
(lamV Ts rhs)`; per emitted def its ORIGINAL value `defnDecl n [] (tr ty) (tr val)`. -/
import Bridge.Real.VType
import Bridge.Real.Conv
import Bridge.Real.NanoLDen
import Bridge.Gen.Place

namespace Bridge.GenNorm
open ConLeche Bridge.Real Bridge.Real.Engine ExprSpec ParSpec Bridge.Real.VType
open Bridge.Real.NanoDen (nm nm2)

/-- the type of a shape's values -/
def trS (s : Sh) : Expr := tr (shTy s)

/-- the env variables, outermost first: `[.bvar (n-1), …, .bvar 0]` -/
def bvarsE : Nat → List Expr
  | 0 => []
  | n + 1 => .bvar n :: bvarsE n

/-! ### position names: an aux def is named by its def and its node's preorder index in that def's body -/

/-- node count (the preorder width of a term) -/
def size : X → Nat
  | .app f a => size f + size a + 1
  | .lam t b => size t + size b + 1
  | .pi t b => size t + size b + 1
  | .lt _ t v b => size t + size v + size b + 1
  | _ => 1

/-- the aux def of the `let` / `Prod.casesOn` node at preorder index `i` of def `d` -/
def kname (d : Name) (i : Nat) : Name := .str (.str d "k") (toString i)

/-- the aux def of an `ite` branch (`tag`: then / else) at node `i` of def `d` -/
def kbname (d : Name) (i : Nat) (tag : Bool) : Name := .str (.str d (if tag then "kbt" else "kbe")) (toString i)

/-- a `<` instance rebuilt on the normalized condition's operands (the emitter's instance may drop unused `have`s;
Lean's definitional check of the stored equations covers the difference) -/
def decOf (nc nd : Expr) : Expr :=
  match nc, nd with
  | .app (.app (.app (.app (.const _ _) _) _) na) nb, .app (.app h _) _ => .app (.app h na) nb
  -- `==`: the monomorphic stored instance `deq.u64` / `deq.nat` (`:= instDecidableEqBool _ _`), whose type the engine reads
  | .app (.app (.app (.const _ _) _) (.app (.app (.app (.app (.const _ _) T) _) na) nb)) _, _ =>
    .app (.app (.const (nm2 "deq" (if T = .const (nm "Nat") [] then "nat" else "u64")) []) na) nb
  | _, _ => nd

/-- **the normalizer**, at def `d`, preorder index `i` (children: `.app f a` ↦ `f` at `i+1`, `a` at `i+1+size f`;
`.lt _ t v b` ↦ `t`, `v`, `b` at `i+1`, `i+1+size t`, `i+1+size t+size v`; `.lam t b` like `.app`) -/
def N (d : Name) : Nat → List Sh → X → Expr
  | _, _, .bv i => .bvar i
  | _, _, .c n ls => .const (trName n) (ls.map trLevel)
  | _, _, .nat k => .lit (.natVal k)
  | _, _, .lam t b => .lam (tr t) (tr b) ⟨.never⟩
  | _, _, .pi t b => .forallE (tr t) (tr b) ⟨.never⟩
  | i, Γ, .lt _ t v _ => apps (.const (kname d i) []) (bvarsE Γ.length ++ [N d (i + 1 + size t) Γ v])
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam _ (.lam _ _)) =>
    apps (.const (kname d i) [])
      (bvarsE Γ.length ++ [N d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v])
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) _) _ =>
    Engine.apps (.const (trName "ite") (ls.map trLevel))
      [tr T, N d (i + 4 + size (.app (.c "ite" ls) T)) Γ c,
        decOf (N d (i + 4 + size (.app (.c "ite" ls) T)) Γ c)
          (N d (i + 3 + size (.app (.app (.c "ite" ls) T) c)) Γ dd),
        Engine.apps (.const (kbname d i true) []) (bvarsE Γ.length),
        Engine.apps (.const (kbname d i false) []) (bvarsE Γ.length)]
  | i, Γ, .app f a => .app (N d (i + 1) Γ f) (N d (i + 1 + size f) Γ a)

/-- the suffix of a shape's stored equations -/
def shN : Sh → String
  | .uw | .b8 | .big => "u64" | .nt => "nat" | .ls => "lu8" | .bf => "buf" | .p a b => "p_" ++ shN a ++ "_" ++ shN b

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
/-- the UInt64 `BEq` instance Lean 4.35.0-rc3 elaborates (`ExprSpec.beqInstU`, through `Std.LinearOrderPackage`; the
leaf is the private `_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64`) -/
def instBU : Expr :=
  Engine.apps (.const (trName "Std.PreorderPackage.toBEq") [.zero]) [u64C,
    Engine.apps (.const (trName "Std.LinearPreorderPackage.toPreorderPackage") [.zero]) [u64C,
      Engine.apps (.const (trName "Std.LinearOrderPackage.toLinearPreorderPackage") [.zero]) [u64C,
        .const (trName "_private.Init.Data.UInt.Package.0.instLinearOrderPackageUInt64") []]]]
def beqUC (a b : Expr) : Expr := Engine.apps (.const (nm2 "BEq" "beq") [.zero]) [u64C, instBU, a, b]
/-- `instBU` is closed -/
@[simp] theorem substB_instBU (σ : List Expr) : substB σ instBU = instBU := rfl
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

/-- the preorder index of a `Prod.casesOn` node's body (node at `i`; minor `λ T1. λ T2. body`) -/
def casesBodyPos (i : Nat) (ls : List Nat) (A B Mo v T1 T2 : X) : Nat :=
  i + 1 + size (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) + 1 + size T1 + 1 + size T2

/-- the aux equations reachable in `e` at def `d`, index `i` (shapes by `xsh` at fuel `k`; positions as in `N`) -/
def auxEqs (sig : String → Option (List Sh × Sh)) (k : Nat) (d : Name) : Nat → List Sh → X → List Thm
  | i, Γ, .lt _ t v b =>
    auxEqs sig k d (i + 1 + size t) Γ v ++
    match xsh sig k Γ v with
    | some sv => match xsh sig k (sv :: Γ) b with
      | some sb => auxThm (kname d i) (sv :: Γ) sb (N d (i + 1 + size t + size v) (sv :: Γ) b) ::
          auxEqs sig k d (i + 1 + size t + size v) (sv :: Γ) b
      | none => []
    | none => []
  | i, Γ, .app (.app (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo) v) (.lam T1 (.lam T2 body)) =>
    auxEqs sig k d (i + 2 + size (.app (.app (.app (.c "Prod.casesOn" ls) A) B) Mo)) Γ v ++
    match xsh sig k Γ v with
    | some (.p l r) => match xsh sig k (r :: l :: Γ) body with
      | some sb =>
        casesThm (kname d i) Γ l r sb (N d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body) ::
          auxEqs sig k d (casesBodyPos i ls A B Mo v T1 T2) (r :: l :: Γ) body
      | none => []
    | _ => []
  | i, Γ, .app (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t) f =>
    -- (the decision term `dd` contributes no aux equations: `N` replaces it by `decOf (N c) (N dd)`, which keeps
    -- only `dd`'s head when `iteCond` holds, so names made inside `dd` are never referenced)
    auxEqs sig k d (i + 4 + size (.app (.c "ite" ls) T)) Γ c ++
    match xsh sig k Γ t with
    | some s => auxThm (kbname d i true) Γ s (N d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t) ::
        auxThm (kbname d i false) Γ s (N d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f) ::
        (iteThms s ++ auxEqs sig k d (i + 2 + size (.app (.app (.app (.c "ite" ls) T) c) dd)) Γ t ++
          auxEqs sig k d (i + 1 + size (.app (.app (.app (.app (.c "ite" ls) T) c) dd) t)) Γ f)
    | none => []
  | i, Γ, .app f a => auxEqs sig k d (i + 1) Γ f ++ auxEqs sig k d (i + 1 + size f) Γ a
  | _, _, _ => []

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

/-- in a body whose counter is bvar `fi`: the counter is replaced by `e`, the other parameters are the `m` variables of the equation -/
def ctrSub (fi m : Nat) (e : Expr) : List Expr := mv fi (e :: (List.range m).map .bvar)

/-- substitute for the fuel loop's discriminant and binder (see `defEqs`).  The succ minor's body lives in `.nt :: ps.reverse`: bvar 0 = the
predecessor, then the parameters, innermost first, the counter at `fi`.  In `n_succ`'s telescope (pred :: rest), pred = bvar `m`. -/
def loopSub (fi m : Nat) : List Expr := .bvar m :: ctrSub fi m (.app Tiny.succC (.bvar m))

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
        | .app (.app (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)) z) (.lam T s) =>
          let zP := 2 + size (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi))
          let sP := 1 + size (.app (.app (.app (.c "Nat.casesOn" ls) M) (.bv fi)) z) + 1 + size T
          if ps.reverse[fi]? = some .nt then
            let c := Gen.placeOf ps fi
            let rest := ps.eraseIdx c
            -- n_zero : ∀ rest, n rest… 0 …rest = z[fuel := 0]  (the literal `0`, as the value encodings; at the counter's place `c`)
            [⟨name.str "zero", rest.map trS, AddOne.L1, trS res,
                apps (.const name []) (mv c (.lit (.natVal 0) :: bvarsE rest.length)),
                substB (ctrSub fi rest.length (.lit (.natVal 0))) (N name zP ps.reverse z)⟩,
             ⟨name.str "succ", (Sh.nt :: rest).map trS, AddOne.L1, trS res,
                apps (.const name []) (mv c (.app Tiny.succC (.bvar rest.length) :: bvarsE rest.length)),
                substB (loopSub fi rest.length) (N name sP (.nt :: ps.reverse) s)⟩] ++
            auxEqs sig k name zP ps.reverse z ++ auxEqs sig k name sP (.nt :: ps.reverse) s
          else []
        | _ =>
          ⟨name.str "eq", ps.map trS, AddOne.L1, trS res, apps (.const name []) (bvarsE ps.length),
            N name 0 ps.reverse b⟩ :: auxEqs sig k name 0 ps.reverse b

/-- all the program's def and aux equations -/
def allEqs (k : Nat) (o : List (String × X × X)) : List Thm :=
  o.flatMap (defEqs (sigOf o) k)

/-- a shape and the shape with words for bytes (`ExprSpec.wSh`) have the same type and the same equations -/
theorem shTy_w : ∀ s : Sh, shTy (ExprSpec.wSh s) = shTy s
  | .uw | .b8 | .big | .nt | .ls | .bf => rfl
  | .p a b => by simp only [ExprSpec.wSh, shTy, shTy_w a, shTy_w b]
theorem trS_w (s : Sh) : trS (ExprSpec.wSh s) = trS s := by unfold trS; rw [shTy_w]
theorem shN_w : ∀ s : Sh, shN (ExprSpec.wSh s) = shN s
  | .uw | .b8 | .big | .nt | .ls | .bf => rfl
  | .p a b => by simp only [ExprSpec.wSh, shN, shN_w a, shN_w b]
theorem iteThms_w (s : Sh) : iteThms (ExprSpec.wSh s) = iteThms s := by
  simp only [iteThms, iteLtT, condTT, condFT, iteLtNT, iteBeqT, iteBeqNT, trS_w, shN_w]

theorem sc_trS : ∀ s : Sh, sc 0 (trS s) = true
  | .uw | .b8 | .big | .nt | .ls | .bf => rfl
  | .p a b => by
    have : trS (.p a b) = Engine.apps (.const (trName "Prod") [.zero, .zero]) [trS a, trS b] := rfl
    rw [this]
    simp [Engine.apps, sc, sc_trS a, sc_trS b]

end Bridge.GenNorm
