/- Bridge.Gen.LiftRef: a REFERENCE λ-lifter (DENOTES_GENERAL §5.2) for acceptance tests of the generator's aux defs
and `rfl` equations. DENOTES-3's pure normalizer `N` (with its proofs) replaces it; this one is untrusted and only
shows the shape con-leche must accept:
* `let y : t := v; b` at ctx `Γ` ↦ `k Γ N(v)`, aux `k : Γ → t → S := λ Γ y. b`, `k_eq : ∀ Γ y, k Γ y = N(b)`;
* `Prod.casesOn A B M v (λ a b. body)` ↦ `k Γ (Prod.fst A B N(v)) (Prod.snd A B N(v))`, aux over `Γ, a, b`.
Aux names: `<eq>_k<path>`, path = child positions. -/
import Bridge.Gen.Prog

namespace Bridge.Gen
open ExprSpec

/-- `k (bv (n-1)) … (bv 0)` applied further to `extra` -/
def callAux (k : String) (n : Nat) (extra : List X) : X := apps (appCtx k n) extra

def pathS (p : List Nat) : String := "_".intercalate (p.reverse.map toString)

/-- lift at ctx `ctx` (innermost first), path `p` -/
partial def liftGo (heads : String → Option X) (q : String) : List Nat → List X → X → Option (X × List Aux)
  | p, ctx, .lt _ t v b => do
    let (v', a1) ← liftGo heads q (0 :: p) ctx v
    let (b', a2) ← liftGo heads q (1 :: p) (t :: ctx) b
    let S ← inferX heads (t :: ctx) b
    let k := q ++ "_k" ++ pathS p
    some (callAux k ctx.length [v'], a1 ++ a2 ++ [⟨k, (t :: ctx).reverse, S, b, b'⟩])
  | p, ctx, e@(.app f a) =>
    match spine e with
    | (.c "Prod.casesOn" ls, [A, B, .lam _ S, v, .lam T1 (.lam T2 body)]) => do
      let _ := ls
      let (v', a1) ← liftGo heads q (0 :: p) ctx v
      let (b', a2) ← liftGo heads q (1 :: p) (T2 :: T1 :: ctx) body
      let k := q ++ "_k" ++ pathS p
      some (callAux k ctx.length [apps (.c "Prod.fst" [0, 0]) [A, B, v'], apps (.c "Prod.snd" [0, 0]) [A, B, v']],
        a1 ++ a2 ++ [⟨k, (T2 :: T1 :: ctx).reverse, S, body, b'⟩])
    | _ => do
      let (f', a1) ← liftGo heads q (0 :: p) ctx f
      let (a', a2) ← liftGo heads q (1 :: p) ctx a
      some (.app f' a', a1 ++ a2)
  | _, _, .lam .. | _, _, .pi .. => none
  | _, _, e => some (e, [])

/-- the program's def types and the prims' types -/
def progHeadsX (o : List (String × X × X)) : String → Option X := fun n =>
  match o.lookup n with
  | some (ty, _) => some ty
  | none =>
    (List.range 10).findSome? fun p =>
      let (m, ps, r) := primInfo p
      if m == n && p ≠ 0 && p ≠ 5 then some (ps.foldr (fun q a => .pi (shTy (psSh q)) a) (shTy r)) else none

def liftRef (o : List (String × X × X)) : Norm := fun q ctx e => liftGo (progHeadsX o) q [] ctx.reverse e

end Bridge.Gen
