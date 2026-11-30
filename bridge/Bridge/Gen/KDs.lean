/- Bridge.Gen.KDs: bring a parsed export into the kernel. `#load_ds name "file.ndjson"` runs con-leche's own reader
(`parseChunks`, `preparePrelude`) at elaboration time and adds `def name : Array ConLeche.Declaration` whose value is
the parsed records as a Lean term (con-leche `Expr` nodes shared as in memory), so `decide +kernel` can evaluate
`GenOkF … name` on exactly the records the stream checks read. -/
import Bridge.Gen.Frag

namespace Bridge.Gen.KDs
open Lean Elab Command Meta

deriving instance ToExpr for ConLeche.Name

instance : ToExpr ConLeche.PropWhen where
  toExpr pw := match pw.toList? with
    | none => mkConst ``ConLeche.PropWhen.never
    | some ps => mkApp (mkConst ``ConLeche.PropWhen.ifAllZero) (toExpr ps)
  toTypeExpr := mkConst ``ConLeche.PropWhen

deriving instance ToExpr for ConLeche.Level
deriving instance ToExpr for ConLeche.Literal
deriving instance ToExpr for ConLeche.BinderMeta
deriving instance ToExpr for ConLeche.Expr
deriving instance ToExpr for ConLeche.ReducibilityHint
deriving instance ToExpr for ConLeche.BasisKind
deriving instance ToExpr for ConLeche.QuotKind
deriving instance ToExpr for ConLeche.RecRuleFire
deriving instance ToExpr for ConLeche.IndCaps

/-- the shared converter: one Lean term per con-leche `Expr` object -/
unsafe def convE (cache : IO.Ref (Std.HashMap USize Lean.Expr)) (e : ConLeche.Expr) : IO Lean.Expr := do
  let k := ptrAddrUnsafe e
  if let some r := (← cache.get).get? k then return r
  let r ← match e with
    | .bvar i => pure (mkApp (mkConst ``ConLeche.Expr.bvar) (mkRawNatLit i))
    | .fvar i t => do pure (mkApp2 (mkConst ``ConLeche.Expr.fvar) (mkRawNatLit i) (← convE cache t))
    | .sort u => pure (mkApp (mkConst ``ConLeche.Expr.sort) (toExpr u))
    | .const n us => pure (mkApp2 (mkConst ``ConLeche.Expr.const) (toExpr n) (toExpr us))
    | .app f a => do pure (mkApp2 (mkConst ``ConLeche.Expr.app) (← convE cache f) (← convE cache a))
    | .lam t b m => do pure (mkApp3 (mkConst ``ConLeche.Expr.lam) (← convE cache t) (← convE cache b) (toExpr m))
    | .forallE t b m => do pure (mkApp3 (mkConst ``ConLeche.Expr.forallE) (← convE cache t) (← convE cache b) (toExpr m))
    | .letE t v b => do pure (mkApp3 (mkConst ``ConLeche.Expr.letE) (← convE cache t) (← convE cache v) (← convE cache b))
    | .lit l => pure (mkApp (mkConst ``ConLeche.Expr.lit) (toExpr l))
    | .proj s i x => do pure (mkApp3 (mkConst ``ConLeche.Expr.proj) (toExpr s) (mkRawNatLit i) (← convE cache x))
  cache.modify (·.insert k r)
  return r

unsafe def convCV (c : IO.Ref (Std.HashMap USize Lean.Expr)) (v : ConLeche.ConstantVal) : IO Lean.Expr := do
  pure (mkApp3 (mkConst ``ConLeche.ConstantVal.mk) (toExpr v.name) (toExpr v.levelParams) (← convE c v.type))

unsafe def convRule (c : IO.Ref (Std.HashMap USize Lean.Expr)) (r : ConLeche.RecRule) : IO Lean.Expr := do
  pure (mkAppN (mkConst ``ConLeche.RecRule.mk) #[toExpr r.ctor, mkRawNatLit r.nfields, mkRawNatLit r.ctorParams,
    toExpr r.fire, ← convE c r.rhs, toExpr r.k, toExpr r.eta, toExpr r.paramsBlind])

unsafe def convCI (c : IO.Ref (Std.HashMap USize Lean.Expr)) : ConLeche.ConstantInfo → IO Lean.Expr
  | .indInfo v caps => do pure (mkApp2 (mkConst ``ConLeche.ConstantInfo.indInfo) (← convCV c v) (toExpr caps))
  | .ctorInfo v p f => do
    pure (mkApp3 (mkConst ``ConLeche.ConstantInfo.ctorInfo) (← convCV c v) (mkRawNatLit p) (mkRawNatLit f))
  | .recInfo v mi rp rs => do
    let rs' ← rs.mapM (convRule c)
    pure (mkAppN (mkConst ``ConLeche.ConstantInfo.recInfo) #[← convCV c v, mkRawNatLit mi, mkRawNatLit rp,
      ← mkListLitIO (mkConst ``ConLeche.RecRule) rs'])
  | _ => throw (IO.userError "ConstantInfo kind not supported")
where
  mkListLitIO (ty : Lean.Expr) (xs : List Lean.Expr) : IO Lean.Expr :=
    pure (xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc) (mkApp (mkConst ``List.nil [Level.zero]) ty))

def listLit (ty : Lean.Expr) (xs : List Lean.Expr) : Lean.Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc) (mkApp (mkConst ``List.nil [Level.zero]) ty)

unsafe def convD (c : IO.Ref (Std.HashMap USize Lean.Expr)) : ConLeche.Declaration → IO Lean.Expr
  | .axiomDecl v => do pure (mkApp (mkConst ``ConLeche.Declaration.axiomDecl) (← convCV c v))
  | .defnDecl v x h => do pure (mkApp3 (mkConst ``ConLeche.Declaration.defnDecl) (← convCV c v) (← convE c x) (toExpr h))
  | .thmDecl v x => do pure (mkApp2 (mkConst ``ConLeche.Declaration.thmDecl) (← convCV c v) (← convE c x))
  | .opaqueDecl v x => do pure (mkApp2 (mkConst ``ConLeche.Declaration.opaqueDecl) (← convCV c v) (← convE c x))
  | .basisDecl k => pure (mkApp (mkConst ``ConLeche.Declaration.basisDecl) (toExpr k))
  | .indDecl b n => do
    let b' ← b.mapM (convCI c)
    pure (mkApp2 (mkConst ``ConLeche.Declaration.indDecl) (listLit (mkConst ``ConLeche.ConstantInfo) b') (mkRawNatLit n))
  | .quotDecl k v => do pure (mkApp2 (mkConst ``ConLeche.Declaration.quotDecl) (toExpr k) (← convCV c v))

unsafe def loadDsUnsafe (path : String) : IO Lean.Expr := do
  let .ok pp := ConLeche.Frontend.builtinPreludeE | throw (IO.userError "prelude")
  let bytes ← IO.FS.readBinFile path
  let .ok r := ConLeche.Frontend.parseChunks [bytes] | throw (IO.userError "parse")
  let ds := ConLeche.Frontend.preparePrelude pp r.decls
  let c ← IO.mkRef ({} : Std.HashMap USize Lean.Expr)
  let xs ← ds.toList.mapM (convD c)
  pure (mkApp2 (mkConst ``Array.mk [Level.zero]) (mkConst ``ConLeche.Declaration)
    (listLit (mkConst ``ConLeche.Declaration) xs))

@[implemented_by loadDsUnsafe] opaque loadDs (path : String) : IO Lean.Expr

elab "#load_ds " n:ident p:str : command => do
  let v ← liftIO (loadDs p.getString)
  let ty := mkApp (mkConst ``Array [Level.zero]) (mkConst ``ConLeche.Declaration)
  let dv : DefinitionVal :=
    { name := n.getId, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe }
  liftCoreM <| addDecl (Declaration.defnDecl dv)

end Bridge.Gen.KDs
