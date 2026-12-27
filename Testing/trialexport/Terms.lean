/- TRIAL: ProofGen.lean's nano terms with their quotation, and how a theorem is given to the kernel. Untrusted. -/
import Names
import ProofLemmas
import Nano.Expr.DecSpec
import Lean
open Lean Meta Elab
open ExprSpec (X)
namespace ProofGen

/-! ## nano terms with their quotation -/
/-- a nano term, as data and as a Lean term, and its binders' names (only for the text) -/
structure T where
  x : X
  e : Expr
  n : Names.Nm := .no
  deriving Inhabited

def xc (s : String) : Expr := mkConst (``ExprSpec.X ++ Name.mkSimple s)
def T.app (f a : T) : T := ⟨.app f.x a.x, mkApp2 (xc "app") f.e a.e, .mkApp f.n a.n⟩
def T.c (n : String) (ls : List Nat := []) : T := { x := .c n ls, e := mkApp2 (xc "c") (mkStrLit n) (toExpr ls) }
def T.bv (i : Nat) : T := { x := .bv i, e := mkApp (xc "bv") (mkNatLit i) }
def T.nat (i : Nat) : T := { x := .nat i, e := mkApp (xc "nat") (mkNatLit i) }
def T.lam (t b : T) (s : String := "") : T := ⟨.lam t.x b.x, mkApp2 (xc "lam") t.e b.e, .lam s t.n b.n⟩
def T.pi (t b : T) : T := { x := .pi t.x b.x, e := mkApp2 (xc "pi") t.e b.e }
def T.lt (nd : Bool) (t v b : T) (s : String := "") : T := ⟨.lt nd t.x v.x b.x, mkApp4 (xc "lt") (toExpr nd) t.e v.e b.e, .lt s t.n v.n b.n⟩
def T.apps (f : T) (as : List T) : T := as.foldl T.app f
def ofX : X → T
  | .bv i => .bv i | .c n ls => .c n ls | .app f a => .app (ofX f) (ofX a) | .lam t b => .lam (ofX t) (ofX b)
  | .pi t b => .pi (ofX t) (ofX b) | .lt nd t v b => .lt nd (ofX t) (ofX v) (ofX b) | .nat k => .nat k

def xT : Expr := mkConst ``ExprSpec.X
def vT : Expr := mkConst ``ExprSpec.V
def U : Expr := mkConst ``UInt64
def U' : X := .c "UInt64" []
def tU : T := .c "UInt64"
def tNat : T := .c "Nat"
def listE (t : Expr) (l : List Expr) : Expr :=
  l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) t a r) (mkApp (mkConst ``List.nil [0]) t)
def vp (a b : Expr) : Expr := mkApp2 (mkConst ``ExprSpec.V.p) a b
def vw (a : Expr) : Expr := mkApp (mkConst ``ExprSpec.V.w) a
def vn (a : Expr) : Expr := mkApp (mkConst ``ExprSpec.V.n) a
def u64 (k : Nat) : Expr := mkApp (mkConst ``UInt64.ofNat) (mkRawNatLit k)
def rfl' (t a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) t a
def optV (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) vT v
def ev (s : String) (as : Array Expr) : Expr := mkAppN (mkConst (``ExprSpec.Ev ++ Name.mkSimple s)) as

/-- NANO_DIAG=FILE: the kernel checks a proof's parts one by one, smallest first; the last line of FILE is the part it does not get through -/
partial def diag (file : String) (n : Name) (e : Expr) : MetaM Unit := do
  let say (s : String) : IO Unit := do let h ← IO.FS.Handle.mk file .append; h.putStr s; h.flush
  match e with
  | .lam x t b _ => withLocalDeclD x t fun y => diag file n (b.instantiate1 y)
  | .app .. =>
    let as := e.getAppArgs
    for a in as do
      let a := a.consumeMData
      if a.isLambda || a.isApp then if a.getUsedConstants.any fun c => c.getPrefix == ``ExprSpec.Ev || c.getPrefix == ``ExprSpec.EvB || c == ``Trial.conv then diag file n a
    if e.getAppFn.isConst || e.getAppFn.isLambda then
      say s!"DIAG {n} {e.getAppFn.constName?} {(toString (← ppExpr (← inferType e))).length} "
      let t ← IO.monoMsNow
      let r := match Kernel.check (← getEnv) (← getLCtx) e with | .ok _ => "ok" | .error _ => "ERROR"
      say s!"{r} {(← IO.monoMsNow) - t} ms\n"
  | _ => return

def addThm (n : Name) (type value : Expr) : MetaM Unit := do
  if let some f := ← IO.getEnv "NANO_DIAG" then diag f n value
  -- not asynchronously: the kernel's answer is waited for
  try withTheReader Core.Context (fun c => { c with maxRecDepth := 1000000 }) <| withOptions (fun o => maxRecDepth.set (o.setBool `Elab.async false) 1000000) <| addDecl (.thmDecl { name := n, levelParams := [], type, value }) (forceExpose := true)
  catch e => throwError "nano_prove: the kernel refuses the proof `{n}` (a bug of the tool): {e.toMessageData}"


end ProofGen
