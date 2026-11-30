import ConLeche.Cached.Installed
import Stuck
open ConLeche
/-! CLOSE-A §6: Lean's kernel evaluates con-leche's `Cached.checkDecls` on a 3-declaration export (tinyk.ndjson,
given here as the parsed `Array Declaration`, printed by K2.lean). -/
def okB : Except (CheckError × Nat) Env → Bool | .ok _ => true | .error _ => false
def ds : Array Declaration :=
  #[ConLeche.Declaration.defnDecl
      { name := ConLeche.Name.str (ConLeche.Name.anonymous) "T",
        levelParams := [],
        type := ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.succ (ConLeche.Level.zero))) }
      (ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.zero)))
      (ConLeche.ReducibilityHint.regular 1),
    ConLeche.Declaration.thmDecl
      { name := ConLeche.Name.str (ConLeche.Name.anonymous) "idP",
        levelParams := [],
        type := ConLeche.Expr.forallE
                  (ConLeche.Expr.sort (ConLeche.Level.zero))
                  (ConLeche.Expr.forallE (ConLeche.Expr.bvar 0) (ConLeche.Expr.bvar 1) { pw := ConLeche.PropWhen.never })
                  { pw := ConLeche.PropWhen.never } }
      (ConLeche.Expr.lam
        (ConLeche.Expr.sort (ConLeche.Level.zero))
        (ConLeche.Expr.lam (ConLeche.Expr.bvar 0) (ConLeche.Expr.bvar 0) { pw := ConLeche.PropWhen.never })
        { pw := ConLeche.PropWhen.never }),
    ConLeche.Declaration.defnDecl
      { name := ConLeche.Name.str (ConLeche.Name.anonymous) "K",
        levelParams := [],
        type := ConLeche.Expr.forallE
                  (ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.zero)))
                  (ConLeche.Expr.forallE
                    (ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.zero)))
                    (ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.zero)))
                    { pw := ConLeche.PropWhen.never })
                  { pw := ConLeche.PropWhen.never } }
      (ConLeche.Expr.lam
        (ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.zero)))
        (ConLeche.Expr.lam
          (ConLeche.Expr.sort (ConLeche.Level.succ (ConLeche.Level.zero)))
          (ConLeche.Expr.bvar 1)
          { pw := ConLeche.PropWhen.never })
        { pw := ConLeche.PropWhen.never })
      (ConLeche.ReducibilityHint.regular 1)]
#eval okB (Cached.checkDecls .verified natOpPinSets ds)
run_meta stuck (Lean.mkApp (Lean.mkConst ``okB) (Lean.mkApp3 (Lean.mkConst ``ConLeche.Cached.checkDecls) (Lean.mkConst ``ConLeche.CheckMode.verified) (Lean.mkConst ``ConLeche.natOpPinSets) (Lean.mkConst ``ds)))
set_option maxRecDepth 100000 in
theorem k1 : okB (Cached.checkDecls .verified natOpPinSets ds) = true := by decide +kernel
