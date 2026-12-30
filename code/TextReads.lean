-- SPDX-License-Identifier: GPL-2.0-only
import TextCheck
/-! # nano reads a long text as this program, checked by the kernel
nano's proof tool checks each stage of nano's reader by running it in the kernel. Its stage `desugars` is one theorem for 18 passes, and for a text of 20 KB that takes more than 15 GB. Here each pass is a theorem with its result written out, and `ds_of` puts them together; every other stage is the tool's own. -/
namespace TextReads
open Lean Meta Elab DsSpec
theorem ds_of {w a b c d e f g h i j k l m n o p q t : List UInt64} (h0 : first w = true) (h1 : PropSpec.props w = some a) (h2 : frame (a.length + 1) a 0 [] = some b) (h3 : DotSpec.dots b = some c) (h4 : PrjSpec.prj c = some d) (h5 : OpSpec.ops d = some e)
    (h6 : FunSpec.fnDs e = some f) (h7 : ctrDs f = some g) (h8 : PipeSpec.pipe g = some h) (h9 : ValSpec.vals h = some i) (h10 : cmpDs i = some j) (h11 : ds0 j = some k) (h12 : dsS k = some l) (h13 : dsW l = some m)
    (h14 : holes (m.length + 1) m 0 = some n) (h15 : AscSpec.dsA n = some o) (h16 : NameSpec.keep o = some p) (h17 : TypSpec.tyDs p = some q) (h18 : BytSpec.byts q = some t) : ds w = some t := by
  simp only [ds, dsN, dsF, dsM, dsQ, h0, ite_true, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, Option.bind_some]
/-- the passes in their order, each as it stands in `ds_of` -/
def passes : List (String × Expr × (List UInt64 → Option (List UInt64))) :=
  let f (n : Name) := mkConst n
  let W := toTypeExpr (List UInt64)
  let more (x : Expr) := mkNatAdd (mkApp2 (mkConst ``List.length [0]) (toTypeExpr UInt64) x) (mkNatLit 1)
  [("props", f ``PropSpec.props, PropSpec.props), ("frame", .lam `x W (mkApp4 (f ``frame) (more (.bvar 0)) (.bvar 0) (mkNatLit 0) (toExpr ([] : List (List UInt64)))) .default, fun t => frame (t.length + 1) t 0 []),
   ("dots", f ``DotSpec.dots, DotSpec.dots), ("prj", f ``PrjSpec.prj, PrjSpec.prj), ("ops", f ``OpSpec.ops, OpSpec.ops), ("fnDs", f ``FunSpec.fnDs, FunSpec.fnDs), ("ctrDs", f ``ctrDs, ctrDs), ("pipe", f ``PipeSpec.pipe, PipeSpec.pipe),
   ("vals", f ``ValSpec.vals, ValSpec.vals), ("cmpDs", f ``cmpDs, cmpDs), ("ds0", f ``ds0, ds0), ("dsS", f ``dsS, dsS), ("dsW", f ``dsW, dsW),
   ("holes", .lam `x W (mkApp3 (f ``holes) (more (.bvar 0)) (.bvar 0) (mkNatLit 0)) .default, fun t => holes (t.length + 1) t 0), ("dsA", f ``AscSpec.dsA, AscSpec.dsA), ("keep", f ``NameSpec.keep, NameSpec.keep), ("tyDs", f ``TypSpec.tyDs, TypSpec.tyDs), ("byts", f ``BytSpec.byts, BytSpec.byts)]
def add (n : Name) (t p : Expr) : MetaM Unit := addDecl (.thmDecl { name := n, levelParams := [], type := t, value := p })
/-- `text_is_read N "FILE"`, after `nano_prove` with NANO_TEXT=skip: the theorem `N.reads`, that nano reads `N.src`, the bytes of FILE, as `N.table` -/
elab "text_is_read" n:ident file:str : command => Command.liftTermElabM do
  let nn := n.getId; let bytes := (← IO.FS.readBinFile file.getString).toList
  let r ← TextCheck.check nn bytes (mkConst (nn ++ `table)) fun name t p => do
    if name != nn ++ `desugars then add name t p else
    let some (_, l, r) := t.eq? | throwError "desugars: {t}"
    let some w := ExprSpec.lexN bytes | throwError "lex"
    let mut x := w; let mut xE := l.appArg!; let mut hs : Array Expr := #[]; let mut xs := #[xE]
    let e ← mkEq (mkApp (mkConst ``first) xE) (mkConst ``Bool.true); add (nn ++ `begins) e (← mkEqRefl (mkConst ``Bool.true)); hs := hs.push (mkConst (nn ++ `begins))
    for (s, fE, f) in passes do
      let some y := f x | throwError "{s} refuses the text"
      let yE ← if s == "byts" then pure r.appArg! else do TextCheck.addD (nn ++ .mkSimple s!"after_{s}") (toTypeExpr (List UInt64)) (toExpr y); pure (mkConst (nn ++ .mkSimple s!"after_{s}"))
      let e ← mkEq (fE.beta #[xE]) (← mkAppM ``some #[yE])
      add (nn ++ .mkSimple s!"pass_{s}") e (← mkEqRefl e.appArg!); hs := hs.push (mkConst (nn ++ .mkSimple s!"pass_{s}")); x := y; xE := yE; xs := xs.push yE
    add name t (mkAppN (mkConst ``ds_of) (xs ++ hs))
  add (nn ++ `reads) (← inferType r) r
end TextReads
