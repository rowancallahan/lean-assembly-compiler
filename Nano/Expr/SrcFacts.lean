/- Nano/Expr/SrcFacts: the kernel-checked facts about C's own source text `SrcGen.X0` (its words `SrcGen.W0`, tokens
`SrcGen.T0`, AST `Cert.PC.all`) that the desugar and numeral steps need: no `match`, no `let x := []`, no step clause
first, no `_`, no `with`, no `fun`, fewer than 2^24 words, only plain conditions, no operator form, no structure, no list that is built, a `;` for every `let`, NumSpec-valid numerals, no def named like a root name of Lean.  One module
for both users (SelfSrc: machine-independent; SelfC: RISC-V), so each check runs once and outside the two modules (Testing/notes/BUILD_SPEED.md).
ONE THEOREM PER DEF.  `W_k = w_k ++ W_(k+1)` (SrcLink/Chain), `w_k` the words of def k.  `Scan.one` does all checks at once on the words of one def; the kernel runs it with a variable for
the rest of the text, so nothing walks over more than one def, and the memory does not grow with C (1.6 GB, of which 1.4 GB are the imports; before, 12.4 GB at 773 defs).  The command `src_facts` states the theorems for all defs that it finds: no generated file. -/
import Lean.Elab.Command
import Nano.SelfHost.Cert.All
import Nano.SelfHost.SrcLink.Top
import Nano.Lexer.Scan
import Nano.Parser.NumSpec
import Nano.SelfHost.Cert.Num
namespace SrcFacts
open ParSpec Scan

/-- the scanner gets through the def with the words `w`, whatever comes after it; `Last`: when nothing comes -/
def One (w : List UInt64) : Prop := ∀ s, one (w.tail ++ 1 :: s) = some (1 :: s)
def Last (w : List UInt64) : Prop := one w.tail = some []
/-- `W` is good, starts with `def` and has at most `n` words -/
def Ok (W : List UInt64) (n : Nat) : Prop := Good W ∧ (W = 1 :: W.tail) ∧ W.length = n
theorem ok_last (w : List UInt64) (n : Nat) (h : Last w) (hw : w = 1 :: w.tail) (hl : w.length = n) (hG : Nat.ble (n + 1) G = true) : Ok w n := by
  refine ⟨?_, hw, hl⟩
  rw [hw]; exact good_def h good_nil (by rw [← hw, hl]; exact Nat.le_of_ble_eq_true hG)
theorem ok_cons (w W : List UInt64) (k n m : Nat) (h : One w) (hw : w = 1 :: w.tail) (hl : w.length = k) (hr : Ok W n) (hm : Nat.add k n = m) (hG : Nat.ble (m + 1) G = true) : Ok (w ++ W) m := by
  obtain ⟨h1, h2, h3⟩ := hr
  have l : (w ++ W).length = m := by rw [List.length_append, hl, h3]; exact hm
  have e : w ++ W = 1 :: (w.tail ++ W) := by conv => lhs; rw [hw]
                                             rfl
  refine ⟨?_, by rw [e]; rfl, l⟩
  have hG := Nat.le_of_ble_eq_true hG
  rw [← l, e] at hG; rw [e]
  have h := h W.tail; rw [← h2] at h
  exact good_def h h1 hG

/-- the state in front of a text -/
def s0 : Q := ⟨false, 0, [], [0], 0, 0, 0, false, [], SmlSpec.s0⟩
theorem of_ok {W : List UInt64} {n : Nat} (h : Ok W n) : Sc s0 (W.length + 1) W := h.1 s0 _ rfl (Nat.lt_succ_self _)
theorem len_ok {W : List UInt64} {n : Nat} (h : Ok W n) (hn : Nat.blt n (2 ^ 24) = true) : W.length < 2 ^ 24 := h.2.2 ▸ Nat.le_of_ble_eq_true hn
theorem bal_ok {W : List UInt64} (h : Sc s0 (W.length + 1) W) (hl : W.length < 2 ^ 24) : LexSpec.bal W = true := h.ba 0 16777216 hl

theorem bare_ok {W : List UInt64} (h : Sc s0 (W.length + 1) W) : BldSpec.anyBare (W.length + 1) W = false := anyBare_no _ _ _ _ _ _ h.bb (Nat.lt_succ_self _)

open Lean Meta Elab Command in
/-- for every def k of C, from the last one on: `one_k : One w_k` and `ok_k : Ok W_k n`, n the number of words.  Each proof is `rfl` for the kernel alone; the last theorem is `ok0` -/
elab "src_facts" : command => liftTermElabM <| withOptions (Elab.async.set · false) do   -- one after the other: side by side they need 7 GB
  let w (k : Nat) := .str `SrcGen s!"w{k}"
  let mut N := 0
  while (← getEnv).contains (w N) do N := N + 1
  let U := mkConst ``UInt64; let L := mkApp (mkConst ``List [0]) U
  let thm (n : Name) (t p : Expr) := addDecl (.thmDecl { name := `SrcFacts ++ n, levelParams := [], type := t, value := p })
  let refl (t a : Expr) := mkApp2 (mkConst ``Eq.refl [1]) t a
  let cons1 (r : Expr) := mkApp3 (mkConst ``List.cons [0]) U (toExpr (1 : UInt64)) r
  let oL := mkApp (mkConst ``Option [0]) L
  let some' (r : Expr) := mkApp2 (mkConst ``Option.some [0]) L r
  let yes := refl (mkConst ``Bool) (mkConst ``Bool.true)
  let mut n := 0
  for i in [0:N] do
    let k := N - 1 - i
    let wk := mkConst (w k)
    let len := (← (unsafe evalConst (List UInt64) (w k) : TermElabM (List UInt64))).length
    let hw := refl L (cons1 (mkApp2 (mkConst ``List.tail [0]) U wk)); let hl := refl (mkConst ``Nat) (mkRawNatLit len)
    if i = 0 then
      thm (.mkSimple s!"one{k}") (mkApp (mkConst ``Last) wk) (refl oL (some' (mkApp (mkConst ``List.nil [0]) U)))
      n := len
      thm (.mkSimple s!"ok{k}") (mkApp2 (mkConst ``Ok) (mkConst (.str `SrcGen s!"W{k}")) (mkRawNatLit n))
        (mkAppN (mkConst ``ok_last) #[wk, mkRawNatLit n, mkConst (.str `SrcFacts s!"one{k}"), hw, hl, yes])
    else
      thm (.mkSimple s!"one{k}") (mkApp (mkConst ``One) wk) (.lam `s L (refl oL (some' (cons1 (.bvar 0)))) .default)
      let m := len + n
      thm (.mkSimple s!"ok{k}") (mkApp2 (mkConst ``Ok) (mkConst (.str `SrcGen s!"W{k}")) (mkRawNatLit m))
        (mkAppN (mkConst ``ok_cons) #[wk, mkConst (.str `SrcGen s!"W{k+1}"), mkRawNatLit len, mkRawNatLit n, mkRawNatLit m, mkConst (.str `SrcFacts s!"one{k}"), hw, hl,
          mkConst (.str `SrcFacts s!"ok{k+1}"), refl (mkConst ``Nat) (mkRawNatLit m), yes])
      n := m
  logInfo m!"src_facts: {N} defs, {n} words"
src_facts

/-- all of C's text: every check -/
theorem all : Sc s0 (SrcGen.W0.length + 1) SrcGen.W0 := of_ok ok0

/-- C's own text has no `match`, `with` -/
theorem noMatch : DsSpec.noMatch (SrcGen.W0.length + 1) SrcGen.W0 = true := all.ma
/-- C's own text has no `let x := []` -/
theorem noNil : DsSpec.noNilLet (SrcGen.W0.length + 1) SrcGen.W0 = true := all.ni
/-- C's own loops have their zero clause first -/
theorem noSwap : DsSpec.noSwap (SrcGen.W0.length + 1) SrcGen.W0 false = true := all.sw
/-- C's own text has no `_` -/
theorem noWild : DsSpec.noWild (SrcGen.W0.length + 1) SrcGen.W0 = true := all.wi
theorem len : SrcGen.W0.length < 2 ^ 24 := len_ok ok0 rfl
/-- C's own text does not use `Bytes` -/
theorem noByt : BytSpec.has (SrcGen.W0.length + 1) SrcGen.W0 = false := all.bt
theorem start : StrSpec.start SrcGen.W0 = true := by decide +kernel
/-- C's own text has no constant text -/
theorem noTxt : StrSpec.has (SrcGen.W0.length + 1) SrcGen.W0 = false := all.tx
/-- C's own text has no small form (`SmlSpec`) -/
theorem noSml : SmlSpec.noSml (SrcGen.W0.length + 1) SmlSpec.s0 SrcGen.W0 = true := all.sm
/-- C's own text has only plain conditions (`<`, `==`) and no condition token -/
theorem noRw : DsSpec.noRw (SrcGen.W0.length + 1) SrcGen.W0 = true := all.rw
/-- C's own text has no comparison as a value: comparisons occur only in the conditions of `if` -/
theorem noVal : ValSpec.noVal (SrcGen.W0.length + 1) SrcGen.W0 [0] 0 = true := all.va
/-- C's own text has no prefix operator -/
theorem noOp : OpSpec.noOp (SrcGen.W0.length + 1) SrcGen.W0 [] = true := all.op
/-- C's own defs are plain: no `fun`, no equations on names, no constructor name or repeated name in a pattern -/
theorem noFun : FunSpec.chk (SrcGen.W0.length + 1) SrcGen.W0 0 1 = 1 := all.fu
/-- C's numerals mean what Lean's mean (NumSpec on its AST): checked in generated parts of 64 defs (Cert/Num*.lean,
gen_cert.py), which grow with C by themselves -/
theorem num : NumSpec.numOkP Cert.PC.all = true := Cert.num_ok
/-- C's own text has no `let x : UInt64 :=`, no `let x : Nat :=` and no `let x : UInt8 :=` -/
theorem noAsc : AscSpec.noAsc AscSpec.IDN (SrcGen.W0.length + 1) SrcGen.W0 = true ∧ AscSpec.noAsc AscSpec.IDK (SrcGen.W0.length + 1) SrcGen.W0 = true ∧ AscSpec.noAsc AscSpec.IDB (SrcGen.W0.length + 1) SrcGen.W0 = true ∧ AscSpec.noAsc AscSpec.IDW (SrcGen.W0.length + 1) SrcGen.W0 = true := ⟨all.a1, all.a2, all.a3, all.a4⟩
/-- C's own text has no conversion -/
theorem noDot8 : BldSpec.dot8 (SrcGen.W0.length + 1) SrcGen.W0 = SrcGen.W0 := all.d8
/-- C's own text has a `;` for every `let` -/
theorem bal : LexSpec.bal SrcGen.W0 = true := bal_ok all len
/-- no def of C is named like a root name of Lean (NameSpec): every def name is one character or has a digit or `_` second, `NameSpec.short`, which no root name is -/
theorem names : NameSpec.namesOk SrcGen.W0 = true := NameSpec.namesOk_short all.na
/-- C's own text has no structure, no brace or `⟨ ⟩` and no `x.f` -/
theorem noTy : TypSpec.noTy (SrcGen.W0.length + 1) SrcGen.W0 = true := all.ty
/-- C's own text does not use `Option` -/
theorem noOpt : DotSpec.hasOpt (SrcGen.W0.length + 1) SrcGen.W0 = false := all.ot
/-- C's own text builds no list (`BldSpec`) -/
theorem noBld : BldSpec.has 0 (SrcGen.W0.length + 1) SrcGen.W0 = false ∧ BldSpec.anyBare (SrcGen.W0.length + 1) SrcGen.W0 = false := ⟨all.bh, bare_ok all⟩
end SrcFacts
