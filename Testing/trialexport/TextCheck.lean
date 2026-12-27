/- TRIAL: the kernel proof of `ExprSpec.emitXs src = .ok table` for one text (theorems in TextFast.lean): every stage's result is computed by
the compiled stage, written out as a def, and the kernel checks `stage input = result` by running the stage.  The lexer and the layout scan go
in chunks, one theorem each, so that the kernel's memory is freed in between. -/
import Lean
import TextFast
namespace TextCheck
open Lean Meta ParSpec ExprSpec TextFast

deriving instance ToExpr for Tok
deriving instance ToExpr for Sh
deriving instance ToExpr for Ps
deriving instance ToExpr for DefI
deriving instance ToExpr for LaySpec.St
partial def ndE : Nd → Expr
  | .const v => mkApp (mkConst ``Nd.const) (toExpr v)
  | .loc s w => mkApp2 (mkConst ``Nd.loc) (toExpr s) (toExpr w)
  | .bin o a b => mkApp3 (mkConst ``Nd.bin) (toExpr o) (ndE a) (ndE b)
  | .ite c a b t e => mkApp5 (mkConst ``Nd.ite) (toExpr c) (ndE a) (ndE b) (ndE t) (ndE e)
  | .letE s w v b => mkApp4 (mkConst ``Nd.letE) (toExpr s) (toExpr w) (ndE v) (ndE b)
  | .pair cs => mkApp (mkConst ``Nd.pair) (l cs)
  | .call i as => mkApp2 (mkConst ``Nd.call) (toExpr i) (l as)
  | .prim i as => mkApp2 (mkConst ``Nd.prim) (toExpr i) (l as)
  | .loop z s => mkApp2 (mkConst ``Nd.loop) (ndE z) (ndE s)
  | .cont e => mkApp (mkConst ``Nd.cont) (ndE e)
where l (cs : List Nd) : Expr := cs.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nd) (ndE a) r) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nd))
instance : ToExpr Nd := ⟨ndE, mkConst ``Nd⟩
deriving instance ToExpr for DefA

/-- lexer steps and scan steps per chunk -/
def lexChunk : Nat := 40
def layChunk : Nat := 200

/-- `xs` in front of the list `tl` -/
def onto {α : Type} [ToExpr α] (xs : List α) (tl : Expr) : Expr :=
  xs.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) (toTypeExpr α) (toExpr a) r) tl

def addD (n : Name) (ty v : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type := ty, value := v, hints := .abbrev, safety := .safe })

/-- the texts from each lexer chunk on, as defs `nn.src_j` (`nn.src` is the whole text); returns the chunks (text, steps, words) -/
partial def chunks (l : List UInt8) (acc : Array (List UInt8 × List UInt64)) : Option (Array (List UInt8 × List UInt64)) :=
  if l.isEmpty then some acc else do
    let (e, r) ← lexK lexChunk l
    chunks r (acc.push (l.take (l.length - r.length), e))

/-- adds `nn.src` -/
def addSrc (nn : Name) (bytes : List UInt8) : MetaM Unit := do
  let L8 := toTypeExpr (List UInt8)
  let nil := toExpr ([] : List UInt8)
  let some cs := chunks bytes #[] | throwError "nano_prove: the text does not lex"
  let mut tl := nil
  for i in [0:cs.size] do
    let j := cs.size - 1 - i
    let n := if j == 0 then nn ++ `src else nn ++ .mkSimple s!"src_{j}"
    addD n L8 (onto cs[j]!.1 tl); tl := mkConst n

/-- `emitXs nn.src = .ok table` (`none`: a `let` without `;`, which this check does not cover); `thm` adds a theorem -/
def check (nn : Name) (bytes : List UInt8) (table : Expr) (thm : Name → Expr → Expr → MetaM Unit) : MetaM (Option Expr) := do
  let some w := lexAll (bytes.length + 1) bytes | throwError "nano_prove: lex"
  unless LexSpec.bal w do return none
  let some ts := DsSpec.ds w | throwError "nano_prove: desugar"
  let some k := tokens ts | throwError "nano_prove: tokens"
  let some (ds, as) := pDefs (8 * k.length + 8) (k.length + 1) [] k | throwError "nano_prove: parse"
  let some cs := chunks bytes #[] | throwError "nano_prove: lex"
  let N := num bytes; let L := bytes.length
  let nm (s : String) := nn ++ .mkSimple s
  let W := toTypeExpr (List UInt64)
  let src := mkConst (nn ++ `src)
  -- `l = r` by running `l`
  let byRun (n : String) (l r : Expr) : MetaM Expr := do
    let t ← IO.monoMsNow; let e ← mkEq l r; let t1 ← IO.monoMsNow; thm (nm n) e (← mkEqRefl l)
    if (← IO.getEnv "NANO_TIME").isSome then IO.eprintln s!"TIME {n} {t1 - t} {(← IO.monoMsNow) - t1}"
    return mkConst (nm n)
  let some' (e : Expr) := mkAppM ``some #[e]
  let tt := toExpr true
  -- the words, chunk by chunk from the end
  let mut wE := toExpr ([] : List UInt64); let mut f := 0
  let mut H := mkApp (mkConst ``lx_nil) (mkRawNatLit 0)
  let mut rest := toExpr ([] : List UInt8)
  for i in [0:cs.size] do
    let j := cs.size - 1 - i
    let (_, e) := cs[j]!
    let l := mkConst (if j == 0 then nn ++ `src else nm s!"src_{j}")
    let wj := nm s!"words_{j}"
    addD wj W (onto e wE)
    let eE := toExpr e; let kE := mkRawNatLit lexChunk
    let h ← byRun s!"lex_{j}" (← mkAppM ``lexK #[kE, l]) (← some' (← mkAppM ``Prod.mk #[eE, rest]))
    let hw ← mkEqRefl (mkConst wj)
    let g := lexChunk + f
    let pf := mkAppN (mkConst ``lx_step) #[kE, mkRawNatLit f, mkRawNatLit g, l, rest, eE, wE, mkConst wj, H, h, hw, ← mkEqRefl (mkRawNatLit g)]
    thm (nm s!"lx_{j}") (mkApp3 (mkConst ``Lx) (mkRawNatLit g) l (mkConst wj)) pf
    H := mkConst (nm s!"lx_{j}"); f := g; rest := l; wE := mkConst wj
  let d {α : Type} [ToExpr α] (s : String) (a : α) : MetaM Expr := do addD (nm s) (toTypeExpr α) (toExpr a); return mkConst (nm s)
  let hx := mkAppN (mkConst ``lex_ok) #[mkRawNatLit f, src, wE, H, ← mkEqRefl tt]
  let tsE ← d "tokenWords" ts; let kE ← d "tokens" k; let dsE ← d "heads" ds; let asE ← d "bodies" as
  let hb ← byRun "balanced" (← mkAppM ``LexSpec.bal #[wE]) tt
  let hd ← byRun "desugars" (← mkAppM ``DsSpec.ds #[wE]) (← some' tsE)
  let ht ← byRun "tokenizes" (← mkAppM ``tokens #[tsE]) (← some' kE)
  let kl := k.length
  let hp ← byRun "parses" (← mkAppM ``pDefs #[mkNatLit (8 * kl + 8), mkNatLit (kl + 1), toExpr ([] : List DefI), kE]) (← some' (← mkAppM ``Prod.mk #[dsE, asE]))
  let hn ← byRun "numerals" (← mkAppM ``NumSpec.numOkP #[asE]) tt
  let he ← byRun "emits" (← mkAppM ``emitAll #[dsE, toExpr (as.map (·.kind)), toExpr (as.map (·.nres)), mkNatLit 0, asE,
    ← mkAppM ``Prod.mk #[← mkAppM ``sideLets #[kE], ← mkAppM ``sideNils #[kE]]]) (← some' table)
  -- the layout, chunk by chunk
  let NE ← d "srcNumber" N; let LE := mkRawNatLit L
  let hN ← byRun "srcNumber_eq" (← mkAppM ``num #[src]) NE
  let hL ← byRun "src_length" (← mkAppM ``List.length #[src]) LE
  let mut p := s0; let mut pE := mkConst ``s0; let mut i := 0; let mut hr : Option Expr := none
  while i < L do
    let c := min layChunk (L - i)
    let q := run N L c p; let qE ← d s!"scan_{i + c}" q
    let h ← byRun s!"layout_{i}" (mkAppN (mkConst ``run) #[NE, LE, mkRawNatLit c, pE]) qE
    let ty ← mkEq (mkAppN (mkConst ``run) #[NE, LE, mkRawNatLit (i + c), mkConst ``s0]) qE
    if let some h0 := hr then
      thm (nm s!"scans_{i}") ty (mkAppN (mkConst ``run_step) #[NE, LE, mkRawNatLit i, mkRawNatLit c, mkRawNatLit (i + c), mkConst ``s0, pE, qE, h0, h, ← mkEqRefl (mkRawNatLit (i + c))])
      hr := some (mkConst (nm s!"scans_{i}"))
    else hr := some h
    p := q; pE := qE; i := i + c
  let some hrF := hr | throwError "nano_prove: empty text"
  let hl := mkAppN (mkConst ``lay_ok) #[src, NE, LE, pE, hN, hL, hrF, ← mkEqRefl tt]
  let r := mkEqRefl tt
  return some (mkAppN (mkConst ``reads_of) #[src, wE, tsE, kE, dsE, asE, table, hx, hb, hd, ht, hp, ← r, hn, he, ← r, ← r, ← r, ← r, hl])
end TextCheck
