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

/-- the positions where the lexer puts a `;` (the body of a `let` that its line break ends); `[]` when every `let` has its `;` -/
def inserts (bytes : List UInt8) : List Nat :=
  match lexAll (bytes.length + 1) bytes with | some w => if LexSpec.bal w then [] else LaySpec.sites bytes | none => []

/-- the text in lexer chunks (text, steps, words): `lexChunk` steps each, or up to the next position in `ss`, where a new chunk must begin;
`off`: the position of `l` -/
partial def chunks (l : List UInt8) (off : Nat) (ss : List Nat) (acc : Array (List UInt8 × Nat × List UInt64)) : Option (Array (List UInt8 × Nat × List UInt64)) :=
  if l.isEmpty then (if ss.isEmpty then some acc else none) else do
    let ss := if ss.head? == some off then ss.tail else ss
    let rec go (k : Nat) (r : List UInt8) (n : Nat) (e : List UInt64) : Option (Nat × List UInt64 × List UInt8 × Nat) := do
      if k == lexChunk || r.isEmpty || ss.head? == some n then return (k, e, r, n)
      let (e1, r1) ← lexK 1 r
      go (k + 1) r1 (n + (r.length - r1.length)) (e ++ e1)
    let (k, e, r, n) ← go 0 l off []
    chunks r n ss (acc.push (l.take (n - off), k, e))
def chunksOf (bytes : List UInt8) := chunks bytes 0 (inserts bytes) #[]

/-- adds `nn.src` -/
def addSrc (nn : Name) (bytes : List UInt8) : MetaM Unit := do
  let L8 := toTypeExpr (List UInt8)
  let nil := toExpr ([] : List UInt8)
  let some cs := chunksOf bytes | throwError "nano_prove: the text does not lex"
  let mut tl := nil
  for i in [0:cs.size] do
    let j := cs.size - 1 - i
    let n := if j == 0 then nn ++ `src else nn ++ .mkSimple s!"src_{j}"
    addD n L8 (onto cs[j]!.1 tl); tl := mkConst n

/-- `emitXs nn.src = .ok table`; `thm` adds a theorem -/
def check (nn : Name) (bytes : List UInt8) (table : Expr) (thm : Name → Expr → Expr → MetaM Unit) : MetaM Expr := do
  let some w0 := lexAll (bytes.length + 1) bytes | throwError "nano_prove: lex"
  let bal := LexSpec.bal w0; let ss := inserts bytes
  let some w := lexN bytes | throwError "nano_prove: lex"
  let some ts := DsSpec.ds w | throwError "nano_prove: desugar"
  let some k := tokens ts | throwError "nano_prove: tokens"
  let some (ds, as) := pDefs (8 * k.length + 8) (k.length + 1) [] k | throwError "nano_prove: parse"
  let some cs := chunksOf bytes | throwError "nano_prove: lex"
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
  -- the same with the inserted `;` (only when a `let` has none): words, theorem, steps, positions left; and the length of the rest
  let LE := mkRawNatLit L; let nE (n : Nat) := mkRawNatLit n
  let mut vE := wE; let mut HS := mkApp (mkConst ``lxS_nil) LE; let mut fs := 0; let mut left := ss.reverse; let mut sE := toExpr ([] : List Nat)
  let mut len := 0; let mut hlen ← mkEqRefl (nE 0)
  for i in [0:cs.size] do
    let j := cs.size - 1 - i
    let (c, k, e) := cs[j]!
    let l := mkConst (if j == 0 then nn ++ `src else nm s!"src_{j}")
    let wj := nm s!"words_{j}"
    addD wj W (onto e wE)
    let eE := toExpr e; let kE := mkRawNatLit k
    let h ← byRun s!"lex_{j}" (← mkAppM ``lexK #[kE, l]) (← some' (← mkAppM ``Prod.mk #[eE, rest]))
    let hw ← mkEqRefl (mkConst wj)
    let g := k + f
    let pf := mkAppN (mkConst ``lx_step) #[kE, mkRawNatLit f, mkRawNatLit g, l, rest, eE, wE, mkConst wj, H, h, hw, ← mkEqRefl (mkRawNatLit g)]
    thm (nm s!"lx_{j}") (mkApp3 (mkConst ``Lx) (mkRawNatLit g) l (mkConst wj)) pf
    if !bal then
      let vj := nm s!"nlwords_{j}"; addD vj W (onto e vE)
      let gs := k + fs
      let pf := mkAppN (mkConst ``lxS_step) #[LE, kE, nE fs, nE gs, nE len, sE, l, rest, eE, vE, mkConst vj, HS, h, hlen, ← mkEqRefl tt, ← mkEqRefl (mkConst vj), ← mkEqRefl (nE gs)]
      thm (nm s!"nl_{j}") (mkAppN (mkConst ``LxS) #[LE, nE gs, sE, l, mkConst vj]) pf
      vE := mkConst vj; HS := mkConst (nm s!"nl_{j}"); fs := gs
      let len' := c.length + len
      let hl := mkAppN (mkConst ``len_app) #[toExpr c, rest, l, nE len, nE len', hlen, ← mkEqRefl l, ← mkEqRefl (nE len')]
      thm (nm s!"length_{j}") (← mkEq (← mkAppM ``List.length #[l]) (nE len')) hl
      len := len'; hlen := mkConst (nm s!"length_{j}")
      if left.head? == some (L - len) then
        let p := L - len
        let vj := nm s!"nlwords_{j}s"; addD vj W (onto [(13 : UInt64)] vE)
        let s' := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (nE p) sE
        let pf := mkAppN (mkConst ``lxS_put) #[LE, nE fs, nE (fs + 1), nE p, nE len, sE, l, vE, mkConst vj, HS, hlen, ← mkEqRefl tt, ← mkEqRefl (mkConst vj), ← mkEqRefl (nE (fs + 1))]
        thm (nm s!"nl_{j}s") (mkAppN (mkConst ``LxS) #[LE, nE (fs + 1), s', l, mkConst vj]) pf
        vE := mkConst vj; HS := mkConst (nm s!"nl_{j}s"); fs := fs + 1; sE := s'; left := left.tail
    H := mkConst (nm s!"lx_{j}"); f := g; rest := l; wE := mkConst wj
  unless left.isEmpty do throwError "nano_prove: a `;` position is not at a chunk's start"
  let d {α : Type} [ToExpr α] (s : String) (a : α) : MetaM Expr := do addD (nm s) (toTypeExpr α) (toExpr a); return mkConst (nm s)
  let hx := mkAppN (mkConst ``lex_ok) #[mkRawNatLit f, src, wE, H, ← mkEqRefl tt]
  let tsE ← d "tokenWords" ts; let kE ← d "tokens" k; let dsE ← d "heads" ds; let dwE ← d "headsInWords" (ds.map DefI.words); let asE ← d "bodies" as
  let hb ← byRun "balanced" (← mkAppM ``LexSpec.bal #[wE]) (toExpr bal)
  let w0E := wE; wE := if bal then wE else vE
  let hd ← byRun "desugars" (← mkAppM ``DsSpec.ds #[wE]) (← some' tsE)
  let ht ← byRun "tokenizes" (← mkAppM ``tokens #[tsE]) (← some' kE)
  let kl := k.length
  let hp ← byRun "parses" (← mkAppM ``pDefs #[mkNatLit (8 * kl + 8), mkNatLit (kl + 1), toExpr ([] : List DefI), kE]) (← some' (← mkAppM ``Prod.mk #[dsE, asE]))
  -- a byte is the word that holds it
  let hw ← byRun "headsAsWords" (← mkAppM ``List.map #[mkConst ``DefI.words, dsE]) dwE
  let hn ← byRun "numerals" (← mkAppM ``NumSpec.numOkP #[asE]) tt
  let he ← byRun "emits" (← mkAppM ``emitAll #[dwE, mkNatLit 0, asE,
    ← mkAppM ``Prod.mk #[← mkAppM ``sideLets #[kE], ← mkAppM ``sideNils #[kE]]]) (← some' table)
  -- the layout, chunk by chunk
  let NE ← d "srcNumber" N
  let hN ← byRun "srcNumber_eq" (← mkAppM ``num #[src]) NE
  let hL ← byRun "src_length" (← mkAppM ``List.length #[src]) LE
  let mut p := s0; let mut pE := mkConst ``s0; let mut i := 0; let mut hr : Option Expr := none; let mut hc : Option Expr := none
  let natL := mkApp (mkConst ``List [0]) (mkConst ``Nat); let mut hs : Option Expr := none; let mut found : List Nat := []
  while i < L do
    let c := min layChunk (L - i)
    let q := run N L c p; let qE ← d s!"scan_{i + c}" q
    let h ← byRun s!"layout_{i}" (mkAppN (mkConst ``run) #[NE, LE, mkRawNatLit c, pE]) qE
    let ty ← mkEq (mkAppN (mkConst ``run) #[NE, LE, mkRawNatLit (i + c), mkConst ``s0]) qE
    let hp0 := hr.getD h
    if let some h0 := hr then
      thm (nm s!"scans_{i}") ty (mkAppN (mkConst ``run_step) #[NE, LE, mkRawNatLit i, mkRawNatLit c, mkRawNatLit (i + c), mkConst ``s0, pE, qE, h0, h, ← mkEqRefl (mkRawNatLit (i + c))])
      hr := some (mkConst (nm s!"scans_{i}"))
    else hr := some h
    let cr (n i : Nat) := mkAppN (mkConst ``crN) #[NE, nE n, nE i]
    let h2 ← byRun s!"crlf_{i}" (cr c i) tt
    if let some h0 := hc then
      thm (nm s!"crlfs_{i}") (← mkEq (cr (i + c) 0) tt) (mkAppN (mkConst ``crN_step) #[NE, nE i, nE c, nE (i + c), h0, h2, ← mkEqRefl (nE (i + c))])
      hc := some (mkConst (nm s!"crlfs_{i}"))
    else hc := some h2
    if !bal then
      let s' := sitL N L c p; let sit (c : Nat) (p : Expr) := mkAppN (mkConst ``sitL) #[NE, LE, nE c, p]
      let h1 ← byRun s!"inserts_{i}" (sit c pE) (toExpr s')
      if let some h0 := hs then
        let u := found ++ s'
        thm (nm s!"insertsTo_{i + c}") (← mkEq (sit (i + c) (mkConst ``s0)) (toExpr u))
          (mkAppN (mkConst ``sit_step) #[NE, LE, nE i, nE c, nE (i + c), mkConst ``s0, pE, toExpr found, toExpr s', toExpr u, hp0, h0, h1, mkApp2 (mkConst ``Eq.refl [1]) natL (toExpr u), ← mkEqRefl (nE (i + c))])
        found := u; hs := some (mkConst (nm s!"insertsTo_{i + c}"))
      else found := s'; hs := some h1
    p := q; pE := qE; i := i + c
  let some hrF := hr | throwError "nano_prove: empty text"
  let hl := mkAppN (mkConst ``lay_ok) #[src, NE, LE, pE, hN, hL, hc.get!, hrF, ← mkEqRefl tt]
  let r ← mkEqRefl tt
  let hx := if bal then mkAppN (mkConst ``lexN_plain) #[src, w0E, hx, hb] else
    mkAppN (mkConst ``lexN_nl) #[nE fs, LE, src, w0E, wE, sE, hx, hb, mkAppN (mkConst ``sites_ok) #[src, NE, LE, toExpr found, hN, hL, hs.get!], hL, HS, r]
  return mkAppN (mkConst ``reads_of) #[src, wE, tsE, kE, dsE, dwE, asE, table, hx, hd, ht, hp, hw, r, hn, he, r, r, r, r, hl]
end TextCheck
