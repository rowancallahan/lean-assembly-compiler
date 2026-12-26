/- Nano/Enum/EnumSpec: PROTOTYPE SPECIFICATION of tag-only enums (FEATURE_BLOCKERS #4, DECISIONS_TYPES (b) option B1;
Testing/notes/PROTO_ENUM.md).  NOT part of the compiler C and of no headline theorem: no stage of C implements it yet.

    inductive Color where | red | green | blue  [deriving BEq, DecidableEq, Repr]
    Color.red                                    (an expression)
    match c with | .red => a | Color.green => b | .blue => d      (every constructor once, or a final `| _ =>`)

Three parts, each a function, composed in `emitXsE`:
* `lexE`: `LexSpec.step` plus the dot (`stepE`): `52` after an identifier that a `.` and a name start follow without a
  space (`Color.red`), `53` for a `.` that does not follow a word and is followed by a name start (`.red`).  It also
  returns the LAYOUT VIEW of the text: declarations `inductive …` blanked (Lean checks no column inside one), `.` → `_`
  (so `Color.red` / `.red` are one name for `LaySpec.layOk`); columns are kept.
* `lower vw`: token words → token words in today's language (input of `DsSpec.ds`).  A declaration becomes one constant
  def per constructor, `def Color$red : UInt64 := 0` (`$`: no Lean text spells the name); the type name becomes
  `UInt64`; `Color.red` the constant in parentheses, `( Color$red )` (an expression only: a bare name could be read as
  a binder in `let`, a parameter list or a fuel def's arm); a constructor arm `| .c =>` the literal arm `| i =>`, the arm of the
  last constructor still missing `| _ =>`.  `DsSpec.ds` then turns the match into the `if μ == i` chain, rejects a
  match that is not closed (a missing constructor) and an arm after the closing one.
* NOMINAL TYPING without a new `ParSpec` type: enum `k` is well typed iff the program still parses when `k` alone is
  made abstract (`vw = some k`: its type is `Buf`, its constructors `bnew`, a match on it reads `bsize (scrutinee)`),
  and the all-`UInt64` lowering parses.  A value of enum `k` meeting a `UInt64`, another enum, a numeral, an operator,
  `==`, `<` or a shift fails in view `k`; meeting a real `Buf` fails in the all-`UInt64` view.

Narrower than Lean (deliberately): `where` is required; constructors without fields only; no `==` on enum values (so
`deriving` adds nothing nano can use); `.c` only as a pattern; no variable or tuple pattern in an enum match; a
constructor name is small letters, digits, `_` and not a name Lean generates (`ctorOk`); the enum name is no root
name of Lean's `Init` (`leanRoots`). -/
import Nano.Expr.ExprSpec
namespace EnumSpec
open DsSpec (splitTok MATCH WITH WILD)

/-! ## lexing: the dot, and the layout view -/

/-- a byte that can start a name -/
def wstart (b : UInt8) : Bool := LexSpec.isW b && !LexSpec.isD b

/-- `LexSpec.step` with the dot rule -/
def stepE : List UInt8 → Option (List UInt64 × List UInt8)
  | 46 :: r => if (r.head?.map wstart).getD false then some ([53], r) else none
  | l => (LexSpec.step l).bind fun (e, r) =>
    match r with
    | 46 :: r' =>
      if ((l.take (l.length - r.length)).getLast?.map LexSpec.isW).getD false then
        (if e.head? = some 14 ∧ (r'.head?.map wstart).getD false then some (e ++ [52], r') else none)
      else some (e, r)
    | _ => some (e, r)

/-- the identifier token of an ASCII word -/
def idOf (s : String) : List UInt64 := 14 :: (s.toUTF8.toList.flatMap fun b => [1, b.toUInt64]) ++ [0]
def INDUCTIVE : List UInt64 := idOf "inductive"
def WHERE : List UInt64 := idOf "where"
def DERIVING : List UInt64 := idOf "deriving"

/-- consumed text that Lean skips inside a declaration: whitespace, a dash-dash line, a plain block comment -/
def plainTrivia : List UInt8 → Bool
  | 32 :: _ => true | 10 :: _ => true | 13 :: _ => true
  | 45 :: 45 :: _ => true
  | 47 :: 45 :: c :: _ => c != 45 && c != 33
  | _ => false

/-- the lexer loop: token words and the layout view; `ind`: inside an `inductive` declaration -/
def lexA : Nat → List UInt8 → Bool → List UInt64 → List UInt8 → Option (List UInt64 × List UInt8)
  | _, [], _, acc, lv => some (acc.reverse, lv.reverse)
  | 0, _, _, _, _ => none
  | f + 1, l, ind, acc, lv => (stepE l).bind fun (e, r) =>
    let cons := l.take (l.length - r.length)
    let ind' := e == INDUCTIVE ||
      (ind && (if e == [] then plainTrivia cons else !(e == [1] || e.head? == some 48 || e.head? == some 49 ||
        e.head? == some 50 || e.head? == some 51)))
    let out := if ind' && e != [] then cons.map fun b => if b == 10 || b == 13 then b else 32
      else cons.map fun b => if b == 46 then 95 else b
    lexA f r ind' (e.reverse ++ acc) (out.reverse ++ lv)

def lexE (src : List UInt8) : Option (List UInt64 × List UInt8) := lexA (src.length + 1) src false [] []

/-! ## the lowering -/

/-- the tokens of a word list -/
def toksOf : Nat → List UInt64 → Option (List (List UInt64))
  | _, [] => some []
  | 0, _ => none
  | f + 1, ws => (splitTok ws).bind fun (a, r) => (toksOf f r).map (a :: ·)

def isId (a : List UInt64) : Bool := a.head? == some 14

/-- an enum: its name and constructor names (identifier tokens) -/
structure En where
  name : List UInt64
  ctors : List (List UInt64)

/-- the bytes of an identifier token -/
def idBytes (a : List UInt64) : List UInt64 := (a.drop 1).filter (· != 1) |>.dropLast

/-- small-letter words Lean 4.35.0-rc3 does not take as a constructor name: `rec` (generated in the type's namespace) and
the declaration modifiers.  Found by trying every small-letter token of Lean's token table (192 with `import Lean`) and
Lean's generated names as a constructor, a `.c` pattern and a `T.c` term (PROTO_ENUM.md) -/
def ctorBad : List String := ["rec", "meta", "noncomputable", "nonrec", "partial", "private", "protected", "public",
  "unsafe"]

/-- a constructor name nano accepts: starts with a small letter; small letters, digits, `_`; not in `ctorBad` -/
def ctorOk (c : List UInt64) : Bool :=
  let b := idBytes c
  isId c && (b.head?.map fun x => decide (97 ≤ x ∧ x ≤ 122)).getD false &&
    b.all (fun x => decide ((97 ≤ x ∧ x ≤ 122) ∨ (48 ≤ x ∧ x ≤ 57) ∨ x = 95)) && !(ctorBad.map idOf).contains c

/-- the capitalised root names of Lean 4.35.0-rc3 with `import Init` (the first component of every constant: 261 names,
Testing/nano/enum/roots.lean prints them), its capitalised keywords (`Type Sort Prop StateRefT`) and the prelude's `Buf`.
An enum with another name declares only new constants (`N`, `N.c`, `N.rec`, …) -/
def leanRoots : List String := [
  "Acc", "Add", "Alternative", "And", "AndOp", "AndThen", "Append", "Applicative", "Array", "BEq", "BaseIO", "Bind",
  "BitVec", "Bool", "Break", "BreakT", "Buf", "ByteArray", "Char", "Classical", "Coe", "CoeDep", "CoeFun", "CoeHTC",
  "CoeHTCT", "CoeHead", "CoeOTC", "CoeOut", "CoeSort", "CoeT", "CoeTC", "CoeTail", "Complement", "Continue",
  "ContinueT", "Decidable", "DecidableEq", "DecidableLE", "DecidableLT", "DecidablePred", "DecidableRel",
  "DerivingHelpers", "Div", "DoResultBC", "DoResultPR", "DoResultPRBC", "DoResultSBC", "Dvd", "Dyadic", "Dynamic",
  "EIO", "EST", "EStateM", "EarlyReturn", "EarlyReturnT", "Empty", "EmptyCollection", "Eq", "EquivBEq",
  "Equivalence", "Erased", "Except", "ExceptCpsT", "ExceptT", "Exists", "False", "Fin", "Float", "Float32",
  "FloatArray", "ForIn", "ForIn'", "ForInStep", "ForM", "Function", "Functor", "GE", "GT", "GetElem", "HAdd",
  "HAnd", "HAndThen", "HAppend", "HDiv", "HEq", "HMod", "HMul", "HOr", "HOrElse", "HPow", "HSMul", "HShiftLeft",
  "HShiftRight", "HSub", "HXor", "HasEquiv", "HasSSubset", "HasSubset", "Hashable", "HomogeneousPow", "IO", "ISize",
  "Id", "Iff", "Inhabited", "Insert", "Int", "Int16", "Int32", "Int64", "Int8", "IntCast", "Inter", "Inv",
  "InvImage", "LE", "LT", "LawfulApplicative", "LawfulBEq", "LawfulFunctor", "LawfulGetElem", "LawfulHashable",
  "LawfulMonad", "LawfulMonadAttach", "LawfulMonadLift", "LawfulMonadLiftT", "LawfulSingleton", "Lean", "List",
  "ListSlice", "MProd", "Max", "Membership", "Min", "Mod", "Monad", "MonadAttach", "MonadControl", "MonadControlT",
  "MonadEval", "MonadEvalT", "MonadExcept", "MonadExceptOf", "MonadFinally", "MonadFunctor", "MonadFunctorT",
  "MonadLift", "MonadLiftT", "MonadReader", "MonadReaderOf", "MonadShareCommon", "MonadState", "MonadStateOf",
  "MonadWithReader", "MonadWithReaderOf", "Mul", "Nat", "NatCast", "NatPow", "Ne", "NeZero", "Neg", "NonScalar",
  "Nonempty", "NonemptyType", "Not", "OfNat", "OfScientific", "One", "Option", "OptionT", "Or", "OrElse", "OrOp",
  "Ord", "Ordering", "PEmpty", "PLift", "PNonScalar", "PProd", "PSigma", "PSum", "PULift", "PUnit",
  "PartialEquivBEq", "Pi", "Pow", "Prod", "Prop", "Pure", "Quot", "Quotient", "RandomGen", "Rat", "ReaderM",
  "ReaderT", "ReflBEq", "Relation", "Repr", "ReprAtom", "ReprTuple", "Runtime", "SDiff", "SMul", "SSuperset", "ST",
  "STWorld", "Sep", "Seq", "SeqLeft", "SeqRight", "Setoid", "ShareCommon", "ShareCommonM", "ShareCommonT",
  "ShiftLeft", "ShiftRight", "Sigma", "Singleton", "SizeOf", "Sort", "Squash", "StateCpsT", "StateM", "StateRefT",
  "StateRefT'", "StateT", "Std", "StdGen", "Stream", "String", "Sub", "Subarray", "SubarrayIterator", "Subrelation",
  "Subsingleton", "Substring", "Subtype", "Sum", "Superset", "System", "Task", "Thunk", "ToBool", "ToStream",
  "ToString", "Trans", "True", "Type", "TypeName", "TypeNameData", "UInt16", "UInt32", "UInt64", "UInt8", "ULift",
  "USize", "Union", "Unit", "Vector", "Void", "WeaklyLawfulMonadAttach", "WellFounded", "WellFoundedRelation",
  "XorOp", "Zero"]

/-- an enum name nano accepts: starts with a capital letter and is not in `leanRoots` -/
def nameOk (n : List UInt64) : Bool :=
  isId n && ((idBytes n).head?.map fun x => decide (65 ≤ x ∧ x ≤ 90)).getD false && !(leanRoots.map idOf).contains n

/-- the classes of a `deriving` clause nano lets through (they add instances only) -/
def derivOk : List (List UInt64) := [idOf "BEq", idOf "DecidableEq", idOf "Repr"]

/-- `(| c)+`: the constructor names and the rest -/
def ctorsP : Nat → List (List UInt64) → Option (List (List UInt64) × List (List UInt64))
  | 0, _ => none
  | f + 1, [18] :: c :: r =>
    if ctorOk c then
      match r with
      | [18] :: _ => (ctorsP f r).map fun (cs, r') => (c :: cs, r')
      | _ => some ([c], r)
    else none
  | _ + 1, _ => none

/-- `cls (, cls)*` -/
def derivP : Nat → List (List UInt64) → Option (List (List UInt64) × List (List UInt64))
  | 0, _ => none
  | f + 1, c :: r =>
    if derivOk.contains c then
      match r with
      | [15] :: r1 => (derivP f r1).map fun (cs, r') => (c :: cs, r')
      | _ => some ([c], r)
    else none
  | _ + 1, _ => none

/-- a declaration after its `inductive`: `Name where (| c)+ [deriving cls (, cls)*]`, then a def, a declaration, a scope
line or the end -/
def declP (r : List (List UInt64)) : Option (En × List (List UInt64)) :=
  match r with
  | n :: w :: r1 =>
    if w = WHERE ∧ nameOk n then
      (ctorsP (r1.length + 1) r1).bind fun (cs, r2) =>
        (match r2 with
          | d :: r3 => if d = DERIVING then
              (derivP (r3.length + 1) r3).bind fun (ds, r4) => if ds.eraseDups.length = ds.length then some r4 else none
            else some r2
          | [] => some r2).bind fun r5 =>
          if cs.eraseDups.length == cs.length &&
            (match r5 with | [] => true | a :: _ => a == [1] || a == INDUCTIVE || a.head? == some 48 || a.head? == some 49 ||
              a.head? == some 50 || a.head? == some 51)
          then some ({ name := n, ctors := cs }, r5) else none
    else none
  | _ => none

/-- the constant of constructor `c` of enum `n`: the identifier `n$c` -/
def ctorId (n c : List UInt64) : List UInt64 := n.dropLast ++ [1, 36] ++ c.drop 1

def numTok (i : Nat) : List UInt64 := 5 :: LexSpec.le8 i

/-- the type token of enum `k` in view `vw` -/
def tyTok (vw : Option Nat) (k : Nat) : List UInt64 := if vw = some k then [36] else [3]

/-- the constant defs of enum `k`: `def n$c : UInt64 := i` (in view `k`: `def n$c : Buf := bnew`) -/
def ctorDefs (vw : Option Nat) (k : Nat) (e : En) : List (List UInt64) :=
  e.ctors.zipIdx.flatMap fun (c, i) =>
    [[1], ctorId e.name c, [8], tyTok vw k, [9], if vw = some k then [43] else numTok i]

def findEn (ens : List En) (n : List UInt64) : Option (Nat × En) :=
  (ens.zipIdx.find? fun e => e.1.name == n).map fun e => (e.2, e.1)

/-- the enums that have a constructor `c`, with its index -/
def ctorOwners (ens : List En) (c : List UInt64) : List (Nat × Nat) :=
  ens.zipIdx.filterMap fun (e, k) => if e.ctors.contains c then some (k, e.ctors.idxOf c) else none

/-- a constructor pattern and the rest after its `=>`: (enum, constructor index).  `.c`: the one enum with a `c` -/
def ctorPat (ens : List En) (r : List (List UInt64)) : Option ((Nat × Nat) × List (List UInt64)) :=
  match r with
  | [53] :: c :: [19] :: r' => (match ctorOwners ens c with | [o] => some (o, r') | _ => none)
  | n :: [52] :: c :: [19] :: r' =>
    (findEn ens n).bind fun (k, e) => if e.ctors.contains c then some ((k, e.ctors.idxOf c), r') else none
  | _ => none

/-- the enum a `match` is on: the enum of its first arm's constructor pattern (`none`: not an enum match) -/
def matchEn (ens : List En) (r : List (List UInt64)) : Option Nat :=
  match r.dropWhile (· != WITH) with
  | _ :: [18] :: p => (ctorPat ens p).map (·.1.1)
  | _ => none

/-- an enum match open at a paren depth: the enum, the constructor indices seen, closed (the catch-all arm was read) -/
abbrev Cell := Option (Nat × List Nat × Bool)

/-- `o` put before the loop's output -/
def pre (o : List (List UInt64)) (x : Option (List En × List (List UInt64))) : Option (List En × List (List UInt64)) :=
  x.map fun (es, t) => (es, o ++ t)

/-- **the lowering loop**.  `vw`: the view (`none`: every enum is `UInt64`; `some k`: enum `k` is abstract);
`dn`: the def names of the whole text; `ens`: the enums declared so far; `stk`: per paren depth (innermost first) the
enum match open there; `pend`: the match whose `with` has not come yet (its cell, and whether its scrutinee is wrapped
in `bsize ( … )`) -/
def go (vw : Option Nat) (dn : List (List UInt64)) :
    Nat → List (List UInt64) → List En → List Cell → Option (Cell × Bool) → Option (List En × List (List UInt64))
  | 0, _, _, _, _ => none
  | _ + 1, [], ens, _, _ => some (ens, [])
  | f + 1, a :: r, ens, stk, pend =>
    if a = [52] ∨ a = [53] ∨ a = WHERE ∨ a = DERIVING then none
    else if a = INDUCTIVE then
      if stk.length = 1 ∧ pend = none then
        (declP r).bind fun (e, r') =>
          if (findEn ens e.name).isNone ∧ !dn.contains e.name then
            pre (ctorDefs vw ens.length e) (go vw dn f r' (ens ++ [e]) [none] none)
          else none
      else none
    else if a = [48] ∨ a = [49] then
      match r with
      | n :: r' => pre [a, n] (go vw dn f r' ens stk pend)
      | [] => none
    else if a = [1] then
      match r with
      | n :: _ => if (findEn ens n).isSome then none else pre [a] (go vw dn f r ens [none] none)
      | [] => none
    else if a = [6] then pre [a] (go vw dn f r ens (none :: stk) pend)
    else if a = [7] then (if stk.length ≤ 1 then none else pre [a] (go vw dn f r ens stk.tail pend))
    else if a = MATCH then
      if pend.isSome then none else
      match matchEn ens r with
      | some k =>
        if vw = some k then pre [MATCH, [44], [6]] (go vw dn f r ens stk (some (some (k, [], false), true)))
        else pre [MATCH] (go vw dn f r ens stk (some (some (k, [], false), false)))
      | none => pre [MATCH] (go vw dn f r ens stk (some (none, false)))
    else if a = WITH then
      match pend with
      | some (c, wrap) => pre (if wrap then [[7], WITH] else [WITH]) (go vw dn f r ens (c :: stk.tail) none)
      | none => none
    else if a = [18] then
      match stk.head? with
      | some (some (k, seen, false)) =>
        (match r with
        | w :: [19] :: r' =>
          if w = WILD then pre [[18], WILD, [19]] (go vw dn f r' ens (some (k, seen, true) :: stk.tail) pend)
          else none
        | _ => none).orElse fun _ =>
          (ctorPat ens r).bind fun ((k', i), r') =>
            if k' = k ∧ !seen.contains i then
              (ens[k]?).bind fun e =>
                if seen.length + 1 = e.ctors.length then
                  pre [[18], WILD, [19]] (go vw dn f r' ens (some (k, i :: seen, true) :: stk.tail) pend)
                else pre [[18], numTok i, [19]] (go vw dn f r' ens (some (k, i :: seen, false) :: stk.tail) pend)
            else none
      | _ =>
        match r with
        | n :: _ => if (findEn ens n).isSome then none else pre [a] (go vw dn f r ens stk pend)
        | [] => pre [a] (go vw dn f r ens stk pend)
    else match findEn ens a with
      | some (k, e) =>
        (match r with
        | [52] :: c :: r' => if e.ctors.contains c then pre [[6], ctorId e.name c, [7]] (go vw dn f r' ens stk pend) else none
        | _ => pre [tyTok vw k] (go vw dn f r ens stk pend))
      | none => pre [a] (go vw dn f r ens stk pend)

/-- the names after `def` -/
def defNames : List (List UInt64) → List (List UInt64)
  | a :: b :: r => if a = [1] then b :: defNames (b :: r) else defNames (b :: r)
  | _ => []

/-- **the lowering** of the token words `ws` in view `vw`: the number of enums and the words in today's language -/
def lower (vw : Option Nat) (ws : List UInt64) : Option (Nat × List UInt64) :=
  (toksOf (ws.length + 1) ws).bind fun ts =>
    (go vw (defNames ts) (ts.length + 1) ts [] [none] none).map fun (es, o) => (es.length, o.flatten)

/-! ## the program -/

/-- the words desugar and parse (the typing check of a view) -/
def parses (ws : List UInt64) : Bool :=
  match (DsSpec.ds ws).bind ParSpec.tokens with
  | some toks => (ParSpec.pDefs (8 * toks.length + 8) (toks.length + 1) [] toks).isSome
  | none => false

open ExprSpec ParSpec in
/-- `ExprSpec.emitXs` from the lexer's words `ws` on, with the layout verdict `lay` given -/
def emitWs (ws : List UInt64) (lay : Bool) : Except String (List (String × X × X)) := do
  let some ts := DsSpec.ds ws | throw "desugar"
  let some toks := tokens ts | throw "tokens"
  let some (ds, as) := pDefs (8 * toks.length + 8) (toks.length + 1) [] toks | throw "parse"
  unless (match ds.getLast? with | some d => isMain d | none => false) do throw "main"
  if !NumSpec.numOkP as then throw "num"
  let some o := emitAll ds (as.map (·.kind)) (as.map (·.nres)) 0 as (sideLets toks, sideNils toks) | throw "emit"
  let ns := o.map (·.1)
  if ns.eraseDups.length ≠ ns.length ∨ ns.any reserved then throw "names"
  unless namesB o do throw "frag names"
  unless (ds[as.length - 1]?.map fun d => (d.name, d.params, d.res)) == some ([109], [.inp], .ls) do throw "main sig"
  unless o.all (fun e => ddAllB e.2.2) do throw "dd"
  unless lay do throw "layout"
  pure o

/-- `emitXs` is `emitWs` after the lexer -/
theorem emitXs_eq (src : List UInt8) :
    ExprSpec.emitXs src = (match ParSpec.lexAll (src.length + 1) src with
      | some ws => emitWs ws (LaySpec.layOk src)
      | none => throw "lex") := by
  unfold ExprSpec.emitXs emitWs
  cases ParSpec.lexAll (src.length + 1) src <;> rfl

/-- **the Exprs of a program text with enums** (PROTOTYPE): lex with the dot, every enum well typed (its abstract view
parses), lower, then exactly `ExprSpec.emitXs`'s checks on the lowered words; layout: `LaySpec.layOk` of the view -/
def emitXsE (src : List UInt8) : Except String (List (String × ExprSpec.X × ExprSpec.X)) := do
  let some (ws, lv) := lexE src | throw "lex"
  let some (n, o) := lower none ws | throw "enum"
  unless (List.range n).all (fun k => match lower (some k) ws with | some (_, w) => parses w | none => false) do
    throw "enum type"
  emitWs o (LaySpec.layOk lv)

/-! ## examples (more, against real Lean: Testing/nano/enum/enum_probe.py, enum_fuzz.py) -/
def okStr (s : String) : Bool := match emitXsE s.toUTF8.toList with | .ok _ => true | .error _ => false
def exDecl : String := "inductive Color where\n  | red | green | blue\n\ndef code (c : Color) : UInt64 :=\n  match c with\n  | .red => 10\n  | Color.green => 20\n  | .blue => 30\n\n"
def exMain : String := "def m (x : List UInt8) : List UInt8 := put [] (code (if rd x 0 < 9 then Color.red else Color.blue))\n"
#guard okStr (exDecl ++ exMain)
-- the lowered words are today's language: three constant defs, `UInt64`, literal arms, the last one `_`
#guard ((lexE (exDecl ++ exMain).toUTF8.toList).bind fun (ws, _) => (lower none ws).map (·.1)) = some 1
#guard ((lexE "inductive C where | a | b\ndef f (c : C) : UInt64 := match c with | .a => 1 | .b => 2".toUTF8.toList).bind fun (ws, _) =>
  (lower none ws).map (·.2)) =
  (ParSpec.lexAll 200 "def f (c : UInt64) : UInt64 := match c with | 0 => 1 | _ => 2".toUTF8.toList).map fun t =>
    [1] ++ idOf "C$a" ++ [8, 3, 9] ++ numTok 0 ++ [1] ++ idOf "C$b" ++ [8, 3, 9] ++ numTok 1 ++ t
-- a text of today's language is unchanged
#guard okStr "def m (x : List UInt8) : List UInt8 := put [] (rd x 0 + 1)\n"
-- nominal typing: an enum value is no UInt64, a UInt64 no enum value, a missing or repeated constructor, `==`
#guard !okStr (exDecl ++ "def m (x : List UInt8) : List UInt8 := put [] (Color.red + 1)\n")
#guard !okStr (exDecl ++ "def m (x : List UInt8) : List UInt8 := put [] (code (rd x 0))\n")
#guard !okStr (exDecl ++ "def k (c : Color) : UInt64 := match c with | .red => 1 | .green => 2\n" ++ exMain)
#guard !okStr (exDecl ++ "def k (c : Color) : UInt64 := match c with | .red => 1 | .red => 2 | _ => 3\n" ++ exMain)
#guard !okStr (exDecl ++ "def k (c : Color) : UInt64 := if c == Color.red then 1 else 2\n" ++ exMain)
-- a constructor is no binder; `.c` is a pattern only; the dot must touch
#guard !okStr (exDecl ++ "def k (Color.red : UInt64) : UInt64 := 1\n" ++ exMain)
#guard !okStr (exDecl ++ "def m (x : List UInt8) : List UInt8 := put [] (code .red)\n")
#guard !okStr (exDecl ++ "def m (x : List UInt8) : List UInt8 := put [] (code (Color .red))\n")

end EnumSpec
