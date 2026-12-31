/- Nano/Expr/TypeRec: THE TYPE RECORD.  nano's theorem speaks about a program in which every structure is a pair of its fields and every
enum a number, a type whose constructors have fields the number of its constructor with all fields (`TypSpec`).  `typeRecs` says which pair is which structure and which number which constructor: one record per declared type, in order, with the type that stands for it.
Specification only: nano's own code does not use it.  What is proved about it: Nano/Expr/TypeRecP.lean.
ENCODING.  How a value of a user's type looks from outside (memory, output) is not decided (Testing/notes/MUST_FIX_TYPE_ENCODING.md):
`Encoding.undefined`.  It is a value in Lean, not a byte, and nothing writes it.  Nothing needs it: a program is `List UInt8 → List UInt8`
(`main_bytes`).  A feature that would need it must refuse the program instead.
A new kind of declaration is one more constructor of `Decl`, a line in `src` and one in `recs`. -/
import Nano.Expr.ExprSpec
namespace TypeRec
open DsSpec TypSpec ParSpec

/-- how a value of the type looks from outside nano; more to come -/
inductive Encoding
  | undefined
  deriving DecidableEq, Repr

/-- a field's type as written: `UInt64`, `Nat`, `Buf`, `List UInt8`, `Bytes`, the name of a type declared before, or `Option` of a type -/
inductive FieldTy
  | u64 | u8
  | buf
  | list
  | bytes
  | nat
  | named (name : List UInt64)
  | option (of : FieldTy)
  deriving DecidableEq, Repr

/-- fields of a constructor that are written together, `(w h : UInt64)`: every field with its name and its key `c@k`, field `k` of constructor `c` -/
structure Group where
  fields : List (List UInt64 × List UInt64)
  type : FieldTy
  deriving DecidableEq, Repr

/-- which `==` an enum has: none, `deriving DecidableEq`, or `deriving BEq` alone -/
inductive Equality
  | none
  | decidableEq
  | beq
  deriving DecidableEq, Repr

/-- a declaration as written.  `enum`: its constructors in order; constructor `i` is the number `i` (`TypSpec.ctrW`).  `bool`: Lean's `Bool`,
which the text does not declare: a program that uses it gets this row first, `false` is 0 and `true` is 1.  `sum`: constructors with fields, in groups
as written.  A value is the pair of the constructor's number and the
fields of ALL constructors, those of the others 0.  `option`: Lean's `Option` of the type `of`; `none` is 0, `some` is 1.  A program that uses `Option` has
`Option UInt64` as its first row and after every row `T` the row `Option T` -/
inductive Decl
  | struct (fields : List (List UInt64 × FieldTy))
  | enum (ctors : List (List UInt64)) (eq : Equality)
  | bool
  | sum (ctors : List (List UInt64 × List Group)) (eq : Equality)
  | option (of : FieldTy)
  deriving DecidableEq, Repr

/-- names are lists of characters.  (`Bool` has the name `%`, `Option T` the name `%o`: no text can write them.)  `stands`: the type that takes its place in the theorem's program, a nested pair or `UInt64`;
`words`: the same as the types stage writes it, `( UInt64 × UInt64 )` -/
structure Rec where
  name : List UInt64
  decl : Decl
  stands : Sh
  words : W
  encoding : Encoding
  deriving DecidableEq, Repr

/-! ## the words of a declaration -/
/-- a name's token, and back -/
def wd (n : List UInt64) : W := 14 :: n.flatMap (fun c => [1, c]) ++ [0]
def chars : W → List UInt64
  | 1 :: c :: r => c :: chars r
  | _ => []
def FieldTy.words : FieldTy → W | .u64 => [3] | .u8 => [38] | .buf => [36] | .list => [37, 38] | .bytes => [4] | .nat => [35] | .named n => wd n | .option t => OPW :: t.words
def fieldW (f : List UInt64 × FieldTy) : W := wd f.1 ++ [8] ++ f.2.words
def groupW (g : Group) : W := [6] ++ g.fields.flatMap (fun x => wd x.1 ++ wd x.2) ++ [8] ++ g.type.words ++ [7]
def ctorW (c : List UInt64 × List Group) : W := wd c.1 ++ c.2.flatMap groupW
/-- the word after an enum's name -/
def Equality.word : Equality → UInt64 | .none => WHE | .decidableEq => 116 | .beq => 118
def eqOf (w : UInt64) : Equality := if w = 116 then .decidableEq else if w = 118 then .beq else .none
/-- the declaration's own words in the program: `structure P where x : UInt64 …`, `inductive C where red green …` -/
def Rec.src (r : Rec) : W := match r.decl with
  | .struct fs => [STR] ++ wd r.name ++ [WHE] ++ fs.flatMap fieldW
  | .enum cs q => [IND] ++ wd r.name ++ [q.word] ++ cs.flatMap wd
  | .bool => DotSpec.BOOL
  | .sum cs q => [IND] ++ wd r.name ++ [q.word] ++ cs.flatMap ctorW
  | .option _ => []
/-- how a program names the type (an `Option` has no name: `%o` is none that a text can write) -/
def Rec.Written (r : Rec) (w : W) : Prop := w = wd r.name ∨ ∃ t, r.decl = .option t ∧ w = OPW :: t.words
def Rec.isOption (r : Rec) : Bool := match r.decl with | .option _ => true | _ => false
/-- the program uses `Option` -/
def hasO (rs : List Rec) : Bool := match rs with | r :: _ => r.isOption | [] => false
/-- `Option` of a type with the words `w` and the shape `sh` -/
def recO (t : FieldTy) (w : W) (sh : Sh) : Rec := { name := [37, 111], decl := .option t, stands := .p .uw sh, words := [6, 3, 16] ++ w ++ [7], encoding := .undefined }
/-- a declared type and what comes with it -/
def Rec.withO (rs : List Rec) (r : Rec) : List Rec := r :: (if hasO rs then [recO (.named r.name) r.words r.stands] else [])
/-- the def of the identity on the type, `def @:T ( a : T ) : T := a`, which the types stage writes for a `let x : T := let …`: its name and its words -/
def Rec.idName (r : Rec) : W := [14, 1, 64, 1, 58] ++ (match r.decl with
  | .option (.named n) => [1, 32] ++ (wd n).drop 1
  | .option _ => [1, 32, 0]
  | _ => (wd r.name).drop 1)
def Rec.ident (r : Rec) : W := [1] ++ r.idName ++ [6, 14, 1, 97, 0, 8] ++ r.words ++ [7, 8] ++ r.words ++ [9, 14, 1, 97, 0]
/-- the identities on some of the types `l` -/
def Idents (l : List Rec) (d : W) : Prop := ∃ l' : List Rec, l'.Sublist l ∧ d = l'.flatMap Rec.ident

/-! ## computing the records -/
/-- a nested pair -/
def pairs : List Sh → Sh
  | [] => .uw
  | [a] => a
  | a :: l => .p a (pairs l)
/-- the type code `c` of the types stage: 1 is `UInt64`, 2 `Buf`, 3 `List UInt8`, 4 `Nat`, 5 `UInt8`, `k + 6` is row `k` -/
def fieldSh (rs : List Rec) (c : Nat) : Sh :=
  if c = 2 then .bf else if c = 3 then .ls else if c = 4 then .nt else if c = 5 then .b8 else if c < 6 then .uw else match rs[c - 6]? with | some r => r.stands | none => .uw
/-- a field's type as written -/
def fieldTy : W → FieldTy
  | 3 :: _ => .u64
  | 38 :: _ => .u8
  | 36 :: _ => .buf
  | 37 :: _ => .list
  | 4 :: _ => .bytes
  | 35 :: _ => .nat
  | 121 :: 3 :: _ => .option .u64
  | 121 :: r => .option (.named (match name r with | some (n, _) => chars n.tail | none => []))
  | ts => .named (match name ts with | some (n, _) => chars n.tail | none => [])
/-- the fields `x : T`, as `TypSpec.decls` reads them: name, type as written, type code -/
def readFields (ss : List S) : Nat → W → Option (List (W × FieldTy × Nat) × W)
  | 0, _ => none
  | f + 1, ts => match name ts with
    | some (x, 8 :: r) => (fldTy ss r).bind fun (c, r1) => (readFields ss f r1).map fun (l, r2) => ((x, fieldTy r, c) :: l, r2)
    | _ => some ([], ts)
/-- the names `a c@1 b c@2 …`, two and two -/
def readPairs : Nat → W → List (W × W) × W
  | 0, ts => ([], ts)
  | f + 1, ts => match name ts with
    | some (a, r) => (match name r with | some (x, r1) => let (l, r2) := readPairs f r1; ((a, x) :: l, r2) | none => ([], ts))
    | none => ([], ts)
/-- the groups of a constructor, as `TypSpec.cflds` reads them -/
def readGroups (ss : List S) : Nat → W → Option (List (List (W × W) × FieldTy × Nat) × W)
  | 0, _ => none
  | f + 1, 6 :: ts => match readPairs (f + 1) ts with
    | (xs, 8 :: r1) => (fldTy ss r1).bind fun (c, r2) => match r2 with
      | 7 :: r3 => (readGroups ss f r3).map fun (l, r4) => ((xs, fieldTy r1, c) :: l, r4)
      | _ => none
    | _ => none
  | _ + 1, ts => some ([], ts)
/-- the constructors with their groups, as `TypSpec.ctrF` -/
def readCtors (ss : List S) : Nat → W → Option (List (W × List (List (W × W) × FieldTy × Nat)) × W)
  | 0, _ => none
  | f + 1, ts => match name ts with
    | some (c, r) => (readGroups ss (f + 1) r).bind fun (l, r1) => (readCtors ss f r1).map fun (cs, r2) => ((c, l) :: cs, r2)
    | none => some ([], ts)
/-- the fields of a constructor (key, type code) -/
def flat (l : List (List (W × W) × FieldTy × Nat)) : List (W × Nat) := l.flatMap fun g => g.1.map fun x => (x.2, g.2.2)

/-- the record of the structure `n` with the fields `fs`, after the types `rs` (`ss`: the same in the types stage) -/
def recOf (rs : List Rec) (ss : List S) (n : W) (fs : List (W × FieldTy × Nat)) : Rec :=
  { name := chars n.tail, decl := .struct (fs.map fun f => (chars f.1.tail, f.2.1)), stands := pairs (fs.map fun f => fieldSh rs f.2.2),
    words := (mkS ss n (fs.map fun f => (f.1, f.2.2))).type, encoding := .undefined }
/-- the type `n` with the constructors `cs`: for the types stage (`TypSpec.top`), and its record; `w`: the word after its name -/
def ctrT (ss : List S) (n : W) (cs : List (W × List (List (W × W) × FieldTy × Nat))) (w : UInt64) : S :=
  if (cs.map fun c => (c.1, flat c.2)).all (·.2.isEmpty) then mkE n (cs.map (·.1)) (w != WHE) else mkM ss n (cs.map fun c => (c.1, flat c.2))
def recI (rs : List Rec) (ss : List S) (n : W) (cs : List (W × List (List (W × W) × FieldTy × Nat))) (w : UInt64) : Rec :=
  { name := chars n.tail
    decl := if cs.all (·.2.isEmpty) then (if [IND] ++ n ++ [w] ++ (cs.map (·.1)).flatten = DotSpec.BOOL then .bool else .enum (cs.map fun c => chars c.1.tail) (eqOf w))
      else .sum (cs.map fun c => (chars c.1.tail, c.2.map fun g => ⟨g.1.map fun x => (chars x.1.tail, chars x.2.tail), g.2.1⟩)) (eqOf w)
    stands := if (cs.map fun c => (c.1, flat c.2)).all (·.2.isEmpty) then .uw else pairs ((((n, 1) :: (cs.map fun c => (c.1, flat c.2)).flatMap (·.2)) : List (W × Nat)).map fun f => fieldSh rs f.2)
    words := (ctrT ss n cs w).type
    encoding := .undefined }

/-- the records of the declarations in the words the types stage reads (after `DotSpec.OPT`), in its own order (`TypSpec.addT`) -/
def recs : Nat → List Rec → List S → W → Option (List Rec)
  | 0, _, _, _ => none
  | _ + 1, rs, _, [] => some rs
  | f + 1, rs, ss, ts => (splitTok ts).bind fun (a, r) =>
    if a = [STR] then (name r).bind fun (n, r1) => match r1 with
      | _ :: r2 => (readFields ss (r2.length + 1) r2).bind fun (fs, r3) => recs f (rs ++ (recOf rs ss n fs).withO rs) (addT ss (mkS ss n (fs.map fun f => (f.1, f.2.2)))) r3
      | [] => none
    else if a = [IND] then (name r).bind fun (n, r1) => match r1 with
      | w :: r2 => (readCtors ss (r2.length + 1) r2).bind fun (cs, r3) => recs f (rs ++ (recI rs ss n cs w).withO rs) (addT ss (ctrT ss n cs w)) r3
      | [] => none
    else recs f rs ss r

/-- the words the types stage reads: every stage of `DsSpec.ds` before it -/
def beforeTypes (ws : W) : Option W :=
  (if StrSpec.start ws then StrSpec.strs ws else none).bind fun a => (PropSpec.props a).bind fun a => (dsN a).bind fun a => (AscSpec.dsA a).bind fun a => (NameSpec.keep a).map fun a => BldSpec.dot8 (a.length + 1) a

/-- **the type records of a program text** -/
def typeRecs (src : List UInt8) : Option (List Rec) :=
  (ExprSpec.lexN src).bind fun ws => (beforeTypes ws).bind fun ts =>
    if DotSpec.OPT.isPrefixOf ts then recs ((ts.drop DotSpec.OPT.length).length + 1) [recO .u64 [3] .uw] [mkO [] 1] (ts.drop DotSpec.OPT.length) else recs (ts.length + 1) [] [] ts

/-! ## what the records mean for the program -/
/-- the names after the words `structure` and `inductive`, in order, read token by token (independent of `recs`) -/
def declared : Nat → W → List W
  | 0, _ => []
  | f + 1, ts => match splitTok ts with
    | none => []
    | some (a, r) => if a = [STR] ∨ a = [IND] then (match name r with | some (n, _) => [n] | none => []) ++ declared f r else declared f r

/-- a def's header and the header the types stage writes: every declared type, and `Option` of one, is replaced by the words that stand for it,
every other token stays (`Option` never does) -/
inductive Header (rs : List Rec) : W → W → Prop
  | nil : Header rs [] []
  | same {a h h' : W} (tok : splitTok a = some (a, [])) (no : a ≠ [OPW] ∧ ∀ r ∈ rs, wd r.name ≠ a) (H : Header rs h h') : Header rs (a ++ h) (a ++ h')
  | type {r : Rec} {w h h' : W} (mem : r ∈ rs) (hw : r.Written w) (H : Header rs h h') : Header rs (w ++ h) (r.words ++ h')

/-- `ts` is a program with the types `rs` declared before it, `o` what the types stage makes of it, `rs'` all types at its end: the
declarations are gone, each is the text of one record (with its `Option` if the program has it), in its place may be the identities on the new types, and in
every def's header the records' types stand for the names.  The body
starts at the `:=` (9) or at the first `|` (18) -/
inductive Lowered : List Rec → W → W → List Rec → Prop
  | nil {rs} : Lowered rs [] [] rs
  | decl {rs ts o rs' d} (r : Rec) (new : ∀ q ∈ rs, q.name ≠ r.name) (ids : Idents (r.withO rs) d) (H : Lowered (rs ++ r.withO rs) ts o rs') : Lowered rs (r.src ++ ts) (d ++ o) rs'
  | defn {rs ts o rs'} {n h h' b b' : W} (hd : Header rs h h') (start : b.head? = b'.head? ∧ (b.head? = some 9 ∨ b.head? = some 18))
      (H : Lowered rs ts o rs') : Lowered rs ([1] ++ n ++ h ++ b ++ ts) ([1] ++ n ++ h' ++ b' ++ o) rs'

/-- the parser's token for a word that is not part of a name or a number -/
def tk (w : UInt64) : Tok := .k w.toNat
/-- the parser reads the words `w` as the shape `sh` -/
def Reads (w : W) (sh : Sh) : Prop := ∀ f rest, w.length < f → pTyAtom f (w.map tk ++ rest) = some (.sh sh, rest)

/-- the defs that the types stage puts in front of a program that needs them: the identity on `UInt64`, `Nat`, `UInt8`, `Buf` and `List UInt8` -/
def Helpers (p : W) : Prop := ∃ a d f b c : Bool, p = (if a then AscSpec.IDDEF else []) ++ (if d then AscSpec.IDDEFK else []) ++ (if f then AscSpec.IDDEFB else []) ++ (if b then BDEF else []) ++ (if c then LDEF else [])

/-- **what the records `rs` say about the program `src`**, from the words the types stage reads on; that the lexer and the earlier stages leave
the declarations of the text alone is tested, not proved -/
structure Describes (rs : List Rec) (src : List UInt8) : Prop where
  /-- `pre ++ ts`: the program before the types stage, `lo`: after it; the theorem's program is parsed from `lo` with `List UInt8` for the word `Bytes` (`BytSpec.byts`).  `pre`: the declaration of
  `Option UInt64` if the program uses `Option`.  One record per `structure` and `inductive` in `ts`, in the same order, and the `Option`s; `lo` is `ts` without the
  declarations and with the records' types for the names (`Lowered`).  A text without types of its own and field names is unchanged; `p`: the defs of `@`, `@b`, `@l`
  in front, `d`: that of the identity on `Option UInt64` -/
  program : ∃ ws pre ts lo, ExprSpec.lexN src = some ws ∧ beforeTypes ws = some (pre ++ ts) ∧ DsSpec.ds ws = BytSpec.byts lo ∧ (pre = [] ∨ pre = DotSpec.OPT) ∧
    (declared (ts.length + 1) ts = (rs.filter (!·.isOption)).map fun r => wd r.name) ∧
    ((lo = pre ++ ts ∧ rs = []) ∨ ∃ o' p d, let r0 := if pre = [] then [] else [recO .u64 [3] .uw]
      Lowered r0 ts o' rs ∧ Idents r0 d ∧ Helpers p ∧ lo = p ++ d ++ o')
  /-- the words that stand for a type are read as the shape in its record -/
  pair : ∀ r ∈ rs, Reads r.words r.stands
  /-- no encoding is defined yet -/
  encoding : ∀ r ∈ rs, r.encoding = .undefined
end TypeRec
