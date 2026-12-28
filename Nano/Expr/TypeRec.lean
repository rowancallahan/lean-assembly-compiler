/- Nano/Expr/TypeRec: THE TYPE RECORD.  nano's theorem speaks about a program in which every structure is a pair of its fields and every
enum a number (`TypSpec`).  `typeRecs` says which pair is which structure and which number which constructor: one record per declared type, in order, with the type that stands for it.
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

/-- a field's type as written: `UInt64`, `Buf`, `List UInt8`, or the name of a type declared before -/
inductive FieldTy
  | u64
  | buf
  | list
  | named (name : List UInt64)
  deriving DecidableEq, Repr

/-- which `==` an enum has: none, `deriving DecidableEq`, or `deriving BEq` alone -/
inductive Equality
  | none
  | decidableEq
  | beq
  deriving DecidableEq, Repr

/-- a declaration as written.  `enum`: its constructors in order; constructor `i` is the number `i` (`TypSpec.ctrW`).  `bool`: Lean's `Bool`,
which the text does not declare: a program that uses it gets this row first, `false` is 0 and `true` is 1 -/
inductive Decl
  | struct (fields : List (List UInt64 × FieldTy))
  | enum (ctors : List (List UInt64)) (eq : Equality)
  | bool
  deriving DecidableEq, Repr

/-- names are lists of characters.  (`Bool` has the name `%`).  `stands`: the type that takes its place in the theorem's program, a nested pair or `UInt64`;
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
def FieldTy.words : FieldTy → W | .u64 => [3] | .buf => [36] | .list => [37, 38] | .named n => wd n
def fieldW (f : List UInt64 × FieldTy) : W := wd f.1 ++ [8] ++ f.2.words
/-- the word after an enum's name -/
def Equality.word : Equality → UInt64 | .none => WHE | .decidableEq => 116 | .beq => 118
def eqOf (w : UInt64) : Equality := if w = 116 then .decidableEq else if w = 118 then .beq else .none
/-- the declaration's own words in the program: `structure P where x : UInt64 …`, `inductive C where red green …` -/
def Rec.src (r : Rec) : W := match r.decl with
  | .struct fs => [STR] ++ wd r.name ++ [WHE] ++ fs.flatMap fieldW
  | .enum cs q => [IND] ++ wd r.name ++ [q.word] ++ cs.flatMap wd
  | .bool => DotSpec.BOOL

/-! ## computing the records -/
/-- a nested pair -/
def pairs : List Sh → Sh
  | [] => .uw
  | [a] => a
  | a :: l => .p a (pairs l)
/-- the type code `c` of the types stage: 1 is `UInt64`, 2 `Buf`, 3 `List UInt8`, `k + 4` is declaration `k` -/
def fieldTy (rs : List Rec) (c : Nat) : FieldTy :=
  if c = 2 then .buf else if c = 3 then .list else if c < 4 then .u64 else match rs[c - 4]? with | some r => .named r.name | none => .u64
def fieldSh (rs : List Rec) (c : Nat) : Sh :=
  if c = 2 then .bf else if c = 3 then .ls else if c < 4 then .uw else match rs[c - 4]? with | some r => r.stands | none => .uw
/-- the record of the structure `n` with the fields `fs`, after the types `rs` (`ss`: the same in the types stage) -/
def recOf (rs : List Rec) (ss : List S) (n : W) (fs : List (W × Nat)) : Rec :=
  { name := chars n.tail, decl := .struct (fs.map fun f => (chars f.1.tail, fieldTy rs f.2)), stands := pairs (fs.map fun f => fieldSh rs f.2),
    words := (mkS ss n fs).type, encoding := .undefined }

/-- the record of the enum `n` with the constructors `cs`; `w`: the word after its name -/
def recE (n : W) (cs : List W) (w : UInt64) : Rec :=
  { name := chars n.tail, decl := if [IND] ++ n ++ [w] ++ cs.flatten = DotSpec.BOOL then .bool else .enum (cs.map fun c => chars c.tail) (eqOf w),
    stands := .uw, words := [3], encoding := .undefined }

/-- the records of the declarations in the words the types stage reads.  The fields are read by the stage's own `TypSpec.decls` -/
def recs : Nat → List Rec → List S → W → Option (List Rec)
  | 0, _, _, _ => none
  | _ + 1, rs, _, [] => some rs
  | f + 1, rs, ss, ts => (splitTok ts).bind fun (a, r) =>
    if a = [STR] then (name r).bind fun (n, r1) => match r1 with
      | _ :: r2 => (decls ss (r2.length + 1) r2).bind fun (fs, r3) => recs f (rs ++ [recOf rs ss n fs]) (ss ++ [mkS ss n fs]) r3
      | [] => none
    else if a = [IND] then (name r).bind fun (n, r1) => match r1 with
      | w :: r2 => let (cs, r3) := names (r2.length + 1) r2; recs f (rs ++ [recE n cs w]) (ss ++ [mkE n cs (w != WHE)]) r3
      | [] => none
    else recs f rs ss r

/-- the words the types stage reads: every stage of `DsSpec.ds` before it -/
def beforeTypes (ws : W) : Option W :=
  (PropSpec.props ws).bind fun a => (dsN a).bind fun a => (AscSpec.dsA a).bind NameSpec.keep

/-- **the type records of a program text** -/
def typeRecs (src : List UInt8) : Option (List Rec) :=
  (ExprSpec.lexN src).bind fun ws => (beforeTypes ws).bind fun ts => recs (ts.length + 1) [] [] ts

/-! ## what the records mean for the program -/
/-- the names after the words `structure` and `inductive`, in order, read token by token (independent of `recs`) -/
def declared : Nat → W → List W
  | 0, _ => []
  | f + 1, ts => match splitTok ts with
    | none => []
    | some (a, r) => if a = [STR] ∨ a = [IND] then (match name r with | some (n, _) => [n] | none => []) ++ declared f r else declared f r

/-- a def's header and the header the types stage writes: every name of a declared type is replaced by the words that stand for it,
every other token stays -/
inductive Header (rs : List Rec) : W → W → Prop
  | nil : Header rs [] []
  | same {a h h' : W} (tok : splitTok a = some (a, [])) (no : ∀ r ∈ rs, wd r.name ≠ a) (H : Header rs h h') : Header rs (a ++ h) (a ++ h')
  | type {r : Rec} {h h' : W} (mem : r ∈ rs) (H : Header rs h h') : Header rs (wd r.name ++ h) (r.words ++ h')

/-- `ts` is a program with the types `rs` declared before it, `o` what the types stage makes of it, `rs'` all types at its end: the
declarations are gone, each is the text of one record, and in every def's header the records' types stand for the names.  The body
starts at the `:=` (9) or at the first `|` (18) -/
inductive Lowered : List Rec → W → W → List Rec → Prop
  | nil {rs} : Lowered rs [] [] rs
  | decl {rs ts o rs'} (r : Rec) (new : ∀ q ∈ rs, q.name ≠ r.name) (H : Lowered (rs ++ [r]) ts o rs') : Lowered rs (r.src ++ ts) o rs'
  | defn {rs ts o rs'} {n h h' b b' : W} (hd : Header rs h h') (start : b.head? = b'.head? ∧ (b.head? = some 9 ∨ b.head? = some 18))
      (H : Lowered rs ts o rs') : Lowered rs ([1] ++ n ++ h ++ b ++ ts) ([1] ++ n ++ h' ++ b' ++ o) rs'

/-- the parser's token for a word that is not part of a name or a number -/
def tk (w : UInt64) : Tok := .k w.toNat
/-- the parser reads the words `w` as the shape `sh` -/
def Reads (w : W) (sh : Sh) : Prop := ∀ f rest, w.length < f → pTyAtom f (w.map tk ++ rest) = some (.sh sh, rest)

/-- the defs that the types stage puts in front of a program that needs them: the identity on `UInt64`, on `Buf` and on `List UInt8` -/
def Helpers (p : W) : Prop := ∃ a b c : Bool, p = (if a then AscSpec.IDDEF else []) ++ (if b then BDEF else []) ++ (if c then LDEF else [])

/-- **what the records `rs` say about the program `src`**, from the words the types stage reads on; that the lexer and the earlier stages leave
the declarations of the text alone is tested, not proved -/
structure Describes (rs : List Rec) (src : List UInt8) : Prop where
  /-- `ts`: the program before the types stage, `lo`: after it, which is what the theorem's program is parsed from.  One record per
  `structure` and `inductive` in `ts`, in the same order; `lo` is `ts` without the declarations and with the records' types for the names (`Lowered`).  A text
  without types of its own and field names is unchanged; `p`: the defs of `@`, `@b`, `@l` in front -/
  program : ∃ ws ts lo, ExprSpec.lexN src = some ws ∧ beforeTypes ws = some ts ∧ DsSpec.ds ws = some lo ∧
    (declared (ts.length + 1) ts = rs.map fun r => wd r.name) ∧
    ((lo = ts ∧ rs = []) ∨ ∃ o' p, Lowered [] ts o' rs ∧ Helpers p ∧ lo = p ++ o')
  /-- the words that stand for a type are read as the shape in its record -/
  pair : ∀ r ∈ rs, Reads r.words r.stands
  /-- no encoding is defined yet -/
  encoding : ∀ r ∈ rs, r.encoding = .undefined
end TypeRec
