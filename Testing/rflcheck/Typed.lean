/- Typed: nano's expressions with their types.  `den` is the meaning in Lean's own types; `x` is the untyped `ExprSpec.X` that
nano's table holds, including nano's rewriting of conditions and of `UInt8`.  Sound.lean proves that the two agree.
Testing/notes/RFL_CHECK.md. -/
import Nano.Expr.ExprSpec
import Nano.Main.Prelude
namespace Rfl
open ExprSpec ParSpec

inductive Ty | u64 | u8 | bool | nat | bytes | buf | prod (a b : Ty)
  deriving DecidableEq, Repr

abbrev Ty.den : Ty → Type
  | .u64 => UInt64 | .u8 => UInt8 | .bool => Bool | .nat => Nat | .bytes => List UInt8 | .buf => List UInt64
  | .prod a b => a.den × b.den

/-- nano's shape of a type: `UInt8` and `Bool` are words -/
def Ty.sh : Ty → Sh
  | .u64 | .u8 | .bool => .uw | .nat => .nt | .bytes => .ls | .buf => .bf
  | .prod a b => .p a.sh b.sh
def Ty.x (t : Ty) : X := shTy t.sh

abbrev Ctx := List Ty

def Env : Ctx → Type
  | [] => PUnit
  | t :: ts => t.den × Env ts

/-- `a` reversed in front of `b` -/
def Env.rev : (a : Ctx) → {b : Ctx} → Env a → Env b → Env (a.reverseAux b)
  | [], _, _, y => y
  | _ :: a, _, (v0, x), y => Env.rev a x (v0, y)

def Env.app : (a : Ctx) → {b : Ctx} → Env a → Env b → Env (a ++ b)
  | [], _, _, y => y
  | _ :: a, _, (v0, x), y => (v0, Env.app a x y)

def Env.split : (a : Ctx) → {b : Ctx} → Env (a ++ b) → Env a × Env b
  | [], _, e => (⟨⟩, e)
  | _ :: a, _, (v0, e) => let r := Env.split a e; ((v0, r.1), r.2)

/-- a variable; `z` is the innermost binder -/
inductive Var : Ctx → Ty → Type
  | z {Γ t} : Var (t :: Γ) t
  | s {Γ t u} : Var Γ t → Var (u :: Γ) t

def Var.idx : {Γ : Ctx} → {t : Ty} → Var Γ t → Nat
  | _, _, .z => 0
  | _, _, .s i => i.idx + 1

def Var.get : {Γ : Ctx} → {t : Ty} → Var Γ t → Env Γ → t.den
  | _, _, .z, e => e.1
  | _, _, .s i, e => i.get e.2

/-- a def's name and type -/
structure Sig where
  name : String
  ps : Ctx
  ret : Ty

inductive Mem : List Sig → Sig → Type
  | z {Δ s} : Mem (s :: Δ) s
  | s {Δ s u} : Mem Δ s → Mem (u :: Δ) s

/-- Lean's curried function type -/
abbrev Fn : Ctx → Ty → Type
  | [], r => r.den
  | t :: ts, r => t.den → Fn ts r

def Fn.app : {ps : Ctx} → {r : Ty} → Fn ps r → Env ps → r.den
  | [], _, f, _ => f
  | _ :: _, _, f, (v0, e) => Fn.app (f v0) e

def Fn.curry : {ps : Ctx} → {r : Ty} → (Env ps → r.den) → Fn ps r
  | [], _, f => f ⟨⟩
  | _ :: _, _, f => fun v0 => Fn.curry fun e => f (v0, e)

/-- what each earlier def means -/
def FEnv : List Sig → Type
  | [] => PUnit
  | s :: Δ => Fn s.ps s.ret × FEnv Δ

def Mem.get : {Δ : List Sig} → {s : Sig} → Mem Δ s → FEnv Δ → Fn s.ps s.ret
  | _, _, .z, f => f.1
  | _, _, .s m, f => m.get f.2

/-- the function of a recursive call (only inside a loop's step) -/
abbrev Self : Option Sig → Type
  | none => PUnit
  | some s => Env s.ps → s.ret.den

inductive Op | add | sub | mul | and | or | xor | div | mod | shl | shr

def Op.code : Op → Nat
  | .add => 1 | .sub => 2 | .mul => 3 | .and => 4 | .or => 5 | .shl => 6 | .shr => 7 | .xor => 8 | .div => 9 | .mod => 10

def Op.den64 : Op → UInt64 → UInt64 → UInt64
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b | .and, a, b => a &&& b | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b | .div, a, b => a / b | .mod, a, b => a % b | .shl, a, b => a <<< b | .shr, a, b => a >>> b

def Op.den8 : Op → UInt8 → UInt8 → UInt8
  | .add, a, b => a + b | .sub, a, b => a - b | .mul, a, b => a * b | .and, a, b => a &&& b | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b | .div, a, b => a / b | .mod, a, b => a % b | .shl, a, b => a <<< b | .shr, a, b => a >>> b

def bin64 (o : Op) (a b : X) : X := binX o.code a b
def mask (a : X) : X := bin64 .and a (lit .uw 255)
/-- nano has no `UInt8`: a byte is a word, masked where Lean's result wraps -/
def bin8 : Op → X → X → X
  | .add, a, b => mask (bin64 .add a b)
  | .sub, a, b => mask (bin64 .sub a b)
  | .mul, a, b => mask (bin64 .mul a b)
  | .shl, a, b => mask (bin64 .shl a (bin64 .and b (lit .uw 7)))
  | .shr, a, b => bin64 .shr a (bin64 .and b (lit .uw 7))
  | o, a, b => bin64 o a b

/-- what is compared -/
inductive CTy | u64 | u8 | nat
abbrev CTy.ty : CTy → Ty | .u64 => .u64 | .u8 => .u8 | .nat => .nat
def CTy.isNat : CTy → Bool | .nat => true | _ => false

inductive Cmp | lt | le | gt | ge | eq | ne

inductive Prim | rd | len | len' | put | bsize | bget | bset | bpush

def Prim.ps : Prim → Ctx
  | .rd => [.bytes, .u64] | .len => [.bytes] | .len' => [.bytes] | .put => [.bytes, .u64]
  | .bsize => [.buf] | .bget => [.buf, .u64] | .bset => [.buf, .u64, .u64] | .bpush => [.buf, .u64]
def Prim.ret : Prim → Ty
  | .rd => .u64 | .len => .u64 | .len' => .nat | .put => .bytes
  | .bsize => .u64 | .bget => .u64 | .bset => .buf | .bpush => .buf
def Prim.name : Prim → String
  | .rd => "rd" | .len => "len" | .len' => "len'" | .put => "put"
  | .bsize => "bsize" | .bget => "bget" | .bset => "bset" | .bpush => "bpush"
def Prim.den : (p : Prim) → Env p.ps → p.ret.den
  | .rd, (x, i, _) => _root_.rd x i
  | .len, (x, _) => _root_.len x
  | .len', (x, _) => _root_.len' x
  | .put, (o, w, _) => _root_.put o w
  | .bsize, (b, _) => _root_.bsize b
  | .bget, (b, i, _) => _root_.bget b i
  | .bset, (b, i, w, _) => _root_.bset b i w
  | .bpush, (b, w, _) => _root_.bpush b w

/-- a proposition that can be tested, as `if` wants it -/
structure Test where
  p : Prop
  dec : Decidable p
def Test.mk' (p : Prop) [dec : Decidable p] : Test := ⟨p, dec⟩

mutual
/-- `Δ`: the earlier defs; `σ`: the def a recursive call means; `Γ`: the variables -/
inductive Tm (Δ : List Sig) : Option Sig → Ctx → Ty → Type
  | var {σ Γ t} (i : Var Γ t) : Tm Δ σ Γ t
  | lit {σ Γ} (k : UInt64) : Tm Δ σ Γ .u64
  | lit8 {σ Γ} (k : UInt8) : Tm Δ σ Γ .u8
  | litN {σ Γ} (k : Nat) : Tm Δ σ Γ .nat
  | litB {σ Γ} (b : Bool) : Tm Δ σ Γ .bool
  | bin {σ Γ} (o : Op) (a b : Tm Δ σ Γ .u64) : Tm Δ σ Γ .u64
  | bin8 {σ Γ} (o : Op) (a b : Tm Δ σ Γ .u8) : Tm Δ σ Γ .u8
  | toU64 {σ Γ} (a : Tm Δ σ Γ .u8) : Tm Δ σ Γ .u64
  | toU8 {σ Γ} (a : Tm Δ σ Γ .u64) : Tm Δ σ Γ .u8
  | pair {σ Γ a b} (l : Tm Δ σ Γ a) (r : Tm Δ σ Γ b) : Tm Δ σ Γ (.prod a b)
  | letPair {σ Γ a b t} (p : Tm Δ σ Γ (.prod a b)) (body : Tm Δ σ (b :: a :: Γ) t) : Tm Δ σ Γ t
  | letE {σ Γ u t} (e : Tm Δ σ Γ u) (body : Tm Δ σ (u :: Γ) t) : Tm Δ σ Γ t
  | ite {σ Γ t} (c : PE Δ σ Γ) (a b : Tm Δ σ Γ t) : Tm Δ σ Γ t
  /-- `match x with | k => a | _ => b` on a word -/
  | matchLit {σ Γ t} (x : Var Γ .u64) (k : UInt64) (a b : Tm Δ σ Γ t) : Tm Δ σ Γ t
  | call {σ Γ s} (f : Mem Δ s) (args : Args Δ σ Γ s.ps) : Tm Δ σ Γ s.ret
  | self {Γ s} (args : Args Δ (some s) Γ s.ps) : Tm Δ (some s) Γ s.ret
  | prim {σ Γ} (p : Prim) (args : Args Δ σ Γ p.ps) : Tm Δ σ Γ p.ret
  | nil {σ Γ} : Tm Δ σ Γ .bytes
  | bnew {σ Γ} : Tm Δ σ Γ .buf
inductive Args (Δ : List Sig) : Option Sig → Ctx → Ctx → Type
  | nil {σ Γ} : Args Δ σ Γ []
  | cons {σ Γ t ts} (a : Tm Δ σ Γ t) (as : Args Δ σ Γ ts) : Args Δ σ Γ (t :: ts)
/-- a condition as a proposition (`<`, `≤`, `∧`, ..) -/
inductive PE (Δ : List Sig) : Option Sig → Ctx → Type
  | cmp {σ Γ} (c : Cmp) (t : CTy) (a b : Tm Δ σ Γ t.ty) : PE Δ σ Γ
  | and {σ Γ} (a b : PE Δ σ Γ) : PE Δ σ Γ
  | or {σ Γ} (a b : PE Δ σ Γ) : PE Δ σ Γ
  | not {σ Γ} (a : PE Δ σ Γ) : PE Δ σ Γ
  | tru {σ Γ} (b : BE Δ σ Γ) : PE Δ σ Γ
/-- a condition as a `Bool` (`==`, `&&`, ..) -/
inductive BE (Δ : List Sig) : Option Sig → Ctx → Type
  | eq {σ Γ} (t : CTy) (a b : Tm Δ σ Γ t.ty) : BE Δ σ Γ
  | ne {σ Γ} (t : CTy) (a b : Tm Δ σ Γ t.ty) : BE Δ σ Γ
  | and {σ Γ} (a b : BE Δ σ Γ) : BE Δ σ Γ
  | or {σ Γ} (a b : BE Δ σ Γ) : BE Δ σ Γ
  | not {σ Γ} (a : BE Δ σ Γ) : BE Δ σ Γ
  | dec {σ Γ} (p : PE Δ σ Γ) : BE Δ σ Γ
  | var {σ Γ} (b : Tm Δ σ Γ .bool) : BE Δ σ Γ
end

/-! ## the meaning -/

def cmpT : Cmp → (t : CTy) → t.ty.den → t.ty.den → Test
  | .lt, .u64, x, y => .mk' (x < y) | .le, .u64, x, y => .mk' (x ≤ y) | .gt, .u64, x, y => .mk' (x > y)
  | .ge, .u64, x, y => .mk' (x ≥ y) | .eq, .u64, x, y => .mk' (x = y) | .ne, .u64, x, y => .mk' (x ≠ y)
  | .lt, .u8, x, y => .mk' (x < y) | .le, .u8, x, y => .mk' (x ≤ y) | .gt, .u8, x, y => .mk' (x > y)
  | .ge, .u8, x, y => .mk' (x ≥ y) | .eq, .u8, x, y => .mk' (x = y) | .ne, .u8, x, y => .mk' (x ≠ y)
  | .lt, .nat, x, y => .mk' (x < y) | .le, .nat, x, y => .mk' (x ≤ y) | .gt, .nat, x, y => .mk' (x > y)
  | .ge, .nat, x, y => .mk' (x ≥ y) | .eq, .nat, x, y => .mk' (x = y) | .ne, .nat, x, y => .mk' (x ≠ y)

def beqT : (t : CTy) → t.ty.den → t.ty.den → Bool
  | .u64, x, y => x == y | .u8, x, y => x == y | .nat, x, y => x == y
def bneT : (t : CTy) → t.ty.den → t.ty.den → Bool
  | .u64, x, y => x != y | .u8, x, y => x != y | .nat, x, y => x != y

mutual
def Tm.den {Δ} (F : FEnv Δ) : {σ : Option Sig} → {Γ : Ctx} → {t : Ty} → Tm Δ σ Γ t → Self σ → Env Γ → t.den
  | _, _, _, .var i, _, e => i.get e
  | _, _, _, .lit k, _, _ => k
  | _, _, _, .lit8 k, _, _ => k
  | _, _, _, .litN k, _, _ => k
  | _, _, _, .litB b, _, _ => b
  | _, _, _, .bin .add a b, r, e => a.den F r e + b.den F r e
  | _, _, _, .bin .sub a b, r, e => a.den F r e - b.den F r e
  | _, _, _, .bin .mul a b, r, e => a.den F r e * b.den F r e
  | _, _, _, .bin .and a b, r, e => a.den F r e &&& b.den F r e
  | _, _, _, .bin .or a b, r, e => a.den F r e ||| b.den F r e
  | _, _, _, .bin .xor a b, r, e => a.den F r e ^^^ b.den F r e
  | _, _, _, .bin .div a b, r, e => a.den F r e / b.den F r e
  | _, _, _, .bin .mod a b, r, e => a.den F r e % b.den F r e
  | _, _, _, .bin .shl a b, r, e => a.den F r e <<< b.den F r e
  | _, _, _, .bin .shr a b, r, e => a.den F r e >>> b.den F r e
  | _, _, _, .bin8 .add a b, r, e => a.den F r e + b.den F r e
  | _, _, _, .bin8 .sub a b, r, e => a.den F r e - b.den F r e
  | _, _, _, .bin8 .mul a b, r, e => a.den F r e * b.den F r e
  | _, _, _, .bin8 .and a b, r, e => a.den F r e &&& b.den F r e
  | _, _, _, .bin8 .or a b, r, e => a.den F r e ||| b.den F r e
  | _, _, _, .bin8 .xor a b, r, e => a.den F r e ^^^ b.den F r e
  | _, _, _, .bin8 .div a b, r, e => a.den F r e / b.den F r e
  | _, _, _, .bin8 .mod a b, r, e => a.den F r e % b.den F r e
  | _, _, _, .bin8 .shl a b, r, e => a.den F r e <<< b.den F r e
  | _, _, _, .bin8 .shr a b, r, e => a.den F r e >>> b.den F r e
  | _, _, _, .toU64 a, r, e => (a.den F r e).toUInt64
  | _, _, _, .toU8 a, r, e => (a.den F r e).toUInt8
  | _, _, _, .pair a b, r, e => (a.den F r e, b.den F r e)
  | _, _, _, .letPair p b, r, e => let v0 := p.den F r e; b.den F r (v0.2, v0.1, e)
  | _, _, _, .letE v b, r, e => let w := v.den F r e; b.den F r (w, e)
  | _, _, _, .ite c a b, r, e => let d := c.den F r e; @ite _ d.p d.dec (a.den F r e) (b.den F r e)
  | _, _, _, .matchLit x k a b, r, e => if x.get e = k then a.den F r e else b.den F r e
  | _, _, _, .call f as, r, e => (f.get F).app (as.den F r e)
  | _, _, _, .self as, r, e => r (as.den F r e)
  | _, _, _, .prim p as, r, e => p.den (as.den F r e)
  | _, _, _, .nil, _, _ => ([] : List UInt8)
  | _, _, _, .bnew, _, _ => ([] : List UInt64)
def Args.den {Δ} (F : FEnv Δ) : {σ : Option Sig} → {Γ ts : Ctx} → Args Δ σ Γ ts → Self σ → Env Γ → Env ts
  | _, _, _, .nil, _, _ => PUnit.unit
  | _, _, _, .cons a as, r, e => (a.den F r e, as.den F r e)
def PE.den {Δ} (F : FEnv Δ) : {σ : Option Sig} → {Γ : Ctx} → PE Δ σ Γ → Self σ → Env Γ → Test
  | _, _, .cmp c t a b, r, e => cmpT c t (a.den F r e) (b.den F r e)
  | _, _, .and a b, r, e =>
    let x := a.den F r e; let y := b.den F r e
    ⟨x.p ∧ y.p, @instDecidableAnd _ _ x.dec y.dec⟩
  | _, _, .or a b, r, e =>
    let x := a.den F r e; let y := b.den F r e
    ⟨x.p ∨ y.p, @instDecidableOr _ _ x.dec y.dec⟩
  | _, _, .not a, r, e => let x := a.den F r e; ⟨¬x.p, @instDecidableNot _ x.dec⟩
  | _, _, .tru b, r, e => .mk' (b.den F r e = true)
def BE.den {Δ} (F : FEnv Δ) : {σ : Option Sig} → {Γ : Ctx} → BE Δ σ Γ → Self σ → Env Γ → Bool
  | _, _, .eq t a b, r, e => beqT t (a.den F r e) (b.den F r e)
  | _, _, .ne t a b, r, e => bneT t (a.den F r e) (b.den F r e)
  | _, _, .and a b, r, e => a.den F r e && b.den F r e
  | _, _, .or a b, r, e => a.den F r e || b.den F r e
  | _, _, .not a, r, e => !(a.den F r e)
  | _, _, .dec p, r, e => let d := p.den F r e; @decide d.p d.dec
  | _, _, .var b, r, e => b.den F r e
end

/-! ## nano's expression

A condition becomes nano's tests: `a < b`, `a > b`, `a == b` on two words or two `Nat`s.  Everything else becomes a
`Nat` that is 1 or 0 (`Cnd.val`), tested with `== 1`. -/

/-- one test: `if a ⋈ b then t else e`, or with the arms exchanged (`neg`) -/
structure Leaf where
  neg : Bool
  nat : Bool
  cmp : Nat
  a : X
  b : X

def Leaf.ite (l : Leaf) (r : Sh) (t e : X) : X :=
  if l.neg then iteX r l.nat l.cmp l.a l.b e t else iteX r l.nat l.cmp l.a l.b t e

def one : X := lit .nt 1
def zero : X := lit .nt 0

/-- `c1 && c2 && ..` as a number -/
def andVal : List Leaf → X
  | [] => one
  | l :: ls => l.ite .nt (andVal ls) zero

/-- `c1 || c2 || ..`, each `ci` a number -/
def orVal : List X → X
  | [] => zero
  | c :: cs => (Leaf.mk false true 1 c one).ite .nt one (orVal cs)

/-- a number tested -/
def isOne (neg : Bool) (v : X) : Leaf := ⟨neg, true, 1, v, one⟩

/-- what is known of a condition: its single test (`plain`, nano leaves it), as a number (`val`), its `&&` and `||` parts -/
structure Cnd where
  plain : Bool
  leaf : Leaf
  ands : List Leaf
  ors : List X

def Cnd.val (c : Cnd) : X := if c.ors.length ≤ 1 then andVal c.ands else orVal c.ors
def Cnd.ite (c : Cnd) (r : Sh) (t e : X) : X := if c.plain then c.leaf.ite r t e else (isOne false c.val).ite r t e

def Cnd.single (plain : Bool) (l : Leaf) : Cnd := ⟨plain, l, [l], [andVal [l]]⟩
/-- `∧` / `&&`: `xs` then `ys` in one chain -/
def Cnd.mkAnd (xs ys : List Leaf) : Cnd :=
  let v := andVal (xs ++ ys)
  ⟨false, isOne false v, xs ++ ys, [v]⟩
def Cnd.mkOr (xs ys : List X) : Cnd :=
  let v := orVal (xs ++ ys)
  ⟨false, isOne false v, [isOne false v], xs ++ ys⟩
def Cnd.mkNot (c : Cnd) (atom : Option Leaf) : Cnd :=
  .single false (match atom with | some l => { l with neg := !l.neg } | none => isOne true c.val)

def cmpLeaf (c : Cmp) (nat : Bool) (a b : X) : Leaf :=
  match c with
  | .lt => ⟨false, nat, 2, a, b⟩ | .gt => ⟨false, nat, 4, a, b⟩ | .eq => ⟨false, nat, 1, a, b⟩
  | .le => ⟨true, nat, 4, a, b⟩ | .ge => ⟨true, nat, 2, a, b⟩ | .ne => ⟨true, nat, 1, a, b⟩

def isPlain : Cmp → Bool | .lt | .gt | .eq => true | _ => false

/-- where a recursive call puts the counter: the def's name, the counter's place, the number of variables at the start of the step -/
structure Rec where
  name : String
  j : Nat
  base : Nat

mutual
def Tm.x {Δ} (R : Rec) : {σ : Option Sig} → {Γ : Ctx} → {t : Ty} → Tm Δ σ Γ t → X
  | _, _, _, .var i => .bv i.idx
  | _, _, _, .lit k => ExprSpec.lit .uw k.toNat
  | _, _, _, .lit8 k => ExprSpec.lit .uw k.toNat
  | _, _, _, .litN k => ExprSpec.lit .nt k
  | _, _, _, .litB b => ExprSpec.lit .uw (if b then 1 else 0)
  | _, _, _, .bin o a b => bin64 o (a.x R) (b.x R)
  | _, _, _, .bin8 o a b => Rfl.bin8 o (a.x R) (b.x R)
  | _, _, _, .toU64 a => a.x R
  | _, _, _, .toU8 a => mask (a.x R)
  | _, _, _, @Tm.pair _ _ _ a b l r => apps (.c "Prod.mk" [0, 0]) [a.x, b.x, l.x R, r.x R]
  | _, _, t, @Tm.letPair _ _ _ a b _ p body =>
    apps (.c "Prod.casesOn" [1, 0, 0]) [a.x, b.x, .lam (Ty.prod a b).x t.x, p.x R, .lam a.x (.lam b.x (body.x R))]
  | _, _, _, @Tm.letE _ _ _ u _ e body => .lt true u.x (e.x R) (body.x R)
  | _, _, t, .ite c a b => (c.cnd R).ite t.sh (a.x R) (b.x R)
  | _, _, t, .matchLit i k a b => iteX t.sh false 1 (ExprSpec.lit .uw k.toNat) (.bv i.idx) (a.x R) (b.x R)
  | _, _, _, @Tm.call _ _ _ s _ as => apps (.c s.name []) (as.x R)
  | _, Γ, _, .self as =>
    let l := as.x R
    apps (.c R.name []) (l.take R.j ++ .bv (Γ.length - R.base) :: l.drop R.j)
  | _, _, _, .prim p as => apps (.c p.name []) (as.x R)
  | _, _, _, .nil => .app (.c "List.nil" [0]) (.c "UInt8" [])
  | _, _, _, .bnew => .c "bnew" []
def Args.x {Δ} (R : Rec) : {σ : Option Sig} → {Γ ts : Ctx} → Args Δ σ Γ ts → List X
  | _, _, _, .nil => []
  | _, _, _, .cons a as => a.x R :: as.x R
def PE.cnd {Δ} (R : Rec) : {σ : Option Sig} → {Γ : Ctx} → PE Δ σ Γ → Cnd
  | _, _, .cmp c t a b => .single (isPlain c) (cmpLeaf c t.isNat (a.x R) (b.x R))
  | _, _, .and a b =>   -- `∧` groups to the right
    .mkAnd [(a.cnd R).leaf] (b.cnd R).ands
  | _, _, .or a b => .mkOr [andVal (a.cnd R).ands] (b.cnd R).ors
  | _, _, .not a => .mkNot (a.cnd R) none
  | _, _, .tru b => b.cnd R
def BE.cnd {Δ} (R : Rec) : {σ : Option Sig} → {Γ : Ctx} → BE Δ σ Γ → Cnd
  | _, _, .eq t a b => .single true (cmpLeaf .eq t.isNat (a.x R) (b.x R))
  | _, _, .ne t a b => .single false (cmpLeaf .ne t.isNat (a.x R) (b.x R))
  | _, _, .and a b =>   -- `&&` groups to the left
    .mkAnd (a.cnd R).ands [(b.cnd R).leaf]
  | _, _, .or a b => .mkOr (a.cnd R).ors [andVal (b.cnd R).ands]
  | _, _, .not a => .mkNot (a.cnd R) none
  | _, _, .dec p => p.cnd R
  | _, _, .var b => .single true ⟨false, false, 1, b.x R, ExprSpec.lit .uw 1⟩
end

/-! ## defs and programs -/

inductive Def (Δ : List Sig) : Sig → Type
  | plain {name ps ret} (body : Tm Δ none (ps.reverseAux []) ret) : Def Δ ⟨name, ps, ret⟩
  /-- a fuel loop: the counter stands between `pre` and `post`; `self` takes the other parameters -/
  | loop {name pre post ret} (zero : Tm Δ none ((pre ++ .nat :: post).reverseAux []) ret)
      (step : Tm Δ (some ⟨name, pre ++ post, ret⟩) (.nat :: (pre ++ .nat :: post).reverseAux []) ret) :
      Def Δ ⟨name, pre ++ .nat :: post, ret⟩

def loopDen {Δ} (F : FEnv Δ) {name pre post ret}
    (zero : Tm Δ none ((pre ++ .nat :: post).reverseAux []) ret)
    (step : Tm Δ (some ⟨name, pre ++ post, ret⟩) (.nat :: (pre ++ .nat :: post).reverseAux []) ret) :
    Nat → Env pre → Env post → ret.den
  | 0, a, b => zero.den F PUnit.unit (Env.rev _ (b := []) (Env.app pre a (b := .nat :: post) ((0 : Nat), b)) PUnit.unit)
  | n + 1, a, b =>
    step.den F (fun (e : Env (pre ++ post)) => loopDen F zero step n (Env.split pre e).1 (Env.split pre e).2)
      (n, Env.rev _ (b := []) (Env.app pre a (b := .nat :: post) (n + 1, b)) PUnit.unit)

def Def.den {Δ s} (F : FEnv Δ) : Def Δ s → Env s.ps → s.ret.den
  | .plain body, e => body.den F PUnit.unit (Env.rev _ (b := []) e PUnit.unit)
  | @Def.loop _ _ pre _ _ z st, e =>
    let p := Env.split pre e
    loopDen F z st p.2.1 p.1 p.2.2

def Def.fn {Δ s} (d : Def Δ s) (F : FEnv Δ) : Fn s.ps s.ret := Fn.curry (d.den F)

def Def.value {Δ s} : Def Δ s → X
  | .plain body => lamX (s.ps.map fun t => .sh t.sh) (body.x ⟨"", 0, 0⟩)
  | @Def.loop _ name pre post ret z st =>
    let ps := pre ++ .nat :: post
    let R : Rec := ⟨name, pre.length, ps.length + 1⟩
    lamX (ps.map fun t => .sh t.sh) (apps (.c "Nat.casesOn" [1]) [.lam (.c "Nat" []) ret.x, .bv (ps.length - 1 - pre.length),
      z.x R, .lam (.c "Nat" []) (st.x R)])

def Def.entry {Δ s} (d : Def Δ s) : String × X × X := (s.name, piX (s.ps.map fun t => .sh t.sh) s.ret.x, d.value)

/-- the defs in the order of the text; the list of signatures has the latest first -/
inductive Program : List Sig → Type
  | nil : Program []
  | snoc {Δ s} (p : Program Δ) (d : Def Δ s) : Program (s :: Δ)

def Program.table : {Δ : List Sig} → Program Δ → List (String × X × X)
  | _, .nil => []
  | _, .snoc p d => p.table ++ [d.entry]

/-- nano's `g` (arguments as one tuple) is `f` on all arguments: `∀ a b .., g (a, b, ..) = f a b ..` -/
def Same : (ps : Ctx) → {r : Ty} → (Env ps → r.den) → Fn ps r → Prop
  | [], _, g, f => g PUnit.unit = f
  | _ :: ps, _, g, f => ∀ a, Same ps (fun e => g (a, e)) (f a)

/-- **the check of a program**: each def, with its calls read as the functions `F`, is its function in `F` -/
def Program.Holds : {Δ : List Sig} → Program Δ → FEnv Δ → Prop
  | _, .nil, _ => True
  | _, .snoc p d, F => p.Holds F.2 ∧ Same _ (d.den F.2) F.1

end Rfl
