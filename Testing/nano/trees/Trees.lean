/- Trees.lean: 20 small programs with trees that people would really write (Testing/notes/TREES.md).  Nothing of this is in nano yet.
Checked by Lean: every def without `termination_by` is structural recursion that Lean finds itself, or walks a list or a fuel number.  `lake env lean Testing/nano/trees/Trees.lean` -/
abbrev Bytes := List UInt8
def put (o : Bytes) (x : UInt64) : Bytes := o ++ [x.toUInt8]
def str (s : String) : Bytes := s.toUTF8.toList

namespace P01  -- evaluate
inductive Expr where | num (n : UInt64) | add (a b : Expr) | sub (a b : Expr) | mul (a b : Expr)
open Expr
def eval : Expr → UInt64
  | num n => n | add a b => eval a + eval b | sub a b => eval a - eval b | mul a b => eval a * eval b
#guard eval (add (num 2) (mul (num 3) (num 4))) == 14
end P01
namespace P02  -- size, depth
open P01
def size : Expr → UInt64
  | .num _ => 1 | .add a b => size a + size b + 1 | .sub a b => size a + size b + 1 | .mul a b => size a + size b + 1
def depth : Expr → UInt64
  | .num _ => 1 | .add a b | .sub a b | .mul a b => max (depth a) (depth b) + 1
#guard size (.add (.num 2) (.mul (.num 3) (.num 4))) == 5
#guard depth (.add (.num 2) (.mul (.num 3) (.num 4))) == 3
end P02
namespace P03  -- print, into an output that is handed through
def digits : Nat → UInt64 → Bytes → Bytes
  | 0, _, o => o
  | k + 1, n, o => if n < 10 then put o (n + 48) else put (digits k (n / 10) o) (n % 10 + 48)
def show' : P01.Expr → Bytes → Bytes
  | .num n, o => digits 20 n o
  | .add a b, o => put (show' b (put (show' a (put o 40)) 43)) 41
  | .sub a b, o => put (show' b (put (show' a (put o 40)) 45)) 41
  | .mul a b, o => put (show' b (put (show' a (put o 40)) 42)) 41
#guard show' (.add (.num 12) (.mul (.num 3) (.num 4))) [] == str "(12+(3*4))"
end P03
namespace P04  -- search tree: insert, and look up
inductive Tree where | leaf | node (l : Tree) (k v : UInt64) (r : Tree)
def ins : Tree → UInt64 → UInt64 → Tree
  | .leaf, k, v => .node .leaf k v .leaf
  | .node l k' v' r, k, v => if k < k' then .node (ins l k v) k' v' r else if k' < k then .node l k' v' (ins r k v) else .node l k v r
def get : Tree → UInt64 → Option UInt64
  | .leaf, _ => none
  | .node l k' v r, k => if k < k' then get l k else if k' < k then get r k else some v
#guard get (ins (ins (ins .leaf 5 50) 3 30) 5 51) 5 == some 51
end P04
namespace P05  -- sort the input by a tree
inductive T where | leaf | node (l : T) (k : UInt64) (r : T)
def ins : T → UInt64 → T
  | .leaf, k => .node .leaf k .leaf
  | .node l k' r, k => if k < k' then .node (ins l k) k' r else .node l k' (ins r k)
def fill : Bytes → T → T
  | [], t => t | b :: r, t => fill r (ins t b.toUInt64)
def walk : T → Bytes → Bytes
  | .leaf, o => o | .node l k r, o => walk r (put (walk l o) k)
def m (i : Bytes) : Bytes := walk (fill i .leaf) []
#guard m (str "hello") == str "ehllo"
end P05
namespace P06  -- how often is each byte there: change one place in a tree
open P04
def bump : Tree → UInt64 → Tree
  | .leaf, k => .node .leaf k 1 .leaf
  | .node l k' v r, k => if k < k' then .node (bump l k) k' v r else if k' < k then .node l k' v (bump r k) else .node l k' (v + 1) r
def count : Bytes → Tree → Tree
  | [], t => t | b :: r, t => count r (bump t b.toUInt64)
def pr : Tree → Bytes → Bytes
  | .leaf, o => o | .node l k v r, o => pr r (put (put (pr l o) k) (v + 48))
#guard pr (count (str "hello") .leaf) [] == str "e1h1l2o1"
end P06
namespace P07  -- parser for `+2*34` (operator first): a tree and the rest; the fuel is the length
open P01
structure R where (e : Expr) (at' : UInt64) (ok : Bool)
def rd (i : Bytes) (k : UInt64) : UInt64 := (i.getD k.toNat 0).toUInt64
def pre : Nat → Bytes → UInt64 → R
  | 0, _, p => ⟨.num 0, p, false⟩
  | n + 1, i, p =>
    let c := rd i p
    if 48 ≤ c ∧ c < 58 then ⟨.num (c - 48), p + 1, true⟩
    else if c == 43 ∨ c == 42 then
      let a := pre n i (p + 1); let b := pre n i a.at'
      ⟨if c == 43 then .add a.e b.e else .mul a.e b.e, b.at', a.ok && b.ok⟩
    else ⟨.num 0, p, false⟩
#guard let r := pre 9 (str "+2*34") 0; r.ok && eval r.e == 14
end P07
namespace P08  -- parser for `2+3*4`, `(2+3)*4`: one def, the level tells what is read; it loops with the tree so far
open P01
open P07 (R rd)
/-- lv 0: a sum, 1: a product, 2: a number or brackets, 3 and 4: the rest of a sum, a product, behind `l` -/
def ex : Nat → Bytes → UInt64 → UInt64 → Expr → R
  | 0, _, p, _, l => ⟨l, p, false⟩
  | n + 1, i, p, lv, l =>
    let c := rd i p
    if lv < 2 then (let a := ex n i p (lv + 1) l; if a.ok then ex n i a.at' (lv + 3) a.e else a)
    else if lv == 2 then
      if c == 40 then (let a := ex n i (p + 1) 0 l; ⟨a.e, a.at' + 1, a.ok && rd i a.at' == 41⟩) else ⟨.num (c - 48), p + 1, 48 ≤ c && c < 58⟩
    else if (lv == 3 && c == 43) || (lv == 4 && c == 42) then
      let a := ex n i (p + 1) (lv - 2) l
      if a.ok then ex n i a.at' lv (if lv == 3 then .add l a.e else .mul l a.e) else a
    else ⟨l, p, true⟩
#guard let r := ex 30 (str "2+3*(4+1)*2") 0 0 (.num 0); r.ok && eval r.e == 32
end P08
namespace P09  -- simplify: tree to tree, a `match` on the results
open P01
def simp : Expr → Expr
  | .num n => .num n
  | .add a b => match simp a, simp b with | .num x, .num y => .num (x + y) | .num 0, y => y | x, y => .add x y
  | .sub a b => .sub (simp a) (simp b)
  | .mul a b => match simp a, simp b with | .num x, .num y => .num (x * y) | x, y => .mul x y
#guard P03.show' (simp (.sub (.add (.num 1) (.num 2)) (.num 4))) [] == str "(3-4)"
end P09
namespace P10  -- variables, and values for them in a list
inductive E where | num (n : UInt64) | var (x : UInt64) | add (a b : E) | mul (a b : E) | let' (x : UInt64) (a b : E)
def look : List UInt64 → UInt64 → UInt64
  | [], _ => 0 | v :: r, k => if k == 0 then v else look r (k - 1)
def eval : E → List UInt64 → UInt64
  | .num n, _ => n | .var x, r => look r x | .add a b, r => eval a r + eval b r | .mul a b, r => eval a r * eval b r
  | .let' x a b, r => eval b (r.set x.toNat (eval a r))
#guard eval (.let' 0 (.num 5) (.mul (.var 0) (.var 1))) [0, 7] == 35
end P10
namespace P11  -- derivative: `a` and `b` are used TWICE in the result
open P10
def d (x : UInt64) : E → E
  | .num _ => .num 0 | .var y => .num (if x == y then 1 else 0) | .add a b => .add (d x a) (d x b)
  | .mul a b => .add (.mul (d x a) b) (.mul a (d x b))
  | .let' _ a _ => a
#guard eval (d 0 (.mul (.var 0) (.mul (.var 0) (.var 0)))) [5] == 75
end P11
namespace P12  -- are two trees equal: two trees at once
open P01
def eq : Expr → Expr → Bool
  | .num a, .num b => a == b
  | .add a b, .add c d => eq a c && eq b d | .sub a b, .sub c d => eq a c && eq b d | .mul a b, .mul c d => eq a c && eq b d
  | _, _ => false
#guard eq (.add (.num 1) (.num 2)) (.add (.num 1) (.num 2)) && !eq (.num 1) (.num 2)
end P12
namespace P13  -- Huffman: walk down by the bits, at a leaf start again at the ROOT (the tree is read under two names)
inductive H where | leaf (c : UInt64) | node (l r : H)
def go (root : H) : List UInt8 → H → Bytes → Bytes
  | [], _, o => o
  | b :: i, t, o => match t with
    | .leaf _ => o
    | .node l r => match (if b == 48 then l else r) with | .leaf c => go root i root (put o c) | .node x y => go root i (.node x y) o
#guard let h : H := .node (.leaf 97) (.node (.leaf 98) (.leaf 99)); go h (str "01011") h [] == str "abc"
end P13
namespace P14  -- balanced search tree (red and black): patterns two deep, a colour in the node
inductive C where | red | black
inductive T where | leaf | node (c : C) (l : T) (k : UInt64) (r : T)
def bal : C → T → UInt64 → T → T
  | .black, .node .red (.node .red a x b) y c, z, d => .node .red (.node .black a x b) y (.node .black c z d)
  | .black, .node .red a x (.node .red b y c), z, d => .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red (.node .red b y c) z d => .node .red (.node .black a x b) y (.node .black c z d)
  | .black, a, x, .node .red b y (.node .red c z d) => .node .red (.node .black a x b) y (.node .black c z d)
  | c, l, k, r => .node c l k r
def ins : T → UInt64 → T
  | .leaf, k => .node .red .leaf k .leaf
  | .node c l y r, k => if k < y then bal c (ins l k) y r else if y < k then bal c l y (ins r k) else .node c l y r
def black : T → T | .leaf => .leaf | .node _ l k r => .node .black l k r
def high : T → UInt64 | .leaf => 0 | .node _ l _ r => max (high l) (high r) + 1
def many : Nat → T → T | 0, t => t | n + 1, t => many n (black (ins t n.toUInt64))
#guard high (many 100 .leaf) ≤ 13
end P14
namespace P15  -- a small language: statements contain expressions; `while` needs fuel
open P10 (E eval)
inductive S where | skip | set (x : UInt64) (e : E) | seq (a b : S) | ite (c : E) (a b : S) | loop (c : E) (a : S)
def run : Nat → S → List UInt64 → List UInt64
  | 0, _, r => r
  | n + 1, s, r => match s with
    | .skip => r | .set x e => r.set x.toNat (eval e r) | .seq a b => run n b (run n a r)
    | .ite c a b => if eval c r == 0 then run n b r else run n a r
    | .loop c a => if eval c r == 0 then r else run n (.loop c a) (run n a r)
#guard run 50 (.loop (.var 0) (.seq (.set 1 (.add (.var 1) (.var 0))) (.set 0 (.add (.var 0) (.num (0 - 1)))))) [10, 0] == [0, 55]
end P15
namespace P16  -- compile to a stack machine, and run that
open P01
def comp : Expr → Bytes → Bytes
  | .num n, o => put (put o 0) n | .add a b, o => put (comp b (comp a o)) 1 | .sub a b, o => put (comp b (comp a o)) 2 | .mul a b, o => put (comp b (comp a o)) 3
#guard comp (.add (.num 2) (.mul (.num 3) (.num 4))) [] == [0, 2, 0, 3, 0, 4, 3, 1]
end P16
namespace P17  -- old and new version of a tree are both used afterwards
open P04
def both (t : Tree) (k : UInt64) : UInt64 := let n := ins t k 1; (match get t k with | none => 0 | some _ => 10) + (match get n k with | none => 0 | some _ => 1)
#guard both (ins .leaf 1 1) 2 == 1
end P17
namespace P18  -- a heap (priority queue): `merge` goes down in one of TWO trees, so Lean finds no structural recursion; here with fuel
inductive Q where | nil | node (l : Q) (k : UInt64) (r : Q)
def merge : Nat → Q → Q → Q
  | 0, a, _ => a
  | n + 1, a, b => match a, b with
    | .nil, b => b | a, .nil => a
    | .node l x r, .node l' y r' => if x ≤ y then .node (merge n r (.node l' y r')) x l else .node (merge n r' (.node l x r)) y l'
def pop : Nat → Q → Bytes → Bytes
  | 0, _, o => o | n + 1, q, o => match q with | .nil => o | .node l k r => pop n (merge 99 l r) (put o k)
#guard pop 9 ((str "tree").foldl (fun q b => merge 99 q (.node .nil b.toUInt64 .nil)) .nil) [] == str "eert"
end P18
namespace P19  -- JSON-like: a node with ANY number of children, `List J` (a nested type)
inductive J where | num (n : UInt64) | arr (l : List J)
mutual
def pr : J → Bytes → Bytes
  | .num n, o => P03.digits 20 n o | .arr l, o => put (prs l (put o 91)) 93
def prs : List J → Bytes → Bytes
  | [], o => o | [x], o => pr x o | x :: r, o => prs r (put (pr x o) 44)
end
#guard pr (.arr [.num 1, .arr [], .num 23]) [] == str "[1,[],23]"
end P19
namespace P20  -- the same without a nested type: a list of children is a tree, too (first child, next one)
inductive J where | nil | num (n : UInt64) (next : J) | arr (kids next : J)
def pr : J → UInt64 → Bytes → Bytes
  | .nil, _, o => o
  | .num n r, c, o => pr r 44 (P03.digits 20 n (if c == 0 then o else put o c))
  | .arr k r, c, o => pr r 44 (put (pr k 0 (put (if c == 0 then o else put o c) 91)) 93)
#guard pr (.arr (.num 1 (.arr .nil (.num 23 .nil))) .nil) 0 [] == str "[1,[],23]"
end P20
