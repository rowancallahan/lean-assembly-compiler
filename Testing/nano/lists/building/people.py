#!/usr/bin/env python3
"""people.py CHECK FREE W: 60 ordinary programs on a list of bytes, as somebody who knows Lean may write them: which ones nano takes (Testing/notes/LISTS.md, step 3).  All are valid Lean.  A wrong value fails, a refusal is only counted.
The 60 are one person's choice, no statistics.  UNPROVEN test glue."""
import subprocess,sys,gen
from gen import both
CHK,FREE,W=sys.argv[1:4]
M="def m (x : List UInt8) : List UInt8 := f x\n"; R="def f : List UInt8 → List UInt8\n"; X="def f (x : List UInt8) : List UInt8 := "
U="def up (b : UInt8) : UInt8 := if 97 ≤ b ∧ b ≤ 122 then b - 32 else b\n"
N="def out (n : UInt64) : List UInt8 := [n.toUInt8, (n >>> 8).toUInt8]\n"
P=[ # what it does, what it uses, text
("upper case, b as a UInt8","UInt8 arithmetic",R+"  | [] => []\n  | b :: t => (if 97 ≤ b ∧ b ≤ 122 then b - 32 else b) :: f t\n"),
("upper case, helper on UInt8","UInt8 type",U+R+"  | [] => []\n  | b :: t => up b :: f t\n"),
("upper case, b.toUInt64","taking apart + building",R+"  | [] => []\n  | b :: t => if b.toUInt64 - 97 < 26 then (b.toUInt64 - 32).toUInt8 :: f t else b :: f t\n"),
("upper case, map","map",U+X+"x.map up\n"),
("map with fun","map",X+"x.map (fun b => b ^^^ 1)\n"),
("map with ·","map",X+"x.map (· + 1)\n"),
("rot13, chars","UInt8 arithmetic","def r (b : UInt8) : UInt8 :=\n  if 97 ≤ b ∧ b < 110 then b + 13 else if 110 ≤ b ∧ b ≤ 122 then b - 13 else b\n"+X+"x.map r\n"),
("drop spaces, b == 32","UInt8 compare",R+"  | [] => []\n  | b :: t => if b == 32 then f t else b :: f t\n"),
("drop spaces, b = 32","UInt8 compare",R+"  | [] => []\n  | b :: t => if b = 32 then f t else b :: f t\n"),
("drop spaces, pattern 32 :: t","number in a pattern",R+"  | [] => []\n  | 32 :: t => f t\n  | b :: t => b :: f t\n"),
("drop spaces, filter","filter",X+"x.filter (· != 32)\n"),
("keep digits, filter with fun","filter",X+"x.filter (fun b => 48 ≤ b && b ≤ 57)\n"),
("reverse, ++ [b]","building",R+"  | [] => []\n  | b :: t => f t ++ [b]\n"),
("reverse, accumulator","a list that grows by ::","def g : List UInt8 → List UInt8 → List UInt8\n  | [], a => a\n  | b :: t, a => g t (b :: a)\n"+X+"g x []\n"),
("reverse, library","reverse",X+"x.reverse\n"),
("length, own","taking apart",N+"def l : List UInt8 → UInt64\n  | [] => 0\n  | _ :: t => 1 + l t\n"+X+"out (l x)\n"),
("length, .length","length",N+X+"out x.length.toUInt64\n"),
("length, Nat","Nat result",N+"def l : List UInt8 → Nat\n  | [] => 0\n  | _ :: t => l t + 1\n"+X+"out (l x).toUInt64\n"),
("sum, own","taking apart",N+"def s : List UInt8 → UInt64\n  | [] => 0\n  | b :: t => b.toUInt64 + s t\n"+X+"out (s x)\n"),
("sum, foldl","foldl",N+X+"out (x.foldl (fun a b => a + b.toUInt64) 0)\n"),
("checksum, foldl with a def","foldl",N+"def st (a : UInt64) (b : UInt8) : UInt64 := a * 31 + b.toUInt64\n"+X+"out (x.foldl st 7)\n"),
("sum, for in Id.run","for",N+X+"Id.run do\n  let mut s : UInt64 := 0\n  for b in x do\n    s := s + b.toUInt64\n  return out s\n"),
("xor of all, UInt8","UInt8 result","def s : List UInt8 → UInt8\n  | [] => 0\n  | b :: t => b ^^^ s t\n"+X+"[s x]\n"),
("count lines","UInt8 compare",N+"def l : List UInt8 → UInt64\n  | [] => 0\n  | b :: t => if b == 10 then 1 + l t else l t\n"+X+"out (l x)\n"),
("first line, takeWhile","takeWhile",X+"x.takeWhile (· != 10)\n"),
("first line, own","taking apart + building",R+"  | [] => []\n  | b :: t => if b.toUInt64 = 10 then [] else b :: f t\n"),
("after the first line","rest as a result",R+"  | [] => []\n  | b :: t => if b.toUInt64 = 10 then t else f t\n"),
("take 3","take",X+"x.take 3\n"),("drop 3","drop",X+"x.drop 3\n"),
("take, own","two arguments apart (Nat and list)","def g : Nat → List UInt8 → List UInt8\n  | 0, _ => []\n  | _, [] => []\n  | n + 1, b :: t => b :: g n t\n"+X+"g 3 x\n"),
("drop, own","two arguments apart (Nat and list)","def g : Nat → List UInt8 → List UInt8\n  | 0, l => l\n  | _, [] => []\n  | n + 1, _ :: t => g n t\n"+X+"g 3 x\n"),
("squeeze: a :: b :: t","two bytes in a pattern",R+"  | [] => []\n  | [a] => [a]\n  | a :: b :: t => if a.toUInt64 = b.toUInt64 then f (b :: t) else a :: f (b :: t)\n"),
("pairs swapped","two bytes in a pattern",R+"  | a :: b :: t => b :: a :: f t\n  | l => l\n"),
("hex, two bytes to one","two bytes in a pattern","def h (a : UInt64) : UInt64 := if a < 58 then a - 48 else a - 87\n"+R+"  | a :: b :: t => (h a.toUInt64 * 16 + h b.toUInt64).toUInt8 :: f t\n  | _ => []\n"),
("to hex","building","def h (a : UInt64) : UInt64 := if a < 10 then a + 48 else a + 87\n"+R+"  | [] => []\n  | b :: t => (h (b.toUInt64 >>> 4)).toUInt8 :: (h (b.toUInt64 &&& 15)).toUInt8 :: f t\n"),
("double each byte","building",R+"  | [] => []\n  | b :: t => b :: b :: f t\n"),
("double each byte, flatMap","flatMap",X+"x.flatMap (fun b => [b, b])\n"),
("LF to CRLF","building",R+"  | [] => []\n  | b :: t => if b.toUInt64 = 10 then 13 :: 10 :: f t else b :: f t\n"),
("let r := f t; b :: r","let in front of ::",R+"  | [] => []\n  | b :: t =>\n    let r := f t\n    b :: r\n"),
("is empty","isEmpty",X+"if x.isEmpty then [48] else x\n"),
("is empty, match in a def","taking apart",R+"  | [] => [48]\n  | b :: t => b :: t\n"),
("is empty, x = []","list compare",X+"if x = [] then [48] else x\n"),
("contains","contains",X+"if x.contains 65 then [49] else [48]\n"),
("any","any",X+"if x.any (· == 65) then [49] else [48]\n"),
("all digits, own Bool","Bool result","def d : List UInt8 → Bool\n  | [] => true\n  | b :: t => 48 ≤ b.toUInt64 && b.toUInt64 ≤ 57 && d t\n"+X+"if d x then [49] else [48]\n"),
("equal to a constant","list compare",X+"if x == [97, 98] then [49] else [48]\n"),
("starts with, two lists apart","two lists apart","def p : List UInt8 → List UInt8 → Bool\n  | [], _ => true\n  | _, [] => false\n  | a :: s, b :: t => a == b && p s t\n"+X+"if p [97, 98] x then [49] else [48]\n"),
("head?","head?",X+"match x.head? with\n  | none => []\n  | some b => [b]\n"),
("max byte","taking apart","def g : List UInt8 → UInt64 → UInt64\n  | [], a => a\n  | b :: t, a => g t (if a < b.toUInt64 then b.toUInt64 else a)\n"+X+"[(g x 0).toUInt8]\n"),
("number to decimal","building","def dec : Nat → UInt64 → List UInt8\n  | 0, _ => []\n  | n + 1, a => if a < 10 then [(a + 48).toUInt8] else dec n (a / 10) ++ [(a % 10 + 48).toUInt8]\n"+X+"dec 20 12345\n"),
("parse a number","taking apart",N+"def g : List UInt8 → UInt64 → UInt64\n  | [], a => a\n  | b :: t, a => g t (a * 10 + (b.toUInt64 - 48))\n"+X+"out (g x 0)\n"),
("greeting","text",X+"\"Hello, \".toUTF8.toList ++ x\n"),
("char codes","characters",X+"'H'.toUInt8 :: x\n"),
("x[0]!","index",X+"[x[0]!]\n"),("x[i]? ","index",X+"match x[1]? with\n  | some b => [b]\n  | none => []\n"),
("getD","index",X+"[x.getD 1 0]\n"),
("run lengths, state","taking apart + building","def g : List UInt8 → UInt64 → UInt64 → List UInt8\n  | [], c, n => [n.toUInt8, c.toUInt8]\n  | b :: t, c, n => if b.toUInt64 = c then g t c (n + 1) else n.toUInt8 :: c.toUInt8 :: g t b.toUInt64 1\n"+R+"  | [] => []\n  | b :: t => g t b.toUInt64 1\n"),
("zip with an index","index beside the list","def g : List UInt8 → UInt64 → List UInt8\n  | [], _ => []\n  | b :: t, i => (b.toUInt64 + i).toUInt8 :: g t (i + 1)\n"+X+"g x 0\n"),
("map then filter with |>.","map, filter",X+"x |>.map (· + 1) |>.filter (· != 33)\n"),
("replicate","replicate",X+"List.replicate 3 65 ++ x\n"),
]
T=[p+M for *_,p in P]; L=both.lean(W,T); assert all(b is not None for b,_ in L),[(P[i][0],e) for i,(b,e) in enumerate(L) if b is None]
ok=0
for (n,u,_),t,(a,_),(b,_) in zip(P,T,both.nano(CHK,W,T),L):
    assert a is None or a==b,("WRONG",n); c=bool(subprocess.run([FREE+"/new"],input=t.encode(),capture_output=True,check=True).stdout); ok+=c; print("  ok     " if c else "  refused",f"{n:32}{u}")
print("building, ordinary programs:",ok,"of",len(P)); sys.exit(0 if ok>15 else 1)
