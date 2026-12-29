-- SPDX-License-Identifier: GPL-2.0-only
-- cmp FILE FILE: the first place where two files differ
-- lib: Files Print
-- stdin: no
-- args: count
-- files: all
-- status: first
def lit : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, s, o => o
  | n + 1, x, s, o => if s == 0 then o else lit n x (s >>> 8) (put o (s &&& 255))
def two (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa73656c (lit 8 x 0x6966206f77742073 (lit 8 x 0x656b617420706d63 o))
def same (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x202c (lit 8 x 0x656d617320656874 o)
def bytes (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa736574796220 o
def one (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x2072 (lit 8 x 0x657466612073646e (lit 8 x 0x6520656c69662074 (lit 8 x 0x7372696620656874 o)))
def on (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6e6f (lit 8 x 0x2073656f6720646e (lit 8 x 0x6f63657320656874 (lit 8 x 0x202c736574796220 o)))
def snd (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x207265 (lit 8 x 0x7466612073646e65 (lit 8 x 0x20656c696620646e (lit 8 x 0x6f63657320656874 o)))
def fst (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0xa6e (lit 8 x 0x6f2073656f672074 (lit 8 x 0x7372696620656874 (lit 8 x 0x202c736574796220 o)))
def place (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x20657479 (lit 8 x 0x6220746120726566 (lit 8 x 0x6669642079656874 o))
def line (x : List UInt8) (o : List UInt8) : List UInt8 := lit 8 x 0x2065 (lit 8 x 0x6e696c206e69202c o)
-- the first place from i on that is not as from j on; e and d: the ends
def alike : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, j, d => i
  | n + 1, x, i, e, j, d => if i < e && j < d then (if rd x i == rd x j then alike n x (i + 1) e (j + 1) d else i) else i
def newlines : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, i, e, a => a
  | n + 1, x, i, e, a => if i < e then newlines n x (i + 1) e (if rd x i == 10 then a + 1 else a) else a
-- the files are i .. e - 1 and e + 4 .. d - 1; they are the same up to p
def tell (x : List UInt8) (i e d p : UInt64) : List UInt8 :=
  if p == e && p - i == d - (e + 4) then bytes x (dec 20 x (p - i) (same x (put [] 0))) else
  if p == e then on x (dec 20 x (p - i) (one x (put [] 1))) else
  if p - i == d - (e + 4) then fst x (dec 20 x (p - i) (snd x (put [] 1))) else
  put (dec 20 x (newlines (len' x) x i p 1) (line x (dec 20 x (p - i + 1) (place x (put [] 1))))) 10
def m (x : List UInt8) : List UInt8 :=
  let l := len x;
  if l == 1 then two x (put [] 2) else
  let e := 5 + size x 1;
  if e == l then two x (put [] 2) else
  let d := e + 4 + size x e;
  if d == l then tell x 5 e d (alike (len' x) x 5 e (e + 4) d) else two x (put [] 2)
