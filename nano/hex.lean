-- SPDX-License-Identifier: GPL-2.0-only
-- hex < FILE: 16 bytes in a line: the place of the first one, their numbers, all in base 16, and the bytes themselves, with a dot for one that is no visible character
-- stdin: yes
-- args: count
-- status: first
def digit (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
def two (x : List UInt8) (b : UInt64) (o : List UInt8) : List UInt8 := put (put o (digit (b >>> 4))) (digit (b &&& 15))
-- the numbers of i .. e - 1, 16 columns
def numbers : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => numbers n x (i + 1) e (if i < e then two x (rd x i) (put o 32) else put (put (put o 32) 32) 32)
def letters : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then letters n x (i + 1) e (put o (if 32 < rd x i && rd x i < 127 then rd x i else 46)) else o
def place (x : List UInt8) (p : UInt64) (o : List UInt8) : List UInt8 := two x (p &&& 255) (two x ((p >>> 8) &&& 255) (put o (digit ((p >>> 16) &&& 15))))
def lines : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, e, o => o
  | n + 1, x, i, e, o => if i < e then lines n x (i + 16) e (put (letters 16 x i e (put (put (numbers 16 x i e (put (place x (i - 1) o) 32)) 32) 32)) 10) else o
def m (x : List UInt8) : List UInt8 := if rd x 0 != 0 then put [] 1 else lines (len' x) x 1 (len x) (put [] 0)
