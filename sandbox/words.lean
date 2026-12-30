-- SPDX-License-Identifier: GPL-2.0-only
-- words: a line of at most 4095 bytes -> its words, a 0 behind each, and one more 0 at the end
-- stdin: yes
-- y: 1 inside of a word
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, i, y, o => o
  | n + 1, x, i, y, o => if i < len x then (if rd x i == 32 then go n x (i + 1) 0 (if y == 1 then put o 0 else o) else go n x (i + 1) 1 (put o (rd x i))) else (if y == 1 then put o 0 else o)
def m (x : List UInt8) : List UInt8 := put (go 4096 x 0 0 []) 0
