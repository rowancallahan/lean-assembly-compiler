-- SPDX-License-Identifier: GPL-2.0-only
-- swap: pixels of 4 bytes, blue first, for a screen that wants red first
-- stdin: yes
def go : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, p, o => o
  | n + 1, x, p, o => if p < len x then go n x (p + 4) (put (put (put (put o (rd x (p + 2))) (rd x (p + 1))) (rd x p)) (rd x (p + 3))) else o
def m (x : List UInt8) : List UInt8 := go (len' x) x 0 []
