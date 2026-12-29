-- SPDX-License-Identifier: GPL-2.0-only
-- once: does a name stand exactly once among the entries of a directory?
-- Input: the name as 11 bytes; the entries, 32 bytes each, as dir gives them
-- Output: 1 or 0
-- stdin: yes
-- 1 if the n bytes from i on are the ones from j on
def alike : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, i, j => 1
  | n + 1, x, i, j => if rd x i == rd x j then alike n x (i + 1) (j + 1) else 0
-- how many entries from p on have the name and are neither deleted nor a label or a piece of a long name; k: so far
def count : Nat → List UInt8 → UInt64 → UInt64 → UInt64
  | 0, x, p, k => k
  | n + 1, x, p, k => if p < len x then count n x (p + 32) (if rd x p != 0xE5 && rd x (p + 11) &&& 8 == 0 && alike 11 x p 0 == 1 then k + 1 else k) else k
def m (x : List UInt8) : List UInt8 := if count (len' x) x 11 0 == 1 then put [] 1 else put [] 0
