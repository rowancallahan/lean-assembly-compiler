/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Kernel/CSpace.lhs (resolveAddressBits), on bytes, in nano's subset
-/
import Bytes.Prelude

set_option linter.unusedVariables false

/-! The text after the line `-- nano` is also a nano program: `m` from bytes to bytes.
Input, in 8-byte words (little endian): the address, the number of bits (1 to 64), the root capability (4 words), then
CNodes: slots of 4 words. A capability: kind (5 = CNode), pointer (a position in the input), radix bits + 256 * guard bits,
guard. Output, 4 words: 0, slot, bits left, 0; or `msgFromLookupFailure`'s words (1 invalid root, 3 depth mismatch, 4 guard
mismatch); 9 for a CNode of 0 bits, where the port fails; 10 for a slot outside the input. -/

-- nano
def wd (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24)
    ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)
def rsh (a : UInt64) (k : UInt64) : UInt64 := if k < 64 then a >>> k else 0
def msk (k : UInt64) : UInt64 := let a : UInt64 := 1; if k < 64 then (a <<< k) - 1 else 0 - 1
def pw (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 :=
  put (put (put (put (put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)) (a >>> 32)) (a >>> 40)) (a >>> 48)) (a >>> 56)
def res (x : List UInt8) (a : UInt64) (b : UInt64) (c : UInt64) (d : UInt64) (o : List UInt8) : List UInt8 :=
  pw x d (pw x c (pw x b (pw x a o)))
-- c: position of the capability, b: bits left
def go : Nat → List UInt8 → UInt64 → UInt64 → List UInt8 → List UInt8
  | 0, x, c, b, o => o
  | n + 1, x, c, b, o =>
    if wd x c == 5 then
      let r : UInt64 := wd x (c + 16) &&& 255;
      let g : UInt64 := wd x (c + 16) >>> 8;
      let k : UInt64 := r + g;
      if k == 0 then res x 9 0 0 0 o
      else if b < g then res x 4 b (wd x (c + 24)) g o
      else if (rsh (wd x 0) (b - g) &&& msk g) == wd x (c + 24) then
        if b < k then res x 3 b k 0 o
        else
          let p : UInt64 := wd x (c + 8) + 32 * (rsh (wd x 0) (b - k) &&& msk r);
          if b == k then res x 0 p 0 0 o
          else if len x - 32 < p then res x 10 p 0 0 o
          else if wd x p == 5 then go n x p (b - k) o
          else res x 0 p (b - k) 0 o
      else res x 4 b (wd x (c + 24)) g o
    else res x 1 0 0 0 o
def m (x : List UInt8) : List UInt8 := go 64 x 16 (wd x 8) []
