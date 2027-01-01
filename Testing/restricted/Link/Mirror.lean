/- SPDX-License-Identifier: Apache-2.0 OR GPL-2.0-only -/
/- Box/Program.lean written as nano's tree has it: `<=`, `&&`, `!=` as nano lowers them (`==` and `<`
only) and `let y : T := E` through the identity definition nano makes. The certificate in Link/Cert
is about these; `m_eq` (Link/Meaning.lean) says `Mirror.m = m`. -/
import Nano.Main.Prelude
set_option linter.unusedVariables false
namespace Mirror
def letId (a : UInt64) : UInt64 := a
def w8 (x : List UInt8) (p : UInt64) : UInt64 :=
  rd x p + (rd x (p + 1) <<< 8) + (rd x (p + 2) <<< 16) + (rd x (p + 3) <<< 24) +
  (rd x (p + 4) <<< 32) + (rd x (p + 5) <<< 40) + (rd x (p + 6) <<< 48) + (rd x (p + 7) <<< 56)
def p8 (x : List UInt8) (o : List UInt8) (v : UInt64) : List UInt8 :=
  put (put (put (put (put (put (put (put o v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32))
    (v >>> 40)) (v >>> 48)) (v >>> 56)
def out (x : List UInt8) (k p q : UInt64) : List UInt8 := p8 x (p8 x (p8 x [] k) p) q
-- is block b in one of the k ranges at p?
def has : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, p, k, b => 0
  | n + 1, x, p, k, b =>
    if k == 0 then 0 else
    if (if b < w8 x p then (0 : UInt64) else if b - w8 x p < w8 x (p + 8) then 1 else 0) == 1 then 1
    else has n x (p + 16) (k - 1) b
def inside (x : List UInt8) (a n : UInt64) : UInt64 :=
  if (if a < w8 x 0 then (0 : UInt64) else if w8 x 8 < n then 0 else if w8 x 8 - n < a - w8 x 0 then 0 else 1) == 1
  then 1 else 0
def blk (x : List UInt8) (p k kind : UInt64) : List UInt8 :=
  let b := letId (w8 x 120);
  let a := letId (w8 x 128);
  if (if b < w8 x 16 then (0 : UInt64) else 1) == 1 then out x 0 (0 - 22) 0 else
  if has (len' x) x p k b == 0 then out x 0 (0 - 13) 0 else
  if inside x a 512 == 0 then out x 0 (0 - 14) 0 else
  out x kind b (a - w8 x 0)
def m (x : List UInt8) : List UInt8 :=
  let c := letId (w8 x 176);
  if c == 93 then out x 4 0 0 else
  if c == 64 then
    (if (if w8 x 120 == 1 then (0 : UInt64) else 1) == 1 then out x 0 (0 - 9) 0 else
     if 512 < w8 x 136 then out x 0 (0 - 22) 0 else
     if inside x (w8 x 128) (w8 x 136) == 0 then out x 0 (0 - 14) 0 else
     out x 1 (w8 x 128 - w8 x 0) (w8 x 136)) else
  if c == 0x10000 then blk x 440 (w8 x 24) 2 else
  if c == 0x10001 then blk x (440 + w8 x 24 * 16) (w8 x 32) 3 else
  out x 0 (0 - 38) 0
end Mirror
