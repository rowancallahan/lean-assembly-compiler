/-
SPDX-License-Identifier: GPL-2.0-only
Copyright 2014, General Dynamics C4 Systems
Copyright 2020, Data61, CSIRO (ABN 41 687 119 230)
Copyright 2022, Proofcraft Pty Ltd
Lean port 2026, from l4v 3f1683ca0e02: spec/haskell/src/SEL4/Kernel/CSpace.lhs (resolveAddressBits), on bytes, in nano's subset
-/
import Bytes.Prelude

set_option linter.unusedVariables false

/-! `Bytes/Lookup.lean` again, same input and output, with structures and enumerations; nano's main line refuses it, the
version in `nano/records.sh` accepts it. Only tested (`nano/records.sh`). -/

-- nano
structure CPtr where
  w : UInt64
inductive Kind where
  | null | cnode | other
structure CNode where
  ptr : UInt64
  bits : UInt64
  guard : UInt64
  guardSize : UInt64
structure Cap where
  kind : Kind
  node : CNode
inductive Tag where
  | slot | invalidRoot | depthMismatch | guardMismatch | bad | outside
structure Res where
  tag : Tag
  a : UInt64
  b : UInt64
  c : UInt64
def wd (x : List UInt8) (i : UInt64) : UInt64 :=
  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24)
    ||| (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)
def rsh (a : UInt64) (k : UInt64) : UInt64 := if k < 64 then a >>> k else 0
def msk (k : UInt64) : UInt64 := let a : UInt64 := 1; if k < 64 then (a <<< k) - 1 else 0 - 1
def pw (x : List UInt8) (a : UInt64) (o : List UInt8) : List UInt8 :=
  put (put (put (put (put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)) (a >>> 32)) (a >>> 40)) (a >>> 48)) (a >>> 56)
def code (t : Tag) : UInt64 := match t with | .slot => 0 | .invalidRoot => 1 | .depthMismatch => 3 | .guardMismatch => 4 | .bad => 9 | .outside => 10
def isCNode (k : Kind) : Bool := match k with | .null => false | .cnode => true | .other => false
def getCap (x : List UInt8) (p : UInt64) : Cap :=
  let k := wd x p; let w := wd x (p + 16);
  Cap.mk (if k == 5 then Kind.cnode else if k == 0 then Kind.null else Kind.other) (CNode.mk (wd x (p + 8)) (w &&& 255) (wd x (p + 24)) (w >>> 8))
def go : Nat → List UInt8 → CPtr → Cap → UInt64 → Res
  | 0, x, a, c, bits => Res.mk Tag.bad 0 0 0
  | n + 1, x, a, c, bits =>
    if isCNode c.kind then
      let levelBits : UInt64 := c.node.bits + c.node.guardSize;
      if levelBits == 0 then Res.mk Tag.bad 0 0 0
      else if bits < c.node.guardSize then Res.mk Tag.guardMismatch bits c.node.guard c.node.guardSize
      else if (rsh a.w (bits - c.node.guardSize) &&& msk c.node.guardSize) == c.node.guard then
        if bits < levelBits then Res.mk Tag.depthMismatch bits levelBits 0
        else
          let slot : UInt64 := c.node.ptr + 32 * (rsh a.w (bits - levelBits) &&& msk c.node.bits);
          let next : Cap := getCap x slot;
          if bits == levelBits then Res.mk Tag.slot slot 0 0
          else if len x - 32 < slot then Res.mk Tag.outside slot 0 0
          else if isCNode next.kind then go n x a next (bits - levelBits)
          else Res.mk Tag.slot slot (bits - levelBits) 0
      else Res.mk Tag.guardMismatch bits c.node.guard c.node.guardSize
    else Res.mk Tag.invalidRoot 0 0 0
def m (x : List UInt8) : List UInt8 :=
  let r : Res := go 64 x (CPtr.mk (wd x 0)) (getCap x 16) (wd x 8);
  pw x r.c (pw x r.b (pw x r.a (pw x (code r.tag) [])))
