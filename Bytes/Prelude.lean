/-
SPDX-License-Identifier: GPL-2.0-only
Not a port: nano's functions on bytes, as this port needs them to read a nano program as Lean.
-/

def rd (x : List UInt8) (i : UInt64) : UInt64 := (x.getD i.toNat 0).toUInt64
def put (o : List UInt8) (b : UInt64) : List UInt8 := o ++ [b.toUInt8]
def len (x : List UInt8) : UInt64 := x.length.toUInt64
