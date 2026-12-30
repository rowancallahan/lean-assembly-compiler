-- SPDX-License-Identifier: GPL-2.0-only
/- ---- lib/Records: what `drive`, `step`, `shell` and `call` have in common: the places in the base's memory, and the records that the base obeys, see drive.lean -/
def oUT : UInt64 := 0x2000000      -- what a program has given
def rAW : UInt64 := 0x200000       -- the same, kept: `drive` puts it here
def iNP : UInt64 := 0x300000       -- what comes through `|` or `<`
def cOL : UInt64 := 0x400000       -- files for one run of a tool
def rES : UInt64 := 0x600000       -- what a tool gives in the end
def mSG : UInt64 := 0x800000       -- messages of a pipeline
def rOW : UInt64 := 0x900000       -- the words of a pipeline
def pAP : UInt64 := 0xA00000       -- the output that Ctrl-F and Ctrl-B turn
def sSH : UInt64 := 0xB00000       -- the state of `shell`
def sCA : UInt64 := 0xC00000       -- the state of `call`
def cEL : UInt64 := 0x1200000      -- the cells
def eVT : UInt64 := 0x1318000      -- an event, 8 bytes
def pTH : UInt64 := 0x1310000      -- a path
def sTA : UInt64 := 0x1400000      -- the state of `step`
-- a number of 4 bytes, low one first
def l4 (x : List UInt8) (p : UInt64) : UInt64 := rd x p + rd x (p + 1) * 256 + rd x (p + 2) * 65536 + rd x (p + 3) * 16777216
def w4 (a : UInt64) (o : Bytes) : Bytes := put (put (put (put o a) (a >>> 8)) (a >>> 16)) (a >>> 24)
def rcd (k a b c : UInt64) (o : Bytes) : Bytes := w4 k (w4 c (w4 b (w4 a o)))
def cp (a b n : UInt64) (o : Bytes) : Bytes := rcd 1 a b n o
def pk (a s : UInt64) (o : Bytes) : Bytes := rcd 2 a s (s >>> 32) o
def ce (i s : UInt64) (o : Bytes) : Bytes := pk (cEL + 8 * i) s o
def run (k n : UInt64) (o : Bytes) : Bytes := rcd 3 k n 0 o
-- on with `drive`: phase f; it sees n bytes from a on
def nxt (f a n : UInt64) (o : Bytes) : Bytes := run 15 (384 + n) (cp a 384 n (cp cEL 0 384 (ce 4 f o)))
