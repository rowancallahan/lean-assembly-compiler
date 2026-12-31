-- SPDX-License-Identifier: GPL-2.0-only
/- ---- lib/Brain: how `step`, `shell` and `call` speak. Such a program is started with an event of 8 bytes, its state, and what it wanted to see:
   byte 0 of the event: what came; byte 1: a small number, or the last byte of what came; from 4 on: a number, mostly how many bytes came
   It answers: how many records, 2 bytes; the records, up to 1024; then its body, for the records to copy from -/
def bODY : UInt64 := 0x2000400
-- what goes back to the one who asked: who, and the length of its state; it sees up to n bytes from a on
def who (w s a n : UInt64) (o : Bytes) : Bytes := ce 45 n (ce 40 a (ce 41 w (ce (if w == 0 then 7 else if w == 53 then 8 else 32) s o)))
-- run program p on the k bytes at 0; the one who asked gets 1 and the length of what it gave, which is at rAW then, or 0
def exec (p k : UInt64) (o : Bytes) : Bytes := nxt 5 cEL 0 (run p k o)
-- event k with the numbers l and n for program w, which sees v bytes from a on
def tell (w k l n a v : UInt64) (o : Bytes) : Bytes := nxt 6 cEL 0 (pk eVT (k + l * 256 + n * 4294967296) (ce 45 v (ce 40 a (ce 41 w o))))
-- the file at the path of n bytes at pTH, at most 900000 bytes of it, is wanted at t. The answer: 1 and its length; 2: not there; 3: too long
def want (n t : UInt64) (o : Bytes) : Bytes := nxt 22 pTH 256 (ce 14 t (ce 12 n o))
-- the n bytes at a are a path; one that is longer than 254 is never there, and `drive` does not look at it: it stays where it is, as behind the room at pTH `drive` has its own things
def path (a n : UInt64) (o : Bytes) : Bytes := cp a pTH (if n < 255 then n else 0) o
def nulls : Nat → UInt64 → Bytes → Bytes
  | 0, k, o => o
  | n + 1, k, o => if k == 0 then o else nulls n (k - 1) (put o 0)
def app : Nat → Bytes → UInt64 → UInt64 → Bytes → Bytes
  | 0, b, i, e, o => o
  | n + 1, b, i, e, o => if i < e then app n b (i + 1) e (put o (rd b i)) else o
def answer (r b : Bytes) : Bytes := app (len' b) b 0 (len b) (nulls 1024 (1022 - len r) (app (len' r) r 0 (len r) (put (put [] (len r / 16)) 0)))
