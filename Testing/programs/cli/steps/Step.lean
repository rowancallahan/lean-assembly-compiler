-- What every step has (Testing/notes/STREAMING.md). Input: the arguments as always; a byte, 1 if the input has ended; the length of the state in 4 bytes, high one first; the state; the piece.
-- Output: what comes out, the new state, its length in 4 bytes, the exit status. A state of length 0 is the start.
def big4 (x : List UInt8) (i : UInt64) : UInt64 := ((rd x i * 256 + rd x (i + 1)) * 256 + rd x (i + 2)) * 256 + rd x (i + 3)
-- where the piece starts; e: where the arguments end, the state starts at e + 5
def pieceAt (x : List UInt8) (e : UInt64) : UInt64 := e + 5 + big4 x (e + 1)
-- a number of n bytes at i, low one first
def word : Nat → List UInt8 → UInt64 → UInt64
  | 0, x, i => 0
  | n + 1, x, i => rd x i + word n x (i + 1) * 256
def putWord : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, v, o => o
  | n + 1, x, v, o => putWord n x (v >>> 8) (put o (v &&& 255))
-- the end of the output: the length of the state (below 256) and the status
def close (x : List UInt8) (n s : UInt64) (o : List UInt8) : List UInt8 := put (put (put (put (put o 0) 0) 0) n) s
