-- isort: Insertion sort of the input bytes in a Buf.
-- wanted: #14 fuel expression (inner loop fuel `i + 1`: `x` is passed along only for `len' x`); #3 `&&`/`>`
-- case (hex):  -> 
-- case (hex): 61 -> 61
-- case (hex): 69 6e 73 65 72 74 69 6f 6e 20 73 6f 72 74 -> 20 65 69 69 6e 6e 6f 6f 72 72 73 73 74 74
-- case (hex): ff fe fd fc fb fa f9 f8 f7 f6 f5 f4 f3 f2 f1 f0 ef ee ed ec eb ea e9 e8 e7 e6 e5 e4 e3 e2 e1 e0 df de dd dc db da d9 d8 d7 d6 d5 d4 d3 d2 d1 d0 cf ce cd cc cb ca c9 c8 c7 c6 c5 c4 c3 c2 c1 c0 bf be bd bc bb ba b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 af ae ad ac ab aa a9 a8 a7 a6 a5 a4 a3 a2 a1 a0 9f 9e 9d 9c -> 9c 9d 9e 9f a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 aa ab ac ad ae af b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 ba bb bc bd be bf c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 ca cb cc cd ce cf d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 da db dc dd de df e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 ea eb ec ed ee ef f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 fa fb fc fd fe ff
-- case (hex): 05 05 01 ff 00 05 -> 00 01 05 05 05 ff
-- case (hex): 0b 30 55 7a 9f c4 e9 0e 33 58 7d a2 c7 ec 11 36 5b 80 a5 ca ef 14 39 5e 83 a8 cd f2 17 3c 61 86 ab d0 f5 1a 3f 64 89 ae d3 f8 1d 42 67 8c b1 d6 fb 20 45 6a 8f b4 d9 fe 23 48 6d 92 b7 dc 01 26 4b 70 95 ba df 04 29 4e 73 98 bd e2 07 2c 51 76 9b c0 e5 0a 2f 54 79 9e c3 e8 0d 32 57 7c a1 c6 eb 10 35 5a 7f a4 c9 ee 13 38 5d 82 a7 cc f1 16 3b 60 85 aa cf f4 19 3e 63 88 ad d2 f7 1c 41 66 8b b0 d5 fa 1f 44 69 8e b3 d8 fd 22 47 6c 91 b6 db 00 25 4a 6f 94 -> 00 01 04 07 0a 0b 0d 0e 10 11 13 14 16 17 19 1a 1c 1d 1f 20 22 23 25 26 29 2c 2f 30 32 33 35 36 38 39 3b 3c 3e 3f 41 42 44 45 47 48 4a 4b 4e 51 54 55 57 58 5a 5b 5d 5e 60 61 63 64 66 67 69 6a 6c 6d 6f 70 73 76 79 7a 7c 7d 7f 80 82 83 85 86 88 89 8b 8c 8e 8f 91 92 94 95 98 9b 9e 9f a1 a2 a4 a5 a7 a8 aa ab ad ae b0 b1 b3 b4 b6 b7 ba bd c0 c3 c4 c6 c7 c9 ca cc cd cf d0 d2 d3 d5 d6 d8 d9 db dc df e2 e5 e8 e9 eb ec ee ef f1 f2 f4 f5 f7 f8 fa fb fd fe
def load : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b => load n x (i + 1) (bpush b (rd x i))
def ins : Nat → UInt64 → UInt64 → Buf → Buf
  | 0, j, k, b => b
  | n + 1, j, k, b =>
    if j == 0 then bset b 0 k
    else if k < bget b (j - 1) then ins n (j - 1) k (bset b j (bget b (j - 1)))
    else bset b j k
def srt : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b => srt n x (i + 1) (ins (len' x) i (bget b i) b)
def dump : Nat → List UInt8 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, i, b, o => o
  | n + 1, x, i, b, o => dump n x (i + 1) b (put o (bget b i))
def m (x : List UInt8) : List UInt8 := dump (len' x) x 0 (srt (len' x) x 0 (load (len' x) x 0 bnew)) []
