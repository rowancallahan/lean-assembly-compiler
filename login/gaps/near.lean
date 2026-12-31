/- After AES/Basic, GF, SBox and Spec.lean of https://github.com/keithadler/lean-aes, commit b70ac45, changed so that nano takes it; aesgaps.py makes this text and names each change. The licence of the original:

MIT License

Copyright (c) 2026 Keith Adler

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
structure Word where
  b0 : UInt64
  b1 : UInt64
  b2 : UInt64
  b3 : UInt64
structure State where
  c0 : Word
  c1 : Word
  c2 : Word
  c3 : Word
def wxor (a b : Word) : Word := ⟨a.b0 ^^^ b.b0, a.b1 ^^^ b.b1, a.b2 ^^^ b.b2, a.b3 ^^^ b.b3⟩
def sxor (a b : State) : State := ⟨wxor a.c0 b.c0, wxor a.c1 b.c1, wxor a.c2 b.c2, wxor a.c3 b.c3⟩
def xtime (b : UInt8) : UInt8 := if b &&& 0x80 = 0 then b <<< 1 else (b <<< 1) ^^^ 0x1b
def mulLoop : Nat → UInt8 → UInt8 → UInt8 → UInt8
  | 0, _, _, acc => acc
  | n + 1, a, b, acc => mulLoop n (a >>> 1) (xtime b) (if a &&& 1 = 0 then acc else acc ^^^ b)
def mul (a b : UInt8) : UInt8 := mulLoop 8 a b 0
def sboxTable (i : UInt64) : UInt64 := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0xc56f6bf27b777c63 else 0x76abd7fe2b670130) else (if i < 3 then 0xf04759fa7dc982ca else 0xc072a49cafa2d4ad)) else (if i < 6 then (if i < 5 then 0xccf73f362693fdb7 else 0x1531d871f1e5a534) else (if i < 7 then 0x9a059618c323c704 else 0x75b227ebe2801207))) else (if i < 12 then (if i < 10 then (if i < 9 then 0xa05a6e1b1a2c8309 else 0x842fe329b3d63b52) else (if i < 11 then 0x5bb1fc20ed00d153 else 0xcf584c4a39becb6a)) else (if i < 14 then (if i < 13 then 0x85334d43fbaaefd0 else 0xa89f3c507f02f945) else (if i < 15 then 0xf5389d928f40a351 else 0xd2f3ff1021dab6bc)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0x1744975fec130ccd else 0x73195d643d7ea7c4) else (if i < 19 then 0x88902a22dc4f8160 else 0xdb0b5ede14b8ee46)) else (if i < 22 then (if i < 21 then 0x5c2406490a3a32e0 else 0x79e4959162acd3c2) else (if i < 23 then 0xa94ed58d6d37c8e7 else 0x8ae7a65eaf4566c))) else (if i < 28 then (if i < 26 then (if i < 25 then 0xc6b4a61c2e2578ba else 0x8a8bbd4b1f74dde8) else (if i < 27 then 0xef6034866b53e70 else 0x9e1dc186b9573561)) else (if i < 30 then (if i < 29 then 0x948ed9691198f8e1 else 0xdf2855cee9871e9b) else (if i < 31 then 0x6842e6bf0d89a18c else 0x16bb54b00f2d9941)))))
def invSboxTable (i : UInt64) : UInt64 := (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x38a53630d56a0952 else 0xfbd7f3819ea340bf) else (if i < 3 then 0x87ff2f9b8239e37c else 0xcbe9dec444438e34)) else (if i < 6 then (if i < 5 then 0x3d23c2a632947b54 else 0x4ec3fa420b954cee) else (if i < 7 then 0xb224d92866a12e08 else 0x25d18b6d49a25b76))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x1698688664f6f872 else 0x92b6655dcc5ca4d4) else (if i < 11 then 0xdab9edfd5048706c else 0x849d8da75746155e)) else (if i < 14 then (if i < 13 then 0xad3bc8c00abd890 else 0x645b3b80558e4f7) else (if i < 15 then 0x20f3fca8f1e2cd0 else 0x6b8a130103bdafc1)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then 0xeadc674f4111913a else 0x73e6b4f0cecff297) else (if i < 19 then 0x8535ade72274ac96 else 0x6edf751ce837f9e2)) else (if i < 22 then (if i < 21 then 0x89c5291d711af147 else 0x1bbe18aa0e62b76f) else (if i < 23 then 0x2079d2c64b3e56fc else 0xf45acd78fec0db9a))) else (if i < 28 then (if i < 26 then (if i < 25 then 0x31c7078833a8dd1f else 0x5fec8027591012b1) else (if i < 27 then 0xd4ab519a97f5160 else 0xef9cc9939f7ae52d)) else (if i < 30 then (if i < 29 then 0xb0f52aae4d3be0a0 else 0x619953833cbbebc8) else (if i < 31 then 0x26d677ba7e042b17 else 0x7d0c2155631469e1)))))
def sbox (b : UInt8) : UInt8 := (sboxTable (b.toUInt64 / 8) >>> (b.toUInt64 % 8 * 8)).toUInt8
def invSbox (b : UInt8) : UInt8 := (invSboxTable (b.toUInt64 / 8) >>> (b.toUInt64 % 8 * 8)).toUInt8
def subBytes (s : State) : State := ⟨⟨(sbox s.c0.b0.toUInt8).toUInt64, (sbox s.c0.b1.toUInt8).toUInt64, (sbox s.c0.b2.toUInt8).toUInt64, (sbox s.c0.b3.toUInt8).toUInt64⟩, ⟨(sbox s.c1.b0.toUInt8).toUInt64, (sbox s.c1.b1.toUInt8).toUInt64, (sbox s.c1.b2.toUInt8).toUInt64, (sbox s.c1.b3.toUInt8).toUInt64⟩, ⟨(sbox s.c2.b0.toUInt8).toUInt64, (sbox s.c2.b1.toUInt8).toUInt64, (sbox s.c2.b2.toUInt8).toUInt64, (sbox s.c2.b3.toUInt8).toUInt64⟩, ⟨(sbox s.c3.b0.toUInt8).toUInt64, (sbox s.c3.b1.toUInt8).toUInt64, (sbox s.c3.b2.toUInt8).toUInt64, (sbox s.c3.b3.toUInt8).toUInt64⟩⟩
def shiftRows (s : State) : State :=
  ⟨⟨s.c0.b0, s.c1.b1, s.c2.b2, s.c3.b3⟩,
   ⟨s.c1.b0, s.c2.b1, s.c3.b2, s.c0.b3⟩,
   ⟨s.c2.b0, s.c3.b1, s.c0.b2, s.c1.b3⟩,
   ⟨s.c3.b0, s.c0.b1, s.c1.b2, s.c2.b3⟩⟩
def mixColumn (w : Word) : Word :=
  ⟨(mul 0x02 w.b0.toUInt8).toUInt64 ^^^ (mul 0x03 w.b1.toUInt8).toUInt64 ^^^ w.b2 ^^^ w.b3,
   w.b0 ^^^ (mul 0x02 w.b1.toUInt8).toUInt64 ^^^ (mul 0x03 w.b2.toUInt8).toUInt64 ^^^ w.b3,
   w.b0 ^^^ w.b1 ^^^ (mul 0x02 w.b2.toUInt8).toUInt64 ^^^ (mul 0x03 w.b3.toUInt8).toUInt64,
   (mul 0x03 w.b0.toUInt8).toUInt64 ^^^ w.b1 ^^^ w.b2 ^^^ (mul 0x02 w.b3.toUInt8).toUInt64⟩
def mixColumns (s : State) : State := ⟨mixColumn s.c0, mixColumn s.c1, mixColumn s.c2, mixColumn s.c3⟩
def addRoundKey (s k : State) : State := sxor s k
def invShiftRows (s : State) : State :=
  ⟨⟨s.c0.b0, s.c3.b1, s.c2.b2, s.c1.b3⟩,
   ⟨s.c1.b0, s.c0.b1, s.c3.b2, s.c2.b3⟩,
   ⟨s.c2.b0, s.c1.b1, s.c0.b2, s.c3.b3⟩,
   ⟨s.c3.b0, s.c2.b1, s.c1.b2, s.c0.b3⟩⟩
def invSubBytes (s : State) : State := ⟨⟨(invSbox s.c0.b0.toUInt8).toUInt64, (invSbox s.c0.b1.toUInt8).toUInt64, (invSbox s.c0.b2.toUInt8).toUInt64, (invSbox s.c0.b3.toUInt8).toUInt64⟩, ⟨(invSbox s.c1.b0.toUInt8).toUInt64, (invSbox s.c1.b1.toUInt8).toUInt64, (invSbox s.c1.b2.toUInt8).toUInt64, (invSbox s.c1.b3.toUInt8).toUInt64⟩, ⟨(invSbox s.c2.b0.toUInt8).toUInt64, (invSbox s.c2.b1.toUInt8).toUInt64, (invSbox s.c2.b2.toUInt8).toUInt64, (invSbox s.c2.b3.toUInt8).toUInt64⟩, ⟨(invSbox s.c3.b0.toUInt8).toUInt64, (invSbox s.c3.b1.toUInt8).toUInt64, (invSbox s.c3.b2.toUInt8).toUInt64, (invSbox s.c3.b3.toUInt8).toUInt64⟩⟩
def invMixColumn (w : Word) : Word :=
  ⟨(mul 0x0e w.b0.toUInt8).toUInt64 ^^^ (mul 0x0b w.b1.toUInt8).toUInt64 ^^^ (mul 0x0d w.b2.toUInt8).toUInt64 ^^^ (mul 0x09 w.b3.toUInt8).toUInt64,
   (mul 0x09 w.b0.toUInt8).toUInt64 ^^^ (mul 0x0e w.b1.toUInt8).toUInt64 ^^^ (mul 0x0b w.b2.toUInt8).toUInt64 ^^^ (mul 0x0d w.b3.toUInt8).toUInt64,
   (mul 0x0d w.b0.toUInt8).toUInt64 ^^^ (mul 0x09 w.b1.toUInt8).toUInt64 ^^^ (mul 0x0e w.b2.toUInt8).toUInt64 ^^^ (mul 0x0b w.b3.toUInt8).toUInt64,
   (mul 0x0b w.b0.toUInt8).toUInt64 ^^^ (mul 0x0d w.b1.toUInt8).toUInt64 ^^^ (mul 0x09 w.b2.toUInt8).toUInt64 ^^^ (mul 0x0e w.b3.toUInt8).toUInt64⟩
def invMixColumns (s : State) : State := ⟨invMixColumn s.c0, invMixColumn s.c1, invMixColumn s.c2, invMixColumn s.c3⟩
structure Key where
  w0 : Word
  w1 : Word
  w2 : Word
  w3 : Word
  w4 : Word
  w5 : Word
  w6 : Word
  w7 : Word
def rotWord (w : Word) : Word := ⟨w.b1, w.b2, w.b3, w.b0⟩
def subWord (w : Word) : Word := ⟨(sbox w.b0.toUInt8).toUInt64, (sbox w.b1.toUInt8).toUInt64, (sbox w.b2.toUInt8).toUInt64, (sbox w.b3.toUInt8).toUInt64⟩
def rconByte : Nat → UInt8 → UInt8
  | 0, a => a
  | j + 1, a => rconByte j (xtime a)
def rconAt : Nat → UInt64 → UInt8 → UInt8
  | 0, _, a => a
  | n + 1, j, a => if j = 1 then a else rconAt n (j - 1) (xtime a)
def word (w : Buf) (i : UInt64) : Word := ⟨bget w (4 * i), bget w (4 * i + 1), bget w (4 * i + 2), bget w (4 * i + 3)⟩
def rcon (j : UInt64) : Word := ⟨(rconAt 8 j 1).toUInt64, 0, 0, 0⟩
def nextWord (i : UInt64) (w : Buf) : Word :=
  let temp := word w (i - 1)
  let temp :=
    if i % 8 = 0 then wxor (subWord (rotWord temp)) (rcon (i / 8))
    else if i % 8 = 4 then subWord temp
    else temp
  wxor (word w (i - 8)) temp
def push (w : Buf) (a : Word) : Buf := bpush (bpush (bpush (bpush w a.b0) a.b1) a.b2) a.b3
def expandFrom : Nat → UInt64 → Buf → Buf
  | 0, _, w => w
  | n + 1, i, w => expandFrom n (i + 1) (push w (nextWord i w))
def keyExpansion (k : Buf) : Buf := expandFrom 52 8 k
def roundKey (w : Buf) (r : UInt64) : State :=
  ⟨word w (4 * r), word w (4 * r + 1), word w (4 * r + 2), word w (4 * r + 3)⟩
def cipherRounds : Nat → Buf → UInt64 → State → State
  | 0, _, _, s => s
  | n + 1, w, r, s => cipherRounds n w (r + 1) (addRoundKey (mixColumns (shiftRows (subBytes s))) (roundKey w r))
def lastRound (w : Buf) (s : State) : State := addRoundKey (shiftRows (subBytes s)) (roundKey w 14)
def cipher (w : Buf) (input : State) : State :=
  let s := addRoundKey input (roundKey w 0)
  lastRound w (cipherRounds 13 w 1 s)
def invCipherRounds : Nat → Buf → UInt64 → State → State
  | 0, _, _, s => s
  | n + 1, w, r, s =>
    invCipherRounds n w (r - 1) (invMixColumns (addRoundKey (invSubBytes (invShiftRows s)) (roundKey w r)))
def invLastRound (w : Buf) (s : State) : State := addRoundKey (invSubBytes (invShiftRows s)) (roundKey w 0)
def invCipher (w : Buf) (input : State) : State :=
  let s := addRoundKey input (roundKey w 14)
  invLastRound w (invCipherRounds 13 w 13 s)
def encrypt (key : Buf) (block : State) : State := cipher (keyExpansion key) block
def decrypt (key : Buf) (block : State) : State := invCipher (keyExpansion key) block
def keyOf : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, _, _, w => w
  | n + 1, x, i, w => keyOf n x (i + 1) (bpush w (rd x i))
def putw (o : Bytes) (a : Word) : Bytes := put (put (put (put o a.b0) a.b1) a.b2) a.b3
def puts' (r : State) : Bytes := putw (putw (putw (putw [] r.c0) r.c1) r.c2) r.c3
def block (x : List UInt8) : State := ⟨⟨rd x 33, rd x 34, rd x 35, rd x 36⟩, ⟨rd x 37, rd x 38, rd x 39, rd x 40⟩, ⟨rd x 41, rd x 42, rd x 43, rd x 44⟩, ⟨rd x 45, rd x 46, rd x 47, rd x 48⟩⟩
def m (x : List UInt8) : List UInt8 := if rd x 0 = 0 then puts' (encrypt (keyOf 32 x 1 bnew) (block x)) else puts' (decrypt (keyOf 32 x 1 bnew) (block x))
