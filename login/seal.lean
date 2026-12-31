-- SPDX-License-Identifier: GPL-2.0-only
-- seal: encrypts or decrypts one block of the disk, AES-256 in mode XTS (spec/Aes.lean). No table and no branch depends on a secret: the time is the same for each key.
-- Input: at 0 what to do, 0 encrypt, 1 decrypt, 2 decrypt the header of the disk and look at it; at 8 the key, 64 bytes; at 72 the number of the block, 8 bytes, low one first; from 80 on the bytes, a multiple of 64. Output: as many bytes. For 2: a 1 and the first 64 bytes if the 384 behind them are zeros, else only a 0.
-- 64 bytes are 8 numbers, the planes: bit j of plane k is bit k of byte j.
-- stdin: yes
-- Cells of the buffer: 0 to 7 the planes; 8, 16, 24 three more sets of planes; 40 to 159 the planes of the 15 round keys; 160 to 399 the bytes of the round keys; 400 to 911 the bytes that XTS adds, 16 for each piece
-- the planes at d become the product of those at p and q in GF(2^8), byte by byte
def mul (x : List UInt8) (d p q : UInt64) (b : Buf) : Buf :=
  let a0 := bget b (p + 0);
  let a1 := bget b (p + 1);
  let a2 := bget b (p + 2);
  let a3 := bget b (p + 3);
  let a4 := bget b (p + 4);
  let a5 := bget b (p + 5);
  let a6 := bget b (p + 6);
  let a7 := bget b (p + 7);
  let c0 := bget b (q + 0);
  let c1 := bget b (q + 1);
  let c2 := bget b (q + 2);
  let c3 := bget b (q + 3);
  let c4 := bget b (q + 4);
  let c5 := bget b (q + 5);
  let c6 := bget b (q + 6);
  let c7 := bget b (q + 7);
  let h14 := (a7 &&& c7);
  let h13 := (a6 &&& c7) ^^^ (a7 &&& c6);
  let h12 := (a5 &&& c7) ^^^ (a6 &&& c6) ^^^ (a7 &&& c5);
  let h11 := (a4 &&& c7) ^^^ (a5 &&& c6) ^^^ (a6 &&& c5) ^^^ (a7 &&& c4);
  let h10 := (a3 &&& c7) ^^^ (a4 &&& c6) ^^^ (a5 &&& c5) ^^^ (a6 &&& c4) ^^^ (a7 &&& c3) ^^^ h14;
  let h9 := (a2 &&& c7) ^^^ (a3 &&& c6) ^^^ (a4 &&& c5) ^^^ (a5 &&& c4) ^^^ (a6 &&& c3) ^^^ (a7 &&& c2) ^^^ h13 ^^^ h14;
  let h8 := (a1 &&& c7) ^^^ (a2 &&& c6) ^^^ (a3 &&& c5) ^^^ (a4 &&& c4) ^^^ (a5 &&& c3) ^^^ (a6 &&& c2) ^^^ (a7 &&& c1) ^^^ h12 ^^^ h13;
  bset (bset (bset (bset (bset (bset (bset (bset b (d + 0) ((a0 &&& c0) ^^^ h8)) (d + 1) ((a0 &&& c1) ^^^ (a1 &&& c0) ^^^ h8 ^^^ h9)) (d + 2) ((a0 &&& c2) ^^^ (a1 &&& c1) ^^^ (a2 &&& c0) ^^^ h9 ^^^ h10)) (d + 3) ((a0 &&& c3) ^^^ (a1 &&& c2) ^^^ (a2 &&& c1) ^^^ (a3 &&& c0) ^^^ h8 ^^^ h10 ^^^ h11)) (d + 4) ((a0 &&& c4) ^^^ (a1 &&& c3) ^^^ (a2 &&& c2) ^^^ (a3 &&& c1) ^^^ (a4 &&& c0) ^^^ h8 ^^^ h9 ^^^ h11 ^^^ h12)) (d + 5) ((a0 &&& c5) ^^^ (a1 &&& c4) ^^^ (a2 &&& c3) ^^^ (a3 &&& c2) ^^^ (a4 &&& c1) ^^^ (a5 &&& c0) ^^^ h9 ^^^ h10 ^^^ h12 ^^^ h13)) (d + 6) ((a0 &&& c6) ^^^ (a1 &&& c5) ^^^ (a2 &&& c4) ^^^ (a3 &&& c3) ^^^ (a4 &&& c2) ^^^ (a5 &&& c1) ^^^ (a6 &&& c0) ^^^ h10 ^^^ h11 ^^^ h13 ^^^ h14)) (d + 7) ((a0 &&& c7) ^^^ (a1 &&& c6) ^^^ (a2 &&& c5) ^^^ (a3 &&& c4) ^^^ (a4 &&& c3) ^^^ (a5 &&& c2) ^^^ (a6 &&& c1) ^^^ (a7 &&& c0) ^^^ h11 ^^^ h12 ^^^ h14)
-- .. the square
def sqr (x : List UInt8) (d p : UInt64) (b : Buf) : Buf :=
  let a0 := bget b (p + 0);
  let a1 := bget b (p + 1);
  let a2 := bget b (p + 2);
  let a3 := bget b (p + 3);
  let a4 := bget b (p + 4);
  let a5 := bget b (p + 5);
  let a6 := bget b (p + 6);
  let a7 := bget b (p + 7);
  bset (bset (bset (bset (bset (bset (bset (bset b (d + 0) (a0 ^^^ a4 ^^^ a6)) (d + 1) (a4 ^^^ a6 ^^^ a7)) (d + 2) (a1 ^^^ a5)) (d + 3) (a4 ^^^ a5 ^^^ a6 ^^^ a7)) (d + 4) (a2 ^^^ a4 ^^^ a7)) (d + 5) (a5 ^^^ a6)) (d + 6) (a3 ^^^ a5)) (d + 7) (a6 ^^^ a7)
-- a^254: the inverse
def inv (x : List UInt8) (b : Buf) : Buf :=
  let b := mul x 16 8 0 (sqr x 8 0 b);
  let b := mul x 16 24 16 (sqr x 24 24 (sqr x 24 16 b));
  let b := mul x 24 16 24 (sqr x 16 16 (sqr x 16 16 (sqr x 16 16 (sqr x 16 16 b))));
  mul x 0 24 8 b
def sub (x : List UInt8) (b : Buf) : Buf :=
  let b := inv x b;
  let a0 := bget b 0;
  let a1 := bget b 1;
  let a2 := bget b 2;
  let a3 := bget b 3;
  let a4 := bget b 4;
  let a5 := bget b 5;
  let a6 := bget b 6;
  let a7 := bget b 7;
  bset (bset (bset (bset (bset (bset (bset (bset b 0 (a0 ^^^ a4 ^^^ a5 ^^^ a6 ^^^ a7 ^^^ 0xFFFFFFFFFFFFFFFF)) 1 (a1 ^^^ a5 ^^^ a6 ^^^ a7 ^^^ a0 ^^^ 0xFFFFFFFFFFFFFFFF)) 2 (a2 ^^^ a6 ^^^ a7 ^^^ a0 ^^^ a1)) 3 (a3 ^^^ a7 ^^^ a0 ^^^ a1 ^^^ a2)) 4 (a4 ^^^ a0 ^^^ a1 ^^^ a2 ^^^ a3)) 5 (a5 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ 0xFFFFFFFFFFFFFFFF)) 6 (a6 ^^^ a2 ^^^ a3 ^^^ a4 ^^^ a5 ^^^ 0xFFFFFFFFFFFFFFFF)) 7 (a7 ^^^ a3 ^^^ a4 ^^^ a5 ^^^ a6)
def unsub (x : List UInt8) (b : Buf) : Buf :=
  let a0 := bget b 0;
  let a1 := bget b 1;
  let a2 := bget b 2;
  let a3 := bget b 3;
  let a4 := bget b 4;
  let a5 := bget b 5;
  let a6 := bget b 6;
  let a7 := bget b 7;
  inv x (bset (bset (bset (bset (bset (bset (bset (bset b 0 (a2 ^^^ a5 ^^^ a7 ^^^ 0xFFFFFFFFFFFFFFFF)) 1 (a3 ^^^ a6 ^^^ a0)) 2 (a4 ^^^ a7 ^^^ a1 ^^^ 0xFFFFFFFFFFFFFFFF)) 3 (a5 ^^^ a0 ^^^ a2)) 4 (a6 ^^^ a1 ^^^ a3)) 5 (a7 ^^^ a2 ^^^ a4)) 6 (a0 ^^^ a3 ^^^ a5)) 7 (a1 ^^^ a4 ^^^ a6))
-- the rows of a plane: row r goes r places to the left; and back
def rows (x : List UInt8) (a : UInt64) : UInt64 :=
  let p := a >>> 4;
  let q := a <<< 12;
  let r := a >>> 8;
  let s := a <<< 8;
  let t := a >>> 12;
  let u := a <<< 4;
  (a &&& 0x1111111111111111) ^^^ (p &&& 0x0222022202220222) ^^^ (q &&& 0x2000200020002000) ^^^ (r &&& 0x0044004400440044) ^^^ (s &&& 0x4400440044004400) ^^^ (t &&& 0x0008000800080008) ^^^ (u &&& 0x8880888088808880)
def unrows (x : List UInt8) (a : UInt64) : UInt64 :=
  let p := a <<< 4;
  let q := a >>> 12;
  let r := a >>> 8;
  let s := a <<< 8;
  let t := a <<< 12;
  let u := a >>> 4;
  (a &&& 0x1111111111111111) ^^^ (p &&& 0x2220222022202220) ^^^ (q &&& 0x0002000200020002) ^^^ (r &&& 0x0044004400440044) ^^^ (s &&& 0x4400440044004400) ^^^ (t &&& 0x8000800080008000) ^^^ (u &&& 0x0888088808880888)
-- .. each byte of a column gets the next one; the one after that
def next (x : List UInt8) (a : UInt64) : UInt64 :=
  let p := a >>> 1;
  let q := a <<< 3;
  (p &&& 0x7777777777777777) ^^^ (q &&& 0x8888888888888888)
def second (x : List UInt8) (a : UInt64) : UInt64 :=
  let p := a >>> 2;
  let q := a <<< 2;
  (p &&& 0x3333333333333333) ^^^ (q &&& 0xCCCCCCCCCCCCCCCC)
def shift (x : List UInt8) (b : Buf) : Buf :=
  let a0 := bget b 0;
  let a1 := bget b 1;
  let a2 := bget b 2;
  let a3 := bget b 3;
  let a4 := bget b 4;
  let a5 := bget b 5;
  let a6 := bget b 6;
  let a7 := bget b 7;
  bset (bset (bset (bset (bset (bset (bset (bset b 0 (rows x a0)) 1 (rows x a1)) 2 (rows x a2)) 3 (rows x a3)) 4 (rows x a4)) 5 (rows x a5)) 6 (rows x a6)) 7 (rows x a7)
def unshift (x : List UInt8) (b : Buf) : Buf :=
  let a0 := bget b 0;
  let a1 := bget b 1;
  let a2 := bget b 2;
  let a3 := bget b 3;
  let a4 := bget b 4;
  let a5 := bget b 5;
  let a6 := bget b 6;
  let a7 := bget b 7;
  bset (bset (bset (bset (bset (bset (bset (bset b 0 (unrows x a0)) 1 (unrows x a1)) 2 (unrows x a2)) 3 (unrows x a3)) 4 (unrows x a4)) 5 (unrows x a5)) 6 (unrows x a6)) 7 (unrows x a7)
-- MixColumns; and what makes it the way back if it is done before
def mix (x : List UInt8) (b : Buf) : Buf :=
  let a0 := bget b 0;
  let a1 := bget b 1;
  let a2 := bget b 2;
  let a3 := bget b 3;
  let a4 := bget b 4;
  let a5 := bget b 5;
  let a6 := bget b 6;
  let a7 := bget b 7;
  let n0 := next x a0;
  let n1 := next x a1;
  let n2 := next x a2;
  let n3 := next x a3;
  let n4 := next x a4;
  let n5 := next x a5;
  let n6 := next x a6;
  let n7 := next x a7;
  let t0 := a0 ^^^ n0;
  let t1 := a1 ^^^ n1;
  let t2 := a2 ^^^ n2;
  let t3 := a3 ^^^ n3;
  let t4 := a4 ^^^ n4;
  let t5 := a5 ^^^ n5;
  let t6 := a6 ^^^ n6;
  let t7 := a7 ^^^ n7;
  bset (bset (bset (bset (bset (bset (bset (bset b 0 (t7 ^^^ n0 ^^^ second x t0)) 1 (t0 ^^^ t7 ^^^ n1 ^^^ second x t1)) 2 (t1 ^^^ n2 ^^^ second x t2)) 3 (t2 ^^^ t7 ^^^ n3 ^^^ second x t3)) 4 (t3 ^^^ t7 ^^^ n4 ^^^ second x t4)) 5 (t4 ^^^ n5 ^^^ second x t5)) 6 (t5 ^^^ n6 ^^^ second x t6)) 7 (t6 ^^^ n7 ^^^ second x t7)
def premix (x : List UInt8) (b : Buf) : Buf :=
  let a0 := bget b 0;
  let a1 := bget b 1;
  let a2 := bget b 2;
  let a3 := bget b 3;
  let a4 := bget b 4;
  let a5 := bget b 5;
  let a6 := bget b 6;
  let a7 := bget b 7;
  let u0 := a0 ^^^ second x a0;
  let u1 := a1 ^^^ second x a1;
  let u2 := a2 ^^^ second x a2;
  let u3 := a3 ^^^ second x a3;
  let u4 := a4 ^^^ second x a4;
  let u5 := a5 ^^^ second x a5;
  let u6 := a6 ^^^ second x a6;
  let u7 := a7 ^^^ second x a7;
  bset (bset (bset (bset (bset (bset (bset (bset b 0 (a0 ^^^ u6)) 1 (a1 ^^^ u6 ^^^ u7)) 2 (a2 ^^^ u0 ^^^ u7)) 3 (a3 ^^^ u1 ^^^ u6)) 4 (a4 ^^^ u2 ^^^ u6 ^^^ u7)) 5 (a5 ^^^ u3 ^^^ u7)) 6 (a6 ^^^ u4)) 7 (a7 ^^^ u5)
-- the planes of round key r are added: n of them are left
def key : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, r, k, b => b
  | n + 1, x, r, k, b => key n x r (k + 1) (bset b k (bget b k ^^^ bget b (40 + 8 * r + k)))
def forth : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, r, b => key 8 x r 0 (shift x (sub x b))
  | n + 1, x, r, b => forth n x (r + 1) (key 8 x r 0 (mix x (shift x (sub x b))))
def back : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, r, b => key 8 x 0 0 (unsub x (unshift x b))
  | n + 1, x, r, b => back n x (r - 1) (mix x (premix x (key 8 x r 0 (unsub x (unshift x b)))))
-- all 64 bytes; e: 0 encrypt, else decrypt
def all (x : List UInt8) (e : UInt64) (b : Buf) : Buf := if e == 0 then forth 13 x 1 (key 8 x 0 0 b) else back 13 x 13 (key 8 x 14 0 b)
-- byte a goes into the planes as byte j; n planes are left
def into : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, a, j, k, b => b
  | n + 1, x, a, j, k, b => into n x a j (k + 1) (bset b k (bget b k ^^^ (((a >>> k) &&& 1) <<< j)))
def empty (x : List UInt8) (b : Buf) : Buf := bset (bset (bset (bset (bset (bset (bset (bset b 0 0) 1 0) 2 0) 3 0) 4 0) 5 0) 6 0) 7 0
-- byte j of the planes
def from' : Nat → List UInt8 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, j, k, b => 0
  | n + 1, x, j, k, b => (((bget b k >>> j) &&& 1) <<< k) ^^^ from' n x j (k + 1) b
def sbox (x : List UInt8) (a j : UInt64) (b : Buf) : Buf := let b := sub x (into 8 x a 0 0 (empty x b)); bset b j (from' 8 x 0 0 b)
-- the byte that is added to byte i - 32 of the round keys goes to cell 32
def side (x : List UInt8) (i : UInt64) (b : Buf) : Buf :=
  let j := i % 32;
  if j < 4 then sbox x (bget b (156 + i / 4 * 4 + (i + 1) % 4)) 32 b else
  if 16 ≤ j && j < 20 then sbox x (bget b (156 + i)) 32 b else bset b 32 (bget b (156 + i))
def one (x : List UInt8) : UInt64 := 1
def round (x : List UInt8) (i : UInt64) : UInt64 := if i % 32 == 0 then one x <<< (i / 32 - 1) else 0
-- byte i of the round keys, from the ones before it
def grow : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b =>
    let b := side x i b;
    grow n x (i + 1) (bset b (160 + i) (bget b (128 + i) ^^^ bget b 32 ^^^ round x i))
def copy : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, p, i, b => b
  | n + 1, x, p, i, b => copy n x (p + 1) (i + 1) (bset b i (rd x p))
-- plane k of round key r, for four pieces of 16 bytes at once; j: the byte
def plane : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → UInt64
  | 0, x, r, k, j, b => 0
  | n + 1, x, r, k, j, b => ((((bget b (160 + 16 * r + j) >>> k) &&& 1) <<< j) * 0x0001000100010001) ^^^ plane n x r k (j + 1) b
def planes : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b => planes n x (i + 1) (bset b (40 + i) (plane 16 x (i / 8) (i % 8) 0 b))
-- the 32 bytes of the input at p become the key
def expand (x : List UInt8) (p : UInt64) (b : Buf) : Buf := planes 120 x 0 (grow 208 x 32 (copy 32 x p 160 b))
-- XTS: the first 16 bytes to add are the number of the block, encrypted with the second key; then each 16 are twice the ones before
def number : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, j, b => b
  | n + 1, x, j, b => number n x (j + 1) (into 8 x (rd x (72 + j)) j 0 b)
def first : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, j, b => b
  | n + 1, x, j, b => first n x (j + 1) (bset b (400 + j) (from' 8 x j 0 b))
def carry (x : List UInt8) (i : UInt64) (b : Buf) : UInt64 := if i % 16 == 0 then (bget b (399 + i) >>> 7) * 0x87 else bget b (383 + i) >>> 7
def double : Nat → List UInt8 → UInt64 → Buf → Buf
  | 0, x, i, b => b
  | n + 1, x, i, b => double n x (i + 1) (bset b (400 + i) (((bget b (384 + i) <<< 1) &&& 255) ^^^ carry x i b))
-- 64 bytes of the input at p + 64 * g, and what XTS adds to them; and out again
def take : Nat → List UInt8 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, j, b => b
  | n + 1, x, i, j, b => take n x i (j + 1) (into 8 x (rd x (80 + i + j) ^^^ bget b (400 + i + j)) j 0 b)
def give : Nat → List UInt8 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, i, j, b, o => o
  | n + 1, x, i, j, b, o => give n x i (j + 1) b (put o (from' 8 x j 0 b ^^^ bget b (400 + i + j)))
def groups : Nat → List UInt8 → UInt64 → UInt64 → Buf → List UInt8 → List UInt8
  | 0, x, e, i, b, o => o
  | n + 1, x, e, i, b, o => if 80 + i < len x then (let b := all x e (take 64 x i 0 (empty x b)); groups n x e (i + 64) b (give 64 x i 0 b o)) else o
def zeros : Nat → List UInt8 → Buf → Buf
  | 0, x, b => b
  | n + 1, x, b => zeros n x (bpush b 0)
-- all bits that stand in n bytes of o from i on, put together; and 64 bytes of it to the output
def any : Nat → List UInt8 → Bytes → UInt64 → UInt64 → UInt64
  | 0, x, o, i, a => a
  | n + 1, x, o, i, a => any n x o (i + 1) (a ||| rd o i)
def tell : Nat → List UInt8 → Bytes → UInt64 → List UInt8 → List UInt8
  | 0, x, o, i, r => r
  | n + 1, x, o, i, r => tell n x o (i + 1) (put r (rd o i))
def look (x : List UInt8) (o : Bytes) : List UInt8 := if any 384 x o 64 0 == 0 then tell 64 x o 0 (put [] 1) else put [] 0
def m (x : List UInt8) : List UInt8 :=
  if len x < 80 || 592 < len x || (len x - 80) % 64 != 0 then [] else
  let b := all x 0 (number 8 x 0 (empty x (expand x 40 (zeros 912 x bnew))));
  let o := groups 8 x (rd x 0) 0 (expand x 8 (double 496 x 16 (first 16 x 0 b))) [];
  if rd x 0 == 2 then look x o else o
