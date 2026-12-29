-- SPDX-License-Identifier: GPL-2.0-only
-- sha256sum < FILE: the hash SHA-256 of FIPS 180-4, 64 letters
-- stdin: yes
-- args: count
-- status: first
def low (a : UInt64) : UInt64 := a &&& 4294967295
-- turned to the right by k bits, of 32
def rot (a k : UInt64) : UInt64 := low ((a >>> k) ||| (a <<< (32 - k)))
def key (t : UInt64) : UInt64 :=
  if t < 16 then (if t < 8 then (if t < 4 then (if t < 2 then (if t < 1 then 0x428a2f98 else 0x71374491) else (if t < 3 then 0xb5c0fbcf else 0xe9b5dba5)) else (if t < 6 then (if t < 5 then 0x3956c25b else 0x59f111f1) else (if t < 7 then 0x923f82a4 else 0xab1c5ed5))) else (if t < 12 then (if t < 10 then (if t < 9 then 0xd807aa98 else 0x12835b01) else (if t < 11 then 0x243185be else 0x550c7dc3)) else (if t < 14 then (if t < 13 then 0x72be5d74 else 0x80deb1fe) else (if t < 15 then 0x9bdc06a7 else 0xc19bf174)))) else
  if t < 32 then (if t < 24 then (if t < 20 then (if t < 18 then (if t < 17 then 0xe49b69c1 else 0xefbe4786) else (if t < 19 then 0xfc19dc6 else 0x240ca1cc)) else (if t < 22 then (if t < 21 then 0x2de92c6f else 0x4a7484aa) else (if t < 23 then 0x5cb0a9dc else 0x76f988da))) else (if t < 28 then (if t < 26 then (if t < 25 then 0x983e5152 else 0xa831c66d) else (if t < 27 then 0xb00327c8 else 0xbf597fc7)) else (if t < 30 then (if t < 29 then 0xc6e00bf3 else 0xd5a79147) else (if t < 31 then 0x6ca6351 else 0x14292967)))) else
  if t < 48 then (if t < 40 then (if t < 36 then (if t < 34 then (if t < 33 then 0x27b70a85 else 0x2e1b2138) else (if t < 35 then 0x4d2c6dfc else 0x53380d13)) else (if t < 38 then (if t < 37 then 0x650a7354 else 0x766a0abb) else (if t < 39 then 0x81c2c92e else 0x92722c85))) else (if t < 44 then (if t < 42 then (if t < 41 then 0xa2bfe8a1 else 0xa81a664b) else (if t < 43 then 0xc24b8b70 else 0xc76c51a3)) else (if t < 46 then (if t < 45 then 0xd192e819 else 0xd6990624) else (if t < 47 then 0xf40e3585 else 0x106aa070)))) else (if t < 56 then (if t < 52 then (if t < 50 then (if t < 49 then 0x19a4c116 else 0x1e376c08) else (if t < 51 then 0x2748774c else 0x34b0bcb5)) else (if t < 54 then (if t < 53 then 0x391c0cb3 else 0x4ed8aa4a) else (if t < 55 then 0x5b9cca4f else 0x682e6ff3))) else (if t < 60 then (if t < 58 then (if t < 57 then 0x748f82ee else 0x78a5636f) else (if t < 59 then 0x84c87814 else 0x8cc70208)) else (if t < 62 then (if t < 61 then 0x90befffa else 0xa4506ceb) else (if t < 63 then 0xbef9a3f7 else 0xc67178f2))))
-- byte i of the message with what is added to it: the bytes 1 .. e - 1 of the input, 128, zeros, and in the last 8 bytes before z how many bits
def byte (x : List UInt8) (e z i : UInt64) : UInt64 := if i < e then rd x i else if i == e then 128 else if i + 8 < z then 0 else ((8 * (e - 1)) >>> (8 * (z - 1 - i))) &&& 255
def word (x : List UInt8) (e z i : UInt64) : UInt64 := byte x e z i * 16777216 + byte x e z (i + 1) * 65536 + byte x e z (i + 2) * 256 + byte x e z (i + 3)
-- cells 0 .. 63 of b: the words of the block at i; cells 64 .. 71: the hash so far
def fill : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, z, t, b => b
  | n + 1, x, i, e, z, t, b =>
    fill n x i e z (t + 1) (bset b t (if t < 16 then word x e z (i + 4 * t) else
      low ((rot (bget b (t - 2)) 17 ^^^ rot (bget b (t - 2)) 19 ^^^ (bget b (t - 2) >>> 10)) + bget b (t - 7) + (rot (bget b (t - 15)) 7 ^^^ rot (bget b (t - 15)) 18 ^^^ (bget b (t - 15) >>> 3)) + bget b (t - 16))))
def rounds : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, t, a, b, c, d, e, f, g, h, w =>
    let a1 := low (bget w 64 + a);
    let b1 := low (bget w 65 + b);
    let c1 := low (bget w 66 + c);
    let d1 := low (bget w 67 + d);
    let e1 := low (bget w 68 + e);
    let f1 := low (bget w 69 + f);
    let g1 := low (bget w 70 + g);
    let h1 := low (bget w 71 + h);
    bset (bset (bset (bset (bset (bset (bset (bset w 64 a1) 65 b1) 66 c1) 67 d1) 68 e1) 69 f1) 70 g1) 71 h1
  | n + 1, x, t, a, b, c, d, e, f, g, h, w =>
    let p := h + (rot e 6 ^^^ rot e 11 ^^^ rot e 25) + ((e &&& f) ^^^ ((e ^^^ 4294967295) &&& g)) + key t + bget w t;
    let q := (rot a 2 ^^^ rot a 13 ^^^ rot a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c));
    rounds n x (t + 1) (low (p + q)) a b c (low (d + p)) e f g w
def blocks : Nat → List UInt8 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, x, i, e, z, b => b
  | n + 1, x, i, e, z, b =>
    if i < z then
      let w := fill 64 x i e z 0 b;
      blocks n x (i + 64) e z (rounds 64 x 0 (bget w 64) (bget w 65) (bget w 66) (bget w 67) (bget w 68) (bget w 69) (bget w 70) (bget w 71) w)
    else b
def zeros : Nat → List UInt8 → Buf → Buf
  | 0, x, b => b
  | n + 1, x, b => zeros n x (bpush b 0)
def digit (a : UInt64) : UInt64 := if a < 10 then 48 + a else 87 + a
def hexa : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8
  | 0, x, a, o => o
  | n + 1, x, a, o => put (hexa n x (a >>> 4) o) (digit (a &&& 15))
def m (x : List UInt8) : List UInt8 :=
  if rd x 0 != 0 then put [] 1 else
  let z := 1 + (len x + 71) / 64 * 64;
  let b := blocks (len' x) x 1 (len x) z (bpush (bpush (bpush (bpush (bpush (bpush (bpush (bpush (zeros 64 x bnew) 0x6a09e667) 0xbb67ae85) 0x3c6ef372) 0xa54ff53a) 0x510e527f) 0x9b05688c) 0x1f83d9ab) 0x5be0cd19);
  put (hexa 8 x (bget b 71) (hexa 8 x (bget b 70) (hexa 8 x (bget b 69) (hexa 8 x (bget b 68) (hexa 8 x (bget b 67) (hexa 8 x (bget b 66) (hexa 8 x (bget b 65) (hexa 8 x (bget b 64) (put [] 0))))))))) 10
