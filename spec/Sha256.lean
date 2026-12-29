-- SPDX-License-Identifier: GPL-2.0-only
import Hex
/-! # SHA-256, as FIPS 180-4 (August 2015) defines it: 4.1.2, 4.2.2, 5.1.1, 5.3.3, 6.2 -/
namespace Fips
def rotr (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def Sigma0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def Sigma1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def sigma0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ x >>> 3
def sigma1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ x >>> 10
/-- the first 32 bits behind the point of the cube roots of the first 64 primes -/
def K : List UInt32 := [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
/-- .. of the square roots of the first 8 primes -/
def H0 : List UInt32 := [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
/-- the message, a 1 bit, zeros, and its length in bits as 64 bits, so that it is a multiple of 512 bits -/
def pad (l : List UInt8) : List UInt8 := l ++ [128] ++ List.replicate ((119 - l.length % 64) % 64) 0 ++ (List.range 8).map fun i => (8 * l.length / 256 ^ (7 - i)).toUInt8
def word (a b c d : UInt8) : UInt32 := a.toUInt32 <<< 24 ||| b.toUInt32 <<< 16 ||| c.toUInt32 <<< 8 ||| d.toUInt32
/-- the 16 words of a block, and then as many more as wanted: each from the ones 2, 7, 15 and 16 places before it -/
def words (m : List UInt8) : List UInt32 := (List.range 16).map fun i => word (m.getD (4 * i) 0) (m.getD (4 * i + 1) 0) (m.getD (4 * i + 2) 0) (m.getD (4 * i + 3) 0)
def schedule : Nat → List UInt32 → List UInt32
  | 0, w => w
  | n + 1, w => let g (k : Nat) := w.getD (w.length - k) 0; schedule n (w ++ [sigma1 (g 2) + g 7 + sigma0 (g 15) + g 16])
/-- one of the 64 rounds, on the eight variables a .. h -/
def round (s : List UInt32) (k w : UInt32) : List UInt32 := match s with
  | [a, b, c, d, e, f, g, h] =>
    let t1 := h + Sigma1 e + ch e f g + k + w
    let t2 := Sigma0 a + maj a b c
    [t1 + t2, a, b, c, d + t1, e, f, g]
  | _ => s
/-- a block of 64 bytes changes the hash -/
def block (h : List UInt32) (m : List UInt8) : List UInt32 := List.zipWith (· + ·) h ((K.zip (schedule 48 (words m))).foldl (fun s (k, w) => round s k w) h)
def blocks (h : List UInt32) (m : List UInt8) : List UInt32 := if _h : m = [] then h else blocks (block h (m.take 64)) (m.drop 64)
termination_by m.length
decreasing_by have := List.length_pos_iff.2 _h; simp; omega
def hash (l : List UInt8) : List UInt32 := blocks H0 (pad l)
/-- a word as 8 digits -/
def digits (w : UInt32) : List UInt8 := (List.range 8).map fun i => Hex.digit (w.toNat / 16 ^ (7 - i) % 16)
/-- the hash and a newline; it takes no words -/
def spec (args _files : List (List UInt8)) (inp : List UInt8) : UInt8 × List UInt8 := if args = [] then (0, (hash inp).flatMap digits ++ [10]) else (1, [])
end Fips
