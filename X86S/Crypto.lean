import X86S.X86S
import X86S.Prelude
import X86S.Operands
import X86S.Branchless

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

noncomputable section
namespace X86S

open ArchSem

namespace Functions

open x86_barrier
open x86_access_type
open option
open exception
open XRM
open X87Class
open Widen32to64
open VexLaneBinImmOp
open Vendor
open SystemState
open StringOp
open SegAccess
open RotateDir
open RepPrefix
open Register
open RMForms
open RM
open ProcessorMode
open PackedWidenOp
open PackedUnaryOp
open PackedTernaryOp
open PackedShiftOp
open PackedNarrowOp
open PackedLaneImmOp
open PackedBinOp
open PTCKind
open PTAccess
open Narrow64to32
open MandatoryPrefix
open LoopVariant
open LegacyArea
open IOForm
open FPCompareResult
open FMAOrder
open ExceptionClass
open EvexVvvv
open EvexRounding
open EvexMasking
open EvexFpImm
open EvexExt
open EvexConversion
open EventKind
open CmpOp
open AesRound
open ALUOp

def aes_sbox (x : (BitVec 8)) : (BitVec 8) :=
  let b := (gf2p8_inv x)
  (b ^^^ ((rotr b 4) ^^^ ((rotr b 5) ^^^ ((rotr b 6) ^^^ ((rotr b 7) ^^^ 0x63#8)))))

def aes_inv_sbox (y : (BitVec 8)) : (BitVec 8) :=
  let b := ((rotr y 2) ^^^ ((rotr y 5) ^^^ ((rotr y 7) ^^^ 0x05#8)))
  (gf2p8_inv b)

def aes_sub_bytes (x : (BitVec 128)) : (BitVec 128) := Id.run do
  let r : xmmword := (zeros (n := 128))
  let loop_i_lower := 0
  let loop_i_upper := 15
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      (Sail.BitVec.updateSubrange r (lo +i 7) lo (aes_sbox (velem_nat 8 x i)))
  (pure loop_vars)

def aes_inv_sub_bytes (x : (BitVec 128)) : (BitVec 128) := Id.run do
  let r : xmmword := (zeros (n := 128))
  let loop_i_lower := 0
  let loop_i_upper := 15
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      (Sail.BitVec.updateSubrange r (lo +i 7) lo (aes_inv_sbox (velem_nat 8 x i)))
  (pure loop_vars)

def aes_shift_rows (x : (BitVec 128)) : (BitVec 128) :=
  ((velem_nat 8 x 11) +++ ((velem_nat 8 x 6) +++ ((velem_nat 8 x 1) +++ ((velem_nat 8 x 12) +++ ((velem_nat
              8 x 7) +++ ((velem_nat 8 x 2) +++ ((velem_nat 8 x 13) +++ ((velem_nat 8 x 8) +++ ((velem_nat
                      8 x 3) +++ ((velem_nat 8 x 14) +++ ((velem_nat 8 x 9) +++ ((velem_nat 8 x 4) +++ ((velem_nat
                              8 x 15) +++ ((velem_nat 8 x 10) +++ ((velem_nat 8 x 5) +++ (velem_nat
                                  8 x 0))))))))))))))))

def aes_inv_shift_rows (x : (BitVec 128)) : (BitVec 128) :=
  ((velem_nat 8 x 3) +++ ((velem_nat 8 x 6) +++ ((velem_nat 8 x 9) +++ ((velem_nat 8 x 12) +++ ((velem_nat
              8 x 15) +++ ((velem_nat 8 x 2) +++ ((velem_nat 8 x 5) +++ ((velem_nat 8 x 8) +++ ((velem_nat
                      8 x 11) +++ ((velem_nat 8 x 14) +++ ((velem_nat 8 x 1) +++ ((velem_nat 8 x 4) +++ ((velem_nat
                              8 x 7) +++ ((velem_nat 8 x 10) +++ ((velem_nat 8 x 13) +++ (velem_nat
                                  8 x 0))))))))))))))))

def aes_mix_column (col : (BitVec 32)) : (BitVec 32) :=
  let a0 := (Sail.BitVec.extractLsb col 7 0)
  let a1 := (Sail.BitVec.extractLsb col 15 8)
  let a2 := (Sail.BitVec.extractLsb col 23 16)
  let a3 := (Sail.BitVec.extractLsb col 31 24)
  let b0 := ((gf2p8_mul a0 0x02#8) ^^^ ((gf2p8_mul a1 0x03#8) ^^^ (a2 ^^^ a3)))
  let b1 := (a0 ^^^ ((gf2p8_mul a1 0x02#8) ^^^ ((gf2p8_mul a2 0x03#8) ^^^ a3)))
  let b2 := (a0 ^^^ (a1 ^^^ ((gf2p8_mul a2 0x02#8) ^^^ (gf2p8_mul a3 0x03#8))))
  let b3 := ((gf2p8_mul a0 0x03#8) ^^^ (a1 ^^^ (a2 ^^^ (gf2p8_mul a3 0x02#8))))
  (b3 +++ (b2 +++ (b1 +++ b0)))

def aes_inv_mix_column (col : (BitVec 32)) : (BitVec 32) :=
  let a0 := (Sail.BitVec.extractLsb col 7 0)
  let a1 := (Sail.BitVec.extractLsb col 15 8)
  let a2 := (Sail.BitVec.extractLsb col 23 16)
  let a3 := (Sail.BitVec.extractLsb col 31 24)
  let b0 :=
    ((gf2p8_mul a0 0x0E#8) ^^^ ((gf2p8_mul a1 0x0B#8) ^^^ ((gf2p8_mul a2 0x0D#8) ^^^ (gf2p8_mul a3
            0x09#8))))
  let b1 :=
    ((gf2p8_mul a0 0x09#8) ^^^ ((gf2p8_mul a1 0x0E#8) ^^^ ((gf2p8_mul a2 0x0B#8) ^^^ (gf2p8_mul a3
            0x0D#8))))
  let b2 :=
    ((gf2p8_mul a0 0x0D#8) ^^^ ((gf2p8_mul a1 0x09#8) ^^^ ((gf2p8_mul a2 0x0E#8) ^^^ (gf2p8_mul a3
            0x0B#8))))
  let b3 :=
    ((gf2p8_mul a0 0x0B#8) ^^^ ((gf2p8_mul a1 0x0D#8) ^^^ ((gf2p8_mul a2 0x09#8) ^^^ (gf2p8_mul a3
            0x0E#8))))
  (b3 +++ (b2 +++ (b1 +++ b0)))

def aes_mix_columns (x : (BitVec 128)) : (BitVec 128) :=
  let c0 := (aes_mix_column (Sail.BitVec.extractLsb x 31 0))
  let c1 := (aes_mix_column (Sail.BitVec.extractLsb x 63 32))
  let c2 := (aes_mix_column (Sail.BitVec.extractLsb x 95 64))
  let c3 := (aes_mix_column (Sail.BitVec.extractLsb x 127 96))
  (c3 +++ (c2 +++ (c1 +++ c0)))

def aes_inv_mix_columns (x : (BitVec 128)) : (BitVec 128) :=
  let c0 := (aes_inv_mix_column (Sail.BitVec.extractLsb x 31 0))
  let c1 := (aes_inv_mix_column (Sail.BitVec.extractLsb x 63 32))
  let c2 := (aes_inv_mix_column (Sail.BitVec.extractLsb x 95 64))
  let c3 := (aes_inv_mix_column (Sail.BitVec.extractLsb x 127 96))
  (c3 +++ (c2 +++ (c1 +++ c0)))

def aesenc (state : (BitVec 128)) (key : (BitVec 128)) : (BitVec 128) :=
  ((aes_mix_columns (aes_sub_bytes (aes_shift_rows state))) ^^^ key)

def aesenclast (state : (BitVec 128)) (key : (BitVec 128)) : (BitVec 128) :=
  ((aes_sub_bytes (aes_shift_rows state)) ^^^ key)

def aesdec (state : (BitVec 128)) (key : (BitVec 128)) : (BitVec 128) :=
  ((aes_inv_mix_columns (aes_inv_sub_bytes (aes_inv_shift_rows state))) ^^^ key)

def aesdeclast (state : (BitVec 128)) (key : (BitVec 128)) : (BitVec 128) :=
  ((aes_inv_sub_bytes (aes_inv_shift_rows state)) ^^^ key)

def aesimc (x : (BitVec 128)) : (BitVec 128) :=
  (aes_inv_mix_columns x)

def aes_sub_word (w : (BitVec 32)) : (BitVec 32) :=
  ((aes_sbox (Sail.BitVec.extractLsb w 31 24)) +++ ((aes_sbox (Sail.BitVec.extractLsb w 23 16)) +++ ((aes_sbox
          (Sail.BitVec.extractLsb w 15 8)) +++ (aes_sbox (Sail.BitVec.extractLsb w 7 0)))))

def aes_rot_word (w : (BitVec 32)) : (BitVec 32) :=
  ((Sail.BitVec.extractLsb w 7 0) +++ (Sail.BitVec.extractLsb w 31 8))

def aeskeygenassist (key : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) :=
  let rcon : (BitVec 32) := (zero_extend (m := 32) imm)
  let x1 := (Sail.BitVec.extractLsb key 63 32)
  let x3 := (Sail.BitVec.extractLsb key 127 96)
  let sx1 := (aes_sub_word x1)
  let sx3 := (aes_sub_word x3)
  let y0 : (BitVec 32) := sx1
  let y1 : (BitVec 32) := ((aes_rot_word sx1) ^^^ rcon)
  let y2 : (BitVec 32) := sx3
  let y3 : (BitVec 32) := ((aes_rot_word sx3) ^^^ rcon)
  (y3 +++ (y2 +++ (y1 +++ y0)))

def sha1_f (sel : (BitVec 2)) (b : (BitVec 32)) (c : (BitVec 32)) (d : (BitVec 32)) : (BitVec 32) :=
  match sel with
  | 0b00 => ((b &&& c) ^^^ ((Complement.complement b) &&& d))
  | 0b01 => (b ^^^ (c ^^^ d))
  | 0b10 => ((b &&& c) ^^^ ((b &&& d) ^^^ (c &&& d)))
  | _ => (b ^^^ (c ^^^ d))

def sha1_k (sel : (BitVec 2)) : (BitVec 32) :=
  match sel with
  | 0b00 => 0x5A827999#32
  | 0b01 => 0x6ED9EBA1#32
  | 0b10 => 0x8F1BBCDC#32
  | _ => 0xCA62C1D6#32

def sha1rnds4 (src1 : (BitVec 128)) (src2 : (BitVec 128)) (imm : (BitVec 8)) : (BitVec 128) :=
  let sel := (Sail.BitVec.extractLsb imm 1 0)
  let k := (sha1_k sel)
  let a0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 127 96)
  let b0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 95 64)
  let c0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 63 32)
  let d0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 31 0)
  let w0 : (BitVec 32) := (Sail.BitVec.extractLsb src2 127 96)
  let w1 : (BitVec 32) := (Sail.BitVec.extractLsb src2 95 64)
  let w2 : (BitVec 32) := (Sail.BitVec.extractLsb src2 63 32)
  let w3 : (BitVec 32) := (Sail.BitVec.extractLsb src2 31 0)
  let a1 := ((((sha1_f sel b0 c0 d0) + (rotl a0 5)) + w0) + k)
  let b1 := a0
  let c1 := (rotl b0 30)
  let d1 := c0
  let e1 : (BitVec 32) := d0
  let a2 := (((((sha1_f sel b1 c1 d1) + (rotl a1 5)) + w1) + k) + e1)
  let b2 := a1
  let c2 := (rotl b1 30)
  let d2 := c1
  let e2 : (BitVec 32) := d1
  let a3 := (((((sha1_f sel b2 c2 d2) + (rotl a2 5)) + w2) + k) + e2)
  let b3 := a2
  let c3 := (rotl b2 30)
  let d3 := c2
  let e3 : (BitVec 32) := d2
  let a4 := (((((sha1_f sel b3 c3 d3) + (rotl a3 5)) + w3) + k) + e3)
  let b4 := a3
  let c4 := (rotl b3 30)
  let d4 := c3
  (a4 +++ (b4 +++ (c4 +++ d4)))

def sha1nexte (src1 : (BitVec 128)) (src2 : (BitVec 128)) : (BitVec 128) :=
  let e : (BitVec 32) := (rotl (Sail.BitVec.extractLsb src1 127 96) 30)
  (((Sail.BitVec.extractLsb src2 127 96) + e) +++ ((Sail.BitVec.extractLsb src2 95 64) +++ ((Sail.BitVec.extractLsb
          src2 63 32) +++ (Sail.BitVec.extractLsb src2 31 0))))

def sha1msg1 (src1 : (BitVec 128)) (src2 : (BitVec 128)) : (BitVec 128) :=
  let w0 := (Sail.BitVec.extractLsb src1 127 96)
  let w1 := (Sail.BitVec.extractLsb src1 95 64)
  let w2 := (Sail.BitVec.extractLsb src1 63 32)
  let w3 := (Sail.BitVec.extractLsb src1 31 0)
  let w4 := (Sail.BitVec.extractLsb src2 127 96)
  let w5 := (Sail.BitVec.extractLsb src2 95 64)
  ((w2 ^^^ w0) +++ ((w3 ^^^ w1) +++ ((w4 ^^^ w2) +++ (w5 ^^^ w3))))

def sha1msg2 (src1 : (BitVec 128)) (src2 : (BitVec 128)) : (BitVec 128) :=
  let w13 := (Sail.BitVec.extractLsb src2 95 64)
  let w14 := (Sail.BitVec.extractLsb src2 63 32)
  let w15 := (Sail.BitVec.extractLsb src2 31 0)
  let w16 : (BitVec 32) := (rotl ((Sail.BitVec.extractLsb src1 127 96) ^^^ w13) 1)
  let w17 : (BitVec 32) := (rotl ((Sail.BitVec.extractLsb src1 95 64) ^^^ w14) 1)
  let w18 : (BitVec 32) := (rotl ((Sail.BitVec.extractLsb src1 63 32) ^^^ w15) 1)
  let w19 : (BitVec 32) := (rotl ((Sail.BitVec.extractLsb src1 31 0) ^^^ w16) 1)
  (w16 +++ (w17 +++ (w18 +++ w19)))

def sha_ch (x : (BitVec 32)) (y : (BitVec 32)) (z : (BitVec 32)) : (BitVec 32) :=
  ((x &&& y) ^^^ ((Complement.complement x) &&& z))

def sha_maj (x : (BitVec 32)) (y : (BitVec 32)) (z : (BitVec 32)) : (BitVec 32) :=
  ((x &&& y) ^^^ ((x &&& z) ^^^ (y &&& z)))

def sha256_bigsigma0 (x : (BitVec 32)) : (BitVec 32) :=
  ((rotr x 2) ^^^ ((rotr x 13) ^^^ (rotr x 22)))

def sha256_bigsigma1 (x : (BitVec 32)) : (BitVec 32) :=
  ((rotr x 6) ^^^ ((rotr x 11) ^^^ (rotr x 25)))

def sha256_sigma0 (x : (BitVec 32)) : (BitVec 32) :=
  ((rotr x 7) ^^^ ((rotr x 18) ^^^ (shiftr x 3)))

def sha256_sigma1 (x : (BitVec 32)) : (BitVec 32) :=
  ((rotr x 17) ^^^ ((rotr x 19) ^^^ (shiftr x 10)))

def sha256rnds2 (src1 : (BitVec 128)) (src2 : (BitVec 128)) (xmm0 : (BitVec 128)) : (BitVec 128) :=
  let a0 : (BitVec 32) := (Sail.BitVec.extractLsb src2 127 96)
  let b0 : (BitVec 32) := (Sail.BitVec.extractLsb src2 95 64)
  let c0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 127 96)
  let d0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 95 64)
  let e0 : (BitVec 32) := (Sail.BitVec.extractLsb src2 63 32)
  let f0 : (BitVec 32) := (Sail.BitVec.extractLsb src2 31 0)
  let g0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 63 32)
  let h0 : (BitVec 32) := (Sail.BitVec.extractLsb src1 31 0)
  let wk0 : (BitVec 32) := (Sail.BitVec.extractLsb xmm0 31 0)
  let wk1 : (BitVec 32) := (Sail.BitVec.extractLsb xmm0 63 32)
  let t0 := ((((sha_ch e0 f0 g0) + (sha256_bigsigma1 e0)) + wk0) + h0)
  let a1 := ((t0 + (sha_maj a0 b0 c0)) + (sha256_bigsigma0 a0))
  let b1 := a0
  let c1 := b0
  let d1 := c0
  let e1 := (t0 + d0)
  let f1 := e0
  let g1 := f0
  let h1 := g0
  let t1 := ((((sha_ch e1 f1 g1) + (sha256_bigsigma1 e1)) + wk1) + h1)
  let a2 := ((t1 + (sha_maj a1 b1 c1)) + (sha256_bigsigma0 a1))
  let b2 := a1
  let e2 := (t1 + d1)
  let f2 := e1
  (a2 +++ (b2 +++ (e2 +++ f2)))

def sha256msg1 (src1 : (BitVec 128)) (src2 : (BitVec 128)) : (BitVec 128) :=
  let w0 := (Sail.BitVec.extractLsb src1 31 0)
  let w1 := (Sail.BitVec.extractLsb src1 63 32)
  let w2 := (Sail.BitVec.extractLsb src1 95 64)
  let w3 := (Sail.BitVec.extractLsb src1 127 96)
  let w4 := (Sail.BitVec.extractLsb src2 31 0)
  ((w3 + (sha256_sigma0 w4)) +++ ((w2 + (sha256_sigma0 w3)) +++ ((w1 + (sha256_sigma0 w2)) +++ (w0 + (sha256_sigma0
            w1)))))

def sha256msg2 (src1 : (BitVec 128)) (src2 : (BitVec 128)) : (BitVec 128) :=
  let w14 := (Sail.BitVec.extractLsb src2 95 64)
  let w15 := (Sail.BitVec.extractLsb src2 127 96)
  let w16 := ((Sail.BitVec.extractLsb src1 31 0) + (sha256_sigma1 w14))
  let w17 := ((Sail.BitVec.extractLsb src1 63 32) + (sha256_sigma1 w15))
  let w18 := ((Sail.BitVec.extractLsb src1 95 64) + (sha256_sigma1 w16))
  let w19 := ((Sail.BitVec.extractLsb src1 127 96) + (sha256_sigma1 w17))
  (w19 +++ (w18 +++ (w17 +++ w16)))

