import X86S.X86S
import X86S.Prelude
import X86S.Operands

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

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def popcount (v : (BitVec k_n)) : SailM Nat := do
  let x : qword := (zero_extend (m := 64) v)
  let x := ((x &&& 0x5555555555555555#64) + ((shiftr x 1) &&& 0x5555555555555555#64))
  let x := ((x &&& 0x3333333333333333#64) + ((shiftr x 2) &&& 0x3333333333333333#64))
  let x := ((x &&& 0x0F0F0F0F0F0F0F0F#64) + ((shiftr x 4) &&& 0x0F0F0F0F0F0F0F0F#64))
  let x := ((x &&& 0x00FF00FF00FF00FF#64) + ((shiftr x 8) &&& 0x00FF00FF00FF00FF#64))
  let x := ((x &&& 0x0000FFFF0000FFFF#64) + ((shiftr x 16) &&& 0x0000FFFF0000FFFF#64))
  let x := ((x &&& 0x00000000FFFFFFFF#64) + ((shiftr x 32) &&& 0x00000000FFFFFFFF#64))
  let x := (BitVec.toNatInt x)
  sail_assert (x ≤b (Sail.BitVec.length v)) "branchless.sail:17.16-17.17"
  (pure x)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 512 -/
def or_reduce (v : (BitVec k_n)) : (BitVec 1) :=
  let x : zmmword := (zero_extend (m := 512) v)
  let x := (x ||| (shiftr x 1))
  let x := (x ||| (shiftr x 2))
  let x := (x ||| (shiftr x 4))
  let x := (x ||| (shiftr x 8))
  let x := (x ||| (shiftr x 16))
  let x := (x ||| (shiftr x 32))
  let x := (x ||| (shiftr x 64))
  let x := (x ||| (shiftr x 128))
  let x := (x ||| (shiftr x 256))
  (BitVec.access x 0)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 512 -/
def is_nonzero (v : (BitVec k_n)) : (BitVec 1) :=
  (BitVec.access (or_reduce v) 0)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 512 -/
def is_zero (v : (BitVec k_n)) : (BitVec 1) :=
  (Complement.complement (is_nonzero v))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_eq (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  (is_zero (a ^^^ b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_gt (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  let diff : (BitVec (k_n + 1)) :=
    ((sign_extend (m := ((Sail.BitVec.length b) +i 1)) b) - (sign_extend
        (m := ((Sail.BitVec.length b) +i 1)) a))
  (BitVec.access diff (Sail.BitVec.length b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_gt_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  let diff : (BitVec (k_n + 1)) :=
    ((zero_extend (m := ((Sail.BitVec.length b) +i 1)) b) - (zero_extend
        (m := ((Sail.BitVec.length b) +i 1)) a))
  (BitVec.access diff (Sail.BitVec.length b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_ne (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  (is_nonzero (a ^^^ b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_lt_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  (is_gt_u b a)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_ge_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  (Complement.complement (is_gt_u b a))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def is_le_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec 1) :=
  (Complement.complement (is_gt_u a b))

/-- Type quantifiers: k_m : Nat, shift : Nat, k_m ≥ shift ∧ shift ≥ 0 -/
def rotl (v : (BitVec k_m)) (shift : Nat) : (BitVec k_m) :=
  ((shiftl v shift) ||| (shiftr v ((Sail.BitVec.length v) -i shift)))

/-- Type quantifiers: k_m : Nat, shift : Nat, k_m ≥ shift ∧ shift ≥ 0 -/
def rotr (v : (BitVec k_m)) (shift : Nat) : (BitVec k_m) :=
  ((shiftr v shift) ||| (shiftl v ((Sail.BitVec.length v) -i shift)))

/-- Type quantifiers: k_n : Nat, 0 < k_n -/
def blend (a : (BitVec k_n)) (b : (BitVec k_n)) (sel : (BitVec 1)) : (BitVec k_n) :=
  let m : (BitVec k_n) := (sign_extend (m := (Sail.BitVec.length b)) sel)
  ((a &&& (Complement.complement m)) ||| (b &&& m))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def cmp_eq (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  (sign_extend (m := (Sail.BitVec.length b)) (is_eq a b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def cmp_gt (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  (sign_extend (m := (Sail.BitVec.length b)) (is_gt a b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def psign (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let neg_mask : (BitVec k_n) :=
    (sign_extend (m := (Sail.BitVec.length b)) (BitVec.access b ((Sail.BitVec.length b) -i 1)))
  (((a ^^^ neg_mask) - neg_mask) &&& (sign_extend (m := (Sail.BitVec.length neg_mask))
      (is_nonzero b)))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def max_s (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  (blend a b (is_gt b a))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def min_s (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  (blend a b (is_gt a b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def max_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  (blend a b (is_gt_u b a))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def min_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  (blend a b (is_gt_u a b))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def clz (v : (BitVec k_n)) : SailM Nat := do
  let x1 : (BitVec k_n) := (v ||| (shiftr v 1))
  let x2 : (BitVec k_n) := (x1 ||| (shiftr x1 2))
  let x3 : (BitVec k_n) := (x2 ||| (shiftr x2 4))
  let x4 : (BitVec k_n) := (x3 ||| (shiftr x3 8))
  let x5 : (BitVec k_n) := (x4 ||| (shiftr x4 16))
  let x6 : (BitVec k_n) := (x5 ||| (shiftr x5 32))
  (pure ((Sail.BitVec.length x6) -i (← (popcount x6))))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def ctz (v : (BitVec k_n)) : SailM Nat := do
  (popcount ((Complement.complement v) &&& (BitVec.subInt v 1)))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def bsr (v : (BitVec k_n)) : SailM Nat := do
  let x ← do (clz v)
  sail_assert (x <b (Sail.BitVec.length v)) "branchless.sail:154.15-154.16"
  (pure (((Sail.BitVec.length v) -i 1) -i x))

/-- Type quantifiers: k_n : Nat, List.elem k_n [16, 32, 64] -/
def bswap (v : (BitVec k_n)) : (BitVec k_n) :=
  match (Sail.BitVec.length v) with
  | 16 => ((Sail.BitVec.extractLsb v 7 0) +++ (Sail.BitVec.extractLsb v 15 8))
  | 32 =>
    ((Sail.BitVec.extractLsb v 7 0) +++ ((Sail.BitVec.extractLsb v 15 8) +++ ((Sail.BitVec.extractLsb
            v 23 16) +++ (Sail.BitVec.extractLsb v 31 24))))
  | _ =>
    ((Sail.BitVec.extractLsb v 7 0) +++ ((Sail.BitVec.extractLsb v 15 8) +++ ((Sail.BitVec.extractLsb
            v 23 16) +++ ((Sail.BitVec.extractLsb v 31 24) +++ ((Sail.BitVec.extractLsb v 39 32) +++ ((Sail.BitVec.extractLsb
                  v 47 40) +++ ((Sail.BitVec.extractLsb v 55 48) +++ (Sail.BitVec.extractLsb v 63 56))))))))

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def abs (x : (BitVec k_n)) : (BitVec k_n) :=
  let m : (BitVec k_n) :=
    (sign_extend (m := (Sail.BitVec.length x)) (BitVec.access x ((Sail.BitVec.length x) -i 1)))
  ((x ^^^ m) - m)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def sat_add_s (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let wide : (BitVec (k_n + 1)) :=
    ((sign_extend (m := ((Sail.BitVec.length b) +i 1)) a) + (sign_extend
        (m := ((Sail.BitVec.length b) +i 1)) b))
  let result : (BitVec k_n) := (Sail.BitVec.extractLsb wide ((Sail.BitVec.length b) -i 1) 0)
  let overflow : (BitVec 1) :=
    ((BitVec.access wide (Sail.BitVec.length result)) ^^^ (BitVec.access result
        ((Sail.BitVec.length result) -i 1)))
  let msb_only : (BitVec k_n) :=
    (shiftl (zero_extend (m := (Sail.BitVec.length result)) 1#1) ((Sail.BitVec.length result) -i 1))
  let clamp : (BitVec k_n) :=
    (msb_only ^^^ (sign_extend (m := (Sail.BitVec.length result))
        (Complement.complement (BitVec.access wide (Sail.BitVec.length result)))))
  (blend result clamp overflow)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def sat_add_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let wide : (BitVec (k_n + 1)) :=
    ((zero_extend (m := ((Sail.BitVec.length b) +i 1)) a) + (zero_extend
        (m := ((Sail.BitVec.length b) +i 1)) b))
  ((Sail.BitVec.extractLsb wide ((Sail.BitVec.length b) -i 1) 0) ||| (sign_extend
      (m := (Sail.BitVec.length b)) (BitVec.access wide (Sail.BitVec.length b))))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def sat_sub_s (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let wide : (BitVec (k_n + 1)) :=
    ((sign_extend (m := ((Sail.BitVec.length b) +i 1)) a) - (sign_extend
        (m := ((Sail.BitVec.length b) +i 1)) b))
  let result : (BitVec k_n) := (Sail.BitVec.extractLsb wide ((Sail.BitVec.length b) -i 1) 0)
  let overflow : (BitVec 1) :=
    ((BitVec.access wide (Sail.BitVec.length result)) ^^^ (BitVec.access result
        ((Sail.BitVec.length result) -i 1)))
  let msb_only : (BitVec k_n) :=
    (shiftl (zero_extend (m := (Sail.BitVec.length result)) 1#1) ((Sail.BitVec.length result) -i 1))
  let clamp : (BitVec k_n) :=
    (msb_only ^^^ (sign_extend (m := (Sail.BitVec.length result))
        (Complement.complement (BitVec.access wide (Sail.BitVec.length result)))))
  (blend result clamp overflow)

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def sat_sub_u (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let wide : (BitVec (k_n + 1)) :=
    ((zero_extend (m := ((Sail.BitVec.length b) +i 1)) a) - (zero_extend
        (m := ((Sail.BitVec.length b) +i 1)) b))
  ((Sail.BitVec.extractLsb wide ((Sail.BitVec.length b) -i 1) 0) &&& (sign_extend
      (m := (Sail.BitVec.length b))
      (Complement.complement (BitVec.access wide (Sail.BitVec.length b)))))

/-- Type quantifiers: k_n : Nat, 0 < k_n ∧ k_n ≤ 64 -/
def avg (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let sum : (BitVec (k_n + 1)) :=
    (BitVec.addInt
      ((zero_extend (m := ((Sail.BitVec.length b) +i 1)) a) + (zero_extend
          (m := ((Sail.BitVec.length b) +i 1)) b)) 1)
  (Sail.BitVec.extractLsb sum (Sail.BitVec.length b) 1)

/-- Type quantifiers: k_n : Nat, dst : Nat, 0 < dst ∧ dst < k_n ∧ k_n ≤ 64 -/
def sat_s {dst : _} (x : (BitVec k_n)) : (BitVec dst) :=
  let hi : (BitVec k_n) := (zero_extend (m := (Sail.BitVec.length x)) (ones (n := (dst -i 1))))
  let lo : (BitVec k_n) := (Complement.complement hi)
  (Sail.BitVec.extractLsb (min_s (max_s x lo) hi) (dst -i 1) 0)

/-- Type quantifiers: k_n : Nat, dst : Nat, 0 < dst ∧ dst < k_n ∧ k_n ≤ 64 -/
def sat_su {dst : _} (x : (BitVec k_n)) : (BitVec dst) :=
  let hi : (BitVec k_n) := (zero_extend (m := (Sail.BitVec.length x)) (ones (n := dst)))
  let lo : (BitVec k_n) := (zeros (n := (Sail.BitVec.length x)))
  (Sail.BitVec.extractLsb (min_s (max_s x lo) hi) (dst -i 1) 0)

/-- Type quantifiers: k_n : Nat, dst : Nat, 0 < dst ∧ dst < k_n ∧ k_n ≤ 64 -/
def sat_u {dst : _} (x : (BitVec k_n)) : (BitVec dst) :=
  let hi : (BitVec k_n) := (zero_extend (m := (Sail.BitVec.length x)) (ones (n := dst)))
  (Sail.BitVec.extractLsb (min_u x hi) (dst -i 1) 0)

def pshufb (src : (BitVec 128)) (ctrl : (BitVec 128)) : (BitVec 128) := Id.run do
  let r : (BitVec 128) := (zeros (n := 128))
  let loop_i_lower := 0
  let loop_i_upper := 15
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let lo := (i *i 8)
      let mask : byte := (velem_nat 8 ctrl i)
      let selected : byte := (velem_bits 8 src (Sail.BitVec.extractLsb mask 3 0))
      (Sail.BitVec.updateSubrange r (lo +i 7) lo
        (selected &&& (sign_extend (m := 8) (Complement.complement (BitVec.access mask 7)))))
  (pure loop_vars)

def pmaddubsw_pair (a_even : (BitVec 8)) (b_even : (BitVec 8)) (a_odd : (BitVec 8)) (b_odd : (BitVec 8)) : (BitVec 16) :=
  let p1 : Int := ((BitVec.toNatInt a_even) *i (BitVec.toInt b_even))
  let p2 : Int := ((BitVec.toNatInt a_odd) *i (BitVec.toInt b_odd))
  let sum : Int := (p1 +i p2)
  let wide : (BitVec 17) := (get_slice_int 17 sum 0)
  let sign : (BitVec 1) := (BitVec.access wide 16)
  let of_mask : word := (sign_extend (m := 16) (sign ^^^ (BitVec.access wide 15)))
  let sat : word := ((sign_extend (m := 16) sign) ^^^ 0x7FFF#16)
  ((sat &&& of_mask) ||| ((Sail.BitVec.extractLsb wide 15 0) &&& (Complement.complement of_mask)))

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def abs_diff (a : (BitVec k_n)) (b : (BitVec k_n)) : Int :=
  let d1 := ((0#1 +++ a) - (0#1 +++ b))
  let d2 := ((0#1 +++ b) - (0#1 +++ a))
  let m1 : (BitVec k_n) :=
    (sign_extend (m := (Sail.BitVec.length b))
      (Complement.complement (BitVec.access d1 (Sail.BitVec.length b))))
  let m2 : (BitVec k_n) :=
    (sign_extend (m := (Sail.BitVec.length m1))
      (Complement.complement (BitVec.access d2 (Sail.BitVec.length m1))))
  (BitVec.toNatInt
    (((Sail.BitVec.extractLsb d1 ((Sail.BitVec.length m2) -i 1) 0) &&& m1) ||| ((Sail.BitVec.extractLsb
          d2 ((Sail.BitVec.length m2) -i 1) 0) &&& m2)))

def psadbw (a : (BitVec 64)) (b : (BitVec 64)) : (BitVec 64) :=
  (zero_extend (m := 64)
    (get_slice_int 16
      ((((((((abs_diff (Sail.BitVec.extractLsb a 63 56) (Sail.BitVec.extractLsb b 63 56)) +i (abs_diff
                      (Sail.BitVec.extractLsb a 55 48) (Sail.BitVec.extractLsb b 55 48))) +i (abs_diff
                    (Sail.BitVec.extractLsb a 47 40) (Sail.BitVec.extractLsb b 47 40))) +i (abs_diff
                  (Sail.BitVec.extractLsb a 39 32) (Sail.BitVec.extractLsb b 39 32))) +i (abs_diff
                (Sail.BitVec.extractLsb a 31 24) (Sail.BitVec.extractLsb b 31 24))) +i (abs_diff
              (Sail.BitVec.extractLsb a 23 16) (Sail.BitVec.extractLsb b 23 16))) +i (abs_diff
            (Sail.BitVec.extractLsb a 15 8) (Sail.BitVec.extractLsb b 15 8))) +i (abs_diff
          (Sail.BitVec.extractLsb a 7 0) (Sail.BitVec.extractLsb b 7 0))) 0))

def fp16_to_fp32 (h : (BitVec 16)) : SailM ((BitVec 32) × (BitVec 6)) := do
  let sign : (BitVec 1) := (Sail.BitVec.extractLsb h 15 15)
  let exp5 : (BitVec 5) := (Sail.BitVec.extractLsb h 14 10)
  let frac10 : (BitVec 10) := (Sail.BitVec.extractLsb h 9 0)
  let inf_nan : (BitVec 1) := (is_eq exp5 0b11111#5)
  let zero_exp : (BitVec 1) := (is_eq exp5 0b00000#5)
  let frac_nz : (BitVec 1) := (is_nonzero frac10)
  let normal_body : (BitVec 31) :=
    (((zero_extend (m := 8) exp5) + 0x70#8) +++ (frac10 +++ 0b0000000000000#13))
  let lz ← do (clz frac10)
  let denorm_body : (BitVec 31) :=
    ((to_bits (l := 8) (112 -i lz)) +++ ((shiftl frac10 (lz +i 1)) +++ 0b0000000000000#13))
  let infnan_body : (BitVec 31) :=
    (0xFF#8 +++ (((BitVec.access frac10 9) ||| frac_nz) +++ ((Sail.BitVec.extractLsb frac10 8 0) +++ (zeros
            (n := 13)))))
  let body : (BitVec 31) := (blend normal_body denorm_body (zero_exp &&& frac_nz))
  let body : (BitVec 31) :=
    (blend body (zeros (n := 31)) (zero_exp &&& (Complement.complement frac_nz)))
  let body : (BitVec 31) := (blend body infnan_body inf_nan)
  let invalid := (inf_nan &&& (frac_nz &&& (Complement.complement (BitVec.access frac10 9))))
  (pure ((sign +++ body), (0b00000#5 +++ invalid)))

def fp32_to_fp16 (f : (BitVec 32)) (rc : (BitVec 2)) (daz : (BitVec 1)) (um_om : (BitVec 2)) (intel : (BitVec 1)) : SailM ((BitVec 16) × (BitVec 6)) := do
  let sign : (BitVec 1) := (Sail.BitVec.extractLsb f 31 31)
  let exp8 : (BitVec 8) := (Sail.BitVec.extractLsb f 30 23)
  let frac23 : (BitVec 23) := (Sail.BitVec.extractLsb f 22 0)
  let is_inf_nan : (BitVec 1) := (is_eq exp8 0xFF#8)
  let is_overflow : (BitVec 1) := ((is_gt_u exp8 0x8E#8) &&& (Complement.complement is_inf_nan))
  let denormal := ((is_zero exp8) &&& ((is_nonzero frac23) &&& (Complement.complement daz)))
  let input_zero : (BitVec 1) := ((is_zero exp8) &&& (Complement.complement denormal))
  let is_tiny : (BitVec 1) := ((is_lt_u exp8 0x66#8) &&& (Complement.complement input_zero))
  let is_denorm_out : (BitVec 1) := ((is_lt_u exp8 0x71#8) &&& (is_ge_u exp8 0x66#8))
  let norm_top15 : (BitVec 15) :=
    ((Sail.BitVec.extractLsb (exp8 - 0x70#8) 4 0) +++ (Sail.BitVec.extractLsb frac23 22 13))
  let norm_round : (BitVec 1) := (BitVec.access frac23 12)
  let norm_sticky : (BitVec 1) := (is_nonzero (Sail.BitVec.extractLsb frac23 11 0))
  let shift_amt := (BitVec.toNatInt (0x71#8 - exp8))
  let shifted : (BitVec 37) := (shiftr ((1#1 +++ frac23) +++ 0b0000000000000#13) shift_amt)
  let denorm_top15 : (BitVec 15) := (0b00000#5 +++ (Sail.BitVec.extractLsb shifted 35 26))
  let denorm_round : (BitVec 1) := (BitVec.access shifted 25)
  let denorm_sticky : (BitVec 1) := (is_nonzero (Sail.BitVec.extractLsb shifted 24 0))
  let below : (BitVec 1) := (is_tiny ||| input_zero)
  let top15 : (BitVec 15) :=
    (blend (blend norm_top15 denorm_top15 is_denorm_out) (zeros (n := 15)) below)
  let round_bit : (BitVec 1) :=
    (((norm_round &&& (Complement.complement is_denorm_out)) ||| (denorm_round &&& is_denorm_out)) &&& (Complement.complement
        below))
  let sticky_bit : (BitVec 1) :=
    (((norm_sticky &&& (Complement.complement is_denorm_out)) ||| ((denorm_sticky &&& is_denorm_out) ||| is_tiny)) &&& (Complement.complement
        input_zero))
  let rs : (BitVec 1) := (round_bit ||| sticky_bit)
  let rne_up : (BitVec 1) := (round_bit &&& (sticky_bit ||| (BitVec.access top15 0)))
  let down_up : (BitVec 1) := ((BitVec.access sign 0) &&& rs)
  let up_up : (BitVec 1) := ((Complement.complement (BitVec.access sign 0)) &&& rs)
  let lo : (BitVec 1) :=
    ((rne_up &&& (Complement.complement (BitVec.access rc 0))) ||| (down_up &&& (BitVec.access rc 0)))
  let hi : (BitVec 1) := (up_up &&& (Complement.complement (BitVec.access rc 0)))
  let round_up : (BitVec 1) :=
    ((lo &&& (Complement.complement (BitVec.access rc 1))) ||| (hi &&& (BitVec.access rc 1)))
  let result15 : (BitVec 15) := (top15 + (zero_extend (m := 15) round_up))
  let saturate : (BitVec 1) :=
    ((is_eq rc 0b11#2) ||| (((is_eq rc 0b01#2) &&& (Complement.complement (BitVec.access sign 0))) ||| ((is_eq
            rc 0b10#2) &&& (BitVec.access sign 0))))
  let overflow15 : (BitVec 15) :=
    (blend (0b11111#5 +++ (zeros (n := 10))) (0b11110#5 +++ (ones (n := 10))) saturate)
  let body : (BitVec 15) := (blend result15 overflow15 is_overflow)
  let nan := (is_inf_nan &&& (is_nonzero frac23))
  let body : (BitVec 15) :=
    (blend body (0b11111#5 +++ (nan +++ (Sail.BitVec.extractLsb frac23 21 13))) is_inf_nan)
  let nearest := (norm_round &&& (norm_sticky ||| (BitVec.access frac23 13)))
  let up :=
    (((is_eq rc 0b00#2) &&& nearest) ||| ((Complement.complement saturate) &&& (is_nonzero rc)))
  let carry :=
    ((is_eq (Sail.BitVec.extractLsb frac23 22 13) (ones (n := 10))) &&& (up &&& (norm_round ||| norm_sticky)))
  let tiny := ((is_lt_u exp8 0x71#8) &&& (Complement.complement ((is_eq exp8 0x70#8) &&& carry)))
  let overflow := (is_overflow ||| ((is_eq exp8 0x8E#8) &&& carry))
  let inexact := ((rs ||| overflow) &&& (Complement.complement is_inf_nan))
  let underflow :=
    (tiny &&& ((Complement.complement input_zero) &&& (inexact ||| (Complement.complement
            (BitVec.access um_om 1)))))
  let range_fault :=
    ((underflow &&& (Complement.complement (BitVec.access um_om 1))) ||| (overflow &&& (Complement.complement
          (BitVec.access um_om 0))))
  let normalized ← do (pure (shiftl frac23 (← (clz frac23))))
  let lost :=
    (((Complement.complement denormal) &&& (norm_round ||| norm_sticky)) ||| (denormal &&& (intel ||| (is_nonzero
            (Sail.BitVec.extractLsb normalized 11 0)))))
  let precision := (((Complement.complement range_fault) &&& inexact) ||| (range_fault &&& lost))
  let invalid := (nan &&& (Complement.complement (BitVec.access frac23 22)))
  (pure ((sign +++ body), (precision +++ (underflow +++ (overflow +++ (0#1 +++ (denormal +++ invalid)))))))

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64] -/
def mulhrs (a : (BitVec k_n)) (b : (BitVec k_n)) : (BitVec k_n) :=
  let prod : (BitVec (k_n * 2)) :=
    (to_bits_truncate (l := ((Sail.BitVec.length b) *i 2)) ((BitVec.toInt a) *i (BitVec.toInt b)))
  let shifted := (zopz0zKzKzK prod ((Sail.BitVec.length b) -i 2))
  let rounded : (BitVec (k_n * 2)) :=
    (to_bits_truncate (l := ((Sail.BitVec.length b) *i 2)) ((BitVec.toInt shifted) +i 1))
  (Sail.BitVec.extractLsb (zopz0zKzKzK rounded 1) ((Sail.BitVec.length b) -i 1) 0)

def gf2p8_mul (a : (BitVec 8)) (b : (BitVec 8)) : (BitVec 8) := Id.run do
  let result : (BitVec 9) := (zeros (n := 9))
  let aa : (BitVec 9) := (zero_extend (m := 9) a)
  let (aa, result) ← (( do
    let loop_i_lower := 0
    let loop_i_upper := 7
    let mut loop_vars := (aa, result)
    for i in [loop_i_lower:loop_i_upper:1]i do
      let (aa, result) := loop_vars
      loop_vars :=
        let result : (BitVec 9) :=
          (result ^^^ ((sign_extend (m := 9) (Sail.BitVec.extractLsb b i i)) &&& aa))
        let aa : (BitVec 9) := (shiftl aa 1)
        let aa : (BitVec 9) :=
          (aa ^^^ ((sign_extend (m := 9) (BitVec.access aa 8)) &&& 0b100011011#9))
        (aa, result)
    (pure loop_vars) ) : Id ((BitVec 9) × (BitVec 9)) )
  (pure (Sail.BitVec.extractLsb result 7 0))

def gf2p8_affine (src : (BitVec 8)) (matrix : (BitVec 64)) (imm8 : (BitVec 8)) : (BitVec 8) := Id.run do
  let r : byte := (zeros (n := 8))
  let loop_i_lower := 0
  let loop_i_upper := 7
  let mut loop_vars := r
  for i in [loop_i_lower:loop_i_upper:1]i do
    let r := loop_vars
    loop_vars :=
      let row_lo : Nat := ((7 -i i) *i 8)
      let row : byte := (Sail.BitVec.extractLsb matrix (row_lo +i 7) row_lo)
      let product : byte := (src &&& row)
      let x4 : (BitVec 4) :=
        ((Sail.BitVec.extractLsb product 7 4) ^^^ (Sail.BitVec.extractLsb product 3 0))
      let x2 : (BitVec 2) := ((Sail.BitVec.extractLsb x4 3 2) ^^^ (Sail.BitVec.extractLsb x4 1 0))
      let bit : (BitVec 1) := (BitVec.access ((BitVec.access x2 1) ^^^ (BitVec.access x2 0)) 0)
      (BitVec.update r i (bit ^^^ (BitVec.access imm8 i)))
  (pure loop_vars)

def gf2p8_inv (x : (BitVec 8)) : (BitVec 8) :=
  let x2 := (gf2p8_mul x x)
  let x3 := (gf2p8_mul x2 x)
  let x6 := (gf2p8_mul x3 x3)
  let x12 := (gf2p8_mul x6 x6)
  let x15 := (gf2p8_mul x12 x3)
  let x30 := (gf2p8_mul x15 x15)
  let x60 := (gf2p8_mul x30 x30)
  let x63 := (gf2p8_mul x60 x3)
  let x126 := (gf2p8_mul x63 x63)
  let x252 := (gf2p8_mul x126 x126)
  (gf2p8_mul x252 x2)

