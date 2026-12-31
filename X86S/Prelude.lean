import X86S.Vector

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

/-- Type quantifiers: k_a : Type -/
def unreachable (_ : Unit) : SailM k_a := do
  let _ : Unit := (print_endline "unreachable")
  throw Error.Exit

/-- Type quantifiers: k_n : Int, m : Int, m ≥ k_n -/
def sign_extend {m : _} (v : (BitVec k_n)) : (BitVec m) :=
  (Sail.BitVec.signExtend v m)

/-- Type quantifiers: k_n : Int, m : Int, m ≥ k_n -/
def zero_extend {m : _} (v : (BitVec k_n)) : (BitVec m) :=
  (Sail.BitVec.zeroExtend v m)

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def zeros {n : _} : (BitVec n) :=
  (BitVec.zero n)

/-- Type quantifiers: n : Nat, n ≥ 0 -/
def ones {n : _} : (BitVec n) :=
  (sail_ones n)

/-- Type quantifiers: m : Nat, k_n : Nat, m ≥ 0 ∧ m ≤ k_n -/
def trunc {m : _} (v : (BitVec k_n)) : (BitVec m) :=
  (Sail.BitVec.truncate v m)

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def zopz0zI_s (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toInt x) <b (BitVec.toInt y))

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def zopz0zK_s (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toInt x) >b (BitVec.toInt y))

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def zopz0zIzJ_s (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toInt x) ≤b (BitVec.toInt y))

/-- Type quantifiers: k_n : Nat, k_n > 0 -/
def zopz0zKzJ_s (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toInt x) ≥b (BitVec.toInt y))

/-- Type quantifiers: k_n : Int -/
def zopz0zI_u (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toNatInt x) <b (BitVec.toNatInt y))

/-- Type quantifiers: k_n : Int -/
def zopz0zK_u (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toNatInt x) >b (BitVec.toNatInt y))

/-- Type quantifiers: k_n : Int -/
def zopz0zIzJ_u (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toNatInt x) ≤b (BitVec.toNatInt y))

/-- Type quantifiers: k_n : Int -/
def zopz0zKzJ_u (x : (BitVec k_n)) (y : (BitVec k_n)) : Bool :=
  ((BitVec.toNatInt x) ≥b (BitVec.toNatInt y))

/-- Type quantifiers: k_n : Nat, shift : Nat, k_n ≥ 1 ∧ shift ≥ 0 -/
def zopz0zKzKzK (value : (BitVec k_n)) (shift : Nat) : (BitVec k_n) :=
  let sign : (BitVec k_n) :=
    (sign_extend (m := (Sail.BitVec.length value))
      (Sail.BitVec.extractLsb value ((Sail.BitVec.length value) -i 1)
        ((Sail.BitVec.length value) -i 1)))
  let shifted : (BitVec (k_n + 64)) :=
    (shiftr (zero_extend (m := ((Sail.BitVec.length value) +i 64)) (value ^^^ sign)) shift)
  ((Sail.BitVec.extractLsb shifted ((Sail.BitVec.length value) -i 1) 0) ^^^ sign)

/-- Type quantifiers: k_ex1349459_ : Bool -/
def bool_bit_forwards (arg_ : Bool) : (BitVec 1) :=
  match arg_ with
  | true => 1#1
  | false => 0#1

def bool_bit_backwards (arg_ : (BitVec 1)) : Bool :=
  match arg_ with
  | 1 => true
  | _ => false

/-- Type quantifiers: k_ex1349460_ : Bool -/
def bool_bit_forwards_matches (arg_ : Bool) : Bool :=
  match arg_ with
  | true => true
  | false => true

def bool_bit_backwards_matches (arg_ : (BitVec 1)) : Bool :=
  match arg_ with
  | 1 => true
  | 0 => true
  | _ => false

/-- Type quantifiers: k_ex1349461_ : Bool -/
def bool_to_bit (x : Bool) : (BitVec 1) :=
  (bool_bit_forwards x)

/-- Type quantifiers: l : Nat, n : Nat, l ≥ 0 ∧ 0 ≤ n ∧ n < (2 ^ l) -/
def to_bits {l : _} (n : Nat) : (BitVec l) :=
  (get_slice_int l n 0)

/-- Type quantifiers: n : Int, l : Nat, l ≥ 0 -/
def to_bits_truncate {l : _} (n : Int) : (BitVec l) :=
  (get_slice_int l n 0)

