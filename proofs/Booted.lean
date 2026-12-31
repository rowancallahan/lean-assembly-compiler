-- SPDX-License-Identifier: GPL-2.0-only
import Plays
import Lean
/-! # From the start to a typed line: a run of `sys` that is there
`enter_machine` (code/Placed86.lean) speaks of a machine that has come from `Start` to a prompt where a line has been typed and Enter is pressed. Here is such a run: a disk with the mark, two partitions and limits (`mark0`, `lim0`); 12 rounds to the prompt, then the 13 keys of `r:2 w:2 S a x`, one round for each, and Enter. What `sys` gets in each round (`x1` to `x25`) and which records it gives (`r0` to `r24`) stands here as numbers, computed when this file is made; that they are right, Lean's kernel checks (`decide +kernel`). `boxtables` and `boxgates` are not computed: their theorems say that they say yes. -/
/-- the bytes that the term stands for, as numbers -/
elab "bytes% " t:term : term => do
  return Lean.toExpr (← unsafe Lean.Elab.Term.evalTerm (List UInt8) (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``UInt8)) t)
/-- the records in these bytes -/
elab "recs% " t:term : term => do
  let l ← unsafe Lean.Elab.Term.evalTerm (List UInt8) (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``UInt8)) t
  let f := fun (c : List UInt8) (k : Nat) => UInt64.ofNat (Sys.field c 0 k)
  return Lean.toExpr ((List.range (l.length / 16)).map fun i => let c := l.drop (16 * i); (f c 3, f c 0, f c 1, f c 2))
set_option autoImplicit false
namespace Sys
/-! ## The disk and what the base says at the start -/
def num4 (n : Nat) : List UInt8 := (List.range 4).map (digit8 n)
def num8 (n : Nat) : List UInt8 := (List.range 8).map (digit8 n)
def zeros (n : Nat) : List UInt8 := List.replicate n 0
/-- block 0: partition 1 begins at block 8 and has 2560, partition 2 begins at 2568 and has 8 -/
def mark0 : List UInt8 := bytes% "SANDBOX DISK".toUTF8.toList ++ zeros 434 ++ (zeros 4 ++ [0xEF, 0, 0, 0] ++ num4 8 ++ num4 2560) ++ (zeros 4 ++ [0xDA, 0, 0, 0] ++ num4 2568 ++ num4 8) ++ zeros 32 ++ [0x55, 0xAA]
/-- block 1: blocks 0 to 2999 may be read, partition 2 may be written -/
def lim0 : List UInt8 := bytes% "SANDBOX LIMITS".toUTF8.toList ++ zeros 2 ++ num8 1 ++ num8 1 ++ num8 0 ++ num8 3000 ++ zeros 112 ++ num8 2568 ++ num8 8 ++ zeros 336
def D0 (a b : Nat) : List UInt8 := if a = 0 then (if b = 0 then mark0 else if b = 1 then lim0 else []) else []
/-- one disk; ticks; where BOSS and the memory of `sys` are; the disk is there, whole, not read only, with blocks of 512 bytes, and 2999 is the last one -/
def inf0 : List UInt8 := bytes% num8 1 ++ num8 100000 ++ num8 0x10000000 ++ num8 0x100000000 ++ (zeros 5 ++ [1, 0, 0] ++ zeros 4 ++ num4 512 ++ num8 2999 ++ num8 0) ++ zeros 16
def M0 : Mem := patch 0x1300000 80 (fun i => inf0.getD i 0) (fun _ => 0)
def x0 : List UInt8 := []
/-! ## Round after round -/
set_option hygiene false in
/-- round `i`: from the memory `M` and the input `x` to `M'` and `x'`, with the records `r`; `a`: that `sys` gives them, `b`: that `x'` is what comes next -/
macro "round% " M:ident x:ident r:ident a:ident b:ident M':ident x':ident key:num : command => `(
  def $r : List Rec := recs% m $x
  def $x' : List UInt8 := bytes% (acts $key D0 $r ($M, $x)).2
  def $M' : Mem := (acts $key D0 $r ($M, $x)).1
  theorem $a : m $x = List.flatMap enc $r := by decide +kernel
  theorem $b : (acts $key D0 $r ($M, $x)).2 = $x' := by decide +kernel)
round% M0 x0 r0 out_0 in_0 M1 x1 0
round% M1 x1 r1 out_1 in_1 M2 x2 0
round% M2 x2 r2 out_2 in_2 M3 x3 0
round% M3 x3 r3 out_3 in_3 M4 x4 0
round% M4 x4 r4 out_4 in_4 M5 x5 0
round% M5 x5 r5 out_5 in_5 M6 x6 0
round% M6 x6 r6 out_6 in_6 M7 x7 0
round% M7 x7 r7 out_7 in_7 M8 x8 0
round% M8 x8 r8 out_8 in_8 M9 x9 0
round% M9 x9 r9 out_9 in_9 M10 x10 0
round% M10 x10 r10 out_10 in_10 M11 x11 0
round% M11 x11 r11 out_11 in_11 M12 x12 114
round% M12 x12 r12 out_12 in_12 M13 x13 58
round% M13 x13 r13 out_13 in_13 M14 x14 50
round% M14 x14 r14 out_14 in_14 M15 x15 32
round% M15 x15 r15 out_15 in_15 M16 x16 119
round% M16 x16 r16 out_16 in_16 M17 x17 58
round% M17 x17 r17 out_17 in_17 M18 x18 50
round% M18 x18 r18 out_18 in_18 M19 x19 32
round% M19 x19 r19 out_19 in_19 M20 x20 83
round% M20 x20 r20 out_20 in_20 M21 x21 32
round% M21 x21 r21 out_21 in_21 M22 x22 97
round% M22 x22 r22 out_22 in_22 M23 x23 32
round% M23 x23 r23 out_23 in_23 M24 x24 120
round% M24 x24 r24 out_24 in_24 M25 x25 13
end Sys
