/- Kraken-bound, layer 1: the PROPOSED Spec decoder `x86Decode` (Testing/x86/Spec/X86/Kraken.lean) on every
instruction form the translator emits (X86K/JX86.lean's emitters on an empty buffer, `bs`), for every hardware register
(< 16; xmm 0–7), every displacement / immediate (`imm32B`: the decoder's sign-extended 32-bit field of the emitted
bytes).  Proofs: a case split over the registers and `rfl` (the decoder is evaluated on concrete REX / ModRM bytes;
displacements stay symbolic). -/
import X86K.XSem
import X86K.Step
set_option autoImplicit false
namespace X86K
open Proven.Top
open Kraken (Labels)
open Kraken.X64 hiding MachineState

theorem fin16 {t : Nat} (h : t < 16) : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨
    t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega

macro "cases16 " h:term : tactic =>
  `(tactic| (rcases fin16 $h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst e))

/-- the decoder's 32-bit field of the four bytes the emitters write for `f` -/
def imm32B (f : UInt64) : Int64 :=
  x86Imm32 (f &&& C.e_6).toUInt8 ((f >>> 8) &&& C.e_6).toUInt8 ((f >>> 16) &&& C.e_6).toUInt8
    ((f >>> 24) &&& C.e_6).toUInt8

def dW (op : Operation .W64) (n : Nat) : X86Dec := ⟨.regular .W64 .W64 op, n, 0⟩

set_option maxRecDepth 4000

set_option maxHeartbeats 2000000 in
theorem dec_mem (p t b : Nat) (hp : p = 141 ∨ p = 139 ∨ p = 137) (ht : t < 16) (hb : b < 16) (f : UInt64) (pc : Int64)
    (rest : List UInt8) :
    x86Decode pc (bs (C.e107 [] p.toUInt64 t.toUInt64 b.toUInt64 f) ++ rest) = some (dW
      (if p = 141 then .lea (x86R64 t) (x86Mem b (imm32B f))
       else if p = 139 then .mov (.reg (x86R64 t)) (.mem (x86Mem b (imm32B f)))
       else .mov (.mem (x86Mem b (imm32B f))) (.reg (x86R64 t))) 8) := by
  rcases hp with rfl | rfl | rfl <;> cases16 ht <;> cases16 hb <;> rfl

set_option maxHeartbeats 2000000 in
theorem dec_movzx (t b : Nat) (ht : t < 16) (hb : b < 16) (f : UInt64) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e108 [] t.toUInt64 b.toUInt64 f) ++ rest) =
      some (dW (.movzx (w' := .W8) (.reg (x86R64 t)) (.mem (x86Mem b (imm32B f)))) 9) := by
  cases16 ht <;> cases16 hb <;> rfl

set_option maxHeartbeats 2000000 in
theorem dec_stb (t b : Nat) (ht : t < 16) (hb : b < 16) (f : UInt64) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e109 [] t.toUInt64 b.toUInt64 f) ++ rest) =
      some ⟨.regular .W64 .W8 (.mov (.mem (x86Mem b (imm32B f))) (.reg (.low (x86Reg t) .W8))), 8, 0⟩ := by
  cases16 ht <;> cases16 hb <;> rfl

theorem dec_st0 (b : Nat) (hb : b < 16) (f : UInt64) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e110 [] b.toUInt64 f) ++ rest) =
      some (dW (.mov (.mem (x86Mem b (imm32B f))) (.imm (.int64 (imm32B 0)))) 12) := by
  cases16 hb <;> rfl

set_option maxHeartbeats 2000000 in
theorem dec_rr (p b d : Nat) (hp : p = 137 ∨ p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49 ∨ p = 57) (hb : b < 16)
    (hd : d < 16) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64) ++ rest) = some (dW
      (if p = 137 then .mov (.reg (x86R64 d)) (.reg (x86R64 b))
       else if p = 1 then .add (.reg (x86R64 d)) (.reg (x86R64 b))
       else if p = 9 then .or (.reg (x86R64 d)) (.reg (x86R64 b))
       else if p = 33 then .and (.reg (x86R64 d)) (.reg (x86R64 b))
       else if p = 41 then .sub (.reg (x86R64 d)) (.reg (x86R64 b))
       else if p = 49 then .xor (.reg (x86R64 d)) (.reg (x86R64 b))
       else .cmp (.reg (x86R64 d)) (.reg (x86R64 b))) 3) := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases16 hb <;> cases16 hd <;> rfl

set_option maxHeartbeats 2000000 in
theorem dec_imul (d b : Nat) (hd : d < 16) (hb : b < 16) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e130 [] d.toUInt64 b.toUInt64) ++ rest) =
      some (dW (.imul (some (.reg (x86R64 d))) (.reg (x86R64 d)) (.reg (x86R64 b))) 4) := by
  cases16 hd <;> cases16 hb <;> rfl

theorem dec_grp (p x d : Nat) (hp : (p = 247 ∧ x = 3) ∨ (p = 211 ∧ (x = 4 ∨ x = 5))) (hd : d < 16) (pc : Int64)
    (rest : List UInt8) :
    x86Decode pc (bs (C.e111 [] p.toUInt64 x.toUInt64 d.toUInt64) ++ rest) = some (dW
      (if p = 247 then .neg (.reg (x86R64 d)) else if x = 4 then .shl (.reg (x86R64 d)) .cl else .shr (.reg (x86R64 d)) .cl) 3) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> cases16 hd <;> rfl

theorem dec_shI0 (x d k : Nat) (hx : x = 4 ∨ x = 5) (hd : d < 16) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e113 [] x.toUInt64 d.toUInt64 k.toUInt64) ++ rest) = some (dW
      (if x = 4 then .shl (.reg (x86R64 d)) (.imm8 (.int64 (Int64.ofNat (k.toUInt64.toUInt8).toNat)))
       else .shr (.reg (x86R64 d)) (.imm8 (.int64 (Int64.ofNat (k.toUInt64.toUInt8).toNat)))) 4) := by
  rcases hx with rfl | rfl <;> cases16 hd <;> rfl

theorem dec_shI (x d k : Nat) (hx : x = 4 ∨ x = 5) (hd : d < 16) (hk : k < 64) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e113 [] x.toUInt64 d.toUInt64 k.toUInt64) ++ rest) = some (dW
      (if x = 4 then .shl (.reg (x86R64 d)) (.imm8 (.int64 (Int64.ofNat k)))
       else .shr (.reg (x86R64 d)) (.imm8 (.int64 (Int64.ofNat k)))) 4) := by
  have hk' : (k.toUInt64.toUInt8).toNat = k := by simp; omega
  rw [dec_shI0 x d k hx hd pc rest, hk']

theorem dec_movI (p x d : Nat) (hp : (p = 199 ∧ x = 0) ∨ (p = 129 ∧ x = 7)) (hd : d < 16) (vl : UInt64) (pc : Int64)
    (rest : List UInt8) :
    x86Decode pc (bs (C.e112 [] p.toUInt64 x.toUInt64 d.toUInt64 vl) ++ rest) = some (dW
      (if p = 199 then .mov (.reg (x86R64 d)) (.imm (.int64 (imm32B vl)))
       else .cmp (.reg (x86R64 d)) (.imm (.int64 (imm32B vl)))) 7) := by
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases16 hd <;> rfl

theorem dec_jcc (c : Nat) (hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12) (vl : UInt64) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e114 [] c.toUInt64 vl) ++ rest) =
      some ⟨.regular .W64 .W64 (.jcc (x86Cond c) "t"), 6, pc + 6 + imm32B vl⟩ := by
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem dec_jmp (vl : UInt64) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e103 (bpush [] 233) vl) ++ rest) = some (dW (.jmp (.rel (.int64 (imm32B vl)))) 5) := rfl

theorem dec_jmpR (t : Nat) (ht : t < 16) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e116 [] t.toUInt64) ++ rest) = some (dW (.jmp (.reg (x86R64 t))) 3) := by
  cases16 ht <;> rfl

/-- `lea r64(t), [rip + 5]` (the first instruction of `e135`) -/
theorem dec_leaRip (t : Nat) (ht : t < 16) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e103 (C.e132 [] (C.e104 t.toUInt64 0) 141 (C.e105 0 t.toUInt64 5)) 5) ++ rest) =
      some (dW (.lea (x86R64 t) { base := some .rip, idx := none, disp := .int64 (imm32B 5) }) 7) := by
  cases16 ht <;> rfl

set_option maxHeartbeats 2000000 in
theorem dec_vmov (y k t : Nat) (hy : y = 110 ∨ y = 126) (hk : 0 < k ∧ k < 8) (ht : t < 16) (pc : Int64) (rest : List UInt8) :
    x86Decode pc (bs (C.e115 [] y.toUInt64 k.toUInt64 t.toUInt64) ++ rest) =
      some ⟨if y = 110 then .avx .W64 .W128 (.vmovIn .W64 (x86Xmm k) (.reg (x86R64 t)))
        else .avx .W64 .W128 (.vmovOut .W64 (.reg (x86R64 t)) (x86Xmm k)), 5, 0⟩ := by
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hy with rfl | rfl <;> rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases16 ht <;> rfl

end X86K
