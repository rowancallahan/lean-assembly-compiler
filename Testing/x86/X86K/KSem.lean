/- **The x86-64 block facts on Kraken**: `x86Sem : X86Sem x86K X86Executable X86Writable`, each field one Kraken-bound
block lemma (KBlk1 / KBlk / KBlkM / KDiv). -/
import X86K.KDiv
import X86K.KBlkM
set_option autoImplicit false
namespace X86K
open Proven.Top JT

/-- **the x86-64 block facts hold on Kraken's x86-64 model** -/
theorem x86SemI : X86SemG x86K X86Executable X86Writable (GoesIn x86K X86Executable X86Writable) where
  map := rfl
  ram := by decide
  movI := kMovI
  lea := kLea
  ld := kLd
  sd := kSd
  sd0 := kSd0
  lbu := kLbu
  sb := kSb
  shI := kShI
  movR := kMovR
  shI1 := kShI1
  alu2 := kAlu2
  alu1 := kAlu1
  negAdd := kNegAdd
  mul2 := kMul2
  mul1 := kMul1
  shC := kShC
  br := kBr
  br0 := kBr0
  jmp := kJmp
  jal := kJal
  jmpR := kJmpR
  div := kDiv

theorem x86Sem : X86Sem x86K X86Executable X86Writable := x86SemI.mono fun _ _ _ h => h.k

end X86K
