-- SPDX-License-Identifier: GPL-2.0-only
import Coded
import X86K.XRelease
/-! # AES-256-XTS as nano's machine code on x86-64
The compiler is nano's (`compileNanoX86`), the machine is Kraken's model of x86-64 (`x86K`). That nano's compiler is right on it is nano's theorem `C_correct_release_x86K` -/
set_option autoImplicit false
open ExprSpec NanoMain Proven.Top Proven.Top.Alloc X86K
abbrev Started86 (code : CompiledA) (input : List UInt8) (start : x86K.State) (call : Call) : Prop := Started x86K X86Executable X86Writable code input start call
/-- **the machine code gives `Xts.encrypt`, or `Xts.decrypt`** -/
theorem seals86 {code : CompiledA} (compiled : compileNanoX86 (SrcC.mk NanoUser.nano.src) = some code) (e : UInt8) (e2 : e ≠ 2) {k p : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hp : p.length % 64 = 0) (small : p.length ≤ 512)
    {start : x86K.State} {call : Call} (at' : Started86 code (Seal.input e k n p) start call) : ∃ (finish : x86K.State), Finishes x86K start call (if e = 0 then Xts.encrypt k n p else Xts.decrypt k n p) finish :=
  machine_seals C_correct_release_x86K compiled e e2 hk hn hp small at'
/-- **there and back**: what the machine code encrypts, the same machine code decrypts, for every key, every number of a block and every content -/
theorem round_trip86 {code : CompiledA} (compiled : compileNanoX86 (SrcC.mk NanoUser.nano.src) = some code) {k p : List UInt8} {n : Nat} (hk : k.length = 64) (hn : n < 2 ^ 64) (hp : p.length % 64 = 0) (small : p.length ≤ 512)
    {start : x86K.State} {call : Call} (first : Started86 code (Seal.input 0 k n p) start call) :
    ∃ (c : List UInt8) (finish : x86K.State), (Finishes x86K start call c finish) ∧ (c = Xts.encrypt k n p) ∧
      (∀ {start' : x86K.State} {call' : Call}, Started86 code (Seal.input 1 k n c) start' call' → ∃ (finish' : x86K.State), Finishes x86K start' call' p finish') :=
  machine_round_trip C_correct_release_x86K compiled hk hn hp small first
/-- **the header is opened by the machine code**, in two runs -/
theorem opens86 {code : CompiledA} (compiled : compileNanoX86 (SrcC.mk NanoUser.nano.src) = some code) {h line : List UInt8} (hh : h.length = 512) (hl : line.length ≤ 32)
    {start : x86K.State} {call : Call} (first : Started86 code (Seal.input 0 (Header.full line ++ Header.salt h) 0 (List.replicate 64 0)) start call) :
    ∃ (d : List UInt8) (finish : x86K.State), (Finishes x86K start call d finish) ∧ (∀ {start' : x86K.State} {call' : Call}, Started86 code (Seal.input 2 d 0 (Header.body h)) start' call' → ∃ (finish' : x86K.State), Finishes x86K start' call' (Header.answer h line) finish') :=
  machine_opens C_correct_release_x86K compiled hh hl first
#print axioms seals86
#print axioms round_trip86
#print axioms opens86
