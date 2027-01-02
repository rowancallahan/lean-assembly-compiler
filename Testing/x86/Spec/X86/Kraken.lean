/- PROPOSED Spec file (Spec/X86/Kraken.lean), pending owner review.
Kept out of Spec/ and out of every root glob until the owner approves it (Testing/notes/X86_PLAN.md §5, route S1); the
module name is already `Spec.X86.Kraken`, so moving it to Spec/X86/Kraken.lean is a pure rename.
Built only by Main/lakefile-x86.toml (lib X86Spec, srcDir ../Testing/x86).

Kraken's x86-64 semantics (AeneasVerif/kraken @ 0ed346cb, MIT; cloned next to the repo, NOT vendored, never edited;
nothing below is copied from it) as a `Machine`:
* a state is a Kraken `MachineState` (registers, flags, data memory `dmem`, pc), the CODE bytes (a separate partial map:
  Kraken keeps code out of `dmem`), and an ORACLE for Kraken's `undefined` choices (flags after shifts, `imul`, ...);
* `step` decodes ONE instruction at pc from the code bytes with the fixed-length decoder below, runs Kraken's own
  `Instr.interp`, and resolves its effect tree: `undefined` takes the oracle's next value, the `require_*` access
  checks pass (as in Kraken's `Effects.All`), anything else (a fault, a load or store outside `dmem`, an
  unimplemented operation) is `none`; no decodable instruction at pc (no code byte there) is `none`, which is how a run
  halts at the return address, as for `armDM`.
* `observe`: pc, the 16 GPRs by their hardware numbers (rax 0, rcx 1, rdx 2, rbx 3, rsp 4, rbp 5, rsi 6, rdi 7,
  r8–r15 8–15), memory = code bytes, else `dmem`.
The start state's oracle is universally quantified in every statement, so a run exists for EVERY resolution of the
undefined values (every 1–64-bit value and every flag combination is some `from_hash` image): Kraken's `All`.

The decoder is trusted. It accepts only the fixed-length forms nano's x86 back end emits (one byte length per form;
every memory operand is `[base + disp32]` through a SIB byte, so rsp/r12/rbp/r13 need no special case), and rejects
everything else; it is checked against `objdump -d` and native execution (Testing/x86/check). -/
import Spec.Top
import Spec.Machines
import Kraken.X64.Semantics

namespace Proven.Top
open Kraken (Labels NondetSupportingType)
open Kraken.X64 hiding MachineState

/-! ## the register map -/

/-- hardware register number ↦ Kraken register -/
def x86Reg (n : Nat) : Reg64 :=
  match n with
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11 | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

/-- x86-64: link r15, input rdi/rsi, work rdx, work top rsp (nano's stack pointer), output r8, length of the output block r9; result rdi (status) and
rsi (output length); kept: rbx, rsp.  (Nano's J code keeps 16 registers live, so every GPR holds one: the other SysV
callee-saved registers rbp, r12–r14 are J registers the code writes, and the host's trampoline saves them.) -/
def x86Mapping : RegisterMapping where
  returnAddress := 15
  inputAddress := 7
  inputLength := 6
  workAddress := 2
  workTop := 4
  outputAddress := 8
  outputRoom := 9
  status := 7
  outputLength := 6
  kept := [3, 4]

/-! ## the decoder (fixed-length forms only) -/

/-- little-endian 32-bit field, sign-extended -/
def x86Imm32 (b0 b1 b2 b3 : UInt8) : Int64 :=
  Int64.ofInt (BitVec.ofNat 32 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat)).toInt

/-- `[base + disp32]` -/
def x86Mem (base : Nat) (disp : Int64) : AddrExpr := { base := some (.reg (x86Reg base)), idx := none, disp := .int64 disp }

def x86R64 (n : Nat) : Reg .W64 := .low (x86Reg n) .W64

/-- condition codes in their hardware order (`0F 80+cc`) -/
def x86Cond (n : Nat) : CondCode :=
  match n with
  | 0 => .o | 1 => .no | 2 => .c | 3 => .nc | 4 => .z | 5 => .nz | 6 => .be | 7 => .a
  | 8 => .s | 9 => .ns | 10 => .p | 11 => .np | 12 => .l | 13 => .ge | 14 => .le | _ => .g

/-- the xmm register of number `n` (0–7) -/
def x86Xmm (n : Nat) : AvxReg .W128 :=
  match n with
  | 0 => .xmm .mm0 | 1 => .xmm .mm1 | 2 => .xmm .mm2 | 3 => .xmm .mm3 | 4 => .xmm .mm4 | 5 => .xmm .mm5
  | 6 => .xmm .mm6 | _ => .xmm .mm7

/-- a decoded instruction: Kraken's instruction, its byte length, and the absolute target of a `jcc` (its label) -/
structure X86Dec where
  instr : Instr
  length : Nat
  target : Int64

/-- `op r/m64, r64` (register forms, ModRM mod = 11): add 01, or 09, and 21, sub 29, xor 31, cmp 39, mov 89 -/
def x86Alu (op : UInt8) (dst src : Reg .W64) : Option (Operation .W64) :=
  if op = 0x01 then some (.add (.reg dst) (.reg src))
  else if op = 0x09 then some (.or (.reg dst) (.reg src))
  else if op = 0x21 then some (.and (.reg dst) (.reg src))
  else if op = 0x29 then some (.sub (.reg dst) (.reg src))
  else if op = 0x31 then some (.xor (.reg dst) (.reg src))
  else if op = 0x39 then some (.cmp (.reg dst) (.reg src))
  else if op = 0x89 then some (.mov (.reg dst) (.reg src))
  else none

def x86W (op : Operation .W64) (n : Nat) : Option X86Dec := some ⟨.regular .W64 .W64 op, n, 0⟩

/-- Decode the bytes at pc (`pc` is needed for `jcc`'s absolute target). REX fields: W bit 3, R bit 2, X bit 1, B bit 0. -/
def x86Decode (pc : Int64) : List UInt8 → Option X86Dec
  -- jcc rel32
  | 0x0F :: c :: r0 :: r1 :: r2 :: r3 :: _ =>
    if 0x80 ≤ c ∧ c ≤ 0x8F then
      some ⟨.regular .W64 .W64 (.jcc (x86Cond (c - 0x80).toNat) "t"), 6, pc + 6 + x86Imm32 r0 r1 r2 r3⟩
    else none
  -- vmovq xmm0–7, r64 (VEX.128.66.0F.W1 6E /r) / vmovq r64, xmm0–7 (VEX.128.66.0F.W1 7E /r), register forms
  | 0xC4 :: v1 :: v2 :: op :: m :: _ =>
    if v1 &&& 0xDF = 0xC1 ∧ v2 = 0xF9 ∧ m &&& 0xC0 = 0xC0 then
      let g : Reg .W64 := x86R64 ((1 - ((v1 >>> 5) &&& 1).toNat) * 8 + (m &&& 7).toNat)
      let k := x86Xmm ((m >>> 3) &&& 7).toNat
      if op = 0x6E then some ⟨.avx .W64 .W128 (.vmovIn .W64 k (.reg g)), 5, 0⟩
      else if op = 0x7E then some ⟨.avx .W64 .W128 (.vmovOut .W64 (.reg g) k), 5, 0⟩
      else none
    else none
  -- jmp rel32
  | 0xE9 :: r0 :: r1 :: r2 :: r3 :: _ =>
    x86W (.jmp (.rel (.int64 (x86Imm32 r0 r1 r2 r3)))) 5
  | rex :: rest =>
    if rex &&& 0xF0 ≠ 0x40 then none else
    let w := (rex >>> 3) &&& 1
    let r := ((rex >>> 2) &&& 1).toNat * 8
    let x := (rex >>> 1) &&& 1
    let b := (rex &&& 1).toNat * 8
    match rest with
    -- movzx r64, byte [base + disp32]
    | 0x0F :: 0xB6 :: m :: sib :: d0 :: d1 :: d2 :: d3 :: _ =>
      if w = 1 ∧ x = 0 ∧ m &&& 0xC7 = 0x84 ∧ sib &&& 0xF8 = 0x20 then
        x86W (.movzx (w' := .W8) (.reg (x86R64 (r + ((m >>> 3) &&& 7).toNat)))
          (.mem (x86Mem (b + (sib &&& 7).toNat) (x86Imm32 d0 d1 d2 d3)))) 9
      else none
    -- imul r64, r/m64 (register form)
    | 0x0F :: 0xAF :: m :: _ =>
      if w = 1 ∧ x = 0 ∧ m &&& 0xC0 = 0xC0 then
        let dst := x86R64 (r + ((m >>> 3) &&& 7).toNat)
        x86W (.imul (some (.reg dst)) (.reg dst) (.reg (x86R64 (b + (m &&& 7).toNat)))) 4
      else none
    -- mov r/m64, imm32 (register form, sign-extended)
    | 0xC7 :: m :: i0 :: i1 :: i2 :: i3 :: rest' =>
      if w = 1 ∧ x = 0 ∧ r = 0 ∧ m &&& 0xF8 = 0xC0 then
        x86W (.mov (.reg (x86R64 (b + (m &&& 7).toNat))) (.imm (.int64 (x86Imm32 i0 i1 i2 i3)))) 7
      -- mov qword [base + disp32], imm32 (sign-extended): here i0 is the SIB byte, i1 i2 i3 :: rest' the displacement
      -- and the immediate
      else if w = 1 ∧ x = 0 ∧ r = 0 ∧ m = 0x84 ∧ i0 &&& 0xF8 = 0x20 then
        match rest' with
        | d3 :: j0 :: j1 :: j2 :: j3 :: _ =>
          x86W (.mov (.mem (x86Mem (b + (i0 &&& 7).toNat) (x86Imm32 i1 i2 i3 d3))) (.imm (.int64 (x86Imm32 j0 j1 j2 j3)))) 12
        | _ => none
      else none
    -- shl / shr r64, imm8
    | 0xC1 :: m :: i :: _ =>
      if w = 1 ∧ x = 0 ∧ r = 0 ∧ (m &&& 0xF8 = 0xE0 ∨ m &&& 0xF8 = 0xE8) then
        let d : Dst .W64 := .reg (x86R64 (b + (m &&& 7).toNat))
        let c := ShiftCountExpr.imm8 (.int64 (Int64.ofNat i.toNat))
        x86W (if m &&& 0xF8 = 0xE0 then .shl d c else .shr d c) 4
      else none
    -- shl / shr r64, cl
    | 0xD3 :: m :: _ =>
      if w = 1 ∧ x = 0 ∧ r = 0 ∧ (m &&& 0xF8 = 0xE0 ∨ m &&& 0xF8 = 0xE8) then
        let d : Dst .W64 := .reg (x86R64 (b + (m &&& 7).toNat))
        x86W (if m &&& 0xF8 = 0xE0 then .shl d .cl else .shr d .cl) 3
      else none
    -- cmp r/m64, imm32 (register form, sign-extended)
    | 0x81 :: m :: i0 :: i1 :: i2 :: i3 :: _ =>
      if w = 1 ∧ x = 0 ∧ r = 0 ∧ m &&& 0xF8 = 0xF8 then
        x86W (.cmp (.reg (x86R64 (b + (m &&& 7).toNat))) (.imm (.int64 (x86Imm32 i0 i1 i2 i3)))) 7
      else none
    -- neg r/m64 (register form)
    | 0xF7 :: m :: _ =>
      if w = 1 ∧ x = 0 ∧ r = 0 ∧ m &&& 0xF8 = 0xD8 then x86W (.neg (.reg (x86R64 (b + (m &&& 7).toNat)))) 3
      else none
    -- jmp r64
    | 0xFF :: m :: _ =>
      if w = 0 ∧ x = 0 ∧ r = 0 ∧ m &&& 0xF8 = 0xE0 then
        x86W (.jmp (.reg (x86R64 (b + (m &&& 7).toNat)))) 3
      else none
    -- mov byte [base + disp32], r8 (REX present: register 4–7 is spl/bpl/sil/dil)
    | 0x88 :: m :: sib :: d0 :: d1 :: d2 :: d3 :: _ =>
      if w = 0 ∧ x = 0 ∧ m &&& 0xC7 = 0x84 ∧ sib &&& 0xF8 = 0x20 then
        some ⟨.regular .W64 .W8 (.mov (.mem (x86Mem (b + (sib &&& 7).toNat) (x86Imm32 d0 d1 d2 d3)))
          (.reg (.low (x86Reg (r + ((m >>> 3) &&& 7).toNat)) .W8))), 8, 0⟩
      else none
    -- lea r64, [rip + disp32]
    | 0x8D :: m :: d0 :: d1 :: d2 :: d3 :: _ =>
      if w = 1 ∧ x = 0 ∧ m &&& 0xC7 = 0x05 then
        x86W (.lea (x86R64 (r + ((m >>> 3) &&& 7).toNat))
          { base := some .rip, idx := none, disp := .int64 (x86Imm32 d0 d1 d2 d3) }) 7
      else x86DecodeMem pc rex rest
    | op :: m :: _ =>
      if w = 1 ∧ x = 0 ∧ m &&& 0xC0 = 0xC0 then
        match x86Alu op (x86R64 (b + (m &&& 7).toNat)) (x86R64 (r + ((m >>> 3) &&& 7).toNat)) with
        | some o => x86W o 3
        | none => x86DecodeMem pc rex rest
      else x86DecodeMem pc rex rest
    | _ => none
  | _ => none
where
  /-- `mov r64, imm64` (B8+r, REX.W), else `x86DecodeMem2` -/
  x86DecodeMem (pc : Int64) (rex : UInt8) : List UInt8 → Option X86Dec
    | op :: tail =>
      if 0xB8 ≤ op ∧ op ≤ 0xBF then
        match tail with
        | i0 :: i1 :: i2 :: i3 :: i4 :: i5 :: i6 :: i7 :: _ =>
          if rex &&& 0xFE = 0x48 then
            x86W (.mov (.reg (x86R64 ((rex &&& 1).toNat * 8 + (op &&& 7).toNat))) (.imm (.int64 (Int64.ofNat
              (i0.toNat + 2 ^ 8 * i1.toNat + 2 ^ 16 * i2.toNat + 2 ^ 24 * i3.toNat + 2 ^ 32 * i4.toNat +
                2 ^ 40 * i5.toNat + 2 ^ 48 * i6.toNat + 2 ^ 56 * i7.toNat))))) 10
          else none
        | _ => none
      else x86DecodeMem2 pc rex (op :: tail)
    | [] => none
  /-- lea / mov load / mov store with `[base + disp32]` (ModRM mod = 10, rm = 100, SIB without index) -/
  x86DecodeMem2 (_pc : Int64) (rex : UInt8) : List UInt8 → Option X86Dec
    | op :: m :: sib :: d0 :: d1 :: d2 :: d3 :: _ =>
      if rex &&& 0xFA = 0x48 ∧ m &&& 0xC7 = 0x84 ∧ sib &&& 0xF8 = 0x20 then
        let reg := x86R64 (((rex >>> 2) &&& 1).toNat * 8 + ((m >>> 3) &&& 7).toNat)
        let a := x86Mem ((rex &&& 1).toNat * 8 + (sib &&& 7).toNat) (x86Imm32 d0 d1 d2 d3)
        if op = 0x8D then x86W (.lea reg a) 8
        else if op = 0x8B then x86W (.mov (.reg reg) (.mem a)) 8
        else if op = 0x89 then x86W (.mov (.mem a) (.reg reg)) 8
        else none
      else none
    | _ => none

/-! ## the machine -/

/-- Kraken's state, the code bytes, and the oracle with its position -/
structure X86KState where
  core : Kraken.X64.MachineState
  code : UInt64 → Option UInt8
  oracle : Nat → UInt64
  tick : Nat

/-- the (at most 16) code bytes from `pc` on, up to the first missing one -/
def x86Fetch (code : UInt64 → Option UInt8) (pc : UInt64) : List UInt8 :=
  ((List.range 16).map fun i => code (pc + i.toUInt64)).takeWhile Option.isSome |>.filterMap id

/-- resolve an effect tree along the oracle: undefined values from the oracle, access checks pass, every other
effect (fault, load/store outside `dmem`, unimplemented) has no successor -/
def x86Resolve (oracle : Nat → UInt64) : Effects → Nat → Option (Kraken.X64.MachineState × Nat)
  | .done a, t => some (a, t)
  | @Kraken.Effects.undefined _ _ _ cont, t => x86Resolve oracle (cont (NondetSupportingType.from_hash (oracle t))) (t + 1)
  | .require_read_access _ ok, t => x86Resolve oracle (ok ()) t
  | .require_write_access _ ok, t => x86Resolve oracle (ok ()) t
  | .require_exec_access _ ok, t => x86Resolve oracle (ok ()) t
  | _, _ => none

/-- one instruction: decode at pc, Kraken's `Instr.interp` on `[pc, pc + length)` (a `jcc`'s label is its decoded
target), then resolve -/
def x86KStep (s : X86KState) : Option X86KState :=
  let pc := s.core.pc
  match x86Decode pc (x86Fetch s.code (UInt64.ofBitVec pc.toBitVec)) with
  | none => none
  | some d =>
    letI : Labels := ⟨fun _ => some d.target⟩
    let range : Std.Rco Int64 := ⟨pc, pc + Int64.ofNat d.length⟩
    (x86Resolve s.oracle (d.instr.interp s.core.data range (fun m => .done ⟨m, range.upper⟩)
      (fun a m => .done ⟨m, a⟩)) s.tick).map fun r => { s with core := r.1, tick := r.2 }

def x86KObserve (s : X86KState) : MachineState where
  programCounter := UInt64.ofBitVec s.core.pc.toBitVec
  register number := if number < 16 then UInt64.ofBitVec (s.core.data.regs.get64 (x86Reg number)) else 0
  memory address :=
    match s.code address with
    | some b => some b
    | none => s.core.data.dmem[address.toBitVec]?

def x86K : Machine where
  State := X86KState
  step := x86KStep
  observe := x86KObserve
  configured _ := True
  mapping := x86Mapping
  ramStart := 0x80000000
  ramEnd := 0xC0000000
  returnAlignment := 1

/-- byte loaded as code (fetchable) -/
def X86Executable (state : X86KState) (address : Nat) : Prop :=
  (state.code (UInt64.ofNat address)).isSome

/-- byte in Kraken's data memory (loads and stores succeed there) and not shadowed by code -/
def X86Writable (state : X86KState) (address : Nat) : Prop :=
  (state.core.data.dmem[BitVec.ofNat 64 address]?).isSome ∧ state.code (UInt64.ofNat address) = none

end Proven.Top
