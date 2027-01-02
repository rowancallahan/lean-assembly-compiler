/- `X86Sem M X W`: the ABSTRACT x86-64 BLOCK facts the J → x86-64 translator (X86K/JX86.lean) needs, over any machine
`M` (as `A64SemN` for the native ARM route, Nano/Run/A64SemN.lean), one field per block FORM the translator emits.
Each field: the machine is `configured`, the block's bytes (the translator's own emitter applied to an empty buffer,
`bs`) sit at the pc, they are executable (`FetchX`), the bytes a load / store touches are readable / writable (`W`);
then the machine RUNS (`GoesK`: some `Runs`, configured again, permissions kept) to the stated observable state, at
the pc after the block (or the jump target).  Register numbers are hardware numbers (< 16).
Flags and xmm registers are not observable, so a compare and its conditional jump are ONE fact (`br`, `br0`), and the
D1 division block (xmm spills, a 64-iteration loop) is one fact (`div`).
The model-bound instance is `X86K.x86Sem : X86Sem x86K X86Executable X86Writable` (Kraken). -/
import Nano.Run.PermTarget
import Spec.X86.Kraken
import X86K.JX86
set_option autoImplicit false
namespace X86K
open Proven.Top JT

/-- a translator buffer as bytes -/
def bs (w : Buf) : List UInt8 := w.map UInt64.toUInt8

/-- the bytes `B` are stored at address `a` -/
def BytesAt (o : Proven.Top.MachineState) (a : Nat) (B : List UInt8) : Prop :=
  ∀ k (h : k < B.length), o.memory (UInt64.ofNat (a + k)) = some B[k]

/-- the sign extension of the low 32 bits of `f` (an x86 imm32 / disp32 field) -/
def sx (f : UInt64) : UInt64 :=
  if f.toNat % 2 ^ 32 < 2 ^ 31 then UInt64.ofNat (f.toNat % 2 ^ 32) else UInt64.ofNat (f.toNat % 2 ^ 32 + (2 ^ 64 - 2 ^ 32))

/-- `o` after a block of `n` bytes that writes register `d` with `vl` -/
def setRegX (o : Proven.Top.MachineState) (n d : Nat) (vl : UInt64) : Proven.Top.MachineState :=
  ⟨o.programCounter + n.toUInt64, fun r => if r = d then vl else o.register r, o.memory⟩

/-- `o` after a jump to `t` that writes register `d` with `vl` -/
def jumpSet (o : Proven.Top.MachineState) (d : Nat) (vl t : UInt64) : Proven.Top.MachineState :=
  ⟨t, fun r => if r = d then vl else o.register r, o.memory⟩

/-- `o` after a block of `n` bytes that stores the `w` low bytes of `vl` at `a` (little-endian) -/
def storeX (o : Proven.Top.MachineState) (n a w : Nat) (vl : UInt64) : Proven.Top.MachineState :=
  ⟨o.programCounter + n.toUInt64, o.register,
    fun u => if a ≤ u.toNat ∧ u.toNat < a + w then some (cbyte vl (u.toNat - a)) else o.memory u⟩

/-- the ALU value of x86 opcode `p` (add 01, or 09, and 21, sub 29, xor 31) -/
def opX (p : Nat) (a b : UInt64) : UInt64 :=
  if p = 1 then a + b else if p = 9 then a ||| b else if p = 33 then a &&& b else if p = 41 then a - b else a ^^^ b

/-- the jcc conditions the translator uses, after `cmp a, b`: b (2), ae (3), e (4), ne (5), and l (12; signed `<`,
stated as J's `blt` states it: the unsigned `<` of the operands biased by 2^63) -/
def condX (c : Nat) (a b : UInt64) : Bool :=
  if c = 2 then decide (a.toNat < b.toNat) else if c = 3 then decide (b.toNat ≤ a.toNat)
  else if c = 4 then a == b else if c = 5 then a != b
  else decide ((a + 9223372036854775808).toNat < (b + 9223372036854775808).toNat)

/-- the D1 block's value: `divu` (q = 1; /0 = all ones) or `remu` (q = 0; %0 = a) -/
def divX (q : Nat) (a b : UInt64) : UInt64 := if q = 1 then (if b = 0 then 0 - 1 else a / b) else a % b

/-- the preconditions every field shares: configured, the bytes at the pc, executable, no wrap -/
def BlockAt (M : Machine) (X : M.State → Nat → Prop) (s : M.State) (B : List UInt8) : Prop :=
  M.configured s ∧ BytesAt (M.observe s) (M.observe s).programCounter.toNat B ∧ FetchX M X s B.length ∧
    (M.observe s).programCounter.toNat + B.length < 2 ^ 64

/-- `G n s o`: the machine goes from `s` to a state that shows `o`, by the block of `n` bytes at the program counter.
**The x86-64 block facts the translator needs** -/
structure X86SemG (M : Machine) (X W : M.State → Nat → Prop) (G : Nat → M.State → Proven.Top.MachineState → Prop) : Prop where
  map : M.mapping = x86Mapping
  ram : 2048 ≤ M.ramStart ∧ M.ramEnd ≤ 2 ^ 32
  /-- `mov r64(d), imm32` -/
  movI : ∀ (s : M.State) (d : Nat) (vl : UInt64), d < 16 → BlockAt M X s (bs (C.e112 [] 199 0 d.toUInt64 vl)) →
    G (bs (C.e112 [] 199 0 d.toUInt64 vl)).length s (setRegX (M.observe s) 7 d (sx vl))
  /-- `lea r64(d), [b + f]` -/
  lea : ∀ (s : M.State) (d b : Nat) (f : UInt64), d < 16 → b < 16 → BlockAt M X s (bs (C.e107 [] 141 d.toUInt64 b.toUInt64 f)) →
    G (bs (C.e107 [] 141 d.toUInt64 b.toUInt64 f)).length s (setRegX (M.observe s) 8 d ((M.observe s).register b + sx f))
  /-- `mov r64(d), qword [b + f]` (the 8 bytes at `a` hold `vl`) -/
  ld : ∀ (s : M.State) (d b : Nat) (f : UInt64) (a : Nat) (vl : UInt64), d < 16 → b < 16 →
    BlockAt M X s (bs (C.e107 [] 139 d.toUInt64 b.toUInt64 f)) → a = ((M.observe s).register b + sx f).toNat →
    a + 8 ≤ 2 ^ 64 → (∀ k < 8, W s (a + k)) →
    (∀ k < 8, (M.observe s).memory (UInt64.ofNat (a + k)) = some (cbyte vl k)) →
    G (bs (C.e107 [] 139 d.toUInt64 b.toUInt64 f)).length s (setRegX (M.observe s) 8 d vl)
  /-- `mov qword [b + f], r64(t)` -/
  sd : ∀ (s : M.State) (t b : Nat) (f : UInt64) (a : Nat), t < 16 → b < 16 →
    BlockAt M X s (bs (C.e107 [] 137 t.toUInt64 b.toUInt64 f)) → a = ((M.observe s).register b + sx f).toNat →
    a + 8 ≤ 2 ^ 64 → (∀ k < 8, W s (a + k)) →
    G (bs (C.e107 [] 137 t.toUInt64 b.toUInt64 f)).length s (storeX (M.observe s) 8 a 8 ((M.observe s).register t))
  /-- `mov qword [b + f], 0` -/
  sd0 : ∀ (s : M.State) (b : Nat) (f : UInt64) (a : Nat), b < 16 →
    BlockAt M X s (bs (C.e110 [] b.toUInt64 f)) → a = ((M.observe s).register b + sx f).toNat →
    a + 8 ≤ 2 ^ 64 → (∀ k < 8, W s (a + k)) →
    G (bs (C.e110 [] b.toUInt64 f)).length s (storeX (M.observe s) 12 a 8 0)
  /-- `movzx r64(d), byte [b + f]` -/
  lbu : ∀ (s : M.State) (d b : Nat) (f : UInt64) (a : Nat) (y : UInt8), d < 16 → b < 16 →
    BlockAt M X s (bs (C.e108 [] d.toUInt64 b.toUInt64 f)) → a = ((M.observe s).register b + sx f).toNat →
    W s a → (M.observe s).memory (UInt64.ofNat a) = some y →
    G (bs (C.e108 [] d.toUInt64 b.toUInt64 f)).length s (setRegX (M.observe s) 9 d y.toUInt64)
  /-- `mov byte [b + f], r8(t)` -/
  sb : ∀ (s : M.State) (t b : Nat) (f : UInt64) (a : Nat), t < 16 → b < 16 →
    BlockAt M X s (bs (C.e109 [] t.toUInt64 b.toUInt64 f)) → a = ((M.observe s).register b + sx f).toNat →
    W s a → G (bs (C.e109 [] t.toUInt64 b.toUInt64 f)).length s (storeX (M.observe s) 8 a 1 ((M.observe s).register t))
  /-- `mov r64(d), r64(b); shl / shr r64(d), k` (x = 4 / 5) -/
  shI : ∀ (s : M.State) (x b d k : Nat), b < 16 → d < 16 → (x = 4 ∨ x = 5) → k < 64 →
    BlockAt M X s (bs (C.e113 (C.e106 [] 137 b.toUInt64 d.toUInt64) x.toUInt64 d.toUInt64 k.toUInt64)) →
    G (bs (C.e113 (C.e106 [] 137 b.toUInt64 d.toUInt64) x.toUInt64 d.toUInt64 k.toUInt64)).length s (setRegX (M.observe s) 7 d
      (if x = 4 then (M.observe s).register b <<< k.toUInt64 else (M.observe s).register b >>> k.toUInt64))
  /-- `mov r64(d), r64(b)` -/
  movR : ∀ (s : M.State) (b d : Nat), b < 16 → d < 16 → BlockAt M X s (bs (C.e106 [] 137 b.toUInt64 d.toUInt64)) →
    G (bs (C.e106 [] 137 b.toUInt64 d.toUInt64)).length s (setRegX (M.observe s) 3 d ((M.observe s).register b))
  /-- `shl / shr r64(d), k` (x = 4 / 5) -/
  shI1 : ∀ (s : M.State) (x d k : Nat), d < 16 → (x = 4 ∨ x = 5) → k < 64 →
    BlockAt M X s (bs (C.e113 [] x.toUInt64 d.toUInt64 k.toUInt64)) →
    G (bs (C.e113 [] x.toUInt64 d.toUInt64 k.toUInt64)).length s (setRegX (M.observe s) 4 d
      (if x = 4 then (M.observe s).register d <<< k.toUInt64 else (M.observe s).register d >>> k.toUInt64))
  /-- `mov r64(d), r64(b); op r64(d), r64(c)` -/
  alu2 : ∀ (s : M.State) (p b c d : Nat), b < 16 → c < 16 → d < 16 → (p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49) →
    BlockAt M X s (bs (C.e106 (C.e106 [] 137 b.toUInt64 d.toUInt64) p.toUInt64 c.toUInt64 d.toUInt64)) →
    G (bs (C.e106 (C.e106 [] 137 b.toUInt64 d.toUInt64) p.toUInt64 c.toUInt64 d.toUInt64)).length s (setRegX (M.observe s) 6 d (opX p ((M.observe s).register b)
      (if c = d then (M.observe s).register b else (M.observe s).register c)))
  /-- `op r64(d), r64(b)` -/
  alu1 : ∀ (s : M.State) (p b d : Nat), b < 16 → d < 16 → (p = 1 ∨ p = 9 ∨ p = 33 ∨ p = 41 ∨ p = 49) →
    BlockAt M X s (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64)) →
    G (bs (C.e106 [] p.toUInt64 b.toUInt64 d.toUInt64)).length s (setRegX (M.observe s) 3 d (opX p ((M.observe s).register d) ((M.observe s).register b)))
  /-- `neg r64(d); add r64(d), r64(b)` (b ≠ d): d := b − d -/
  negAdd : ∀ (s : M.State) (b d : Nat), b < 16 → d < 16 → b ≠ d →
    BlockAt M X s (bs (C.e106 (C.e111 [] 247 3 d.toUInt64) 1 b.toUInt64 d.toUInt64)) →
    G (bs (C.e106 (C.e111 [] 247 3 d.toUInt64) 1 b.toUInt64 d.toUInt64)).length s (setRegX (M.observe s) 6 d ((M.observe s).register b - (M.observe s).register d))
  /-- `mov r64(d), r64(b); imul r64(d), r64(c)` -/
  mul2 : ∀ (s : M.State) (b c d : Nat), b < 16 → c < 16 → d < 16 →
    BlockAt M X s (bs (C.e130 (C.e106 [] 137 b.toUInt64 d.toUInt64) d.toUInt64 c.toUInt64)) →
    G (bs (C.e130 (C.e106 [] 137 b.toUInt64 d.toUInt64) d.toUInt64 c.toUInt64)).length s (setRegX (M.observe s) 7 d ((M.observe s).register b *
      (if c = d then (M.observe s).register b else (M.observe s).register c)))
  /-- `imul r64(d), r64(b)` -/
  mul1 : ∀ (s : M.State) (b d : Nat), b < 16 → d < 16 → BlockAt M X s (bs (C.e130 [] d.toUInt64 b.toUInt64)) →
    G (bs (C.e130 [] d.toUInt64 b.toUInt64)).length s (setRegX (M.observe s) 4 d ((M.observe s).register d * (M.observe s).register b))
  /-- `mov r64(d), r64(b); shl / shr r64(d), cl` (x = 4 / 5) -/
  shC : ∀ (s : M.State) (x b d : Nat), b < 16 → d < 16 → (x = 4 ∨ x = 5) →
    BlockAt M X s (bs (C.e111 (C.e106 [] 137 b.toUInt64 d.toUInt64) 211 x.toUInt64 d.toUInt64)) →
    G (bs (C.e111 (C.e106 [] 137 b.toUInt64 d.toUInt64) 211 x.toUInt64 d.toUInt64)).length s (setRegX (M.observe s) 6 d
      (if x = 4 then (M.observe s).register b <<< (if d = 1 then (M.observe s).register b else (M.observe s).register 1)
       else (M.observe s).register b >>> (if d = 1 then (M.observe s).register b else (M.observe s).register 1)))
  /-- `cmp r64(a), r64(b); jcc rel32` -/
  br : ∀ (s : M.State) (c a b : Nat) (f : UInt64), a < 16 → b < 16 → (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12) →
    BlockAt M X s (bs (C.e114 (C.e106 [] 57 b.toUInt64 a.toUInt64) c.toUInt64 f)) →
    G (bs (C.e114 (C.e106 [] 57 b.toUInt64 a.toUInt64) c.toUInt64 f)).length s (jumpTo (M.observe s) (if condX c ((M.observe s).register a) ((M.observe s).register b)
      then (M.observe s).programCounter + 9 + sx f else (M.observe s).programCounter + 9))
  /-- `cmp r64(a), 0; jcc rel32` -/
  br0 : ∀ (s : M.State) (c a : Nat) (f : UInt64), a < 16 → (c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 12) →
    BlockAt M X s (bs (C.e114 (C.e112 [] 129 7 a.toUInt64 0) c.toUInt64 f)) →
    G (bs (C.e114 (C.e112 [] 129 7 a.toUInt64 0) c.toUInt64 f)).length s (jumpTo (M.observe s) (if condX c ((M.observe s).register a) 0
      then (M.observe s).programCounter + 13 + sx f else (M.observe s).programCounter + 13))
  /-- `jmp rel32` -/
  jmp : ∀ (s : M.State) (f : UInt64), BlockAt M X s (bs (C.e103 (bpush [] 233) f)) →
    G (bs (C.e103 (bpush [] 233) f)).length s (jumpTo (M.observe s) ((M.observe s).programCounter + 5 + sx f))
  /-- `lea r64(d), [rip + 5]; jmp rel32`: the link (the address after the block) in d -/
  jal : ∀ (s : M.State) (d : Nat) (f : UInt64), d < 16 → BlockAt M X s (bs (C.e135 [] d.toUInt64 f)) →
    G (bs (C.e135 [] d.toUInt64 f)).length s (jumpSet (M.observe s) d ((M.observe s).programCounter + 12)
      ((M.observe s).programCounter + 12 + sx f))
  /-- `jmp r64(t)` -/
  jmpR : ∀ (s : M.State) (t : Nat), t < 16 → BlockAt M X s (bs (C.e116 [] t.toUInt64)) →
    G (bs (C.e116 [] t.toUInt64)).length s (jumpTo (M.observe s) ((M.observe s).register t))
  /-- the D1 block: d := g / b (q = 1) or g % b (q = 0) -/
  div : ∀ (s : M.State) (q d g b : Nat), d < 16 → g < 16 → b < 16 → (q = 0 ∨ q = 1) →
    BlockAt M X s (bs (C.e117 [] q.toUInt64 d.toUInt64 g.toUInt64 b.toUInt64)) →
    G (bs (C.e117 [] q.toUInt64 d.toUInt64 g.toUInt64 b.toUInt64)).length s (setRegX (M.observe s) 150 d (divX q ((M.observe s).register g) ((M.observe s).register b)))

theorem X86SemG.mono {M : Machine} {X W : M.State → Nat → Prop} {G G' : Nat → M.State → Proven.Top.MachineState → Prop} (hG : ∀ n s o, G n s o → G' n s o) (S : X86SemG M X W G) : X86SemG M X W G' where
  map := S.map
  ram := S.ram
  movI s d vl h1 h2 := hG _ _ _ (S.movI s d vl h1 h2)
  lea s d b f h1 h2 h3 := hG _ _ _ (S.lea s d b f h1 h2 h3)
  ld s d b f a vl h1 h2 h3 h4 h5 h6 h7 := hG _ _ _ (S.ld s d b f a vl h1 h2 h3 h4 h5 h6 h7)
  sd s t b f a h1 h2 h3 h4 h5 h6 := hG _ _ _ (S.sd s t b f a h1 h2 h3 h4 h5 h6)
  sd0 s b f a h1 h2 h3 h4 h5 := hG _ _ _ (S.sd0 s b f a h1 h2 h3 h4 h5)
  lbu s d b f a y h1 h2 h3 h4 h5 h6 := hG _ _ _ (S.lbu s d b f a y h1 h2 h3 h4 h5 h6)
  sb s t b f a h1 h2 h3 h4 h5 := hG _ _ _ (S.sb s t b f a h1 h2 h3 h4 h5)
  shI s x b d k h1 h2 h3 h4 h5 := hG _ _ _ (S.shI s x b d k h1 h2 h3 h4 h5)
  movR s b d h1 h2 h3 := hG _ _ _ (S.movR s b d h1 h2 h3)
  shI1 s x d k h1 h2 h3 h4 := hG _ _ _ (S.shI1 s x d k h1 h2 h3 h4)
  alu2 s p b c d h1 h2 h3 h4 h5 := hG _ _ _ (S.alu2 s p b c d h1 h2 h3 h4 h5)
  alu1 s p b d h1 h2 h3 h4 := hG _ _ _ (S.alu1 s p b d h1 h2 h3 h4)
  negAdd s b d h1 h2 h3 h4 := hG _ _ _ (S.negAdd s b d h1 h2 h3 h4)
  mul2 s b c d h1 h2 h3 h4 := hG _ _ _ (S.mul2 s b c d h1 h2 h3 h4)
  mul1 s b d h1 h2 h3 := hG _ _ _ (S.mul1 s b d h1 h2 h3)
  shC s x b d h1 h2 h3 h4 := hG _ _ _ (S.shC s x b d h1 h2 h3 h4)
  br s c a b f h1 h2 h3 h4 := hG _ _ _ (S.br s c a b f h1 h2 h3 h4)
  br0 s c a f h1 h2 h3 := hG _ _ _ (S.br0 s c a f h1 h2 h3)
  jmp s f h1 := hG _ _ _ (S.jmp s f h1)
  jal s d f h1 h2 := hG _ _ _ (S.jal s d f h1 h2)
  jmpR s t h1 h2 := hG _ _ _ (S.jmpR s t h1 h2)
  div s q d g b h1 h2 h3 h4 h5 := hG _ _ _ (S.div s q d g b h1 h2 h3 h4 h5)

/-- the block facts for the translator's proofs -/
abbrev X86Sem (M : Machine) (X W : M.State → Nat → Prop) : Prop := X86SemG M X W fun _ => GoesK M X W

end X86K
