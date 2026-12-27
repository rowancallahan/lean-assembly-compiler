/- X86K/JX86: the J → x86-64 TRANSLATOR `e124` (nano source; B2 compiles it, and it is valid Lean).
Input: Gen's RISC-V words (the J program `encG`-encoded), read only through JArm's accessor layer `e20`..`e24`
(Nano/Codegen/JArm.lean); output: x86-64 code bytes, or EMPTY (reject).  The specification is `X86K.Img`
(X86K/XImg.lean): ONE BLOCK PER J INSTRUCTION, every J pc an anchor, block lengths independent of the position,
offsets = prefix sums of the lengths.
* registers: `e101` (= `xReg`): J 1 r15, 2 rsp, 5 rax, 6 rcx, 7 rbp, 8 rbx, 10 rdi, 11 rsi, 12 rdx, 13 r8, 14 r9,
  15 r10, 28 r11, 29 r12, 30 r13, 31 r14; anything else 16 (rejected);
* pass 1 `e122`: the offset table z (z[i] = byte offset of J pc i, i = 0..n), rejecting invalid instructions
  (`e120` = 0) and jump targets outside [0, n]; pass 2 `e123`: the bytes (`e121`).
* branches (kinds 9..12 and 15 = `blt`, signed): `cmp; jcc rel32` (`e128`: je, jne, jb, jae, jl);
* `addi` with immediate 0 is a `mov` (or `xor r, r` for x0), a shift in place has no `mov` before it;
* divu / remu: the D1 block `e117` (shift-subtract on fixed registers, operands and spills in xmm1..xmm7).
Lines are nano (B2 compiles them) and valid Lean. -/
import Nano.Codegen.JArm
namespace C

/-! ## registers -/
/-- the x86 register of J register r (16: not mapped) -/
def e101 (t : UInt64) : UInt64 :=
  if t == 1 then 15 else if t == 2 then 4 else if t == 5 then 0 else if t == 6 then 1 else if t == 7 then 5
  else if t == 8 then 3 else if t == 10 then 7 else if t == 11 then 6 else if t == 12 then 2 else if t == 13 then 8
  else if t == 14 then 9 else if t == 15 then 10 else if t == 28 then 11 else if t == 29 then 12
  else if t == 30 then 13 else if t == 31 then 14 else 16
/-- 1 iff t is g mapped J register (not x0) -/
def e102 (t : UInt64) : UInt64 := if e101 t == 16 then 0 else 1

/-! ## bytes (shallow terms: B2 limits the nesting depth) -/
/-- two bytes -/
def e133 (o : Buf) (u y : UInt64) : Buf := bpush (bpush o u) y
/-- three bytes -/
def e132 (o : Buf) (u y w : UInt64) : Buf := bpush (bpush (bpush o u) y) w
/-- 32-bit little-endian field -/
def e103 (o : Buf) (y : UInt64) : Buf :=
  let o1 := e133 o (y &&& e_6) ((y >>> 8) &&& e_6);
  e133 o1 ((y >>> 16) &&& e_6) ((y >>> 24) &&& e_6)
/-- REX.W with R = bit 3 of t, B = bit 3 of b -/
def e104 (t b : UInt64) : UInt64 := ((t >>> 3) <<< 2) + (b >>> 3) + 72
/-- ModRM -/
def e105 (s t b : UInt64) : UInt64 := (s <<< 6) + ((t &&& e_3) <<< 3) + (b &&& e_3)
/-- SIB without index, base b -/
def e134 (b : UInt64) : UInt64 := (b &&& e_3) + 32
/-- `op r/m64(b), r64(t)` register form -/
def e106 (o : Buf) (p t b : UInt64) : Buf := e132 o (e104 t b) p (e105 3 t b)
/-- `op r64(t), [b + f]` (ModRM mod 10, SIB without index) -/
def e107 (o : Buf) (p t b f : UInt64) : Buf :=
  let o1 := e132 o (e104 t b) p (e105 2 t 4);
  e103 (bpush o1 (e134 b)) f
/-- `movzx r64(t), byte [b + f]` -/
def e108 (o : Buf) (t b f : UInt64) : Buf :=
  let o1 := e132 o (e104 t b) 15 182;
  e103 (e133 o1 (e105 2 t 4) (e134 b)) f
/-- `mov byte [b + f], r8(t)` -/
def e109 (o : Buf) (t b f : UInt64) : Buf :=
  let o1 := e132 o (((t >>> 3) <<< 2) + (b >>> 3) + 64) 136 (e105 2 t 4);
  e103 (bpush o1 (e134 b)) f
/-- `mov qword [b + f], 0` -/
def e110 (o : Buf) (b f : UInt64) : Buf :=
  let o1 := e132 o (e104 0 b) 199 (e105 2 0 4);
  e103 (e103 (bpush o1 (e134 b)) f) 0
/-- group opcode p with extension x on register d (neg F7/3, shl cl D3/4, shr cl D3/5) -/
def e111 (o : Buf) (p x d : UInt64) : Buf := e132 o (e104 0 d) p (e105 3 x d)
/-- `op r64(d), imm32` (mov C7/0, cmp 81/7) -/
def e112 (o : Buf) (p x d y : UInt64) : Buf := e103 (e111 o p x d) y
/-- `shl` / `shr` r64(d), imm8 (x = 4 / 5) -/
def e113 (o : Buf) (x d k : UInt64) : Buf := bpush (e111 o 193 x d) k
/-- `jcc rel32` (condition c) -/
def e114 (o : Buf) (c y : UInt64) : Buf := e103 (e133 o 15 (c + 128)) y
/-- `vmovq xmm(k), r64(t)` (y = 110) / `vmovq r64(t), xmm(k)` (y = 126) -/
def e115 (o : Buf) (y k t : UInt64) : Buf :=
  let w := (t >>> 3) <<< 5;
  e132 (e133 o 196 (225 - w)) 249 y (e105 3 k t)
/-- `imul r64(d), r64(s)` -/
def e130 (o : Buf) (d s : UInt64) : Buf := e133 (e133 o (e104 d s) 15) 175 (e105 3 d s)
/-- `jmp r64(t)` -/
def e116 (o : Buf) (t : UInt64) : Buf := e132 o ((t >>> 3) + 64) 255 (e105 3 4 t)
/-- `lea r64(t), [rip + 5]; jmp rel32 y` (jal with a link register) -/
def e135 (o : Buf) (t y : UInt64) : Buf :=
  let o1 := e132 o (e104 t 0) 141 (e105 0 t 5);
  e103 (bpush (e103 o1 5) 233) y

/-! ## the D1 division block -/
/-- rd := g / b (q = 1) or g % b (q = 0) on the x86 registers d g b; unsigned, shift-subtract over rax (remainder),
rbx (divisor), rdx (quotient), rcx (bit index), rdi (scratch), operands and spills in xmm1..xmm7; /0: all ones,
%0: g.  150 bytes. -/
def e117 (o : Buf) (q d g b : UInt64) : Buf :=
  let o1 := e115 (e115 o 110 1 g) 110 2 b;
  let o2 := e115 (e115 (e115 o1 110 3 0) 110 4 3) 110 5 1;
  let o3 := e115 (e115 (e115 (e115 o2 110 6 2) 110 7 7) 126 1 0) 126 2 3;
  let o4 := e112 (e112 o3 199 0 2 0) 199 0 1 63;
  let o5 := e111 (e106 (e106 o4 1 2 2) 137 0 7) 211 5 7;
  let o6 := e106 (e114 (e106 o5 57 3 7) 2 17) 137 3 7;
  let o7 := e107 (e106 (e111 o6 211 4 7) 41 7 0) 141 2 2 1;
  let o8 := e114 (e112 (e107 o7 141 1 1 e_14) 129 7 1 e_14) 5 (e_0 - 56);
  let o9 := e115 (e115 (e115 o8 110 1 (q + q)) 126 3 0) 126 4 3;
  e115 (e115 (e115 (e115 o9 126 5 1) 126 6 2) 126 7 7) 126 1 d

/-! ## one block -/
/-- the x86 opcode of J ALU op p (add 01, sub 29, and 21, or 09, xor 31) -/
def e118 (p : UInt64) : UInt64 := if p == 1 then 1 else if p == 2 then 41 else if p == 4 then 33 else if p == 5 then 9 else 49
/-- 1 iff ALU op p is add / sub / and / or / xor -/
def e119 (p : UInt64) : UInt64 :=
  if p == 1 then 1 else if p == 2 then 1 else if p == 4 then 1 else if p == 5 then 1 else if p == 8 then 1 else 0
/-- 1 iff the jump target i + x lies in [0, n] -/
def e127 (n i x : UInt64) : UInt64 := if n < i + x then 0 else 1
/-- the length of the block of J instruction (kind k, fields g b x, ALU op p) at i of n, 0: rejected -/
def e140 (n i k g b x p : UInt64) : UInt64 :=
  if k == 1 then (if e102 g == 1 then (if b == 0 then (if x == 0 then 3 else 7) else if e102 b == 1 then (if x == 0 then 3 else 8) else 0) else 0)
  else if k == 2 then e102 g * e102 b * (if g == b then 4 else 7)
  else if k == 3 then e102 g * e102 b * (if g == b then 4 else 7)
  else if k == 4 then e102 g * e102 b * 8
  else if k == 7 then e102 g * e102 b * 9
  else if k == 5 then (if e102 b == 1 then (if g == 0 then 12 else e102 g * 8) else 0)
  else if k == 6 then e102 g * e102 b * 8
  else if k == 8 then
    (if e102 g * e102 b * e102 x == 1 then
      (if e119 p == 1 then (if g == x then (if g == b then 6 else if p == 2 then 6 else 3) else 6)
       else if p == 3 then (if g == x then (if g == b then 7 else 4) else 7)
       else if p == 6 then (if x == 6 then (if g == 6 then (if b == 6 then 6 else 0) else 6) else 0)
       else if p == 7 then (if x == 6 then (if g == 6 then (if b == 6 then 6 else 0) else 6) else 0)
       else if p == 9 then 150 else if p == 10 then 150 else 0)
     else 0)
  else if 8 < k then
    (if k == 13 then
      (if g == 0 then e127 n i x * 5 else e102 g * e127 n i x * 12)
     else if k == 14 then e102 b * 3
     else if k < 16 then
      (if e102 g == 1 then (if b == 0 then e127 n i x * 13 else e102 b * e127 n i x * 9) else 0)
     else 0)
  else 0
/-- the jcc condition of J branch kind k (beq je 4, bne jne 5, bltu jb 2, bgeu jae 3, blt jl 12) -/
def e128 (k : UInt64) : UInt64 :=
  if k == 9 then 4 else if k == 10 then 5 else if k == 11 then 2 else if k == 12 then 3 else 12
/-- the offset of J pc t (z: the offset table) -/
def e129 (z : Buf) (t : UInt64) : UInt64 := bget z t
/-- the bytes of the block of J instruction (kind k, fields g b x, ALU op p) at i (z: the offset table) -/
def e141 (z o : Buf) (i k g b x p : UInt64) : Buf :=
  let t1 := e101 g;
  let t2 := e101 b;
  let t3 := e101 x;
  let h := e129 z i;
  if k == 1 then
    (if x == 0 then (if b == 0 then e106 o 49 t1 t1 else e106 o 137 t2 t1)
     else if b == 0 then e112 o 199 0 t1 x else e107 o 141 t1 t2 x)
  else if k == 2 then e113 (if g == b then o else e106 o 137 t2 t1) 4 t1 x
  else if k == 3 then e113 (if g == b then o else e106 o 137 t2 t1) 5 t1 x
  else if k == 4 then e107 o 139 t1 t2 x
  else if k == 7 then e108 o t1 t2 x
  else if k == 5 then (if g == 0 then e110 o t2 x else e107 o 137 t1 t2 x)
  else if k == 6 then e109 o t1 t2 x
  else if k == 8 then
    (if e119 p == 1 then
      (if g == x then
        (if g == b then e106 (e106 o 137 t2 t1) (e118 p) t3 t1
         else if p == 2 then e106 (e111 o 247 3 t1) 1 t2 t1 else e106 o (e118 p) t2 t1)
       else e106 (e106 o 137 t2 t1) (e118 p) t3 t1)
     else if p == 3 then
      (if g == x then (if g == b then e130 (e106 o 137 t2 t1) t1 t3 else e130 o t1 t2)
       else e130 (e106 o 137 t2 t1) t1 t3)
     else if p == 6 then e111 (e106 o 137 t2 t1) 211 4 t1
     else if p == 7 then e111 (e106 o 137 t2 t1) 211 5 t1
     else e117 o (if p == 9 then 1 else 0) t1 t2 t3)
  else if k == 13 then
    (if g == 0 then e103 (bpush o 233) (e129 z (i + x) - (h + 5))
     else e135 o t1 (e129 z (i + x) - (h + 12)))
  else if k == 14 then e116 o t2
  else if b == 0 then e114 (e112 o 129 7 t1 0) (e128 k) (e129 z (i + x) - (h + 13))
  else e114 (e106 o 57 t2 t1) (e128 k) (e129 z (i + x) - (h + 9))

/-- **the length of the block of the J instruction at i (0: rejected)**, through the accessor layer -/
def e120 (c : Buf) (n i : UInt64) : UInt64 := e140 n i (e20 c n i) (e21 c i) (e22 c i) (e23 c i) (e24 c i)
/-- **the bytes of the block of the J instruction at i**, through the accessor layer -/
def e121 (c : Buf) (n : UInt64) (z o : Buf) (i : UInt64) : Buf := e141 z o i (e20 c n i) (e21 c i) (e22 c i) (e23 c i) (e24 c i)

/-! ## the two passes -/
/-- **pass 1**: the offset table from J pc i (z holds the offsets of 0..i), EMPTY on reject; it emits the blocks into
o (with the partial table: jump offsets are wrong here, lengths are not), so z[i] = the size of o after i blocks. -/
def e122 : Nat → Buf → UInt64 → UInt64 → Buf → Buf → Buf
  | 0, c, n, i, z, o => bnew
  | k + 1, c, n, i, z, o =>
    if i < n then
      if e120 c n i == 0 then bnew else
      let o1 := e121 c n z o i;
      e122 k c n (i + 1) (bpush z (bsize o1)) o1
    else if bget z n < 1073741824 then z else bnew
/-- **pass 2**: the bytes of the blocks from J pc i -/
def e123 : Nat → Buf → UInt64 → Buf → UInt64 → Buf → Buf
  | 0, c, n, z, i, o => o
  | k + 1, c, n, z, i, o => if i < n then e123 k c n z (i + 1) (e121 c n z o i) else o
/-- **the translator**: Gen's RISC-V words → x86-64 code bytes (one per buffer entry), or EMPTY -/
def e124 (c : Buf) : Buf :=
  let n := bsize c;
  if n == 0 then bnew else if 262144 < n then bnew else
  let z := e122 16777216 c n 0 (bpush bnew 0) bnew;
  if bsize z == 0 then bnew else e123 16777216 c n z 0 bnew
/-- the buffer's bytes as output -/
def e131 : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, c, w, i, o => o
  | k + 1, c, w, i, o => if i < bsize w then e131 k c w (i + 1) (put o (bget w i)) else o
/-- the translator on code bytes (stand-alone program: input = Gen's output) -/
def e125 (c : List UInt8) : List UInt8 :=
  if (len c &&& e_5) == 0 then
    let w := e124 (e68 (len' c) c 0 bnew);
    e131 1073741824 c w 0 []
  else []
end C
