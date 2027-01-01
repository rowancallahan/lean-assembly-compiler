/- Test driver (not trusted, not a proof): decode each hex line of $X86_HEX with the PROPOSED Spec decoder `x86Decode`
(Testing/x86/Spec/X86/Kraken.lean) at pc = the line's byte offset in the concatenated image, and print the result in
a canonical Intel form that objdump_check.py also derives from `objdump -d -M intel`. -/
import Spec.X86.Kraken
open Proven.Top
open Kraken.X64 hiding MachineState

def r64 : Reg64 → String
  | .rax => "rax" | .rcx => "rcx" | .rdx => "rdx" | .rbx => "rbx" | .rsp => "rsp" | .rbp => "rbp" | .rsi => "rsi"
  | .rdi => "rdi" | .r8 => "r8" | .r9 => "r9" | .r10 => "r10" | .r11 => "r11" | .r12 => "r12" | .r13 => "r13"
  | .r14 => "r14" | .r15 => "r15"

def r8n : Reg64 → String
  | .rax => "al" | .rcx => "cl" | .rdx => "dl" | .rbx => "bl" | .rsp => "spl" | .rbp => "bpl" | .rsi => "sil"
  | .rdi => "dil" | r => r64 r ++ "b"

def regS {w} : Reg w → String
  | .low r .W64 => r64 r
  | .low r .W8 => r8n r
  | _ => "?reg"

def cc : CondCode → String
  | .o => "o" | .no => "no" | .c => "b" | .nc => "ae" | .z => "e" | .nz => "ne" | .be => "be" | .a => "a"
  | .s => "s" | .ns => "ns" | .p => "p" | .np => "np" | .l => "l" | .ge => "ge" | .le => "le" | .g => "g"

def cst : ConstExpr → String
  | .int64 i => toString i.toInt
  | _ => "?c"

def mem (a : AddrExpr) : String :=
  match a.base, a.idx with
  | some (.reg b), none => "[" ++ r64 b ++ "+" ++ cst a.disp ++ "]"
  | some .rip, none => "[rip+" ++ cst a.disp ++ "]"
  | _, _ => "?mem"

def rm {w} (sz : String) : RegOrMem w → String
  | .reg r => regS r
  | .mem a => sz ++ " " ++ mem a

def opd {w} (sz : String) : Operand w → String
  | .regOrMem x => rm sz x
  | .imm c => cst c

def xmmS : AvxReg .W128 → String
  | .xmm .mm0 => "xmm0" | .xmm .mm1 => "xmm1" | .xmm .mm2 => "xmm2" | .xmm .mm3 => "xmm3"
  | .xmm .mm4 => "xmm4" | .xmm .mm5 => "xmm5" | .xmm .mm6 => "xmm6" | .xmm .mm7 => "xmm7" | _ => "?xmm"

def show1 (pc : Int) (d : X86Dec) : String :=
  match d.instr with
  | .regular _ .W64 op =>
    match op with
    | .mov a b => "mov " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .movzx a b => "movzx " ++ rm "qword" a ++ "," ++ rm "byte" b
    | .lea r a => "lea " ++ regS r ++ "," ++ mem a
    | .add a b => "add " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .sub a b => "sub " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .and a b => "and " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .or a b => "or " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .xor a b => "xor " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .cmp a b => "cmp " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .neg a => "neg " ++ rm "qword" a
    | .imul (some a) _ b => "imul " ++ rm "qword" a ++ "," ++ opd "qword" b
    | .shl a (.imm8 e) => "shl " ++ rm "qword" a ++ "," ++ cst e
    | .shr a (.imm8 e) => "shr " ++ rm "qword" a ++ "," ++ cst e
    | .shl a .cl => "shl " ++ rm "qword" a ++ ",cl"
    | .shr a .cl => "shr " ++ rm "qword" a ++ ",cl"
    | .jcc k _ => "j" ++ cc k ++ " " ++ toString d.target.toInt
    | .jmp (.rel e) => "jmp " ++ toString (pc + d.length + (match e with | .int64 i => i.toInt | _ => 0))
    | .jmp (.reg r) => "jmp " ++ regS r
    | _ => "?op"
  | .regular _ .W8 (.mov a b) => "mov " ++ rm "byte" a ++ "," ++ opd "byte" b
  | .avx _ .W128 (.vmovIn .W64 k (.reg r)) => "vmovq " ++ xmmS k ++ "," ++ regS r
  | .avx _ .W128 (.vmovOut .W64 (.reg r) k) => "vmovq " ++ regS r ++ "," ++ xmmS k
  | _ => "?instr"

def hexByte (s : String) : UInt8 := (String.toNat? ("0x" ++ s)).getD 0 |>.toUInt8

/-- linear walk over a whole image: decode at pc, print "<pc> <length> <form>", go on after the instruction -/
partial def walk (bs : ByteArray) (pc : Nat) (acc : Array String) : Array String :=
  if pc ≥ bs.size then acc else
  match x86Decode (Int64.ofNat pc) ((List.range (min 16 (bs.size - pc))).map fun i => bs.get! (pc + i)) with
  | none => acc.push (toString pc ++ " UNDECODABLE")
  | some d => walk bs (pc + d.length) (acc.push (toString pc ++ " " ++ toString d.length ++ " " ++ show1 pc d))

def main : IO Unit := do
  if let some img ← IO.getEnv "X86_IMG" then
    let bs ← IO.FS.readBinFile img
    for l in walk bs 0 #[] do IO.println l
    return
  let path ← IO.getEnv "X86_HEX"
  let mut_ ← IO.getEnv "X86_MUT"   -- mutation mode: every line at pc 0, print "<length> <form>"
  let lines ← IO.FS.lines (path.getD "x86.hex")
  let mut pc : Nat := 0
  for l in lines do
    let bs := (l.splitOn " ").filter (· ≠ "") |>.map fun h =>
      (h.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0).toUInt8
    if mut_.isSome then
      match x86Decode 0 bs with
      | none => IO.println "UNDECODABLE"
      | some d => IO.println (toString d.length ++ " " ++ show1 0 d)
    else
      match x86Decode (Int64.ofNat pc) bs with
      | none => IO.println "UNDECODABLE"
      | some d => IO.println (if d.length = bs.length then show1 pc d else "BADLEN")
      pc := pc + bs.length

#eval main
