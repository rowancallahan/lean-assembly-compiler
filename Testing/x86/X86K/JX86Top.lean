/- X86K/JX86Top: C with the J → x86-64 translator `e124` (X86K/JX86.lean) as its native back end: Gen's word
buffer (`e70`, Nano/Codegen/JArmTop.lean) → `e124` → bytes. -/
import Nano.Codegen.JArmTop
import X86K.JX86
namespace C

/-- **C, native x86-64 by translation**: AST → x86-64 code bytes, or EMPTY -/
def e126 (c : List UInt8) (x : Buf) : List UInt8 :=
  let g := e70 x g_999;
  if e72 16777216 g 0 == 0 then [] else
  let w := e124 g;
  e131 1073741824 c w 0 []

end C
