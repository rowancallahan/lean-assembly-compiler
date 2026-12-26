#!/usr/bin/env python3
"""proto_far.py OUTDIR [PAD_BYTES]: PROTOTYPE, no proofs (Testing/notes/CODE_LIMIT.md, route c).  Writes C's source with "wide" jumps:
Gen's jal word keeps its whole displacement (bits 32..63, in instructions), and each back end makes its own machine jump of it:
  RISC-V  g64 (new pass): `jal` when near, `auipc x16; jalr rd, lo(x16)` when far; a branch over a far jump skips 2 words
  ARM     JArm: a compare is fused with the jump behind it (`b.cond`, reach +-1 MiB) only when that jump is near
  x86-64  JX86: only the size limit changes (rel32)
Output: S.txt (C), X.txt (C + x86 back end), A.txt (C + ARM back end), JX.txt / JA.txt (the translators alone, input = wide
words, 8 bytes each), W.txt (C that writes Gen's wide words, 8 bytes each), P.txt = X.txt + padding defs."""
import re, sys, os
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../..")
P = {"Base": "Nano/Main/Chain", "Lex2": "Nano/Lexer/Lex2", "Lay": "Nano/Lexer/Lay", "Dsg": "Nano/Lexer/Dsg", "Par1": "Nano/Parser/Par1",
     "Num": "Nano/Parser/NumC", "Own": "Nano/Ownership/Own", "Gen": "Nano/Codegen/Gen", "JArm": "Nano/Codegen/JArm",
     "JArmTop": "Nano/Codegen/JArmTop", "JX86": "Testing/x86/X86K/JX86", "JX86Top": "Testing/x86/X86K/JX86Top"}
FAR = 240000       # a jump of at least this many J instructions is far on RISC-V (jal reaches 262143 words; checked again on the result)
AFAR = 131072      # ARM: compare and jump are fused below this distance (b.cond reaches 262143 words; checked again on the result)
MAXW = 1048575     # the largest program, in J instructions
def sub(t, *prs):
    for a, b in prs:
        assert t.count(a) == 1, (t.count(a), a); t = t.replace(a, b)
    return t
PASS = f"""
/-- wide jal at i (word w): target -/
def g61 (i w : UInt64) : UInt64 := (i + (w >>> 32)) &&& 4294967295
/-- 1 iff the word w at i is a far jump -/
def g62 (i w : UInt64) : UInt64 :=
  if (w &&& 127) == 111 then (if g61 i w - i + {FAR} < {2*FAR} then 0 else 1) else 0
/-- pass 1: z[i] = position of J instruction i -/
def g63 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, c, i, h, z => z
  | n + 1, c, i, h, z =>
    if i < bsize c then g63 n c (i + 1) (h + 1 + g62 i (bget c i)) (bpush z h) else bpush z h
/-- pass 2: the RISC-V words; EMPTY when a jump does not reach -/
def g64 : Nat → Buf → Buf → UInt64 → Buf → Buf
  | 0, c, z, i, o => bnew
  | n + 1, c, z, i, o =>
    if i < bsize c then
      let w := bget c i;
      let p := w &&& 127;
      if p == 111 then
        let d := (w >>> 7) &&& 31;
        let a := bget z (g61 i w) - bget z i;
        if g62 i w == 0 then
          (if a + 262144 < 524288 then g64 n c z (i + 1) (bpush o (g65 d (a <<< 2))) else bnew)
        else
          let b := a <<< 2;
          g64 n c z (i + 1) (bpush (bpush o (((((b + 2048) >>> 12) &&& 1048575) <<< 12) ||| 2071)) (g2 g_103 0 d 16 b))
      else if p == 99 then
        let k := (w >>> 9) &&& 7;
        let a := bget z (i + k) - bget z i;
        if a < 8 then g64 n c z (i + 1) (bpush o (w + ((a - k) <<< 9))) else bnew
      else g64 n c z (i + 1) (bpush o w)
    else o
/-- wide J words to RISC-V words -/
def g66 (c : Buf) : Buf :=
  let z := g63 16777216 c 0 0 bnew;
  g64 16777216 c z 0 bnew
"""
def gen(t):
    m = re.search(r"def g5 \(d v : UInt64\) : UInt64 :=\n.*\n", t); old = m.group(0)
    t = t.replace(old, "def g5 (d v : UInt64) : UInt64 := ((v >>> 2) <<< 32) ||| (d <<< 7) ||| g_111\n")
    t = sub(t, ("if v + 1048576 < 2097152 then g_1 else g_0", "if v + 67108864 < 134217728 then g_1 else g_0"),
            ("if 16777215 < bsize o then [] else if 262143 < bsize o then [] else\n    g40 16777216 c o 0 []",
             f"if 16777215 < bsize o then [] else if {MAXW} < bsize o then [] else\n    g40 16777216 c (g66 o) 0 []"),
            ("/-- the code words as little-endian bytes -/", old.replace("def g5", "def g65") + PASS + "\n/-- the code words as little-endian bytes -/"))
    return t
def jarm(t):
    t = sub(t, ("  if 4294967295 < v then 0 else\n", "  if p == 111 then 13 else if 4294967295 < v then 0 else\n"),
            ("  else if p == 111 then (if (e9 v &&& e_5) == 0 then 13 else 0)\n", ""),
            ("else if k == 13 then e13 (e9 v)", "else if k == 13 then (if (v >>> 32) < 2147483648 then v >>> 32 else (v >>> 32) - 4294967296)"),
            ("if e20 c n (i + 1) == 13 then e60 (e21 c (i + 1)) 0 else 0",
             f"if e20 c n (i + 1) == 13 then (if e23 c (i + 1) + {AFAR} < {2*AFAR} then e60 (e21 c (i + 1)) 0 else 0) else 0"),
            ("(if e29 c n i == 1 then 9 else 0)", "(if e29 c n i == 1 then 9 else 24)"),       # atom 24: bltu alone
            ("  else if t == 23 then e39 a * e39 b\n", "  else if t == 23 then e39 a * e39 b\n  else if t == 24 then e39 a * e39 b\n"),
            ("else if t == 23 then i + e23 c i else e_0", "else if t == 23 then i + e23 c i else if t == 24 then i + e23 c i else e_0"),
            ("  else if t == 23 then e66 (e43 c n i t) else e_14", "  else if 22 < t then e66 (e43 c n i t) else e_14"),
            ("  else if t == 23 then bpush (bpush o (e51 3942645760 16 a b)) (e53 1409286155 (g - (h + 1)))\n",
             "  else if t == 23 then bpush (bpush o (e51 3942645760 16 a b)) (e53 1409286155 (g - (h + 1)))\n"
             "  else if t == 24 then bpush (bpush o (e51 3942645760 16 a b)) (e53 1409286147 (g - (h + 1)))\n"),
            ("(if bsize o < 262144 then", f"(if bsize o < {4*MAXW+4} then"),
            ("  if g == e_14 then 1 else if g < n + 1 then e61 (bget z g) 0 else 0",
             "  if g == e_14 then 1 else if g < n + 1 then\n    (if t == 20 then e61 (bget z g) 0 else if bget z g - bget z i + 262140 < 524280 then e61 (bget z g) 0 else 0) else 0"),
            ("else if 262144 < n then bnew", f"else if {MAXW} < n then bnew"),
            ("def e45 (c : List UInt8) : List UInt8 :=\n  if (len c &&& e_5) == 0 then\n    let w := e64 (e68 (len' c) c 0 bnew);",
             "def e69 (c : List UInt8) (i : UInt64) : UInt64 := (rd c i) ||| ((rd c (i + 1)) <<< 8) ||| ((rd c (i + 2)) <<< 16) ||| ((rd c (i + 3)) <<< 24)\n"
             "def e74 : Nat → List UInt8 → UInt64 → Buf → Buf\n  | 0, c, i, w => w\n  | k + 1, c, i, w => if i + 7 < len c then e74 k c (i + 8) (bpush w ((e69 c i) ||| ((e69 c (i + 4)) <<< 32))) else w\n"
             "def e45 (c : List UInt8) : List UInt8 :=\n  if (len c &&& e_5) == 0 then\n    let w := e64 (e74 (len' c) c 0 bnew);"))
    return t
def top(t):
    return sub(t, ("if 262143 < bsize o then bnew", f"if {MAXW} < bsize o then bnew"),
               ("if 4294967295 < bget w i then 0 else e72 k w (i + 1)", "if (bget w i &&& 127) == 111 then e72 k w (i + 1) else if 4294967295 < bget w i then 0 else e72 k w (i + 1)"))
def jx86(t):
    return sub(t, ("else if 262144 < n then bnew", f"else if {MAXW} < n then bnew"),
               ("let w := e124 (e68 (len' c) c 0 bnew);", "let w := e124 (e74 (len' c) c 0 bnew);"))
F = {"Gen": gen, "JArm": jarm, "JArmTop": top, "JX86": jx86}
def stage(p):
    t = open(f"{R}/{P[p]}.lean").read(); t = F.get(p, lambda q: q)(t); t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return "\n".join(l.split("--")[0].rstrip() for l in t.split("\n") if not l.startswith(("import", "namespace", "end C", "set_option linter."))) + "\n"
def write(name, stages, body, extra="", at=99):
    t = re.sub(r"\n\n+", "\n\n", "".join(map(stage, stages[:at])) + extra + "".join(map(stage, stages[at:])) + f"\ndef m (x : List UInt8) : List UInt8 := {body}\n").lstrip("\n")
    assert not re.search(r"(?<!&)&&(?!&)|(?<!\|)\|\|(?!\|)|≤|≠", t); open(f"{O}/{name}", "w").write(t); return len(t.encode())
O = sys.argv[1]; os.makedirs(O, exist_ok=True); PAD = int(sys.argv[2]) if len(sys.argv) > 2 else 0
C = ["Base", "Lex2", "Lay", "Dsg", "Par1", "Own", "Gen", "Num"]; X = C + ["JArm", "JArmTop", "JX86", "JX86Top"]
AST = "(o41 (u10 (y16 (t10 (s10 x)))))"
W8 = """
def zw : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, c, w, i, o => o
  | k + 1, c, w, i, o => if i < 8 * bsize w then zw k c w (i + 1) (put o (bget w (i >>> 3) >>> ((i &&& 7) * 8))) else o
"""
pad = "\ndef zz0 (a : UInt64) : UInt64 := a\n"
k = 0
while len(pad) < PAD:
    k += 1; pad += f"\ndef zz{k} (a : UInt64) : UInt64 :=\n  let b := bpush bnew (a + {k});\n" + "".join(
        f"  let b{j} := bset b{j-1 if j else ''} {j} (bget b{j-1 if j else ''} (a + {j}) + a * {j + k} + zz{k-1} {j});\n" for j in range(24)) + "  bget b23 a\n"
write("S.txt", C, f"if l10 x == 1 then g41 x {AST} else []")
write("X.txt", X, f"if l10 x == 1 then e126 x {AST} else []")
write("A.txt", C + ["JArm", "JArmTop"], f"if l10 x == 1 then e71 x {AST} else []")
write("JX.txt", ["JArm", "JX86"], "e125 x"); write("JA.txt", ["JArm"], "e45 x")
write("W.txt", C + ["JArm", "JArmTop"], f"if l10 x == 1 then zw 1073741824 x (e70 {AST} g_999) 0 [] else []", W8)
write("P.txt", X, f"if l10 x == 1 then e126 x {AST} else []", pad, 5)   # the padding sits after the parser: far calls and far stubs both ways
