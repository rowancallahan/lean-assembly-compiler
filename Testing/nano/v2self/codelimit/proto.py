#!/usr/bin/env python3
"""proto.py OUTDIR PAD_BYTES MODE: PROTOTYPES, no proofs (Testing/notes/CODE_LIMIT.md).  MODE is none or far (d1 is in Gen now).
far: a jump that does not fit Gen's `jal` word (+-1 MiB) becomes a wide word: distance in instructions in bits 32..63.
  RISC-V  g66 runs only above 262143 words: `jal` when near, `auipc x16; jalr rd, lo(x16)` when far; a branch over a far jump skips 2 words
  ARM     JArm reads both forms; a compare is fused with the jump behind it (`b.cond`, reach +-1 MiB) only when that jump is near
  x86-64  JX86 reads both forms (JArm's accessors); the size limit changes (rel32)
Output: S.txt (C), X.txt (C + x86 back end), A.txt (C + ARM back end), JX.txt / JA.txt (the translators alone, input = wide
words, 8 bytes each), W0.txt / W32.txt (C that writes the low / high halves of Gen's words), P.txt = X.txt + padding defs."""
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
/-- 1 iff the word w is a wide jump (g5w) -/
def g61 (w : UInt64) : UInt64 := if 4294967295 < w then 1 else 0
/-- target of the jal w at i (both forms), in J instructions -/
def g62 (i w : UInt64) : UInt64 :=
  if 4294967295 < w then (i + (w >>> 32)) &&& 4294967295 else
  let y := (((w >>> 12) &&& g_255) <<< 10) ||| (((w >>> 20) &&& g_1) <<< 9) ||| ((w >>> 22) &&& 511);
  if (w >>> 31) == 0 then i + y else i + y - 262144
/-- a jump of J instruction i to t gets the long form -/
def g67 (i t : UInt64) : UInt64 := if t - i + {FAR} < {2*FAR} then 0 else 1
/-- pass 1: z[i] = position of J instruction i -/
def g63 : Nat → Buf → UInt64 → UInt64 → Buf → Buf
  | 0, c, i, h, z => z
  | n + 1, c, i, h, z =>
    if i < bsize c then
      let w := bget c i;
      g63 n c (i + 1) (h + 1 + (if (w &&& g_127) == g_111 then g67 i (g62 i w) else 0)) (bpush z h) else bpush z h
/-- pass 2: the RISC-V words; EMPTY when a jump does not reach -/
def g64 : Nat → Buf → Buf → UInt64 → Buf → Buf
  | 0, c, z, i, o => bnew
  | n + 1, c, z, i, o =>
    if i < bsize c then
      let w := bget c i;
      let p := w &&& g_127;
      if p == g_111 then
        let d := (w >>> 7) &&& g_31;
        let t := g62 i w;
        if bsize c < t + 1 then bnew else
        let a := bget z t - bget z i;
        if g67 i t == 0 then
          (if a + 262144 < 524288 then g64 n c z (i + 1) (bpush o (g5 d (a <<< 2))) else bnew)
        else
          let b := a <<< 2;
          g64 n c z (i + 1) (bpush (bpush o (((((b + 2048) >>> 12) &&& 1048575) <<< 12) ||| 2071)) (g2 g_103 0 d 16 b))
      else if p == g_99 then
        let k := (w >>> 9) &&& 7;
        let a := bget z (i + k) - bget z i;
        if a < 8 then g64 n c z (i + 1) (bpush o (w + ((a - k) <<< 9))) else bnew
      else g64 n c z (i + 1) (bpush o w)
    else o
/-- Gen's words to RISC-V words, for programs whose jumps may be wide -/
def g66 (c : Buf) : Buf :=
  let z := g63 16777216 c 0 0 bnew;
  g64 16777216 c z 0 bnew
"""
def gen(t):
    return sub(t,
        ("def g13 (d a b : UInt64) : UInt64 := g5 d ((b - a) <<< 2)\n",
         "def g13 (d a b : UInt64) : UInt64 :=\n  let v := (b - a) <<< 2;\n"
         "  if v + 1048576 < 2097152 then g5 d v else ((b - a) <<< 32) ||| (d <<< 7) ||| g_111\n"),
        ("def g14 (a b : UInt64) : UInt64 :=\n  let v := (b - a) <<< 2;\n  if v + 1048576 < 2097152 then g_1 else g_0\n",
         f"def g14 (a b : UInt64) : UInt64 := if a < {MAXW+1} then (if b < {MAXW+1} then g_1 else g_0) else g_0\n"),
        ("if 16777215 < bsize o then [] else if 262143 < bsize o then [] else\n    g40 16777216 c o 0 []",
         f"if 16777215 < bsize o then [] else if {MAXW} < bsize o then [] else\n    if 262143 < bsize o then g40 16777216 c (g66 o) 0 [] else g40 16777216 c o 0 []"),
        ("/-- the code words as little-endian bytes -/", PASS + "\n/-- the code words as little-endian bytes -/"))
def jarm(t):
    t = sub(t, ("  if 4294967295 < v then 0 else\n", "  if 4294967295 < v then (if p == 111 then 13 else 0) else\n"),
            ("else if k == 13 then e13 (e9 v)", "else if k == 13 then (if 4294967295 < v then (if (v >>> 32) < 2147483648 then v >>> 32 else (v >>> 32) - 4294967296) else e13 (e9 v))"),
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
MODE = sys.argv[3].split(",")
assert set(MODE) <= {"none", "far"}
F = {"Gen": gen, "JArm": jarm, "JArmTop": top, "JX86": jx86} if "far" in MODE else {}
def stage(p):
    t = open(f"{R}/{P[p]}.lean").read(); t = F.get(p, lambda q: q)(t); t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return "\n".join(l.split("--")[0].rstrip() for l in t.split("\n") if not l.startswith(("import", "namespace", "end C", "set_option linter."))) + "\n"
def write(name, stages, body, extra="", at=99):
    t = re.sub(r"\n\n+", "\n\n", "".join(map(stage, stages[:at])) + extra + "".join(map(stage, stages[at:])) + f"\ndef m (x : List UInt8) : List UInt8 := {body}\n").lstrip("\n")
    assert not re.search(r"(?<!&)&&(?!&)|(?<!\|)\|\|(?!\|)|≤|≠", t); open(f"{O}/{name}", "w").write(t); return len(t.encode())
O = sys.argv[1]; os.makedirs(O, exist_ok=True); PAD = int(sys.argv[2])
C = ["Base", "Lex2", "Lay", "Dsg", "Par1", "Own", "Gen", "Num"]; X = C + ["JArm", "JArmTop", "JX86", "JX86Top"]
AST = "(o41 (u10 (y16 (t10 (s10 x)))))"
W8 = """
def zw : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, c, w, i, o => o
  | k + 1, c, w, i, o => if i < 4 * bsize w then zw k c w (i + 1) (put o (bget w (i >>> 2) >>> ((i &&& 3) * 8 + ZH))) else o
"""
pad = "\ndef zz0 (a : UInt64) : UInt64 := a\n"
k = 0
while len(pad) < PAD:
    k += 1; pad += f"\ndef zz{k} (a : UInt64) : UInt64 :=\n  let b := bpush bnew (a + {k});\n" + "".join(
        f"  let b{j} := bset b{j-1 if j else ''} {j} (bget b{j-1 if j else ''} (a + {j}) + a * {j + k} + zz{k-1} {j});\n" for j in range(24)) + "  bget b23 a\n"
write("S.txt", C, f"if l10 x == 1 then g41 x {AST} else []")
write("X.txt", X, f"if l10 x == 1 then e126 x {AST} else []")
write("A.txt", C + ["JArm", "JArmTop"], f"if l10 x == 1 then e71 x {AST} else []")
if "far" in MODE:
  write("JX.txt", ["JArm", "JX86"], "e125 x"); write("JA.txt", ["JArm"], "e45 x")
for h in (0, 32): write(f"W{h}.txt", C + ["JArm", "JArmTop"], f"if l10 x == 1 then zw 1073741824 x (e70 {AST} g_999) 0 [] else []", W8.replace("ZH", str(h)))
write("P.txt", X, f"if l10 x == 1 then e126 x {AST} else []", pad, 5)   # the padding sits after the parser: far calls and far stubs both ways
