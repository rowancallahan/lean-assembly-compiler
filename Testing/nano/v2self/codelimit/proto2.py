#!/usr/bin/env python3
"""proto2.py OUTDIR FLAGS: PROTOTYPES of smaller code (Testing/notes/CODE_SIZE_2.md), no proofs.  FLAGS: comma list, or `none`.
 HP   the checked push of t0 is a shared helper behind the start stubs, called by `jal ra` (the body does not need ra: it is in the frame)
 HR   the prims bnew bget bset bpush rd and the release code are shared helpers too
 IN   with HR: bget and bset stay inline (tight loops)
 IB   with IN: bpush / put inline too;  IR   with IN: rd (input byte) inline too
 K    constants in 11-bit pieces, as many as needed (1, 3, 5, 7, 9, 11 words; was 1 or 17)
 PRO  prologue: one room check for ra, s0 and the locals (6 words, was 12)
 L    `let x := constant or one-word local`: no push and pop
 T    one-word results in t0; pushed only when something must be kept (contains L)
 CO   one room check for a run of constant / local operands (of a call, a prim or a tuple; also a local of several words)
 N    name table j9: one test of 6 constants per call (j6), not 6 nested calls of j5
 X    x86: no `mov r, r` before a shift in place, `mov` / `xor` for register copies and zero
Output: S.txt (C), X.txt (C + x86 back end in one program), A.txt (C + ARM back end), JX.txt / JA.txt (the translators alone)."""
import re, sys, os
R = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../..")
P = {"Base": "Nano/Main/Chain", "Lex2": "Nano/Lexer/Lex2", "Lay": "Nano/Lexer/Lay", "NameTab": "Nano/Lexer/NameTab", "NameC": "Nano/Lexer/NameC",
     "Dsg": "Nano/Lexer/Dsg", "Par1": "Nano/Parser/Par1", "Num": "Nano/Parser/NumC", "Own": "Nano/Ownership/Own", "Erase": "Nano/Ownership/Erase", "Drop": "Nano/Ownership/Drop", "Gen": "Nano/Codegen/Gen",
     "JArm": "Nano/Codegen/JArm", "JArmTop": "Nano/Codegen/JArmTop", "JX86": "Testing/x86/X86K/JX86", "JX86Top": "Testing/x86/X86K/JX86Top"}
O = sys.argv[1]; F = set(sys.argv[2].split(",")) - {"none"}
assert F <= {"HP", "HR", "K", "PRO", "L", "T", "X", "CO", "N", "IN", "IB", "IR"}, F
assert "T" not in F or "HR" in F, "T is written for the prim helpers"
assert not {"T", "L"} <= F
assert "IN" in F or not {"IB", "IR"} & F
assert "IN" not in F or ("HR" in F and "T" not in F)
def sub(t, *prs):
    for a, b in prs:
        assert t.count(a) == 1, (t.count(a), a); t = t.replace(a, b)
    return t
def redef(t, name, new):          # replace one def (up to the next blank line, doc comment or def)
    m = list(re.finditer(rf"(?ms)^def {name} .*?(?=^(?:def |/-|end |$))", t)); assert len(m) == 1, (name, len(m))
    return t[:m[0].start()] + new.strip("\n") + "\n" + t[m[0].end():]
def seq(o, ws):                   # nested bpush, at most 6 deep per let
    out = []; n = 0
    while ws:
        h, ws = ws[:6], ws[6:]; e = o
        for w in h: e = f"bpush ({e}) ({w})"
        n += 1; out.append(f"  let q{n} := {e};"); o = f"q{n}"
    return "\n".join(out), o
RET = "g2 g_103 0 0 1 0"
PUSH5 = ["g10 31 31 g_908", "g4 7 31 30 8", "g13 0 (h + 2) 1", "g12 5 31 0"]
if "T" in F:   # idx / value (the last operand) in t0; results in t0, bset and bpush leave the buffer on the stack
    BGET = ["g10 6 5 0", "g11 5 31 0", "g10 31 31 8", "g11 7 5 0", "g10 14 0 0", "g4 7 6 7 16", "g2 g_19 1 6 6 3", "g1 0 0 5 5 6", "g11 14 5 16", "g10 5 14 0"]
    BSET = ["g11 6 31 0", "g10 31 31 8", "g11 7 31 0", "g11 14 7 0", "g4 7 6 14 16", "g2 g_19 1 6 6 3", "g1 0 0 7 7 6", "g12 5 7 16"]
    BPUSH = ["g11 14 31 0", "g11 7 14 0", "g11 15 14 8", "g4 6 7 15 8", "g13 0 (h + 4) 6", "g2 g_19 1 15 7 3", "g1 0 0 15 15 14", "g12 5 15 16", "g10 7 7 1", "g12 7 14 0"]
    RDI = ["g10 6 5 0", "g10 5 0 0", "g4 7 6 29 12", "g1 0 0 5 28 6", "g2 g_3 4 5 5 0"]
    REST = ["g11 30 31 0", "g10 31 31 8"]
else:
    BGET = ["g11 6 31 0", "g11 5 31 8", "g10 31 31 8", "g11 7 5 0", "g10 14 0 0", "g4 7 6 7 16", "g2 g_19 1 6 6 3", "g1 0 0 5 5 6", "g11 14 5 16", "g12 14 31 0"]
    BSET = ["g11 14 31 0", "g11 6 31 8", "g11 5 31 16", "g10 31 31 16", "g11 7 5 0", "g4 7 6 7 16", "g2 g_19 1 6 6 3", "g1 0 0 6 5 6", "g12 14 6 16"]
    BPUSH = ["g11 6 31 0", "g11 5 31 8", "g10 31 31 8", "g11 7 5 0", "g11 14 5 8", "g4 6 7 14 8", "g13 0 (h + 6) 6", "g2 g_19 1 15 7 3", "g1 0 0 15 15 5",
             "g12 6 15 16", "g10 7 7 1", "g12 7 5 0"]
    RDI = ["g11 6 31 0", "g10 5 0 0", "g4 7 6 29 12", "g1 0 0 5 28 6", "g2 g_3 4 5 5 0", "g12 5 31 0"]
    REST = ["g11 5 31 0", "g11 6 31 8", "g10 31 31 8", "g10 30 6 0", "g12 5 31 0"]
INL = {n for f, m in (("IN", "bget bset"), ("IB", "bpush"), ("IR", "rd")) if f in F for n in m.split()}
addr = 11; ADDR = {}; HELP = []
for f, n, ws in (("HP", "push", PUSH5), ("HR", "bget", BGET), ("HR", "bset", BSET), ("HR", "bpush", BPUSH), ("HR", "rd", RDI), ("HR", "rest", REST)):
    if n in INL: continue
    if f in F: ADDR[n] = addr; HELP.append(ws + [RET]); addr += len(ws) + 1
if "HR" in F: ADDR["bnew"] = addr
BNEW = """def g77 (o : Buf) (u : UInt64) : Buf :=
  let o1 := g23 (bpush o (g10 5 30 0)) 6 ((u + 2) <<< 3);
  let h1 := bsize o1;
  let o2 := bpush (bpush (bpush o1 (g1 0 0 6 6 30)) (g4 7 31 6 8)) (g13 0 (h1 + 2) 1);
  let o3 := bpush (bpush (bpush (g23 o2 7 u) (g12 0 5 0)) (g12 7 5 8)) (g10 30 6 0);
  """ + ("o3" if "T" in F else "g75 o3") + "\n"
def helpers():
    out = ""
    for i, ws in enumerate(HELP):
        b, r = seq("o", ws); out += f"def g8{i} (o : Buf) : Buf :=\n  let h := bsize o;\n{b}\n  {r}\n"
    e = "o"
    for i in range(len(HELP)): e = f"g8{i} ({e})"
    if "HR" in F: e = f"bpush (g77 ({e}) u) ({RET})"
    return out + f"def g76 (o : Buf) (u : UInt64) : Buf := {e}\n"
def call(n): return f"let h := bsize o; bpush o (g13 1 h {ADDR[n]})"
def gen(t):
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    push = lambda n, d: f"def {n} (o : Buf) : Buf :=\n  let h := bsize o;\n  bpush (bpush (bpush (bpush o (g10 31 31 g_908)) (g4 7 31 30 8)) (g13 0 (h + 2) 1)) (g12 {d} 31 0)\n"
    if "K" in F:
        k = lambda i: f"((v >>> {11*i}) &&& 2047)"
        s = "  if v < 2048 then bpush o (g10 d 0 v) else\n"
        for n in range(2, 7):
            ws = [f"g10 d 0 (v >>> {11*(n-1)})"] + sum([["g2 g_19 1 d d 11", f"g10 d d {k(i)}"] for i in range(n - 2, -1, -1)], [])
            b, r = seq("o", ws); b = "  ".join(b.split("\n  "))
            s += (f"  if v < {1 << 11*n} then (\n{b}\n  {r}) else\n" if n < 6 else f"{b}\n  {r}\n")
        t = redef(t, "g23", "def g23 (o : Buf) (d v : UInt64) : Buf :=\n" + s)
    if "HP" in F or "HR" in F:
        t = redef(t, "g21", push("g75", 5) + ("def g21 (o : Buf) : Buf := " + call("push") + "\n" if "HP" in F else push("g21", 5)))
        t = sub(t, ("def g34 (o : Buf) : Buf :=", BNEW + helpers() + "def g34 (o : Buf) : Buf :="))
        t = sub(t, ("(g34 bnew)", "(g76 (g34 bnew) u)"))
    if "HP" in F and "HR" not in F:
        t = sub(t, ("if p == 1 then g22 o 29 else if p == 3 then g22 o 29", "if p == 1 then g21 (bpush o (g10 5 29 0)) else if p == 3 then g21 (bpush o (g10 5 29 0))"),
                )
    if "HP" in F: t = sub(t, ("(if e == 1 then g22 o 30 else o)", "(if e == 1 then g21 (bpush o (g10 5 30 0)) else o)"))
    if "HR" in F:
        rest = (f"  if p == 1 then bpush o (g10 5 29 0) else if p == 3 then bpush o (g10 5 29 0) else if p == 6 then bpush o (g11 5 5 0)\n" if "T" in F else
                f"  if p == 1 then g21 (bpush o (g10 5 29 0)) else if p == 3 then g21 (bpush o (g10 5 29 0))\n"
                "  else if p == 6 then bpush (bpush (bpush o (g11 5 31 0)) (g11 5 5 0)) (g12 5 31 0)\n")
        inl = ""
        for f, n, cond, ws in (("g97", "bget", "p == 7", BGET), ("g98", "bset", "p == 8", BSET), ("g99", "rd", "p == 2", RDI), ("g96", "bpush", "", BPUSH)):
            if n not in INL: continue
            b, r = seq("o", ws); inl += f"def {f} (o : Buf) : Buf :=\n  let h := bsize o;\n{b}\n  {r}\n"; ADDR[n] = 0
            if cond: rest += f"  else if {cond} then {f} o\n"
        if "bpush" in INL: rest += "  else if p == 4 then g96 o else if p == 9 then g96 o\n"
        t = redef(t, "g32", inl + "def g32 (o : Buf) (p u : UInt64) : Buf :=\n  let h := bsize o;\n" + rest +
            f"  else bpush o (g13 1 h (if p == 2 then {ADDR['rd']} else if p == 5 then {ADDR['bnew']} else if p == 7 then {ADDR['bget']} else if p == 8 then {ADDR['bset']} else {ADDR['bpush']}))\n")
        t = redef(t, "g60", f"def g66 (o : Buf) : Buf := {call('rest')}\ndef g60 (o : Buf) (y : UInt64) : Buf := if y == 1 then g66 o else o\n")
    if "PRO" in F:
        a, b = t.index("  let o1 := g22 (g22 o 1) 8;"), t.index("  (r1, (o2, (g18 (g18 k 0 12 0 0) 1 1 0 0, bpush t h)))")
        t = t[:a] + """  let j := (s - p) <<< 3;
  let o1 := bpush (bpush (bpush o (g10 31 31 (g_0 - (j + 16)))) (g4 7 31 30 8)) (g13 0 (h + 2) 1);
  let o2 := bpush (bpush (bpush o1 (g12 1 31 (j + 8))) (g12 8 31 j)) (g10 8 31 j);
""" + t[b:]
    LETW = "(g15 (g15 r 0 (i + 3)) 6 (n + 3),\n      (o, g18 (g18 (g18 k n 1 %d 0) (n + 1) 6 (bget x (i + 1)) (bget x (i + 2))) (n + 2) 1 0 0))"
    if "L" in F:
        t = sub(t, ("def g57 (x : Buf) (i : UInt64) : UInt64 :=", """def g78 (x r : Buf) (i : UInt64) : UInt64 := 
  let c := bget x (i + 3);
  if bget x (i + 2) == 1 then (if c == 1 then 2 else if c == 2 then (if bget x (i + 5) == 1 then (if g43 r (bget x (i + 4)) 1 == 1 then 0 else 3) else 0) else 0) else 0
def g79 (x r o : Buf) (i : UInt64) : Buf :=
  let u := bget x (i + 4);
  bpush (if bget x (i + 3) == 1 then g23 o 5 u else bpush o (g11 5 8 (g24 (bget r 1) u))) (g12 5 8 (g24 (bget r 1) (bget x (i + 1))))
def g57 (x : Buf) (i : UInt64) : UInt64 :="""))
        for m in (1, 0):
            t = sub(t, (LETW % m, f"let j := g78 x r i;\n    if j == 0 then {LETW % m} else\n    let v := g79 x r o i;\n    (g15 (g15 r 0 (i + 3 + j)) 6 (n + 1), (v, g18 k n 1 {m} 0))"))
    if "T" in F: t = tmode(t)
    if "CO" in F: t = co(t)
    return t
def tmode(t):
    # item 13 y = 0: left operand in t0; a leaf goes to t1, else push t0, the right operand to t0 (mode 2), then y = 1: t1 := t0, pop t0
    t = redef(t, "g72", """def g72 (x r o : Buf) : Buf :=
  let i := bget r 0;
  let u := bget x (i + 1);
  if bget x i == 1 then g23 o 6 u else bpush o (g11 6 8 (g24 (bget r 1) u))""")
    t = redef(t, "g30", "def g30 (o : Buf) : Buf := bpush (bpush (bpush o (g10 6 5 0)) (g11 5 31 0)) (g10 31 31 8)")
    t = sub(t, ("  bpush o2 (g12 5 31 0)\n", "  o2\n"))   # g31: result stays in t0
    t = redef(t, "g27", """def g27 : Nat → Buf → UInt64 → UInt64 → Buf
  | 0, k, n, c => k
  | z + 1, k, n, c => if c == 0 then k else g27 z (g18 k n 1 0 0) (n + 1) (c - 1)
def g69 (k : Buf) (n c : UInt64) : Buf := if c == 0 then k else g27 256 (g18 k n 1 2 0) (n + 1) (c - 1)
def g68 (o : Buf) : Buf := bpush (bpush o (g11 5 31 0)) (g10 31 31 8)""")
    a, b = t.index("  let o1 := g25 256 (bget r 1) (bget x (i + 5)) 1 o;"), t.index("  (g15 (g15 r 0 (i + 16)) 6 (n + 5),")
    t = t[:a] + "  let o2 := bpush (bpush o (g11 5 8 (g24 (bget r 1) (bget x (i + 5))))) (g11 6 8 (g24 (bget r 1) (bget x (i + 12))));\n" + t[b:]
    HD = "(g18 (g18 (g18 (g18 (g18 (g18 (g18 k n 5 0 0) (n + 1) 1 %d 0) (n + 2) 4 0 0) (n + 3) 1 %d 0) (n + 4) 3 (bget x (i + 1)) 0)\n        (n + 5) 13 16 0) (n + 6) 1 0 0)"
    HD = HD[1:-1]
    NW = lambda m: f"g18 (g18 (g18 (g18 (g18 (g18 (g18 k n 5 0 0) (n + 1) 1 {m} 0) (n + 2) 4 0 0) (n + 3) 1 {m} 0) (n + 4) 3 (bget x (i + 1)) 0)\n        (n + 5) 13 0 0) (n + 6) 1 2 0"
    t = sub(t, (HD % (1, 1), NW(1)), (HD % (0, 0), NW("y")), ("g58 x r o k 0", "g58 x r o k y"))
    vm = "(if bget x (i + 2) == 1 then 2 else 0)"
    L = "(o, g18 (g18 (g18 k n 1 %d 0) (n + 1) 6 (bget x (i + 1)) (bget x (i + 2))) (n + 2) 1 0 0)"
    t = sub(t, (L % 1, f"(o, g18 (g18 (g18 k n 1 1 0) (n + 1) 6 (bget x (i + 1)) (bget x (i + 2))) (n + 2) 1 {vm} 0)"),
               (L % 0, f"(o, g18 (g18 (g18 k n 1 y 0) (n + 1) 6 (bget x (i + 1)) (bget x (i + 2))) (n + 2) 1 {vm} 0)"))
    t = sub(t, ("if c == 1 then (g15 r 0 (i + 2), (g21 (g23 o 5 (bget x (i + 1))), k)) else",
                """if c == 1 then
    let v := g23 o 5 (bget x (i + 1));
    (g15 r 0 (i + 2), ((if y == 2 then v else g21 v), k)) else"""),
        ("    let v := g25 256 (bget r 1) (bget x (i + 1)) (bget x (i + 2)) o;\n",
         "    let v := (if y == 2 then bpush o (g11 5 8 (g24 (bget r 1) (bget x (i + 1)))) else g25 256 (bget r 1) (bget x (i + 1)) (bget x (i + 2)) o);\n"),
        ("(o, g18 (g18 (g18 k n 2 (bget x (i + 1)) 0) (n + 1) 13 8 0) (n + 2) 1 0 0)", "(o, g18 (g18 (g18 k n 2 (bget x (i + 1)) y) (n + 1) 13 0 0) (n + 2) 1 2 0)"),
        ("(o1, g27 256 (g18 k n 8 p e) (n + 1) q)", "(o1, g69 (g18 k n 8 p (e + 2 * y)) (n + 1) q)"),
        ("  let r1 := g15 r 6 n;\n  if c == 1 then", """  let r1 := g15 r 6 n;
  if c == 14 then (r1, (g68 o, (k, f))) else
  if c == 1 then"""),
        ("if c == 2 then (r1, (g31 o z, (k, f))) else", "if c == 2 then (r1, ((if y == 0 then g21 (g31 o z) else g31 o z), (k, f))) else"),
        ("    let v := g26 256 (bget r1 1) z y o;\n", "    let v := (if y == 1 then bpush o (g12 5 8 (g24 (bget r1 1) z)) else g26 256 (bget r1 1) z y o);\n"),
        ("    (r1, (g60 (g32 o z u) y, (k, f))) else", """    let o1 := g32 o z u;
    if z == 8 then (r1, ((if y == 4 then g68 o1 else o1), (k, f))) else
    if z == 9 then (r1, ((if y == 4 then g68 o1 else o1), (k, f))) else
    if z == 4 then (r1, ((if y == 4 then g68 o1 else o1), (k, f))) else
    let o2 := g60 o1 (y &&& 1);
    (r1, ((if y < 2 then g21 o2 else o2), (k, f))) else"""),
        ("if y == 1 then (r1, (g30 o z, (k, f))) else", "if y == 1 then (r1, (g30 o, (k, f))) else"),
        ("(g15 r1 6 (n + 2), (o, (g18 (g18 k n 13 z 1) (n + 1) 1 0 0, f)))", "(g15 r1 6 (n + 2), (g21 o, (g18 (g18 k n 13 0 1) (n + 1) 1 2 0, f)))"),
        ("let o1 := g72 x r1 o z;", "let o1 := g72 x r1 o;"))
    # CALL and PAIR in mode 2: value on the stack, then popped (item 14)
    t = sub(t, ("/-- visit" if "/-- visit" in t else "def g36 (x r o k : Buf) (y : UInt64)", "def g36z (x r o k : Buf) (y : UInt64)"))
    t = t.replace("def g36z (x r o k : Buf) (y : UInt64) : Buf × (Buf × Buf) :=\n  let i := bget r 0;\n  let n := bget r 6;",
                  "def g67 (x r o k : Buf) (y : UInt64) : Buf × (Buf × Buf) :=\n  let i := bget r 0;\n  let n := bget r 6;")
    t = sub(t, ("def g37 (x r o k t f : Buf)", """def g36 (x r o k : Buf) (y : UInt64) : Buf × (Buf × Buf) :=
  let n := bget r 6;
  let c := bget x (bget r 0);
  if y == 2 then
    if c == 6 then g67 x (g15 r 6 (n + 1)) o (g18 k n 14 0 0) 0
    else if c == 8 then g67 x (g15 r 6 (n + 1)) o (g18 k n 14 0 0) 0
    else g67 x r o k y
  else g67 x r o k y
def g37 (x r o k t f : Buf)"""))
    return t
def co(t):
    # item 15 (z = operands left): a run of leaves at the cursor is pushed at once, any other operand is visited
    t = sub(t, ("def g57 (x : Buf) (i : UInt64) : UInt64 :=", """def g90 (x r : Buf) (i : UInt64) : UInt64 :=
  let c := bget x i;
  if c == 1 then 1 else if c == 2 then
    let w := bget x (i + 2);
    if g43 r (bget x (i + 1)) w == 1 then 0 else w
  else 0
def g91 : Nat → Buf → Buf → UInt64 → UInt64 → UInt64 → UInt64
  | 0, x, r, i, c, w => w
  | n + 1, x, r, i, c, w =>
    if c == 0 then w else
    let q := g90 x r i;
    if q == 0 then w else if 240 < w + q then w else g91 n x r (i + 1 + bget x i) (c - 1) (w + q)
def g92 : Nat → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf
  | 0, p, s, w, d, o => o
  | n + 1, p, s, w, d, o =>
    if w == 0 then o else g92 n p (s + 1) (w - 1) (d - 8) (bpush (bpush o (g11 5 8 (g24 p s))) (g12 5 31 (d - 8)))
def g93 : Nat → Buf → UInt64 → UInt64 → UInt64 → UInt64 → Buf → Buf × (UInt64 × UInt64)
  | 0, x, p, i, c, d, o => (o, (i, c))
  | n + 1, x, p, i, c, d, o =>
    if d == 0 then (o, (i, c)) else
    if bget x i == 1 then g93 n x p (i + 2) (c - 1) (d - 8) (bpush (g23 o 5 (bget x (i + 1))) (g12 5 31 (d - 8)))
    else g93 n x p (i + 3) (c - 1) (d - 8 * bget x (i + 2)) (g92 256 p (bget x (i + 1)) (bget x (i + 2)) d o)
def g94 (o : Buf) (d : UInt64) : Buf :=
  let h := bsize o;
  bpush (bpush (bpush o (g10 31 31 (g_0 - d))) (g4 7 31 30 8)) (g13 0 (h + 2) 1)
def g95 (x r o k : Buf) (n c : UInt64) : Buf × (Buf × Buf) :=
  let i := bget r 0;
  let w := g91 256 x r i c 0;
  if w == 0 then
    if c == 1 then (g15 r 6 (n + 1), (o, g18 k n 1 0 0))
    else (g15 r 6 (n + 2), (o, g18 (g18 k n 15 (c - 1) 0) (n + 1) 1 0 0))
  else
    let p := bget r 1;
    let (o1, y) := g93 256 x p i c (w <<< 3) (g94 o (w <<< 3));
    let (j, a) := y;
    if a == 0 then (g15 r 0 j, (o1, k)) else (g15 (g15 r 0 j) 6 (n + 1), (o1, g18 k n 15 a 0))
def g57 (x : Buf) (i : UInt64) : UInt64 :="""),
      ("(g15 (g15 r 0 (i + 2)) 6 (n + q), (o, g27 256 k n q))", "(if q == 0 then (g15 r 0 (i + 2), (o, k)) else (g15 (g15 r 0 (i + 2)) 6 (n + 1), (o, g18 k n 15 q 0)))"),
      ("(g15 (g15 r 0 (i + 3)) 6 (n + 1 + q), (o, g27 256 (g18 k n 7 (bget x (i + 1)) 0) (n + 1) q))",
       "(if q == 0 then (g15 (g15 r 0 (i + 3)) 6 (n + 1), (o, g18 k n 7 (bget x (i + 1)) 0)) else\n    (g15 (g15 r 0 (i + 3)) 6 (n + 2), (o, g18 (g18 k n 7 (bget x (i + 1)) 0) (n + 1) 15 q 0)))"),
      ("  let r1 := g15 r 6 n;\n", "  let r1 := g15 r 6 n;\n  if c == 15 then\n    let (r2, y1) := g95 x r1 o k n z;\n    let (o2, k2) := y1;\n    (r2, (o2, (k2, f))) else\n"))
    if "T" in F:
        a = "(g15 (g15 r 0 (i + 2)) 6 (n + 1 + q), (o1, g69 (g18 k n 8 p (e + 2 * y)) (n + 1) q)) else"
        b = "g15 (g15 r 0 (i + 2)) 6"; m = "(g18 k n 8 p (e + 2 * y))"
        t = sub(t, (a, f"(if q == 0 then ({b} (n + 1), (o1, {m[1:-1]})) else if q == 1 then ({b} (n + 2), (o1, g18 {m} (n + 1) 1 2 0)) else\n"
                       f"    ({b} (n + 3), (o1, g18 (g18 {m} (n + 1) 1 2 0) (n + 2) 15 (q - 1) 0))) else"))
    else:
        t = sub(t, ("(g15 (g15 r 0 (i + 2)) 6 (n + 1 + q), (o1, g27 256 (g18 k n 8 p e) (n + 1) q))",
                    "(if q == 0 then (g15 (g15 r 0 (i + 2)) 6 (n + 1), (o1, g18 k n 8 p e)) else\n    (g15 (g15 r 0 (i + 2)) 6 (n + 2), (o1, g18 (g18 k n 8 p e) (n + 1) 15 q 0)))"))
    return t
def jx86(t):
    if "X" not in F: return t
    return sub(t, ("(if b == 0 then 7 else if e102 b == 1 then 8 else 0)", "(if b == 0 then (if x == 0 then 3 else 7) else if e102 b == 1 then (if x == 0 then 3 else 8) else 0)"),
        ("else if k == 2 then e102 g * e102 b * 7\n", "else if k == 2 then e102 g * e102 b * (if g == b then 4 else 7)\n"),
        ("else if k == 3 then e102 g * e102 b * 7\n", "else if k == 3 then e102 g * e102 b * (if g == b then 4 else 7)\n"),
        ("(if b == 0 then e112 o 199 0 t1 x else e107 o 141 t1 t2 x)",
         "(if x == 0 then (if b == 0 then e106 o 49 t1 t1 else e106 o 137 t2 t1) else if b == 0 then e112 o 199 0 t1 x else e107 o 141 t1 t2 x)"),
        ("e113 (e106 o 137 t2 t1) 4 t1 x", "e113 (if g == b then o else e106 o 137 t2 t1) 4 t1 x"),
        ("e113 (e106 o 137 t2 t1) 5 t1 x", "e113 (if g == b then o else e106 o 137 t2 t1) 5 t1 x"))
def jarmtop(t): return sub(t, ("(g34 bnew)", "(g76 (g34 bnew) u)")) if "HP" in F or "HR" in F else t
def nametab(t):
    if "N" not in F: return t
    t, n = re.subn(r"\(j5 \(j5 \(j5 \(j5 \(j5 \(j5 \(0\) g (\d+)\) g (\d+)\) g (\d+)\) g (\d+)\) g (\d+)\) g (\d+)\)", r"(j6 g \1 \2 \3 \4 \5 \6)", t); assert n > 50, n
    return sub(t, ("def j9 (h : UInt64)", "def j6 (g a b c d e f : UInt64) : UInt64 := j5 (j5 (j5 (j5 (j5 (j5 0 g a) g b) g c) g d) g e) g f\ndef j9 (h : UInt64)"))
FX = {"NameTab": nametab, "Gen": gen, "JX86": jx86, "JArmTop": jarmtop}
def stage(p):
    t = FX.get(p, lambda q: q)(open(f"{R}/{P[p]}.lean").read()); t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return "\n".join(l.split("--")[0].rstrip() for l in t.split("\n") if not l.startswith(("import", "namespace", "end C", "set_option linter.", "attribute ["))) + "\n"
def write(name, stages, body):
    t = re.sub(r"\n\n+", "\n\n", "".join(map(stage, stages)) + f"\ndef m (x : List UInt8) : List UInt8 := {body}\n").lstrip("\n")
    assert not re.search(r"(?<!&)&&(?!&)|(?<!\|)\|\|(?!\|)|≤|≠", t); open(f"{O}/{name}", "w").write(t)
os.makedirs(O, exist_ok=True)
C = ["Base", "Lex2", "Lay", "NameTab", "NameC", "Dsg", "Par1", "Own", "Erase", "Drop", "Gen", "Num"]
AST = "(o41 (u10 (y16 (t10 (s10 x)))))"
write("S.txt", C, f"if l10 x == 1 then g41 x {AST} else []")
write("X.txt", C + ["JArm", "JArmTop", "JX86", "JX86Top"], f"if l10 x == 1 then e126 x {AST} else []")
write("A.txt", C + ["JArm", "JArmTop"], f"if l10 x == 1 then e71 x {AST} else []")
write("JX.txt", ["JArm", "JX86"], "e125 x"); write("JA.txt", ["JArm"], "e45 x")
