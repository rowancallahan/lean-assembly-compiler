#!/usr/bin/env python3
"""widen_probe.py DIR : the front-end widenings (keep_round1_frontnarrow) vs REAL Lean.  Every probe is elaborated by Lean
(Prelude inlined, plain `lean`, with `#eval m` on a fixed input) and compiled by B2 (RISC-V) and GA_arm (native A64)
under qemu.  FAIL (exit 1): nano accepts a text Lean rejects (GAP), or nano's output differs from Lean's `#eval`
(MEANING).  Lean-valid texts nano rejects are listed as narrow (allowed).  DIR holds B2.bin GA_arm.bin shim_rv shim_arm.
UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
INP = bytes([7, 200, 3, 0, 255])
M = lambda body: f"def m ( x : List UInt8 ) : List UInt8 := {body}\n"
P = [
 # hex numerals (Lean's numberLit: 0x / 0X, hex digits of either case)
 ("hex: 0xFF", M("put [ ] ( 0xFF + rd x 0 )")),
 ("hex: 0xff lower", M("put [ ] ( 0xff &&& rd x 1 )")),
 ("hex: 0X1f prefix X", M("put [ ] ( rd x 2 * 0X1f )")),
 ("hex: largest 0xFFFFFFFFFFFFFFFF", M("put ( put [ ] ( rd x 0 + 0xFFFFFFFFFFFFFFFF ) ) ( ( rd x 1 + 0xFFFFFFFFFFFFFFFF ) >>> 56 )")),
 ("hex: 0x0", M("put [ ] ( 0x0 + rd x 3 )")),
 ("hex: fuel 0x10", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 0x10 ( rd x 0 ) )")),
 ("hex: match arm on a hex value", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 0x70\n  | _ => 0xA\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("hex: shift amount 0x3", M("put [ ] ( rd x 1 >>> 0x3 )")),
 ("hex reject: 0x (no digits)", M("put [ ] ( 0x + rd x 0 )")),
 ("hex reject: 0xG", M("put [ ] ( 0xG + rd x 0 )")),
 ("hex reject: 0x1G", M("put [ ] ( 0x1G + rd x 0 )")),
 ("hex reject: 0x1_0 (separator, narrow)", M("put [ ] ( 0x1_0 + rd x 0 )")),
 ("hex reject: 2^64 = 0x10000000000000000 (narrow: Lean wraps)", M("put [ ] ( 0x10000000000000000 + rd x 0 )")),
 ("hex reject: binary 0b101 (narrow)", M("put [ ] ( 0b101 + rd x 0 )")),
 ("hex reject: 00x1", M("put [ ] ( 00x1 + rd x 0 )")),
 # CR LF line ends (Lean's whitespace: a CR is whitespace only right before a LF)
 ("crlf: one-line def", M("put [ ] ( rd x 0 + 1 )").replace("\n", "\r\n")),
 ("crlf: match arms, layout", ("def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ =>\n    a + 1\n\n"
   + M("put ( put [ ] ( g ( rd x 0 ) ) ) ( g ( rd x 2 ) )")).replace("\n", "\r\n")),
 ("crlf: let block, comments", ("-- a comment\n/- block\n comment -/\n/-- doc -/\n"
   "def m ( x : List UInt8 ) : List UInt8 :=\n  let a := rd x 0 ;\n  let b := a + rd x 1 ; -- tail\n  put [ ] b\n").replace("\n", "\r\n")),
 ("crlf: section lines", ("section\n" + M("put [ ] ( 5 + rd x 0 )") + "end\n").replace("\n", "\r\n")),
 ("crlf: fuel recursion", ("def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n"
   + M("put [ ] ( f 3 ( rd x 0 ) )")).replace("\n", "\r\n")),
 ("crlf: mixed LF and CR LF", "def k : UInt64 := 5\r\n\n" + M("put [ ] ( k + rd x 0 )")),
 ("crlf reject: lone CR between tokens", M("put [ ]\r( rd x 0 + 1 )")),
 ("crlf reject: lone CR line end", "def k : UInt64 := 5\r\r\n" + M("put [ ] ( k + rd x 0 )")),
 ("crlf reject: CR CR LF", M("put [ ] ( rd x 0 + 1 )").replace("\n", "\r\r\n")),
 ("crlf reject: offside arm under CR LF", ("def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n | _ => 1\n\n"
   + M("put [ ] ( g ( rd x 0 ) )")).replace("\n", "\r\n")),
]
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
fails = narrow = 0
open(f"{T}/inp", "wb").write(INP)
for i, (name, src) in enumerate(P):
    lsrc = pre + f"\nnamespace P{i}\n{src}\n#eval (m {list(INP)}).map (·.toNat)\nend P{i}\n"
    open(f"{T}/p{i}.lean", "w", newline="").write(lsrc)
    out = subprocess.run([lean, f"{T}/p{i}.lean"], capture_output=True, text=True)
    lout = out.stdout + out.stderr
    L = "REJ" if "error" in lout else "ok"
    lv = re.findall(r"\[[0-9, ]*\]", out.stdout)
    lv = lv[-1].replace(" ", "") if (L == "ok" and lv) else None
    open(f"{T}/s{i}.src", "wb").write(src.encode())
    n = {}
    for tag, q, b, c in (("rv", "qemu-riscv64", "shim_rv", "B2.bin"), ("arm", "qemu-aarch64", "shim_arm", "GA_arm.bin")):
        code = subprocess.run([q, f"{D}/{b}", f"{D}/{c}"], input=src.encode(), capture_output=True).stdout
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        r = subprocess.run([q, f"{D}/{b}", f"{T}/c{i}.{tag}"], input=INP, capture_output=True).stdout
        n[tag] = "[" + ",".join(str(v) for v in r) + "]"
    assert (n["rv"] is None) == (n["arm"] is None), f"RV and A64 compilers disagree on {name}"
    N = "REJ" if n["rv"] is None else "ok"
    flag = ""
    if L == "REJ" and N == "ok": flag = "  <== GAP"; fails += 1
    elif L == "ok" and N == "REJ": flag = "  (narrow)"; narrow += 1
    elif L == "ok" and N == "ok" and not (lv == n["rv"] == n["arm"]): flag = f"  <== MEANING lean={lv} rv={n['rv']} arm={n['arm']}"; fails += 1
    print(f"lean={L:3} nano={N:3} :: {name}{flag}")
print(f"widen_probe: {len(P)} probes, {fails} FAIL, {narrow} narrow")
sys.exit(1 if fails else 0)
