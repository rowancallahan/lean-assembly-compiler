#!/usr/bin/env python3
"""letnl_probe.py DIR : `let x := e` without `;` (the body on a new line: Lean's optSemicolon) vs REAL Lean.
Every probe is elaborated by Lean (Prelude inlined, plain `lean`) and compiled by nano: B2 (RISC-V, qemu-riscv64 + shim)
and GA_arm (native A64, qemu-aarch64 + shim), or, with NANO_NATIVE=EXE, by that native build of the compiler alone
(stdin: source, stdout: code).  A probe is `acc` (Lean accepts; nano must accept, and emit the same code as its twin
with every `;` written, when a twin is given) or `rej` (Lean rejects; nano must reject).  Exit 1 if Lean's verdict is
not the listed one, if nano's differs from Lean's, or if a twin's code differs.  Last probe: C's own source with every
line-ending `;` removed (Lean accepts it; same code as the source itself).  Rules: NL and S of
Nano/Lexer/LaySpec.lean.  DIR holds B2.bin GA_arm.bin shim_rv shim_arm.  UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
NATIVE = os.environ.get("NANO_NATIVE")
M = 'def m ( x : List UInt8 ) : List UInt8 := put [ ] ( g ( rd x 0 ) )'
H = 'def h ( a : UInt64 ) : UInt64 := a'
H2 = 'def h2 ( a b : UInt64 ) : UInt64 := a'
G = 'def g ( a : UInt64 ) : UInt64 :='
F = 'def f : Nat → UInt64 → UInt64'
def g(body, pre=H): return f"{pre}\n\n{G}\n{body}\n\n{M}\n"
P = [
 # ---- Lean accepts: (name, source, twin with `;` or None)
 ("acc", "one let, body at the let's column", g("  let y := a + 1\n  y"), g("  let y := a + 1 ;\n  y")),
 ("acc", "chain of three", g("  let y := a + 1\n  let z := y * 2\n  let u := z - y\n  u + y"), g("  let y := a + 1 ;\n  let z := y * 2 ;\n  let u := z - y ;\n  u + y")),
 ("acc", "`;` and newline mixed", g("  let y := a + 1 ; let z := y * 2\n  let u := z - y ;\n  u + y"), g("  let y := a + 1 ; let z := y * 2 ;\n  let u := z - y ;\n  u + y")),
 ("acc", "body starts with if", g("  let y := a + 1\n  if y < 5 then y else a"), g("  let y := a + 1 ;\n  if y < 5 then y else a")),
 ("acc", "body starts with (", g("  let y := a + 1\n  ( y + a )"), g("  let y := a + 1 ;\n  ( y + a )")),
 ("acc", "body starts with a number", g("  let y := a + 1\n  7"), g("  let y := a + 1 ;\n  7")),
 ("acc", "body is a call", g("  let y := h a\n  h y"), g("  let y := h a ;\n  h y")),
 ("acc", "body starts with match", g("  let y := a + 1\n  match y with\n  | 1 => 2\n  | _ => 3"), g("  let y := a + 1 ;\n  match y with\n  | 1 => 2\n  | _ => 3")),
 ("acc", "value continues on deeper lines (args), body at the let's column", g("  let y := h2\n    a\n      a\n  y", H2), g("  let y := h2\n    a\n      a ;\n  y", H2)),
 ("acc", "value continues with an operator line at the let's column", g("  let y := a\n  + 1\n  y"), g("  let y := a\n  + 1 ;\n  y")),
 ("acc", "body left of the let", g("      let y := a + 1\n  y"), g("      let y := a + 1 ;\n  y")),
 ("acc", "body right of the let, starts with if", g("  let y := a + 1\n      if y < 5 then y else a"), g("  let y := a + 1 ;\n      if y < 5 then y else a")),
 ("acc", "body right of the let, starts with let", g("  let y := a + 1\n      let z := y\n  z"), g("  let y := a + 1 ;\n      let z := y ;\n  z")),
 ("acc", "let after := on the def line, body on the next line", f"{H}\n\n{G} let y := a + 1\n  y\n\n{M}\n", f"{H}\n\n{G} let y := a + 1 ;\n  y\n\n{M}\n"),
 ("acc", "in parentheses", g("  ( let y := a + 1\n    y )"), g("  ( let y := a + 1 ;\n    y )")),
 ("acc", "in parentheses, body left of the let", g("  h ( let y := a\n y )"), g("  h ( let y := a ;\n y )")),
 ("acc", "in a then branch", g("  if a < 3 then\n    let y := a + 1\n    y\n  else a"), g("  if a < 3 then\n    let y := a + 1 ;\n    y\n  else a")),
 ("acc", "in an else branch", g("  if a < 3 then a else\n    let y := a + 1\n    y"), g("  if a < 3 then a else\n    let y := a + 1 ;\n    y")),
 ("acc", "in a match arm", g("  match a with\n  | 1 =>\n    let y := a + 1\n    y\n  | _ => 3"), g("  match a with\n  | 1 =>\n    let y := a + 1 ;\n    y\n  | _ => 3")),
 ("acc", "in a fuel-def arm", f"{F}\n  | 0 , a => a\n  | n + 1 , a =>\n    let y := a + 1\n    f n y\n\n{G} f 3 a\n\n{M}\n", f"{F}\n  | 0 , a => a\n  | n + 1 , a =>\n    let y := a + 1 ;\n    f n y\n\n{G} f 3 a\n\n{M}\n"),
 ("acc", "let value is a let (inner body, then outer body)", g("  let y : UInt64 :=\n    let z := a\n    z + 1\n  y"), g("  let y : UInt64 :=\n    let z := a ;\n    z + 1 ;\n  y")),
 ("acc", "match as the let value, body at the let's column", g("  let y : UInt64 := match a with\n    | 1 => 2\n    | _ => 3\n  y + 1"), g("  let y : UInt64 := match a with\n    | 1 => 2\n    | _ => 3 ;\n  y + 1")),
 ("acc", "if as the let value over lines", g("  let y : UInt64 := if a < 1 then 2\n    else 3\n  y"), g("  let y : UInt64 := if a < 1 then 2\n    else 3 ;\n  y")),
 ("acc", "pair let", f"def h2 ( a : UInt64 ) : UInt64 × UInt64 := ( a , a )\n\n{G}\n  let ( y , z ) := h2 a\n  y + z\n\n{M}\n", f"def h2 ( a : UInt64 ) : UInt64 × UInt64 := ( a , a )\n\n{G}\n  let ( y , z ) := h2 a ;\n  y + z\n\n{M}\n"),
 ("acc", "comment lines between the let and its body", g("  let y := a + 1 -- c\n  -- d\n  /- e -/\n  y"), g("  let y := a + 1 ; -- c\n  -- d\n  /- e -/\n  y")),
 ("acc", "blank lines between the let and its body", g("  let y := a + 1\n\n\n  y"), g("  let y := a + 1 ;\n\n\n  y")),
 ("acc", "CR LF line ends", g("  let y := a + 1\r\n  let z := y\r\n  z"), g("  let y := a + 1 ;\r\n  let z := y ;\r\n  z")),
 ("acc", "last let of the last def (m)", "def m ( x : List UInt8 ) : List UInt8 :=\n  let y := rd x 0\n  put [ ] y\n", "def m ( x : List UInt8 ) : List UInt8 :=\n  let y := rd x 0 ;\n  put [ ] y\n"),
 ("acc", "NN-7 shape: `; ` replaced by newline + 4 spaces after a def-line let", "def g (a b c : UInt64) : UInt64 := let v := a + 1\n    v + b\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))\n", "def g (a b c : UInt64) : UInt64 := let v := a + 1; v + b\ndef m (x : List UInt8) : List UInt8 := put [] (g (rd x 0) (rd x 1) (rd x 2))\n"),
 ("acc", "term have, body on the next line (feletnl x nntriage)", g("  have y := a + 1\n  y"), g("  have y := a + 1 ;\n  y")),
 ("acc", "have and let chained by newlines", g("  let y := a + 1\n  have z := y * 2\n  z + y"), g("  let y := a + 1 ;\n  have z := y * 2 ;\n  z + y")),
 ("acc", "a have-line ends a let value", g("  let y := h a\n  have z := y\n  z"), g("  let y := h a ;\n  have z := y ;\n  z")),
 # ---- Lean rejects
 ("rej", "no `;`, body on the same line", g("  let y := a + 1 y"), None),
 ("rej", "no `;`, body on the same line after )", g("  let y := ( a + 1 ) ( y )"), None),
 ("rej", "body right of the let: an argument of the value, no body left", g("  let y := h\n    a"), None),
 ("rej", "body right of the let: an argument of the value (type error / no body)", g("  let y := a\n    y"), None),
 ("rej", "let without a body at the end of a def", g("  let y := a + 1"), None),
 ("rej", "have, body on the same line without `;`", g("  have y := a + 1 y"), None),
 ("rej", "value ends with an operator, no body", g("  let y := a +\n  1"), None),
 ("rej", "two `;`", g("  let y := a + 1 ; ;\n  y"), None),
 ("rej", "`;` after a newline body start (the let is closed there)", g("  let y := h a\n  ( a ) ;\n  y"), None),
 ("rej", "`;` with no let", g("  a ;\n  a"), None),
 ("rej", "`;` after the body of a let", g("  let y := a ; y ; y"), None),
 ("rej", "`;` in parentheses with no let there", g("  let y := ( a ; a )\n  y"), None),
 ("rej", "let in parens, arg left of the let becomes the body, then `;`", g("  ( let y := h\n a ; y )"), None),
 ("rej", "body at the let's column but glued: let y := a(y)", g("  let y := a(y)"), None),
 ("rej", "newline let whose body is `else` (no term)", g("  if a < 1 then\n    let y := a\n  else a"), None),
 ("rej", "newline let directly followed by an arm", g("  match a with\n  | 1 =>\n    let y := a\n  | _ => 3"), None),
 ("rej", "newline let directly followed by )", g("  ( let y := a\n  ) + 1"), None),
]
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
def lean_ok(i, src, ns=None):
    body = f"\nnamespace {ns}\n{src}\nend {ns}\n" if ns else f"\nnamespace P{i}\n{src}\nend P{i}\n"
    open(f"{T}/p{i}.lean", "w").write(pre + "\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n" + body)
    out = subprocess.run([lean, f"{T}/p{i}.lean"], capture_output=True, text=True)
    return "error" not in out.stdout + out.stderr
def nano(src):
    """the emitted code (b'' = rejected), the same from every compiler under test"""
    if NATIVE:
        return RC.native(NATIVE, src.encode()) or b""
    r = {}
    for tag, q, b in (("rv", "qemu-riscv64", "shim_rv"), ("arm", "qemu-aarch64", "shim_arm")):
        comp = f"{D}/B2.bin" if tag == "rv" else f"{D}/GA_arm.bin"
        r[tag] = RC.compiled([q, f"{D}/{b}", comp], src.encode()) or b""
    assert (r["rv"] == b"") == (r["arm"] == b""), "RV and A64 compilers disagree"
    return r["rv"]
S = open(f"{R}/Testing/nano/v2self/self_S_input.txt").read()
SN = re.sub(r";[ ]*\n", "\n", S)
assert S.count(";") - SN.count(";") > 1000
P.append(("acc", f"C's own source, {S.count(';') - SN.count(';')} line-ending `;` removed", SN, S))
bad = 0
for i, (exp, name, src, twin) in enumerate(P):
    L = lean_ok(i, src, "C" if src is SN else None)
    code = nano(src)
    n = code != b""
    flag = ""
    if L != (exp == "acc"): flag = "  <== Lean's verdict is not the listed one"
    elif n != L: flag = "  <== GAP (nano accepts, Lean rejects)" if n else "  <== nano rejects a listed accept"
    elif twin is not None and code != nano(twin): flag = "  <== code differs from the `;` twin"
    bad += flag != ""
    print(f"lean={'ok' if L else 'REJ':3} nano={'ok' if n else 'REJ':3} :: {name}{flag}")
print(f"letnl_probe: {len(P)} probes, {bad} bad")
sys.exit(1 if bad else 0)
