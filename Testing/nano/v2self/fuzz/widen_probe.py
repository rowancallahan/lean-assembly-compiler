#!/usr/bin/env python3
"""widen_probe.py DIR : the front-end widenings (keep_round1_frontnarrow; fuel-loop spellings, keep_round1_fefuel) vs REAL Lean.  Every probe is elaborated by Lean
(Prelude inlined, plain `lean`, with `#eval m` on a fixed input) and compiled by B2 (RISC-V) and GA_arm (native A64)
under qemu, and by N_x86 (native x86-64; main_checks X86=1) when DIR has N_x86.bin and shim_x86.  FAIL (exit 1): nano accepts a text Lean rejects (GAP), or nano's output differs from Lean's `#eval`
(MEANING).  Lean-valid texts nano rejects are listed as narrow (allowed).  DIR holds B2.bin GA_arm.bin shim_rv shim_arm (and N_x86.bin shim_x86).
UNPROVEN test glue."""
import os, re, subprocess, sys, tempfile
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
INP = bytes([7, 200, 3, 0, 255])
M = lambda body: f"def m ( x : List UInt8 ) : List UInt8 := {body}\n"
FH = "def f : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n"
FM = "\n" + M("put [ ] ( f (len' x) x 0 0 )")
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
 ("hex reject: 2^64 = 0x10000000000000000 (narrow: Lean wraps)", M("put [ ] ( 0x10000000000000000 + rd x 0 )")),
 ("hex reject: 00x1", M("put [ ] ( 00x1 + rd x 0 )")),
 # `_` digit separators (Lean's takeDigitsFn: `_`s only before a digit; decodeNatLitVal? skips them; `0_…` is ill-formed)
 ("sep: 1_000", M("put ( put [ ] ( 1_000 + rd x 0 ) ) ( ( 1_000 + rd x 0 ) >>> 8 )")),
 ("sep: 1__0 double", M("put [ ] ( 1__0 + rd x 0 )")),
 ("sep: 1_2_3 several", M("put [ ] ( 1_2_3 + rd x 0 )")),
 ("sep: 00_1 leading zeros", M("put [ ] ( 00_1 + rd x 0 )")),
 ("sep: largest 18_446_744_073_709_551_615", M("put [ ] ( rd x 0 + 18_446_744_073_709_551_615 )")),
 ("sep: hex 0x1_0", M("put [ ] ( 0x1_0 + rd x 0 )")),
 ("sep: hex 0x_1F after the prefix", M("put [ ] ( 0x_1F + rd x 0 )")),
 ("sep: hex 0X_a__b", M("put [ ] ( 0X_a__b &&& rd x 1 )")),
 ("sep: hex 0xFFFF_FFFF_FFFF_FFFF", M("put [ ] ( rd x 0 + 0xFFFF_FFFF_FFFF_FFFF )")),
 ("sep: fuel 1_0", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 1_0 ( rd x 0 ) )")),
 ("sep: match arm pattern and value", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 1_0 => 1_1\n  | _ => 0x_A\n\n" + M("put ( put [ ] ( g ( rd x 0 + 3 ) ) ) ( g ( rd x 2 ) )")),
 ("sep: shift amount 00_3", M("put [ ] ( rd x 1 >>> 00_3 )")),
 ("sep reject: 1_ trailing", M("put [ ] ( 1_ + rd x 0 )")),
 ("sep reject: 1_000_ trailing", M("put [ ] ( 1_000_ + rd x 0 )")),
 ("sep reject: 0_1 (ill-formed in Lean)", M("put [ ] ( 0_1 + rd x 0 )")),
 ("sep reject: 0__1", M("put [ ] ( 0__1 + rd x 0 )")),
 ("sep reject: 0_", M("put [ ] ( 0_ + rd x 0 )")),
 ("sep reject: 0x1_ trailing", M("put [ ] ( 0x1_ + rd x 0 )")),
 ("sep reject: 0x_ no digit", M("put [ ] ( 0x_ + rd x 0 )")),
 ("sep reject: 1_a", M("put [ ] ( 1_a + rd x 0 )")),
 ("sep reject: 1_0e2 (scientific)", M("put [ ] ( 1_0e2 + rd x 0 )")),
 ("sep reject: 2^64 = 18_446_744_073_709_551_616 (narrow: Lean wraps)", M("put [ ] ( 18_446_744_073_709_551_616 + rd x 0 )")),
 ("sep reject: 0x1_0000_0000_0000_0000 = 2^64 (narrow: Lean wraps)", M("put [ ] ( 0x1_0000_0000_0000_0000 + rd x 0 )")),
 ("sep: _1 is a name, not a numeral (unbound: rejected)", M("put [ ] ( _1 + rd x 0 )")),
 ("sep: a name x_1 stays a name", "def x_1 : UInt64 := 5\n\n" + M("put [ ] ( x_1 + rd x 0 )")),
 # binary 0b / 0B and octal 0o / 0O numerals (Lean's binNumberFn / octalNumberFn, the same takeDigitsFn)
 ("bin: 0b101", M("put [ ] ( 0b101 + rd x 0 )")),
 ("bin: 0B1111_0000 prefix B, separator", M("put [ ] ( 0B1111_0000 &&& rd x 1 )")),
 ("bin: 0b_1 separator after the prefix", M("put [ ] ( 0b_1 + rd x 0 )")),
 ("bin: 0b0", M("put [ ] ( 0b0 + rd x 3 )")),
 ("bin: largest 2^64 - 1", M("put [ ] ( rd x 0 + 0b" + "1" * 64 + " )")),
 ("oct: 0o17", M("put [ ] ( 0o17 + rd x 0 )")),
 ("oct: 0O7_7 prefix O, separator", M("put [ ] ( rd x 2 * 0O7_7 )")),
 ("oct: largest 0o1777777777777777777777", M("put [ ] ( rd x 0 + 0o1777777777777777777777 )")),
 ("bin/oct: fuel 0b11, shift 0o3", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("put [ ] ( f 0b11 ( rd x 0 ) >>> 0o3 )")),
 ("bin/oct: match arm pattern and value", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 0b111 => 0o70\n  | _ => 0b1010\n\n" + M("put ( put [ ] ( g ( rd x 0 ) ) ) ( g ( rd x 2 ) )")),
 ("bin reject: 0b (no digits)", M("put [ ] ( 0b + rd x 0 )")),
 ("bin reject: 0b2", M("put [ ] ( 0b2 + rd x 0 )")),
 ("bin reject: 0b12", M("put [ ] ( 0b12 + rd x 0 )")),
 ("bin reject: 0b1_ trailing", M("put [ ] ( 0b1_ + rd x 0 )")),
 ("bin reject: 0b1a", M("put [ ] ( 0b1a + rd x 0 )")),
 ("bin reject: 2^64 (narrow: Lean wraps)", M("put [ ] ( 0b1" + "0" * 64 + " + rd x 0 )")),
 ("oct reject: 0o (no digits)", M("put [ ] ( 0o + rd x 0 )")),
 ("oct reject: 0o8", M("put [ ] ( 0o8 + rd x 0 )")),
 ("oct reject: 0o18", M("put [ ] ( 0o18 + rd x 0 )")),
 ("oct reject: 0o7_ trailing", M("put [ ] ( 0o7_ + rd x 0 )")),
 ("oct reject: 0o_ no digit", M("put [ ] ( 0o_ + rd x 0 )")),
 ("oct reject: 2^64 = 0o2000000000000000000000 (narrow: Lean wraps)", M("put [ ] ( 0o2000000000000000000000 + rd x 0 )")),
 ("oct reject: 00o7", M("put [ ] ( 00o7 + rd x 0 )")),
 ("bin: a name b101 / o17 stays a name (unbound: rejected)", M("put [ ] ( b101 + rd x 0 )")),
 # attribute lists (not a widening: Lean rejects a second `reducible`, "failed to set `[reducible]`"; a repeated `inline` is fine)
 ("attr: @[reducible]", "@[reducible] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[inline, inline]", "@[inline, inline] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[inline, reducible, inline]", "@[inline, reducible, inline] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr: @[reducible, inline]", "@[reducible, inline] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[reducible, reducible]", "@[reducible, reducible] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[reducible, inline, reducible]", "@[reducible, inline, reducible] " + "def g ( a : UInt64 ) : UInt64 := a + 1\n\n" + M("put [ ] ( g ( rd x 0 ) )")),
 ("attr reject: @[ reducible , reducible ] on m", "def k : UInt64 := 5\n\n@[ reducible , reducible ] " + M("put [ ] ( k + rd x 0 )")),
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
 # fuel-loop spellings (keep_round1_fefuel, FE_FUEL.md): wildcards in a clause's patterns, step clause first
 ("fuel: two wildcards in the zero clause", FH + "  | 0, _, _, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel: one wildcard (was accepted before)", FH + "  | 0, _, i, a => a + i\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel: wildcards in the step clause, fuel `_ + 1`", FH + "  | 0, _, _, a => a + 7\n  | _ + 1, _, i, _ => i + 9\n" + FM),
 ("fuel: every pattern a wildcard", FH + "  | 0, _, _, _ => 3\n  | _ + 1, _, _, _ => 4\n" + FM),
 ("fuel: a match ends the zero clause (narrow, as before)", FH + "  | 0, _, _, a => match a with\n    | 0 => 5\n    | _ => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel reject: `_` in a body is not a binder", FH + "  | 0, _, _, a => a + _\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel reject: `_` as the fuel of the self-call", FH + "  | 0, _, _, a => a\n  | _ + 1, x, i, a => f _ x (i + 1) (a + rd x i)\n" + FM),
 ("fuel reject: wildcard for the zero literal", FH + "  | _, _, _, a => a\n  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n" + FM),
 ("fuel: step clause first", FH + "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, x, i, a => a\n" + FM),
 ("fuel: step clause first, wildcards", FH + "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, _, _, a => a\n" + FM),
 ("fuel: step clause first, non-tail self-call", "def g : Nat → UInt64 → UInt64\n  | n + 1, a => g n (a + 1) + g n a\n  | 0, a => a\n\n" + M("put [ ] ( g 3 ( rd x 0 ) )")),
 ("fuel: step clause first, two loops and a plain def", "def g : Nat → UInt64 → UInt64\n  | n + 1, a => g n (a + 2)\n  | 0, a => a\n\ndef k (a : UInt64) : UInt64 := a * 3\n\n"
   + FH + "  | _ + 1, _, _, a => k a\n  | 0, _, i, _ => i\n" + M("put ( put [ ] ( g 4 ( rd x 0 ) ) ) ( f (len' x) x 5 ( rd x 1 ) )")),
 ("fuel: step clause first, parenthesised match in the step", FH + "  | n + 1, x, i, a => f n x (i + 1) (match rd x i with\n    | 200 => a\n    | _ => a + rd x i)\n  | 0, x, i, a => a\n" + FM),
 ("fuel: step clause first after a def with a match", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => 70\n  | _ => 1\n\n" + FH + "  | n + 1, x, i, a => f n x (i + 1) (a + g (rd x i))\n  | 0, x, i, a => a\n" + FM),
 ("fuel reject: step clause only", FH + "  | n + 1, x, i, a => a\n" + FM),
 ("fuel reject: step clause twice", FH + "  | n + 1, x, i, a => a\n  | k + 1, x, i, a => a\n" + FM),
 ("fuel reject: three clauses", FH + "  | n + 1, x, i, a => f n x (i + 1) (a + rd x i)\n  | 0, x, i, a => a\n  | n + 1, x, i, a => a\n" + FM),
 ("fuel reject: zero clause twice", FH + "  | 0, x, i, a => a\n  | 0, x, i, a => a\n" + FM),
 ("fuel: step first, a match ends the step clause (narrow: nano ends a match at the next clause)", FH + "  | n + 1, x, i, a => match a with\n    | 3 => 1\n    | _ => f n x (i + 1) a\n  | 0, x, i, a => a\n" + FM),
 ("fuel reject: a variable clause before the zero clause", FH + "  | n, x, i, a => a\n  | 0, x, i, a => a\n" + FM),
]
# the compilers: B2 (RISC-V) and GA_arm (A64) under qemu; N_x86 (C with the x86-64 back end, native) when DIR has it
TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin"), ("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin")]
if os.path.exists(f"{D}/N_x86.bin") and os.path.exists(f"{D}/shim_x86"): TARGETS.append(("x86", [], "shim_x86", "N_x86.bin"))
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
    for tag, q, b, c in TARGETS:
        code = subprocess.run(q + [f"{D}/{b}", f"{D}/{c}"], input=src.encode(), capture_output=True).stdout
        if not code: n[tag] = None; continue
        open(f"{T}/c{i}.{tag}", "wb").write(code)
        r = subprocess.run(q + [f"{D}/{b}", f"{T}/c{i}.{tag}"], input=INP, capture_output=True).stdout
        n[tag] = "[" + ",".join(str(v) for v in r) + "]"
    assert len({n[t[0]] is None for t in TARGETS}) == 1, f"the compilers disagree on {name}: {n}"
    N = "REJ" if n["rv"] is None else "ok"
    flag = ""
    if L == "REJ" and N == "ok": flag = "  <== GAP"; fails += 1
    elif L == "ok" and N == "REJ": flag = "  (narrow)"; narrow += 1
    elif L == "ok" and N == "ok" and not all(n[t[0]] == lv for t in TARGETS): flag = f"  <== MEANING lean={lv} nano={n}"; fails += 1
    print(f"lean={L:3} nano={N:3} :: {name}{flag}")
print(f"widen_probe: {len(P)} probes on {' '.join(t[0] for t in TARGETS)}, {fails} FAIL, {narrow} narrow")
sys.exit(1 if fails else 0)
