#!/usr/bin/env python3
"""widen_probe.py DIR : the front-end widenings (keep_round1_frontnarrow; let ascription, FE_ASCRIBE.md) vs REAL Lean.  Every probe is elaborated by Lean
(Prelude inlined, plain `lean`, with `#eval m` on a fixed input) and compiled by B2 (RISC-V) and GA_arm (native A64)
under qemu, and by N_x86 (native x86-64; main_checks X86=1) when DIR has N_x86.bin and shim_x86.  FAIL (exit 1): nano accepts a text Lean rejects (GAP), or nano's output differs from Lean's `#eval`
(MEANING).  Lean-valid texts nano rejects are listed as narrow (allowed).  DIR holds B2.bin GA_arm.bin shim_rv shim_arm (and N_x86.bin shim_x86).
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
 # type ascription on a let (FE_ASCRIBE.md): `let v : UInt64 := E ;` is compiled as `let v := E ||| 0 ;`
 ("asc: typed value", M("let a : UInt64 := rd x 0 ; put [ ] a")),
 ("asc: numeral, used with a typed operand", M("let a : UInt64 := 5 ; put [ ] ( a + rd x 0 )")),
 ("asc: numeral 300, a put argument", M("let a : UInt64 := 300 ; put [ ] a")),
 ("asc: largest numeral", M("let a : UInt64 := 0xFFFFFFFFFFFFFFFF ; put [ ] ( ( a + rd x 0 ) >>> 56 )")),
 ("asc: shift value", M("let a : UInt64 := rd x 0 <<< 3 ; put [ ] a")),
 ("asc: operator tree, ||| inside", M("let a : UInt64 := rd x 0 ||| rd x 1 + 2 * 3 ; put [ ] a")),
 ("asc: if value", M("let a : UInt64 := if rd x 0 == 7 then 1 else 2 ; put [ ] a")),
 ("asc: if value, typed branches", M("let a : UInt64 := if rd x 0 < 7 then rd x 1 else rd x 2 ; put [ ] a")),
 ("asc: let value, both ascribed", M("let a : UInt64 := let b : UInt64 := rd x 0 ; b + 1 ; put [ ] a")),
 ("asc: let value, outer ascribed only", M("let a : UInt64 := let b := rd x 0 ; b + 1 ; put [ ] a")),
 ("asc: let value, inner ascribed only", M("let a := let b : UInt64 := rd x 0 ; b + 1 ; put [ ] a")),
 ("asc: two lets in a row", M("let a : UInt64 := rd x 0 ; let b : UInt64 := a * a ; put ( put [ ] a ) b")),
 ("asc: plain let between", M("let a : UInt64 := rd x 0 ; let b := a + 1 ; let c : UInt64 := b + a ; put [ ] c")),
 ("asc: inside parentheses", M("put [ ] ( let a : UInt64 := rd x 1 ; a + 1 )")),
 ("asc: in if branches", M("if rd x 0 == 7 then let a : UInt64 := 1 ; put [ ] a else let b : UInt64 := rd x 1 ; put [ ] b")),
 ("asc: call value, def with ascribed lets", "def g ( a b : UInt64 ) : UInt64 := let c : UInt64 := a * b ; let d : UInt64 := c - 1 ; d &&& 255\n\n" + M("let r : UInt64 := g ( rd x 0 ) ( rd x 1 ) ; put [ ] r")),
 ("asc: in a fuel loop", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => let b : UInt64 := a + 1 ; f n b\n\n" + M("put [ ] ( f 3 ( rd x 0 ) )")),
 ("asc: in match arms", "def g ( a : UInt64 ) : UInt64 := match a with\n  | 7 => let b : UInt64 := 70 ; b + a\n  | _ => let c : UInt64 := a ; c\n\n" + M("put ( put [ ] ( g ( rd x 0 ) ) ) ( g ( rd x 2 ) )")),
 ("asc: match value in parentheses (narrow)", M("let a : UInt64 := ( match rd x 0 with | 7 => 1 | _ => 2 ) ; put [ ] a")),
 ("asc: pair let after an ascribed let", M("let a : UInt64 := rd x 0 ; let ( b , c ) := ( a , a + 1 ) ; put ( put [ ] b ) c")),
 ("asc: no spaces", M("let a:UInt64:=rd x 0;put [] a")),
 ("asc: numeral, only compared (narrow: nano needs a UInt64 use)", M("let a : UInt64 := 5 ; if a == 5 then put [ ] 1 else [ ]")),
 ("asc: numeral, compared with a typed value", M("let a : UInt64 := 5 ; if a < rd x 0 then put [ ] 1 else [ ]")),
 ("asc reject: literal left of a shift (Lean rejects it with the ascription too)", M("let a : UInt64 := 7 + ( rd x 0 <<< 3 ) ; put [ ] a")),
 ("asc: Nat let (narrow)", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("let k : Nat := 3 ; put [ ] ( f k ( rd x 0 ) )")),
 ("asc: UInt8 let 300 (narrow: no UInt8)", M("let a : UInt8 := 300 ; put [ ] ( rd x 0 )")),
 ("asc: Buf let (narrow)", M("let b : Buf := bnew ; put [ ] ( bsize b )")),
 ("asc: List UInt8 let (narrow)", M("let o : List UInt8 := put [ ] 1 ; put o 2")),
 ("asc: pair pattern with a type (narrow)", M("let ( a , b ) : UInt64 × UInt64 := ( rd x 0 , rd x 1 ) ; put [ ] ( a + b )")),
 ("asc: parenthesised type (narrow)", M("let a : ( UInt64 ) := rd x 0 ; put [ ] a")),
 ("asc reject: Buf value at UInt64", M("let a : UInt64 := bnew ; put [ ] 1")),
 ("asc reject: list value at UInt64", M("let a : UInt64 := [ ] ; put [ ] 1")),
 ("asc reject: put value at UInt64", M("let a : UInt64 := put [ ] 1 ; put [ ] 1")),
 ("asc reject: pair value at UInt64", M("let a : UInt64 := ( 5 , rd x 0 ) ; put [ ] 1")),
 ("asc reject: ascribed slot as fuel", "def f : Nat → UInt64 → UInt64\n  | 0 , a => a\n  | n + 1 , a => f n ( a + 1 )\n\n" + M("let k : UInt64 := 3 ; put [ ] ( f k ( rd x 0 ) )")),
 ("asc reject: used as a Buf", M("let a : UInt64 := rd x 0 ; put [ ] ( bsize a )")),
 ("asc reject: used as a list", M("let a : UInt64 := rd x 0 ; put a 1")),
 ("asc reject: if with a Buf branch", M("let a : UInt64 := if rd x 0 == 7 then bnew else 2 ; put [ ] 1")),
 ("asc reject: if with a list else-branch", M("let a : UInt64 := if rd x 0 == 7 then 1 else [ ] ; put [ ] 1")),
 ("asc reject: inner let body a Buf", M("let a : UInt64 := let b := bnew ; b ; put [ ] 1")),
 ("asc reject: no value", M("let a : UInt64 := ; put [ ] 1")),
 ("asc reject: = for :=", M("let a : UInt64 = 5 ; put [ ] a")),
 ("asc reject: no type", M("let a : := 5 ; put [ ] a")),
 ("asc reject: unknown type", M("let a : UInt65 := 5 ; put [ ] a")),
 ("asc reject: two types", M("let a : UInt64 : UInt64 := 5 ; put [ ] a")),
 ("asc reject: missing ; (next def)", "def g ( a : UInt64 ) : UInt64 := let b : UInt64 := a\n\n" + M("put [ ] ( g 1 )")),
 ("asc reject: stray ; after the body", M("let a : UInt64 := rd x 0 ; put [ ] a ;")),
 ("asc reject: value closes a parenthesis", M("( let a : UInt64 := rd x 0 ) ; put [ ] 1")),
 ("asc reject: input at UInt64", M("let a : UInt64 := x ; put [ ] 1")),
 ("asc: an explicit ||| 0 is the same program", M("let a := rd x 0 ||| 0 ; put [ ] a")),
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
