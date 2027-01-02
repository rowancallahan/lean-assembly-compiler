#!/usr/bin/env python3
"""layout_probe.py DIR : Lean's layout (offside) rules vs nano.  Every probe is elaborated by REAL Lean (Prelude inlined,
plain `lean`) and compiled by B2 (RISC-V, qemu-riscv64 + shim) and by GA_arm (native A64, qemu-aarch64 + shim).
GAP = nano accepts a text Lean rejects (a strictness bug): exit 1 on any GAP.  NARROW = Lean accepts, nano rejects
(allowed: nano is a strict subset), listed for information.  The probes cover LaySpec's rules (Nano/Lexer/LaySpec.lean):
R1 checkColGt of arguments against the positions of their paren depth (declaration, let, first arm `|`), R2 the arms'
many1Indent, R3 an arm's right-hand side checkColGe, W checkWsBefore of an argument; and Lean-valid layouts nano keeps.
DIR holds B2.bin GA_arm.bin shim_rv shim_arm.  UNPROVEN test glue."""
import os, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
D = sys.argv[1]
R = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
M = 'def m ( x : List UInt8 ) : List UInt8 := put [ ] ( g ( rd x 0 ) )'
H = 'def h ( a : UInt64 ) : UInt64 := a'
H2 = 'def h2 ( a b : UInt64 ) : UInt64 := a'
G = 'def g ( a : UInt64 ) : UInt64 :='
F = 'def f : Nat → UInt64 → UInt64'
P = [
 # Lean rejects (R1: an argument at or left of a saved position of its depth)
 ("R1 app arg at col 0", f"{H}\n\n{G} h\na\n\n{M}\n"),
 ("R1 app arg at an indented def's col", f"  {H}\n\n  {G} h\n  a\n\n{M}\n"),
 ("R1 prim arg at col 0", f"def g ( a : UInt64 ) : UInt64 := a\n\ndef m ( x : List UInt8 ) : List UInt8 := put [ ]\n( g ( rd x 0 ) )\n"),
 ("R1 let value arg at the let's col", f"{H}\n\n{G}\n  let y := h\n  a ;\n  y\n\n{M}\n"),
 ("R1 let value arg left of the let", f"{H}\n\n{G}\n    let y := h\n  a ;\n    y\n\n{M}\n"),
 ("R1 let value: operand left of the let, its arg at the let's col", f"{H}\n\n{G}\n    let y :=\n  h a ;\n    y\n\n{M}\n"),
 ("R1 second arg at the let's col", f"{H2}\n\n{G}\n  let y := h2 a\n  a ;\n  y\n\n{M}\n"),
 ("R1 let in parens, arg left of the let", f"{H}\n\n{G} ( let y := h\n a ; y )\n\n{M}\n"),
 ("R1 let in an arm, value arg at the let's col", f"{H}\n\n{G}\n  match a with\n  | 1 =>\n    let y := h\n    a ;\n    y\n  | _ => 3\n\n{M}\n"),
 ("R1 arm rhs arg at the first | col", f"{H}\n\n{G}\n  match a with\n    | 1 => h\n    a\n    | _ => 3\n\n{M}\n"),
 ("R1 arm rhs arg left of the first |", f"{H}\n\n{G}\n  match a with\n    | 1 => h\n   a\n    | _ => 3\n\n{M}\n"),
 ("R1 nested match rhs arg between the |s", f"{H}\n\n{G}\n  match a with\n  | 1 => ( match a with\n          | 2 => h\n        a\n          | _ => 6 )\n  | _ => 3\n\n{M}\n"),
 ("R1 fuel arm rhs arg at the first | col", f"{H}\n\n{F}\n  | 0 , a => h\n  a\n  | n + 1 , a => f n a\n\n{G} f 3 a\n\n{M}\n"),
 ("R1 match scrutinee arg at col 0", f"{H}\n\n{G} match h\na with\n  | _ => 3\n\n{M}\n"),
 ("R1 doc comment indented, def at col 0, arg at col 2", f"{H}\n\n    /-- d -/\n{G} h\n  a\n\n{M}\n"),
 ("R1 attribute indented, def at col 0, arg at col 2", f"{H}\n\n   @[inline]\n{G} h\n  a\n\n{M}\n"),
 ("R1 private def at col 2, arg at col 1", f"{H}\n\n  private {G} h\n a\n\n{M}\n"),
 # Lean rejects (R2: an arm left of its match's first |)
 ("R2 arm | left of the first |", f"{G} match a with | 1 => 2\n | _ => 3\n\n{M}\n"),
 ("R2 arm | at col 0", f"{G}\n  match a with\n  | 1 => 2\n| _ => 3\n\n{M}\n"),
 ("R2 arm inside parens, left", f"{G} ( match a with   | 1 => 2\n | _ => 3 )\n\n{M}\n"),
 ("R2 nested match arms", f"{G} match a with | 1 => ( match a with | 2 => 2\n | _ => 4 ) | _ => 3\n\n{M}\n"),
 ("R2 fuel arm | left of the first", f"{F}\n  | 0 , a => a\n | n + 1 , a => f n a\n\n{G} f 3 a\n\n{M}\n"),
 # Lean rejects (R3: an arm's right-hand side left of the first |)
 ("R3 arm rhs at col 0", f"{G} match a with | 1 =>\n2 | _ => 3\n\n{M}\n"),
 ("R3 arm rhs left of |", f"{G}\n  match a with\n    | 1 =>\n   2\n    | _ => 3\n\n{M}\n"),
 ("R3 arm rhs `if` left of |", f"{G}\n  match a with\n    | 1 =>\n   if a < 2 then 2 else 3\n    | _ => 3\n\n{M}\n"),
 ("R3 fuel arm rhs left of |", f"{F}\n  | 0 , a =>\n a\n  | n + 1 , a => f n a\n\n{G} f 3 a\n\n{M}\n"),
 # Lean rejects (W: an argument touching the previous term)
 ("W h(a)", f"{H}\n\n{G} h(a)\n\n{M}\n"),
 ("W h2 a(a)", f"{H2}\n\n{G} h2 a(a)\n\n{M}\n"),
 ("W rd x(0)", "def g ( a : UInt64 ) : UInt64 := a\n\ndef m ( x : List UInt8 ) : List UInt8 := put [ ] ( g ( rd x(0) ) )\n"),
 ("W put [ ](g ..)", "def g ( a : UInt64 ) : UInt64 := a\n\ndef m ( x : List UInt8 ) : List UInt8 := put [ ](g ( rd x 0 ))\n"),
 ("W (h a)a", f"{H}\n\n{G} (h a)a\n\n{M}\n"),
 # Lean accepts (nano should too, or is NARROW)
 ("ok: operator at col 0", f"{G} a\n+ 1\n\n{M}\n"),
 ("ok: else at col 0", f"{G} if a < 1 then 2\nelse 3\n\n{M}\n"),
 ("ok: then at col 0", f"{G} if a < 1\nthen 2 else 3\n\n{M}\n"),
 ("ok: fuel-def arm at col 0", f"{F}\n| 0 , a => a\n| n + 1 , a => f n a\n\n{G} f 3 a\n\n{M}\n"),
 ("ok: app arg at col 0 inside parens", f"{H}\n\n{G} ( h\na )\n\n{M}\n"),
 ("ok: arm | right of the first", f"{G} match a with\n | 1 => 2\n   | _ => 3\n\n{M}\n"),
 ("ok: let body at the let's col", f"{H}\n\n{G}\n  let y := h\n    a ;\n  y\n\n{M}\n"),
 ("ok: arm rhs on the next line, indented", f"{G}\n  match a with\n  | 1 =>\n    2\n  | _ => 3\n\n{M}\n"),
 ("ok: arm rhs at the | col", f"{G}\n  match a with\n  | 1 =>\n  2\n  | _ => 3\n\n{M}\n"),
 ("ok: (a)+(a)", f"{G} (a)+(a)\n\n{M}\n"),
 ("ok: (rd x 0) touching )", "def g ( a : UInt64 ) : UInt64 := a\n\ndef m ( x : List UInt8 ) : List UInt8 := put [ ] ( g (rd x 0) )\n"),
 ("ok: put []", "def g ( a : UInt64 ) : UInt64 := a\n\ndef m ( x : List UInt8 ) : List UInt8 := put [] (g ( rd x 0 ))\n"),
 ("ok: def body on the next line at col 0", f"{G}\na\n\n{M}\n"),
 ("ok: else at the let's col", f"{G}\n  let y := if a < 1 then 2\n  else 3 ;\n  y\n\n{M}\n"),
 ("ok: operator line at the let's col", f"{G}\n  let y := a\n  + 1 ;\n  y\n\n{M}\n"),
 ("ok: operator line, then an arg right of the let", f"{H}\n\n{G}\n    let y := a\n  + h a ;\n    y\n\n{M}\n"),
 ("ok: comment between an arg and its function h/- c -/(a)", f"{H}\n\n{G} h/- c -/(a)\n\n{M}\n"),
 ("ok: inner let as a let value on the let's col", f"{G}\n  let h1 :=\n  let j := a ;\n    j ;\n  h1\n\n{M}\n"),
 ("ok: match in a let value closed by ;", f"{G}\n  let c := match a with\n    | 97 => 65\n    | _ => 66 ;\n  c + 1\n\n{M}\n"),
 # pipeline operators (FE-PIPE): `<|` `$` `|>` are operators for the layout; `|>` at a line start is not a match arm
 ("pipe R1 arg at col 0 after <|", f"{H}\n\n{G} h <| h\na\n\n{M}\n"),
 ("pipe R1 arg at col 0 after $", f"{H}\n\n{G} h $ h\na\n\n{M}\n"),
 ("pipe R1 arg of the |> function at col 0", f"{H2}\n\n{G} a |> h2\na\n\n{M}\n"),
 ("pipe R1 let value: arg after <| at the let's col", f"{H}\n\n{G}\n  let y := h <| h\n  a ;\n  y\n\n{M}\n"),
 ("pipe R1 arm rhs arg after |> at the first | col", f"{H2}\n\n{G}\n  match a with\n    | 1 => a |> h2\n    a\n    | _ => 3\n\n{M}\n"),
 ("pipe R2 arm | left of the first, after a |> arm", f"{H}\n\n{G} match a with | 1 => a |> h\n | _ => 3\n\n{M}\n"),
 ("pipe R3 arm rhs with <| left of |", f"{H}\n\n{G}\n  match a with\n    | 1 =>\n   h <| a\n    | _ => 3\n\n{M}\n"),
 ("pipe W a |> h2 a(a)", f"{H2}\n\n{G} a |> h2 a(a)\n\n{M}\n"),
 ("pipe W h <| h(a)", f"{H}\n\n{G} h <| h(a)\n\n{M}\n"),
 ("pipe ok: <| RHS at col 0", f"{H}\n\n{G} h <|\na\n\n{M}\n"),
 ("pipe ok: <| at col 0", f"{H}\n\n{G} h\n<| a\n\n{M}\n"),
 ("pipe ok: |> at col 0", f"{H}\n\n{G} a\n|> h\n\n{M}\n"),
 ("pipe ok: |> function at col 0", f"{H}\n\n{G} a |>\nh\n\n{M}\n"),
 ("pipe ok: <| RHS at the let's col", f"{H}\n\n{G}\n  let y := h <|\n  a ;\n  y\n\n{M}\n"),
 ("pipe ok: <| RHS left of the let", f"{H}\n\n{G}\n    let y := h <|\n  a ;\n    y\n\n{M}\n"),
 ("pipe ok: |> function left of the let", f"{H}\n\n{G}\n    let y := a |>\n  h ;\n    y\n\n{M}\n"),
 ("pipe ok: <| RHS application left of the let, its arg right", f"{H}\n\n{G}\n    let y := h <|\n  h\n      a ;\n    y\n\n{M}\n"),
 ("pipe R1 <| RHS application left of the let, its arg at the let's col", f"{H}\n\n{G}\n    let y := h <|\n  h\n    a ;\n    y\n\n{M}\n"),
 ("pipe ok: |> line in an arm, right of |", f"{H}\n\n{G}\n  match a with\n  | 1 => a\n    |> h\n  | _ => 3\n\n{M}\n"),
 ("pipe ok: |> line in an arm, at the | col", f"{H}\n\n{G}\n  match a with\n  | 1 => a\n  |> h\n  | _ => 3\n\n{M}\n"),
 ("pipe ok: |> line in an arm, left of |", f"{H}\n\n{G}\n  match a with\n    | 1 => a\n  |> h\n    | _ => 3\n\n{M}\n"),
 ("pipe ok: h<|(a) touching", f"{H}\n\n{G} h<|(a)\n\n{M}\n"),
 ("pipe ok: (a)|>h touching", f"{H}\n\n{G} (a)|>h\n\n{M}\n"),
 ("pipe ok: <| then a match arm line", f"{H}\n\n{G}\n  match a with\n  | 1 => h <| a\n  | _ => h $ 3\n\n{M}\n"),
]
# `have` is the same token as `let` (and the same saved position): every `let` probe again with `have`
P += [("have: " + n, __import__("re").sub(r"\blet\b", "have", t)) for n, t in P if " let " in t]
pre = open(f"{R}/Nano/Main/Prelude.lean").read()
T = tempfile.mkdtemp()
lean = os.path.expanduser("~/.elan/bin/lean")
gaps = narrow = 0
# the valid texts nano is known to refuse; a refusal of any other one FAILS (else a compiler that refuses everything would pass)
KNOWN = {p + "ok: " + n for p in ("", "have: ") for n in ("else at the let's col", "inner let as a let value on the let's col", "match in a let value closed by ;")}
assert KNOWN <= {n for n, _ in P}
for i, (name, src) in enumerate(P):
    open(f"{T}/p{i}.lean", "w").write(pre + f"\nnamespace P{i}\n{src}\nend P{i}\n")
    out = subprocess.run([lean, f"{T}/p{i}.lean"], capture_output=True, text=True)
    L = "REJ" if "error" in out.stdout + out.stderr else "ok"
    n = {}
    for tag, q, b in (("rv", "qemu-riscv64", "shim_rv"), ("arm", "qemu-aarch64", "shim_arm")):
        comp = f"{D}/B2.bin" if tag == "rv" else f"{D}/GA_arm.bin"
        r = RC.compiled([q, f"{D}/{b}", comp], src.encode())
        n[tag] = "ok" if r else "REJ"
    assert n["rv"] == n["arm"], f"RV and A64 compilers disagree on {name}"
    flag = ""
    if L == "REJ" and n["rv"] == "ok": flag = "  <== GAP"; gaps += 1
    elif L == "ok" and n["rv"] == "REJ" and name in KNOWN: flag = "  (narrow)"; narrow += 1
    elif L == "ok" and n["rv"] == "REJ": flag = "  <== REJECTED (a supported form)"; gaps += 1
    print(f"lean={L:3} nano={n['rv']:3} :: {name}{flag}")
print(f"layout_probe: {len(P)} probes, {gaps} GAP, {narrow} narrow")
sys.exit(1 if gaps else 0)
