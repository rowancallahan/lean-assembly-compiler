#!/usr/bin/env python3
"""fuzz_syntax.py: differential fuzz of the syntax extensions (SYNTAX_EXP.md): trivia (comments, docstrings, attributes,
namespace/section/open/end, private) and `match`.  UNPROVEN test glue.
Each case is a random program, generated as an AST and rendered twice:
  NEW = with `match`, random trivia, some hex / binary / octal numerals, `_` digit separators and some CR LF line ends (what the new compiler must accept), compiled by the NEW B2 / NEW native-ARM compiler;
  OLD = trivia stripped, `match` desugared by hand exactly as DsSpec.ds does, compiled by MAIN's B2 / native-ARM compiler.
Checks (a) code bytes NEW == OLD (RISC-V and A64), or, where `match` gives other code than the `if` chain, equal outputs of both, and run outputs
RISC-V == A64 on random inputs (QEMU); exit 1 on a MISMATCH or when nano accepts under 85 % of the valid programs;
(b) the outputs equal Lean's own `#eval` of NEW; (c) mutants (token edits, broken comments/attributes, missing or
redundant match arms, layout edits: a dedented body line or an argument glued to its function): if the new compiler accepts one, Lean must accept it with the same outputs (never miscompiled).
G5: N_G5 recursive fuel-loop programs from templates (deep, shallow, out of fuel, buffer / pair results), checked RISC-V == A64
and (lean_check.py) against Lean.
usage: fuzz_syntax.py DIR SEED N_VALID N_MUTANT [N_G5 = $NG or 40]   (DIR holds B2_new.bin B2_main.bin GA_new.bin GA_main.bin shim_rv shim_arm)"""
import os, random, subprocess, sys, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
from multiprocessing import Pool

D, SEED, NV, NM = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
NG = int(sys.argv[5]) if len(sys.argv) > 5 else int(os.environ.get("NG", "40"))   # G5 recursive programs
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
LITS = [0, 1, 2, 3, 5, 7, 10, 48, 57, 65, 97, 255, 256, 1000, 18446744073709551615]
OPS = ["+", "-", "*", "&&&", "|||", "<<<", ">>>", "^^^", "/", "%"]
# an unparenthesized chain `a op b op c ...`: both compilers must parse it with Lean's precedence (the Lean copy is the oracle)

# ---------------- AST: ("lit",n) ("var",v) ("bin",op,a,b) ("if",cmp,a,b,t,e) ("let",v,val,body) ("call",f,[args])
#                       ("match",scrut,arms,catch) arms=[(lit,body)] catch=("wild",body)|("var",v,body)
#                       ("pmatch",e1,e2,p,q,body)
class G:
    def __init__(s, rng): s.r = rng; s.n = 0
    def pin(s, e, vs):
        """make e UInt64-typed for Lean; into let/match bodies, since nano rejects a `let` (or a lowered match) as an operand"""
        if typed(e): return e
        t = e[0]
        if t == "let": return e[:3] + (s.pin(e[3], vs),)
        if t == "pmatch": return e[:5] + (s.pin(e[5], vs),)
        if t == "match":
            c = e[3]; return e[:3] + (("wild", s.pin(c[1], vs)) if c[0] == "wild" else (c[0], c[1], s.pin(c[2], vs)),)
        return ("bin", "+", e, ("bin", "*", ("var", vs[0]), ("lit", 0)))
    def fresh(s, p="v"): s.n += 1; return f"{p}{s.n}"
    def amt(s, d, vs, defs, nm):
        """a shift amount (VAR_SHIFT): any operand; Lean shifts by the amount mod 64, so 64, 65, 2^64-1 are included"""
        r = s.r; k = r.random()
        if k < 0.3: return ("lit", r.randrange(64))
        if k < 0.45: return ("lit", r.choice([0, 63, 64, 65, 127, 128, 18446744073709551615]))
        if k < 0.7 and vs: return ("var", r.choice(vs))
        return s.expr(d, vs, defs, nm, True)
    def expr(s, d, vs, defs, nm=False, op=False):
        """nm: no match inside (a scrutinee may not contain `match`, DsSpec.go).  op: an operand of an operator or a
        comparison: no `let` (nor a match, which the old rendering lowers to one) anywhere inside, which nano mostly rejects"""
        r = s.r; k = r.random()
        if nm and k >= 0.68: k = 0.3
        if op and (0.50 <= k < 0.60 or k >= 0.60 and not (k < 0.68 and defs)): k = r.choice([0.3, 0.45])
        if d <= 0 or k < 0.18:
            return ("var", r.choice(vs)) if vs and r.random() < 0.6 else ("lit", r.choice(LITS))
        if k < 0.38 and r.random() < 0.35:
            es, ops = [s.expr(d - 2, vs, defs, nm, True)], []
            for _ in range(r.randint(2, 4)):
                op = r.choice(OPS); ops.append(op)
                es.append(s.amt(d - 2, vs, defs, nm) if op in ("<<<", ">>>") else
                          ("lit", 0) if op in ("/", "%") and r.random() < 0.3 else s.expr(d - 2, vs, defs, nm, True))
            for j, o in enumerate(ops):   # a shift binds tightest: its left operand must type it (Lean and nano)
                if o in ("<<<", ">>>"): es[j] = s.pin(es[j], vs)
            if not typed(("chain", es, ops)): es[0] = s.pin(es[0], vs)
            return ("chain", es, ops)
        if k < 0.38:
            op, a, b = r.choice(OPS), s.expr(d - 1, vs, defs, nm, True), s.expr(d - 1, vs, defs, nm, True)
            if op in ("<<<", ">>>"): b = s.amt(d - 1, vs, defs, nm)
            if op in ("/", "%") and r.random() < 0.3: b = ("lit", 0)  # x/0 = 0, x%0 = x
            if op in ("<<<", ">>>"): a = s.pin(a, vs)   # nano refuses `3 <<< b`
            if op in ("<<<", ">>>", "&&&", "|||", "^^^") and not typed(a) and not typed(b): a = s.pin(a, vs)  # Lean: no Nat default
            return ("bin", op, a, b)
        if k < 0.50: return ("if", r.choice(["==", "<"]), s.pin(s.expr(d - 1, vs, defs, nm, True), vs), s.pin(s.expr(d - 1, vs, defs, nm, True), vs),
                             s.expr(d - 1, vs, defs, nm, op), s.expr(d - 1, vs, defs, nm, op))
        if k < 0.60:
            v = s.fresh(); return ("let", v, s.pin(s.expr(d - 1, vs, defs, nm), vs), s.expr(d - 1, vs + [v], defs, nm))
        if k < 0.68 and defs:
            f, ar = r.choice(defs); return ("call", f, [s.expr(d - 2, vs, defs, nm, op) for _ in range(ar)])
        if nm: return ("bin", "+", s.expr(d - 1, vs, defs, nm, True), s.expr(d - 1, vs, defs, nm, True))
        if k < 0.75:
            p, q = s.fresh("p"), s.fresh("q")
            return ("pmatch", s.pin(s.expr(d - 1, vs, defs, True), vs), s.pin(s.expr(d - 1, vs, defs, True), vs), p, q, s.expr(d - 1, vs + [p, q], defs))
        lits = r.sample(LITS[:12], r.randint(0, 4))
        arms = [(l, s.expr(d - 1, vs, defs, nm)) for l in lits]
        if r.random() < 0.5: c = ("wild", s.expr(d - 1, vs, defs, nm))
        else:
            v = s.fresh("w"); c = ("var", v, s.expr(d - 1, vs + [v], defs, nm))
        return ("match", s.pin(s.expr(d - 1, vs, defs, True), vs), arms, c)

def simple(e): return e[0] in ("lit", "var", "bin", "chain", "call")

def typed(e):
    """Lean infers UInt64 for e without an expected type (a literal-only term would default to Nat)"""
    t = e[0]
    if t in ("var", "call"): return True
    if t == "bin":
        if e[1] in ("<<<", ">>>"): return typed(e[2])
        return typed(e[2]) or typed(e[3])
    if t == "chain": return any(typed(x) for j, x in enumerate(e[1]) if j == 0 or e[2][j - 1] not in ("<<<", ">>>"))
    if t == "if": return typed(e[4]) or typed(e[5])
    if t == "let": return typed(e[3])
    if t == "match": return any(typed(b) for _, b in e[2]) or typed(e[3][1] if e[3][0] == "wild" else e[3][2])
    if t == "pmatch": return typed(e[5])
    return False

# ---------------- rendering to tokens.  tail: the expression may extend to the end of its context
ASC = [False]   # Lean copy only: ascribe `( e : UInt64 )` where Lean has no expected type (never shown to the compilers)
def A(toks): return ["(", "("] + toks + [")", ":", "UInt64", ")"] if ASC[0] else toks
def sep(d, k, lead):   # `_` separators as Lean's takeDigitsFn allows: runs of `_` before a digit (lead: also before the first, after 0x); not `0_…`
    return "".join(("_" * (1 + (k + j) % 2) if (k + j) % 3 == 0 and (j > 1 or (j == 1 and d[0] != "0") or (j == 0 and lead)) else "") + c
                   for j, c in enumerate(d))
def ty(e):   # `let v : UInt64 := e`: always where the number rule wants it (NUM_RULE.md: a literal-only value, an `if`, a match, a let), else every second one
    return [":", "UInt64"] if e[0] not in ("var", "call", "bin", "chain") or not typed(e) or len(str(e)) % 2 else []
def lits(e): return e[0] == "lit" or any(lits(x) if isinstance(x, tuple) else isinstance(x, list) and any(isinstance(y, tuple) and lits(y) for y in x) for x in e[1:] if x)
def lets(e, new, cnt):
    """(tokens of `let .. ;` in front, tokens of the rest) of a value: a `let` in the value of a `let` is refused by the number rule, so they stand one after another"""
    if e[0] == "let": (p, v), (q, b) = lets(e[2], new, cnt), lets(e[3], new, cnt); return p + ["let", e[1]] + ty(e[2]) + [":="] + A(v) + [";"] + q, b
    if e[0] in ("match", "pmatch"): return split(e, new, cnt)
    return [], rn(e, new, False, cnt)
def scrut(e, new, cnt):
    """the same for a scrutinee; one with a literal, a `let` or a match in it gets a typed `let` of its own, as the number rule wants"""
    p, v = lets(e, new, cnt)
    if not lits(e) and not any(t in ("let", "match") for t in v): return p, A(v)
    cnt[0] += 1; z = f"zs{cnt[0]}"; return p + ["let", z, ":", "UInt64", ":="] + A(v) + [";"], [z]
def split(e, new, cnt):
    """a match as (`let`s in front, the match itself: NEW `match`, OLD the `if` chain or the pair `let`)"""
    if e[0] == "pmatch":
        (l1, s1), (l2, s2) = scrut(e[1], new, cnt), scrut(e[2], new, cnt); pair = ["("] + s1 + [","] + s2 + [")"]
        if new: return l1 + l2, ["match"] + pair + ["with", "|", "(", e[3], ",", e[4], ")", "=>"] + rn(e[5], new, True, cnt)
        cnt[0] += 1; z = f"zq{cnt[0]}"; q, b = lets(e[5], new, cnt)
        return l1 + l2 + ["let", z, ":="] + pair + [";", "let", "(", e[3], ",", e[4], ")", ":=", z, ";"] + q, b
    _, sc, arms, c = e; cbody = c[1] if c[0] == "wild" else c[2]; pre, sc = scrut(sc, new, cnt)
    if new:
        out = ["match"] + sc + ["with"]
        for l, b in arms: out += ["|", str(l), "=>"] + rn(b, new, False, cnt)
        return pre, out + ["|", "_" if c[0] == "wild" else c[1], "=>"] + rn(cbody, new, True, cnt)
    cnt[0] += 1; z = f"zq{cnt[0]}"; pre += ["let", z, ":", "UInt64", ":="] + sc + [";"]; out = []
    if c[0] == "var": pre += ["let", c[1], ":", "UInt64", ":=", z, ";"]
    for i, (l, b) in enumerate(arms): out += ["if", z, "==", str(l), "then"] + rn(b, new, False, cnt) + ["else"]
    return pre, out + rn(cbody, new, True, cnt)
def rn(e, new, tail, cnt):
    t = e[0]
    if t == "lit":   # NEW: some literals as hex (0x / 0X, either case), binary, octal numerals and with `_` separators, the same number token
        h = (e[1] * 7 + len(str(e[1]))) % 3
        if new and e[1] % 7 == 3:   # binary / octal (0b 0B 0o 0O), some with `_`
            d, pre = (f"{e[1]:b}", "0b" if e[1] % 4 < 2 else "0B") if e[1] % 2 else (f"{e[1]:o}", "0o" if e[1] % 4 < 2 else "0O")
            return [pre + (sep(d, e[1], True) if e[1] % 3 == 0 else d)]
        if new and h == 0:
            d = f"{e[1]:x}" if e[1] % 4 < 2 else f"{e[1]:X}"
            return [("0x" if e[1] % 2 else "0X") + (sep(d, e[1], True) if e[1] % 5 < 2 else d)]
        if new and h == 1: return [sep(str(e[1]), e[1], False)]
        return [str(e[1])]
    if t == "var": return [e[1]]
    if t == "bin": return ["("] + A(rn(e[2], new, False, cnt)) + [e[1]] + A(rn(e[3], new, False, cnt)) + [")"]
    if t == "chain":
        out = ["("] + A(rn(e[1][0], new, False, cnt))
        for op, x in zip(e[2], e[1][1:]): out += [op] + A(rn(x, new, False, cnt))
        return out + [")"]
    if t == "if":
        return ["(", "if"] + A(rn(e[2], new, False, cnt)) + [e[1]] + A(rn(e[3], new, False, cnt)) + ["then"] + \
               rn(e[4], new, True, cnt) + ["else"] + rn(e[5], new, True, cnt) + [")"]
    if t == "let": p, b = lets(e, new, cnt); return ["("] + p + b + [")"]
    if t == "call":
        out = ["(", e[1]]
        for a in e[2]: out += rn(a, new, False, cnt)
        return out + [")"]
    if t in ("match", "pmatch"):
        p, m = split(e, new, cnt); last = e[5] if t == "pmatch" else e[3][-1]
        return (p + A(m) if ASC[0] and not p else ["("] + p + m + [")"]) if ASC[0] or p or not new or not (tail and simple(last)) else m

# nano rejects an operator tree (bin/chain nodes, parentheses ignored) holding both a shift and a literal or untyped
# leaf, e.g. `97 / ((c <<< 2) + i)`, also a shift inside a leaf (`if` branches, call arguments: NumSpec.reach; both sides
# of a comparison form one tree): in such a tree every shift becomes `&&&`
SH = ("<<<", ">>>")
def hasSh(e):   # a shift anywhere below (nano's NumSpec.reach)
    if not isinstance(e, tuple): return False
    if (e[0] == "bin" and e[1] in SH) or (e[0] == "chain" and any(o in SH for o in e[2])): return True
    return any(hasSh(x) if isinstance(x, tuple) else (isinstance(x, list) and any(hasSh(y) for y in x)) for x in e)
def scan(e):
    if e[0] == "bin" and e[1] in SH: return (True, False)
    ps = [e[2], e[3]] if e[0] == "bin" else e[1]
    sh, un = e[0] == "chain" and any(o in SH for o in e[2]), False
    for x in ps:
        a, b = scan(x) if x[0] in ("bin", "chain") else (hasSh(x), x[0] == "lit" or not typed(x))
        sh, un = sh or a, un or b
    return sh, un
def strip(e):   # every shift below becomes `&&&`
    if not isinstance(e, tuple): return e
    if e[0] == "bin": return ("bin", "&&&" if e[1] in SH else e[1], strip(e[2]), strip(e[3]))
    if e[0] == "chain": return ("chain", [strip(x) for x in e[1]], ["&&&" if o in SH else o for o in e[2]])
    return tuple(strip(x) if isinstance(x, tuple) else ([strip(y) for y in x] if isinstance(x, list) else x) for x in e)
def deshift(e):
    if not isinstance(e, tuple): return e
    if e[0] in ("bin", "chain") and all(scan(e)): e = strip(e)
    if e[0] == "if" and all(scan(("chain", [e[2], e[3]], ["+"]))): e = e[:2] + (strip(e[2]), strip(e[3])) + e[4:]  # a comparison is one tree
    return tuple(deshift(x) if isinstance(x, tuple) else ([deshift(y) for y in x] if isinstance(x, list) else x) for x in e)

def program(rng):
    g = G(rng); defs = []; out = []
    for i in range(rng.randint(1, 4)):
        ar = rng.choice([1, 2]); ps = ["a", "b"][:ar]; name = f"g{i}"
        body = deshift(g.expr(rng.randint(1, 5), ps, defs))
        out.append((name, ps, body)); defs.append((name, ar))
    # the byte function: h (c i : UInt64), using the helpers
    hb = deshift(g.expr(rng.randint(2, 5), ["c", "i"], defs))
    out.append(("h", ["c", "i"], hb))
    return out

LOOP = ["def", "f", ":", "Nat", "→", "List", "UInt8", "→", "UInt64", "→", "List", "UInt8", "→", "List", "UInt8", "\n",
        "|", "0", ",", "x", ",", "i", ",", "o", "=>", "o", "\n",
        "|", "n", "+", "1", ",", "x", ",", "i", ",", "o", "=>", "f", "n", "x", "(", "i", "+", "1", ")",
        "(", "put", "o", "(", "h", "(", "rd", "x", "i", ")", "i", ")", ")", "\n",
        "def", "m", "(", "x", ":", "List", "UInt8", ")", ":", "List", "UInt8", ":=", "f", "(", "len'", "x", ")", "x", "0", "[", "]", "\n"]

def deftoks(name, ps, body, new):
    return ["def", name, "("] + ps + [":", "UInt64", ")", ":", "UInt64", ":="] + rn(body, new, True, [0]) + ["\n"]

WORDS = ["match", "with", "|", "=>", "def", "let", "end", "open", "x", "if", "(", ")", "--", "@[", "]", "_", "λ", "é", "0"]
def bcomment(rng, d=0):
    parts = [rng.choice(WORDS) for _ in range(rng.randint(0, 4))]
    if d < 2 and rng.random() < 0.3: parts.insert(rng.randint(0, len(parts)), bcomment(rng, d + 1))
    return "/- " + " ".join(parts) + " -/"
def trivia(rng):
    k = rng.random()
    if k < 0.35: return "-- " + " ".join(rng.choice(WORDS + ["/-", "-/"]) for _ in range(rng.randint(0, 4))) + "\n"
    if k < 0.75: return bcomment(rng)
    return "\n"

def render_new(rng, prog, ns, rate):
    """text of NEW: def-level trivia + token-level trivia"""
    # the frame rule (SYNTAX_EXP.md): scopes open before every def and close after the last; `open` is rejected
    lines = [f"/-! fuzz program -/", f"namespace {ns}"]
    sec = rng.random() < 0.5
    if sec: lines.append("section")
    isec = 0   # unnamed sections opened between definitions (FE_TRIVIA: a `section` / `end` line where a command starts)
    for name, ps, body in prog:
        if isec and rng.random() < 0.3: lines.append("end"); isec -= 1
        if rng.random() < 0.15: lines.append("section"); isec += 1
        mods = []
        if rng.random() < 0.3:   # docstrings: the text begins directly after the opener (Lean 4.37), so a comment in it does not hide the closer
            w = rng.choice([x for x in WORDS if "-" not in x and "/" not in x])
            mods.append(rng.choice(["/-- " + w + " -/", "/-- -- " + w + " -/", "/-- /- " + w + " -/ -- -/",
                                    "/--\n -- " + w + "\n " + w + " /- " + w + " -/ -/", "/---/", "/-- " + w + " -- -/"]))
        if rng.random() < 0.3: mods.append(rng.choice(["@[inline]", "@[inline, noinline]", "@[noinline]",
            "@[specialize]", "@[specialize, inline]", "@[specialize, noinline, inline]", "@[ noinline , inline , specialize , specialize ]"]))
        if rng.random() < 0.3: mods.append("private")
        toks = deftoks(name, ps, body, True)
        s = []; inarm = 0
        for tk in toks:
            s.append(tk)
            if tk == "|": inarm = 1
            elif inarm == 1 and tk == "=>": inarm = 2
            elif inarm == 2: inarm = 0
            if tk != "\n" and rng.random() < rate:
                tv = trivia(rng)
                s.append(bcomment(rng) if inarm and (tv.endswith("\n")) else tv)
        # Lean's offside rule: after a line break, indent past every `match` / `|` column seen so far in the def
        # (columns count from the line start, the modifiers' prefix included; nano ignores columns: a known gap, TRUST.md)
        pre = " ".join(mods) + ("\n" if mods and rng.random() < 0.5 else " ")
        txt, col, hi = "", len(pre) - pre.rfind("\n") - 1, 0
        for piece in s:
            if txt and not txt.endswith("\n"): txt += " "; col += 1
            if piece in ("match", "|"): hi = max(hi, col)
            txt += piece
            col = len(txt) - txt.rfind("\n") - 1 if "\n" in piece else col + len(piece)
            if txt.endswith("\n") and piece != "\n" or piece == "\n":
                pass
            if txt.endswith("\n"):
                txt += " " * (hi + 2); col = hi + 2
        lines.append(pre + txt)
    if isec and rng.random() < 0.5: lines.append("end"); isec -= 1
    lines.append(" ".join(LOOP))
    lines += ["end"] * isec
    if sec: lines.append("end")
    if rng.random() < 0.8: lines.append(f"end {ns}")
    t = "\n".join(lines) + "\n"
    return t.replace("\n", "\r\n") if rng.random() < 0.3 else t   # some NEW texts with CR LF line ends

def render_lean(prog, ns):
    """the Lean copy of NEW for #eval: the same program without trivia, with type ascriptions"""
    ASC[0] = True
    try: body = "\n".join(" ".join(deftoks(n, p, b, True)) for n, p, b in prog)
    finally: ASC[0] = False
    return f"namespace {ns}L\n{body}\n" + " ".join(LOOP) + f"\nend {ns}L\n"

def render_old(prog):
    return "\n".join(" ".join(deftoks(n, p, b, False)) for n, p, b in prog) + "\n" + " ".join(LOOP) + "\n"

# ---------------- running
def comp(compiler, arm, src):
    sh = f"{D}/shim_arm" if arm else f"{D}/shim_rv"
    return RC.compiled(["qemu-aarch64" if arm else "qemu-riscv64", sh, f"{D}/{compiler}"], src.encode()) or b""
def run(code, arm, inp, tmp):
    fn = f"{tmp}.{'a' if arm else 'r'}.bin"; open(fn, "wb").write(code)
    sh = f"{D}/shim_arm" if arm else f"{D}/shim_rv"
    st, out = RC.run(["qemu-aarch64" if arm else "qemu-riscv64", sh, fn], inp)
    return out, f"status {st}, {len(out)} output bytes"

def inputs(rng): return [b"", bytes(rng.randrange(256) for _ in range(5)), bytes(rng.randrange(256) for _ in range(40))]

def case_valid(i):
    rng = random.Random(SEED * 1000003 + i)
    prog = program(rng); ns = f"Fz{i}"
    new = render_new(rng, prog, ns, rng.choice([0.0, 0.1, 0.3])); old = render_old(prog)
    tmp = f"{D}/w/v{i}"
    rn_, ro = comp("B2_new.bin", False, new), comp("B2_main.bin", False, old)
    an, ao = comp("GA_new.bin", True, new), comp("GA_main.bin", True, old)
    r = {"i": i, "kind": "valid", "ns": ns, "src": new, "lsrc": render_lean(prog, ns)}
    if not ro: r["res"] = "old-rejects"; return r          # generator produced something the old compiler rejects
    if not rn_:   # refused without the trivia too: the number rule refuses the `match` form (narrow, allowed); else the trivia are to blame
        plain = "\n".join(" ".join(deftoks(*d, True)) for d in prog) + "\n" + " ".join(LOOP) + "\n"
        r["res"] = "MISMATCH new-rejects" if comp("B2_new.bin", False, plain) else "narrow"; return r
    if not an or not ao: r["res"] = "MISMATCH a64-rejects"; return r
    r["twin"] = rn_ == ro and an == ao   # False: `match` is compiled better than its hand-written `if` chain; then the outputs decide
    outs = []
    for inp in inputs(rng):
        o1, s1 = run(rn_, False, inp, tmp); o2, s2 = run(an, True, inp, tmp)
        if (o1, s1) != (o2, s2): r["res"] = f"MISMATCH rv-vs-a64 {s1} {s2}"; return r
        if not r["twin"] and (run(ro, False, inp, tmp + "o"), run(ao, True, inp, tmp + "o")) != ((o1, s1), (o2, s2)): r["res"] = f"MISMATCH output of the twin {s1}"; return r
        outs.append([list(inp), s1, list(o1)])
    r["res"] = "ok"; r["outs"] = outs; return r

def mutate(rng, prog, ns):
    k = rng.random()
    if k < 0.15:
        return render_new(rng, prog, ns, 0.1) + rng.choice(["/- unterminated", "/- a /- b -/", "@[inline", "-/"]), "nolean"
    if k < 0.27:   # Lean-quirk trivia (doc openers, `open … in`, attribute contents) before a def or inside a body
        text = render_new(rng, prog, ns, 0.1).split("\n")
        idx = [j for j, l in enumerate(text) if l.startswith(("def g", "def h", "/--", "@[", "private"))]
        if idx:
            j = rng.choice(idx)
            if rng.random() < 0.3 and ":=" in text[j]:
                text[j] = text[j].replace(":=", rng.choice([":= open Nat in", ":= open Nat in\n", ":= open Nat\n in"]), 1)
            else:
                text.insert(j, rng.choice(["/-- d -/ /-- e -/", "@[inline] @[reducible]", "private @[inline]", "@[inline] /-- d -/",
                    "private private", "/-- d -/ /-! m -/", "@[noinline]", "@[simp]", "@[inline,]", "@[ inline , reducible ]",
                    "/-- -- x -/", "/-- -- x -/\n y -/", "/-- --/", "/-- /- x -/ -- -/\n -/", "/--/ x -/", "/-! /- a -/ -- b -/\n c -/",
                    "/-- /--/ -/ -/", "/-- /-! q -/ -/", "/- /-- x -/ -/", "open Nat in", "open Nat -- c", "open Nat.Foo",
                    "namespace A.B", "@[inline -- ]\n]", "@[x.y]", "@[simp, inline]", "@[ inline ]", "/-- \r\n-- x -/\n y -/",
                    "@[reducible, reducible]", "@[reducible , inline , reducible]", "@[inline, inline]", "@[inline, reducible, inline]",
                    "@[specialize]", "@[simp, simp]", "@[noinline, inline]", "@[specialize, reducible, reducible]", "@[always_inline]",
                    "@[macro_inline]", "@[simp ←]", "@[specialize x]", "@[simpl]", "@[local simp]", "section", "end", "section\nend",
                    "section\nsection\nend", "section X", "end\nsection", "protected", "namespace Zq1"]))
        return "\n".join(text), "lean"
    if k < 0.35:   # break a match: drop the catch-all arm or add an arm after it (re-render from the AST)
        def walk(e):
            if e[0] == "match":
                return ("bad", e[1], e[2], e[3]) if rng.random() < 0.5 else e
            return e
        def dropc(e):
            if isinstance(e, tuple):
                if e[0] == "match" and rng.random() < 0.6:
                    if rng.random() < 0.5: return ("matchnc", dropc(e[1]), [(l, dropc(b)) for l, b in e[2]])
                    return ("matchx", dropc(e[1]), [(l, dropc(b)) for l, b in e[2]], e[3])
                return tuple(dropc(x) if isinstance(x, tuple) else ([dropc(y) if isinstance(y, tuple) else y for y in x] if isinstance(x, list) else x) for x in e)
            return e
        prog2 = [(n, p, dropc(b)) for n, p, b in prog]
        return render_new(rng, prog2, ns, 0.1), "lean"
    if k < 0.47:   # layout (LaySpec R1-R3, W): dedent a body line, or glue an argument `(` to the term before it
        text = render_new(rng, prog, ns, 0.1).split("\n")
        body = [j for j, l in enumerate(text) if l.startswith(" ") and l.strip()]
        if body and rng.random() < 0.6:
            j = rng.choice(body); l = text[j]; ind = len(l) - len(l.lstrip(" "))
            text[j] = " " * rng.randrange(0, ind) + l.lstrip(" ")
        else:
            cands = [(j, q) for j, l in enumerate(text) for q in range(1, len(l)) if l.startswith(" (", q) and l[q - 1] not in " (,"]
            if cands:
                j, q = rng.choice(cands); text[j] = text[j][:q] + text[j][q + 1:]
        return "\n".join(text), "lean"
    # token-level: edit one token of one def body (namespace lines untouched)
    text = render_new(rng, prog, ns, 0.0).split("\n")
    idx = [j for j, l in enumerate(text) if l.lstrip().startswith(("def g", "def h", "private", "@[", "/--")) and ":=" in l]
    if not idx: return "\n".join(text), "lean"
    j = rng.choice(idx); toks = text[j].split(" ")
    p = rng.randrange(len(toks)); m = rng.random()
    if m < 0.3: del toks[p]
    elif m < 0.5: toks.insert(p, toks[p])
    elif m < 0.7 and p + 1 < len(toks): toks[p], toks[p + 1] = toks[p + 1], toks[p]
    else: toks.insert(p, rng.choice(["match", "with", "|", "=>", "_", "(", ")", "3", ",", "end", "x", "@[x]",
                                     "/-- d -/", "@[inline]", "private", "/-! m -/", "@[inline] private", "/-- d -/ @[reducible]",
                                     "@[reducible, inline]", "@[inline reducible]", "@[]", "open Nat", "namespace Q", "section"]))
    text[j] = " ".join(toks)
    return "\n".join(text), "lean"

# extra renderings used only by mutants
_rn = rn
def rn(e, new, tail, cnt):
    if e[0] in ("matchnc", "matchx"):
        out = ["(", "match"] + rn(e[1], new, False, cnt) + ["with"]
        for l, b in e[2]: out += ["|", str(l), "=>"] + rn(b, new, False, cnt)
        if e[0] == "matchx":
            c = e[3]; cb = c[1] if c[0] == "wild" else c[2]
            out += ["|", "_" if c[0] == "wild" else c[1], "=>"] + rn(cb, new, False, cnt) + ["|", "3", "=>", "0"]
        return out + [")"]
    return _rn(e, new, tail, cnt)

def case_mut(i):
    rng = random.Random(SEED * 7919 + i + 10 ** 9)
    prog = program(rng); ns = f"Mu{i}"
    src, mode = mutate(rng, prog, ns)
    rn_ = comp("B2_new.bin", False, src)
    r = {"i": i, "kind": "mut", "ns": ns, "src": src, "mode": mode}
    if not rn_: r["res"] = "rejected"; return r
    if mode == "nolean": r["res"] = "MISMATCH accepted-broken-trivia"; return r
    an = comp("GA_new.bin", True, src); tmp = f"{D}/w/m{i}"
    if not an: r["res"] = "MISMATCH a64-rejects"; return r
    outs = []
    for inp in inputs(rng):
        o1, s1 = run(rn_, False, inp, tmp); o2, s2 = run(an, True, inp, tmp)
        if (o1, s1) != (o2, s2): r["res"] = "MISMATCH rv-vs-a64"; return r
        outs.append([list(inp), s1, list(o1)])
    r["res"] = "accepted"; r["outs"] = outs; return r

# ---------------- G5: recursive fuel loops (non-tail self-calls), from templates with random constants / operators / fuel
G5OPS = ["+", "-", "*", "&&&", "|||", "^^^", "/", "%"]
def g5_program(rng, ns):
    k = lambda: rng.choice(LITS); op = lambda: rng.choice(G5OPS)
    small = lambda: rng.choice([0, 1, 2, 3, 5, 8, 11])            # fuel: 0/1/2 run out of fuel early (zero arm)
    t = rng.randrange(7)
    if t == 0:   # tree recursion (fib-like), word result
        d = f"def r : Nat → UInt64 → UInt64\n  | 0, a => {k()}\n  | n + 1, a => if a < 2 then {k()} else r n (a - 1) {op()} r n (a - 2)"
        mb = f"put [] (r {small()} (rd x 0 &&& 15))"
    elif t == 1:   # deep linear recursion (depth up to the fuel), word result
        f = rng.choice([50, 400, 3000])
        d = f"def r : Nat → UInt64 → UInt64\n  | 0, a => {k()}\n  | n + 1, a => if a == 0 then {k()} else r n (a - 1) {op()} a"
        mb = f"put (put [] (r {f} (rd x 0 + {rng.choice([0, 100, 2500])}))) (r {small()} 3)"
    elif t == 2:   # buffer result, the input as a state
        d = (f"def r : Nat → List UInt8 → Buf → UInt64 → Buf\n  | 0, x, b, a => bpush b {k()}\n"
             f"  | n + 1, x, b, a => if a < len x then bpush (r n x b (a + 1)) (rd x a {op()} a) else b")
        mb = f"let b := r {rng.choice([0, 3, 50])} x bnew {rng.choice([0, 1])}; put (put (put [] (bsize b)) (bget b 0)) (bget b (bsize b - 1))"
    elif t == 3:   # pair result
        d = (f"def r : Nat → UInt64 → UInt64 × UInt64\n  | 0, a => (a, {k()})\n"
             f"  | n + 1, a => let (u, v) := r n (a + {rng.choice([1, 3])}); (v, u {op()} v)")
        mb = f"let (u, v) := r {small() + rng.choice([0, 20])} (rd x 1); put (put [] u) v"
    elif t == 4:   # tail and non-tail self-calls in one arm
        d = (f"def r : Nat → UInt64 → UInt64 → UInt64\n  | 0, a, s => s {op()} {k()}\n"
             f"  | n + 1, a, s => if a == 0 then s else if (a &&& 1) == 0 then r n (a >>> 1) (s + 1) else r n (a - 1) s {op()} {k()}")
        mb = f"put [] (r {rng.choice([2, 10, 70])} (rd x 0 + rd x 1) {k()})"
    elif t == 5:   # self-call in a let value, a call argument and an if condition
        d = (f"def h (u : UInt64) : UInt64 := u {op()} {k()}\n"
             f"def r : Nat → UInt64 → UInt64\n  | 0, a => a\n"
             f"  | n + 1, a => let q := r n (a >>> 1); if r n (q &&& 7) < {rng.choice([3, 100])} then h (r n q) else q {op()} a")
        mb = f"put [] (r {rng.choice([0, 2, 6, 9])} (rd x 2))"
    else:          # several self-calls in one expression, a word state and the input
        d = (f"def r : Nat → List UInt8 → UInt64 → UInt64\n  | 0, x, a => rd x a\n"
             f"  | n + 1, x, a => (r n x (a + 1) {op()} r n x (a + 2)) {op()} rd x a")
        mb = f"put [] (r {rng.choice([0, 1, 4, 7])} x 0)"
    return f"namespace {ns}\n{d}\ndef m (x : List UInt8) : List UInt8 := {mb}\nend {ns}\n"

def case_g5(i):
    rng = random.Random(SEED * 104729 + i + 2 * 10 ** 9)
    ns = f"Gf{i}"; src = g5_program(rng, ns); tmp = f"{D}/w/g{i}"
    r = {"i": i, "kind": "g5", "ns": ns, "src": src}
    rv, a = comp("B2_new.bin", False, src), comp("GA_new.bin", True, src)
    if not rv: r["res"] = "MISMATCH g5-rejected"; return r
    if not a: r["res"] = "MISMATCH g5-a64-rejects"; return r
    outs = []
    for inp in inputs(rng):
        o1, s1 = run(rv, False, inp, tmp); o2, s2 = run(a, True, inp, tmp)
        if (o1, s1) != (o2, s2): r["res"] = f"MISMATCH g5 rv-vs-a64 {s1} {s2}"; return r
        outs.append([list(inp), s1, list(o1)])
    r["res"] = "ok"; r["outs"] = outs; return r

if __name__ == "__main__":
    os.makedirs(f"{D}/w", exist_ok=True)
    with Pool(int(os.environ.get("JOBS", "4"))) as pool:
        res = pool.map(case_valid, range(NV), chunksize=8) + pool.map(case_mut, range(NM), chunksize=8) + pool.map(case_g5, range(NG), chunksize=4)
    json.dump(res, open(f"{D}/res_{SEED}.json", "w"))
    from collections import Counter
    print(Counter(r["res"].split(" ")[0] if r["res"].startswith("MISMATCH") else r["res"] for r in res))
    for r in res:
        if r["res"].startswith("MISMATCH"): print(r["i"], r["kind"], r["res"]); print(r["src"][:600]); break
    ok = sum(r["kind"] == "valid" and r["res"] == "ok" for r in res); print(f"valid programs accepted: {ok} of {NV}, code unlike the twin's: {sum(r.get('twin') is False for r in res)}")
    assert NV < 10 or ok >= 0.85 * NV, "too many programs refused: the set tests little"
    if any(r["res"].startswith("MISMATCH") for r in res): sys.exit(1)
