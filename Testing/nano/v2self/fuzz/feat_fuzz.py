#!/usr/bin/env python3
"""feat_fuzz.py DIR SEED N [FEATS] [NMUT] : independent differential fuzz of the round-1 front-end features vs REAL Lean
(Testing/notes/FUZZ_FEATURES.md).  UNPROVEN test glue; reads no compiler source, Lean is the only oracle.
NANORUN=path of the interpreter run/nanorun (built from nanorun.c) replaces qemu-riscv64 and shim_rv (RISC-V only);
LEAN=path of lean when it is not ~/.elan/bin/lean.
FEATS (comma list, default all): base cmp prop pipe letnl match shift u32 asc fuel trivia nn uop nam fun lit mix
  prop   the conditions of cmp written with = ≠ ≤ ≥ ∧ ∨ ¬ (PropSpec), a few with both styles or without blanks
  cmp    comparisons > >= <= != (and the unicode forms), && || !, parenthesised conditions, unparenthesised precedence
  pipe   <| $ |>            letnl  newline-separated lets          match  or-patterns, multi-scrutinee scalar match
  shift  variable shift amounts (amounts >= 64 included)           u32    UInt32 arithmetic and conversions
  asc    type ascription    fuel   fuel-loop spellings / fuel expressions      trivia  comments, sections, attributes
  nn     `->` for the arrow, `have` for `let` (keep_round1_nntriage)
  uop    prefix operators `-e`, `~~~e` on any operand, literal ones too (keep_round1_feunary; also in lit)
  nam    the operators' names `UInt64.add a b` (rarely `a.add b`, rejected), and `max a b`, `min a b` (keep_round1_feunary; also in lit)
  fun    defs written with `fun` / `λ` or with equations (Testing/notes/FE_FUN.md), and wrong forms of them
  lit    literal-only operands (`3 - 5`, `2^64-1 + 1`, `7 / 0`, nested, parenthesised, a let's) wherever an expression is
         allowed, with the conditions of cmp, the forms of match, pipe and fun: a Nat in Lean where no UInt64 meets it
  dense  (not in the default list) one short def full of small literals and operators over UInt64, pairs and triples, all
         features at once, whose result tells a Nat from a UInt64; only the programs nano accepts go to Lean, so thousands
         of programs take minutes: `feat_fuzz.py DIR SEED 5000 dense 1000`
  mix    all of the above but u32 and lit in one program, each def drawn again until nano accepts it (at least half of the
         programs must be accepted: asserted);  base = none (the generator's own sanity check)
For each feature N programs are generated.  Every program is compiled by the nano compilers in DIR (B2.bin under
shim_rv / qemu-riscv64; GA_arm.bin under shim_arm / qemu-aarch64 and N_x86.bin under shim_x86 when DIR has them) and
elaborated by Lean (Prelude inlined; PRELUDE env or this checkout's).  Verdicts:
  nano rejects                      -> counted as skipped (a feature that has not landed: not a failure)
  nano accepts, Lean rejects        -> STRICT   (nano's language must be a subset of Lean's)
  nano accepts, outputs != #eval m  -> VALUE    (a wrong desugar / miscompile; every target, every input)
  the compilers disagree on accept  -> TARGETS
Strictness: NMUT (default N) mutants per feature of the nano-accepted programs (token edits, layout edits); a mutant
nano accepts gets the same two checks (Lean alone, no namespace wrapper).  Findings are shrunk (lines, then tokens) and
written to DIR/findings/.  Exit 1 on any finding.  Results: DIR/feat_SEED.json."""
import json, os, random, re, subprocess, sys, zlib
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../run")); import runcode as RC   # accept / reject / crash
from multiprocessing import Pool

D, SEED, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
ALLF = ["base", "cmp", "prop", "pipe", "letnl", "match", "shift", "u32", "asc", "fuel", "trivia", "nn", "uop", "nam", "fun", "lit", "mix"]
OPT = ["dense"]   # by name only
FEATS = sys.argv[4].split(",") if len(sys.argv) > 4 and sys.argv[4] != "all" else ALLF
NMUT = int(sys.argv[5]) if len(sys.argv) > 5 else N
assert all(f in ALLF + OPT for f in FEATS), FEATS
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "../../../.."))
PRE = open(os.environ.get("PRELUDE", f"{ROOT}/Nano/Main/Prelude.lean")).read()
U32P = "def toU32" in PRE
LEAN = os.environ.get("LEAN", os.path.expanduser("~/.elan/bin/lean"))
JOBS = int(os.environ.get("JOBS", "4"))
TARGETS = [("rv", ["qemu-riscv64"], "shim_rv", "B2.bin")]
if os.path.exists(f"{D}/GA_arm.bin") and os.path.exists(f"{D}/shim_arm"): TARGETS.append(("arm", ["qemu-aarch64"], "shim_arm", "GA_arm.bin"))
if os.path.exists(f"{D}/N_x86.bin") and os.path.exists(f"{D}/shim_x86"): TARGETS.append(("x86", [], "shim_x86", "N_x86.bin"))
NANORUN = os.environ.get("NANORUN")
if NANORUN: TARGETS = [("rv", [], "B2.bin", "B2.bin")]
for _, _, sh, cc in TARGETS: assert os.path.exists(f"{D}/{sh}") and os.path.exists(f"{D}/{cc}"), (sh, cc)
T = f"{D}/ff_{SEED}"; os.makedirs(T, exist_ok=True); os.makedirs(f"{D}/findings", exist_ok=True)

M64 = (1 << 64) - 1
EDGE = [0, 1, 2, 3, 7, 31, 32, 63, 64, 65, 255, 256, 1 << 31, (1 << 32) - 1, 1 << 32, (1 << 63) - 1, 1 << 63, M64 - 1, M64]
LITS = [0, 1, 2, 3, 5, 7, 8, 31, 32, 63, 64, 65, 255, 256, 65535, 4294967295, 4294967296, 9223372036854775808, M64]
NAMES = ["add", "sub", "mul", "div", "mod", "land", "lor", "xor", "shiftLeft", "shiftRight"]
def inputs(rng, feat=""):
    """6 inputs of 24 bytes = three little-endian words a b c (plus one short input: reads past the end give 0)"""
    ins = [[0] * 24, [5, 0, 0, 0, 0, 0, 0, 0, 3]]
    for _ in range(4):
        ws = [rng.choice(EDGE) if rng.random() < 0.6 else rng.getrandbits(rng.choice([6, 8, 33, 64])) for _ in range(3)]
        if feat == "lit": ws = [rng.choice([0, 0, 1]), rng.choice([0, 0, 1]), rng.choice([0, 1, M64])]   # the patterns of its matches
        ins.append([b for v in ws for b in v.to_bytes(8, "little")])
    return ins

# ------------------------------------------------------------------ generator
# 7 of 8 lets of the features without `asc` have a written type (the number rule refuses some without one: NUM_RULE.md); no random draw
typ = lambda v, e: ' : UInt64' if zlib.crc32((v + e).encode()) & 7 else ''
PROP = {"==": "=", "!=": "≠", "<=": "≤", ">=": "≥", "&&": "∧", "||": "∨", "!": "¬"}
def respell(t, pick=lambda: True):
    """the operators of a condition in their propositional spelling (PropSpec), each if pick()"""
    return re.sub(r"\|\|\||&&&|==|!=|<=|>=|&&|\|\||!", lambda m: PROP[m[0]] if m[0] in PROP and pick() else m[0], t)
class Gen:
    def __init__(s, rng, F, ty="UInt64"):
        s.r, s.F, s.n, s.ty, s.helpers, s.loop = rng, set(F), 0, ty, [], None
        s.litv = set()   # lit: the let variables with a literal-only value
    def on(s, f, p): return f in s.F and s.r.random() < p
    def fresh(s, p="v"): s.n += 1; return f"{p}{s.n}"
    def lit(s):
        v = s.r.choice(LITS)
        if s.on("asc", 0.05): return f"({v} : {s.ty})"
        return str(v)
    def litx(s, d, par=True):
        """a literal-only expression (par: atomic, in parentheses)"""
        r = s.r; n = lambda: str(r.choice([0, 1, 1, 2, 3, 5, 7, 4294967296, 1 << 63, M64 - 1, M64]))
        if s.on("uop", 0.2): e = r.choice(["-", "~~~"]) + s.litx(d - 1); return f"({e})" if par else e
        if s.on("nam", 0.05): return f"({r.choice(['max', 'min'])} {n()} {n()})"
        if s.on("nam", 0.1): return f"(UInt64.{r.choice(NAMES)} {s.litx(d - 1)} {s.litx(d - 1)})"
        if d <= 0 or r.random() < 0.15: return n()
        k = r.random()
        if k < 0.1: return f"(if {s.litx(d - 1)} {r.choice(['==', '<'])} {s.litx(d - 1)} then {s.litx(d - 1, False)} else {s.litx(d - 1, False)})"
        if k < 0.6: e = r.choice(["3 - 5", f"{M64} + 1", "4294967296 * 4294967296", "7 / 0", "7 % 0", "2 - 3 + 1", f"({M64} + 2) / 2", "0 - 1", "5 ^^^ 3", "6 &&& 3"])
        else: e = f"{s.litx(d - 1)} {r.choice(['+', '-', '*', '-', '/', '%', '|||'])} {s.litx(d - 1)}"
        return f"({e})" if par or r.random() < 0.2 else e
    def islit(s, e): return all(w in s.litv or w in ("if", "then", "else") for w in re.findall(r"[A-Za-z_]\w*", e))
    def atom(s, vs):
        if s.on("lit", 0.05): return s.litx(2)
        return s.r.choice(vs) if s.r.random() < 0.8 else s.lit()
    def op(s):   # lit: no shifts (a literal let next to a shift: known gap, feat_hand/base_gaps.txt)
        return s.r.choice(["+", "-", "*", "&&&", "|||", "^^^", "/", "%"] + ([] if "lit" in s.F else ["<<<", ">>>"]) + ["+", "-", "*"])
    def rhs(s, o, d, vs):
        r = s.r
        if o in ("<<<", ">>>"):
            if s.on("shift", 0.85): return s.term(d - 1, vs) if r.random() < 0.8 else str(r.choice([64, 65, 127, 128, 200, 1 << 32, M64]))
            return str(r.randrange(64))
        if o in ("/", "%") and r.random() < 0.2: return "0"
        return s.term(d - 1, vs)
    def call(s, d, vs):
        """an application without outer parentheses (None: no helper)"""
        r = s.r
        if s.loop and r.random() < 0.25: return f"{s.loop} {r.randrange(7)} {s.term(d - 1, vs)} {s.term(d - 1, vs)}"
        if not s.helpers: return None
        h, ar = r.choice(s.helpers)
        return h + "".join(" " + s.term(d - 1, vs) for _ in range(ar))
    def pipe(s, d, vs):
        """a pipeline expression without outer parentheses (None: no helper)"""
        r = s.r
        if not s.helpers: return None
        h, ar = r.choice(s.helpers)
        fn = h + "".join(" " + s.term(d - 1, vs) for _ in range(ar - 1))
        k = r.random()
        arg = s.expr(d - 1, vs) if r.random() < 0.7 else (s.pipe(d - 1, vs) or s.expr(d - 1, vs))
        if k < 0.35: return f"{fn} <| {arg}"
        if k < 0.6: return f"{fn} $ {arg}"
        if k < 0.9: return f"{arg} |> {fn}"
        return f"{arg} |> {fn} |> {fn}" if ar == 1 else f"{arg} |> {fn}"
    def term(s, d, vs):
        """an atomic operand: an atom or something in parentheses"""
        r = s.r
        if s.on("uop", 0.2 if len(s.F) < 8 else 0.05): return f"({s.pre(True)}{s.term(d - 1, vs)})"
        if s.on("nam", 0.15 if len(s.F) < 8 else 0.03):   # one-token operands, mostly
            a, b = (s.atom(vs) if r.random() < 0.99 else s.term(d - 1, vs) for _ in range(2))
            return f"({s.pre(True) if r.random() < 0.1 else ''}{r.choice(['max', 'min'])} {a} {b})"   # `-max a b`: nano rejects it
        if s.on("nam", 0.35 if len(s.F) < 8 else 0.04):   # rarely `a.add b` (nano rejects it); rare in mix: narrow
            f = "UInt64." if r.random() < 0.997 else (r.choice(vs) if r.random() < 0.97 else s.term(d - 1, vs)) + "."
            return f"({s.pre(True) if r.random() < 0.1 else ''}{f}{r.choice(NAMES)}{' ' + s.term(d - 1, vs) if f == 'UInt64.' else ''} {s.term(d - 1, vs)})"
        if d <= 0 or r.random() < 0.3: return s.atom(vs)
        k = r.random()
        if k < 0.4: return f"({s.expr(d - 1, vs, True)})"
        if k < 0.55: return f"(if {s.cond(d - 1, vs)} then {s.expr(d - 1, vs)} else {s.expr(d - 1, vs)})"
        if k < 0.75:
            c = s.call(d, vs)
            return f"({c})" if c else s.atom(vs)
        if k < 0.85 and "pipe" in s.F:
            c = s.pipe(d, vs)
            return f"({c})" if c else s.atom(vs)
        if 0.87 < k < 0.9 and "asc" in s.F: return f"({s.expr(d - 1, vs)} : {s.ty})"
        if 0.92 < k < 0.93 and "match" in s.F: return "(" + s.match(d - 1, vs, None) + ")"
        if 0.945 < k < 0.95 and "letnl" in s.F:
            v = s.fresh(); e = s.expr(d - 1, vs); return f"(let {v}{typ(v, e) if s.ty == 'UInt64' else ''} := {e}; {s.expr(d - 1, vs + [v])})"
        if s.ty == "UInt32" and k < 0.99:
            a, b = [t if not re.fullmatch(r"\d+", t) else r.choice(vs) for t in (s.term(d - 1, vs), s.term(d - 1, vs))]
            if U32P and r.random() < 0.9:   # the branch's prelude conversions (keep_round1_uint32: toU32 / toU64)
                return r.choice([f"(toU32 (toU64 {a} * toU64 {b} >>> 32))", f"(toU32 (toU64 {a} + toU64 {b}))", f"(toU32 (toU64 {a} * toU64 {b} + 4294967296))",
                                 f"(toU32 ((toU64 {a} <<< 32) / (toU64 {b} + 1)))", f"(toU32 (toU64 {a} - 1))"])
            return r.choice([f"({a}.toUInt64 * {b}.toUInt64 >>> 32).toUInt32", f"({a}.toUInt64 + {b}.toUInt64).toUInt32",
                             f"(({a}.toUInt64 <<< 32) / ({b}.toUInt64 + 1)).toUInt32", f"(UInt64.toUInt32 (UInt32.toUInt64 {a} - 1))"])
        return s.atom(vs)
    def expr(s, d, vs, chain=False):
        """an expression that may be an unparenthesised operator chain or application"""
        r = s.r
        if s.on("lit", 0.05): return s.litx(2, False)
        if d <= 0: return s.atom(vs)
        k = r.random()
        if k < 0.25 and not chain: return s.term(d, vs)
        if k < 0.33:
            c = s.call(d, vs)
            if c: return c
        if k < 0.38 and "pipe" in s.F and not chain:
            c = s.pipe(d, vs)
            if c: return c
        prev = out = s.pre(True) + s.term(d - 1, vs)
        for _ in range(1 if r.random() < 0.6 else r.randint(2, 4)):
            o = s.op()
            if o in ("<<<", ">>>") and re.fullmatch(r"\(?\d+\)?", prev) and r.random() < 0.95: o = "+"   # Lean: a literal shifted is a Nat
            prev = s.rhs(o, d, vs); out += f" {o} {s.pre(o not in ('<<<', '>>>'))}{prev}"
        return out
    def pre(s, neg):
        """uop: a prefix operator or nothing (neg: `-` may stand here; Lean has none after a shift or `~~~`)"""
        if not s.on("uop", 0.35 if len(s.F) < 8 else 0.08): return ""
        if s.r.random() < 0.02: neg = not neg
        return s.r.choice(["-", "-", "- ", "- -", "-~~~", "~~~", "~~~"] if neg else ["~~~", "~~~~~~"])
    def cond(s, d, vs, k=None):
        """a condition; `prop`: the outermost one, with the conditions inside its operands, in the propositional spelling"""
        if k is not None or not s.on("prop", 0.9 if len(s.F) < 8 else 0.4): return s.cond0(d, vs, k)
        c = respell(s.cond0(d, vs, None), (lambda: True) if s.r.random() < 0.9 else lambda: s.r.random() < 0.5)
        return re.sub(r" ([=≠≤≥∧∨]) ", r"\1", c) if s.r.random() < 0.1 else c
    def cond0(s, d, vs, k):
        r = s.r
        if "cmp" not in s.F: return f"{s.expr(d - 1, vs)} {r.choice(['==', '<'])} {s.expr(d - 1, vs)}"
        if k is None: k = r.choice([0, 0, 1, 1, 2, 3])
        if k <= 0 or r.random() < 0.3:
            x = r.random()
            if x < 0.01: return r.choice(["true", "false", f"{s.atom(vs)} < {s.atom(vs)} < {s.atom(vs)}", f"{s.atom(vs)} == {s.atom(vs)} == {s.atom(vs)}",
                                          s.atom(vs), f"decide ({s.atom(vs)} < {s.atom(vs)})"])
            o = r.choice(["==", "<", ">", ">=", "<=", "!="] * 25 + ["≠", "≤", "≥"])
            c = f"{s.expr(d - 1, vs)} {o} {s.expr(d - 1, vs)}"
            return f"({c})" if r.random() < 0.3 else c
        x = r.random()
        if x < 0.35: return f"{s.cond(d, vs, k - 1)} && {s.cond(d, vs, k - 1)}"
        if x < 0.7: return f"{s.cond(d, vs, k - 1)} || {s.cond(d, vs, k - 1)}"
        if x < 0.72: return f"{s.cond(d, vs, k - 1)} {r.choice(['∧', '∨'])} {s.cond(d, vs, k - 1)}"
        if x < 0.93:
            c = s.cond(d, vs, k - 1); sp = " " if r.random() < 0.2 else ""
            bang = "¬" if r.random() < 0.05 else "!"
            return f"{bang}{sp}({c})" if r.random() < 0.6 else f"{bang}{sp}{c}"
        return f"({s.cond(d, vs, k - 1)})"
    def define(s, f, ps, d):
        """a def of the scalar parameters ps; feature `fun`: its last parameters moved into the type, with a `fun` or equations"""
        r = s.r; T = s.ty
        if not s.on("fun", 0.85): return f"def {f} ({' '.join(ps)} : {T}) : {T} :=\n  {s.tail(d, ps, '  ')}\n"
        k = r.randint(1, len(ps)); named, late = ps[:-k], ps[-k:]
        arrows = k if r.random() < 0.97 else r.choice([k - 1, k + 1])   # a wrong number of arrows
        head = f"def {f}" + (f" ({' '.join(named)} : {T})" if named else "") + " :" + f" {T} →" * arrows + f" {T}"
        x = r.random()
        if x < 0.55:   # fun
            groups, i = [], 0
            while i < k:
                j = r.randint(1, k - i); g = " ".join(v if r.random() < 0.95 else "_" for v in late[i:i + j]); i += j
                groups.append(g if r.random() < 0.6 else f"({g} : {T if r.random() < 0.97 else r.choice(['Nat', 'Buf', f'({T})', 'UInt8'])})")
            fn, ar = r.choice(["fun", "fun", "λ"]), r.choice(["=>", "=>", "↦"]); out = fn
            for i, g in enumerate(groups): out += f" {g}" + (f" {ar} {r.choice(['fun', 'λ'])}" if i + 1 < len(groups) and r.random() < 0.3 else "")
            sep = r.choice([" ", "\n  "])
            return f"{head} :={sep}{out} {ar}\n    {s.tail(d, ps, '    ')}\n"
        pre = head + (r.choice([" := fun", " :=\n  fun"]) if r.random() < 0.25 else "")
        bar = r.choice(["\n  | ", "\n  | ", "\n| ", "\n    | "]); ind = " " * (len(bar) - 3) + "  "
        if x < 0.7 or k > 2:   # one clause of names
            return f"{pre}{bar}{', '.join(v if r.random() < 0.9 else '_' for v in late)} =>\n{ind}{s.tail(d, ps, ind)}\n"
        pl = [0, 0, 1] if "lit" in s.F else [0, 1, 2, 3, 5, 7, 255, 256, M64]; seen, out = set(), pre
        for _ in range(r.randint(0, 4)):
            p = tuple(str(r.choice(pl)) if k == 1 or r.random() < 0.7 else "_" for _ in range(k))
            if p in seen and r.random() < 0.95: continue
            seen.add(p); alt = f" | {r.choice(pl)}" if k == 1 and r.random() < 0.15 else ""
            out += f"{bar}{', '.join(p)}{alt} => {s.expr(d - 1, named or ['7'])}"
        if r.random() < 0.97:
            if k == 2 and seen: out += f"{bar}_, _ =>\n{ind}{s.tail(d, named or ['3'], ind)}"
            else: out += f"{bar}{', '.join(late)} =>\n{ind}{s.tail(d, ps, ind)}"
        elif not seen: out += f"{bar}0 => 1"
        return out + "\n"
    def match(s, d, vs, ind):
        """a match; ind None: on one line (for parentheses)"""
        r = s.r; feat = "match" in s.F
        ns = r.choice([2, 2, 3]) if feat and r.random() < 0.4 else 1
        scr = ", ".join(s.expr(d - 1, vs) if r.random() < 0.4 else r.choice(vs) for _ in range(ns))
        if "lit" in s.F:   # a literal-only scrutinee is a Nat: no variable of the arms or of a let is one (known gap: feat_hand/base_gaps.txt)
            uv = [x for x in vs if x not in s.litv]
            ns = r.choice([1, 2, 2])
            j = r.randrange(ns); scr = ", ".join(s.litx(2, False) if i == j and r.random() < 0.6 else r.choice(uv) for i in range(ns))
        seen, arms = set(), []
        pl = [0, 1, 2, 3, 5, 7, 255, 256, M64]
        if "lit" in s.F: pl = [0, 0, 0, 1]
        for _ in range(r.randint(0, 4)):
            alts, bound = [], []
            for _ in range(r.choice([2, 2, 3]) if feat and r.random() < 0.6 else 1):
                p = tuple(str(r.choice(pl)) if (ns == 1 or r.random() < 0.75) else "_" for _ in range(ns))
                if p in seen and r.random() < 0.9: continue
                seen.add(p); alts.append(p)
            if not alts: continue
            if "lit" in s.F and ns > 1: alts = alts[:1]   # several pairs in one arm: not supported
            elif feat and ns > 1 and len(alts) == 1 and r.random() < 0.3:   # a variable in a literal arm
                j = r.randrange(ns); v = s.fresh("p"); alts = [alts[0][:j] + (v,) + alts[0][j + 1:]]; bound = [v]
            arms.append((" | ".join(", ".join(p) for p in alts), bound))
        last, bound = [], []
        for _ in range(ns):
            if r.random() < (0.95 if "lit" in s.F else 0.5): last.append("_")
            else: v = s.fresh("p"); last.append(v); bound.append(v)
        arms.append((", ".join(last), bound))
        if ind is None:
            return f"match {scr} with " + " ".join(f"| {p} => {s.expr(d - 1, vs + b)}" for p, b in arms)
        ai = ind + r.choice(["", "  ", "  "])
        out = f"match {scr} with"
        for p, b in arms:
            if r.random() < 0.6: body = " " + s.expr(d - 1, vs + b)
            elif r.random() < 0.5: body = " " + s.tail(d - 1, vs + b, ai + "  ")
            else: body = "\n" + ai + "    " + s.tail(d - 1, vs + b, ai + "    ")
            out += f"\n{ai}| {p} =>{body}"
        return out
    def tail(s, d, vs, ind):
        """an expression in tail position (extends to the end of its context), laid out at indentation ind"""
        r = s.r
        if d <= 0: return s.expr(1, vs)
        k = r.random()
        if k < 0.2: return s.expr(d, vs)
        if k < 0.5:
            v = s.fresh(); i2 = ind + "    "
            asc = (f" : {s.ty}" if r.random() < 0.95 else r.choice([" : Nat", " : UInt8", " : (UInt64)", " : Buf"])) if s.on("asc", 0.6) else ""
            val = ("\n" + i2 + s.tail(d - 1, vs, i2)) if r.random() < 0.2 else " " + s.expr(d - 1, vs)
            if s.on("letnl", 0.8): sep = "\n" + ind
            else: sep = r.choice([";\n" + ind, ";\n" + ind, "; "]) if "\n" not in val else ";\n" + ind
            kw = "have" if s.on("nn", 0.6) else "let"
            if "lit" in s.F and s.islit(val): s.litv.add(v)
            if s.ty == "UInt64" and "asc" not in s.F: asc = typ(v, val)
            return f"{kw} {v}{asc} :={val}{sep}{s.tail(d - 1, vs + [v], ind)}"
        if k < 0.75:
            c = s.cond(d, vs); i2 = ind + "  "
            if r.random() < 0.5: return f"if {c} then {s.expr(d - 1, vs)} else {s.tail(d - 1, vs, ind)}"
            return f"if {c} then\n{i2}{s.tail(d - 1, vs, i2)}\n{ind}else\n{i2}{s.tail(d - 1, vs, i2)}"
        if k < 0.92: return s.match(d, vs, ind)
        if "pipe" in s.F:
            c = s.pipe(d, vs)
            if c: return c
        return s.expr(d, vs)

RD = ("def r (x : List UInt8) (i : UInt64) : UInt64 :=\n  rd x i ||| (rd x (i + 1) <<< 8) ||| (rd x (i + 2) <<< 16) ||| (rd x (i + 3) <<< 24) |||"
      " (rd x (i + 4) <<< 32) ||| (rd x (i + 5) <<< 40) ||| (rd x (i + 6) <<< 48) ||| (rd x (i + 7) <<< 56)\n")
def WR(nil): return ("def w (x : List UInt8) (v : UInt64) : List UInt8 :=\n  put (put (put (put (put (put (put (put " + nil +
                     " v) (v >>> 8)) (v >>> 16)) (v >>> 24)) (v >>> 32)) (v >>> 40)) (v >>> 48)) (v >>> 56)\n")
TRIV = ["-- a comment", "/- a block\n   comment -/", "/- nested /- block -/ comment -/", "/-! module doc -/", "-- def z : UInt64 := 1"] * 12 + [
        "section", "section S1", "namespace N1", "open Nat", "set_option maxRecDepth 1000", "#eval 1 + 1", "example : 1 = 1 := rfl", "open Nat in"]
ATTR = ["@[inline] ", "@[noinline] ", "@[specialize] ", "@[inline, specialize] ", "private ", "/-- doc -/\n", "/-- doc\n  two lines -/\n", "@[inline]\n", "@[inline, inline] ",
        "@[noinline] ", "@[specialize] ", "@[specialize, noinline] ", "@[ specialize , noinline , inline ]\n", "@[specialize] private ", "private ", "@[inline, noinline]\n"] * 12 + ["@[simp] ", "@[reducible] ",
        "@[reducible, reducible] ", "@[simp ←] ", "@[always_inline] ", "@[irreducible] ", "@[macro_inline] ", "protected ", "@[simp 100] ", "@[local simp] ", "@[inline] @[simp] ",
        "noncomputable ", "partial ", "unsafe ", "@[semireducible] ", "@[specialize a] "]

class Dense:
    """one def f, dense in small literals: every number may be a Nat or a UInt64 in Lean, and the last expression shows which.
    Types: U (UInt64), P (a pair), T (a triple)."""
    TY = {"U": "UInt64", "P": "UInt64 × UInt64", "T": "UInt64 × UInt64 × UInt64"}
    def __init__(s, rng): s.r, s.n, s.nested, s.V = rng, 0, False, {"U": ["a", "b"], "P": ["p"], "T": []}
    def num(s): return s.r.choice("0 0 1 1 2 3 5 7 63 64 65 18446744073709551615".split())
    def us(s): return s.V["U"] + ([f"{p}.{i}" for p in s.V["P"] for i in "12"] if s.r.random() < 0.02 else [] if s.V["U"] else ["1"])
    def fresh(s):
        s.n += 1; u = s.V["U"]
        return s.r.choice(u) if s.r.random() < 0.1 and u else f"k{s.n}"
    def par(s, t): return t if re.fullmatch(r"[\w.]+|\(.*\)", t) and s.closed(t) else f"({t})"
    def closed(s, t):   # `(..)` is one group, not `(..) + (..)`
        d = 0
        for i, c in enumerate(t):
            d += (c == "(") - (c == ")")
            if d == 0 and i < len(t) - 1 and t[0] == "(": return False
        return True
    def under(s, vs, f):   # f with the variables vs (name, type) in scope
        old = {k: list(v) for k, v in s.V.items()}
        for v, t in vs:
            for k in s.V: s.V[k] = [x for x in s.V[k] if x != v]
            s.V[t].append(v)
        out = f(); s.V = old; return out
    def cond(s, d):
        r = s.r; k = r.random()
        if d > 0 and k < 0.25: return f"{s.cond(d - 1)} {r.choice(['&&', '||'])} {s.cond(d - 1)}"
        if k < 0.32: return f"!({s.cond(d - 1)})"
        a, b = ((lambda x: x) if r.random() < 0.3 else s.par)(s.e(d - 1)), s.par(s.e(d - 1))
        return f"{a} {r.choice(['<', '<', '==', '>', '>=', '<=', '!='])} {b}"
    def pat(s, k):   # patterns of k scrutinees, and the variables they bind
        r = s.r
        if k == 1 and r.random() < 0.25: return f"{s.num()} | {s.num()}", []
        ps, vs = [], []
        for _ in range(k):
            if k == 1 or r.random() < 0.7: ps.append(s.num())
            elif r.random() < 0.5: ps.append("_")
            else: s.n += 1; ps.append(f"q{s.n}"); vs.append((f"q{s.n}", "U"))
        return ", ".join(ps), vs
    def mat(s, d, body):
        r = s.r; k = r.choice([1, 1, 1, 2]); out = "match " + ", ".join(s.e(d - 1) for _ in range(k)) + " with"
        for _ in range(r.choice([0, 1, 1, 2])):
            p, vs = s.pat(k); out += f" | {p} => {s.under(vs, body)}"
        ps, vs = [], []
        for _ in range(k):
            if r.random() < 0.5: ps.append("_")
            else: s.n += 1; ps.append(f"q{s.n}"); vs.append((f"q{s.n}", "U"))
        return out + f" | {', '.join(ps)} => {s.under(vs, body)}"
    def let(s, d, body, sep="; "):
        r = s.r; ty = r.choice("UUUUUPPT"); kw = "have" if r.random() < 0.15 else "let"
        if ty != "U" and r.random() < 0.45:
            vs = []
            for t in "UU" if ty == "P" else "UP" if r.random() < 0.97 else "UUU": s.n += 1; vs.append((f"k{s.n}", t))
            return f"{kw} ({', '.join(v for v, _ in vs)}) := {s.val(ty, d)}{sep}" + s.under(vs, body)
        val = s.nest() if ty == "U" and d > 0 and r.random() < 0.3 else s.val(ty, d); v = s.fresh(); asc = f" : {s.TY[ty]}" if r.random() < 0.02 else ""
        return f"{kw} {v}{asc} := {val}{sep}" + s.under([(v, ty)], body)
    def val(s, ty, d):
        r = s.r
        if ty == "U": return s.e(d)
        k = r.random(); b = lambda: s.val(ty, d - 1)
        if d > 0 and k < 0.15: return f"if {s.cond(d - 1)} then {b()} else {b()}"
        if d > 0 and k < 0.25: return f"({s.let(d - 1, b)})"
        if d > 0 and k < 0.35: return f"({s.mat(d - 1, b)})"
        if s.V[ty] and k < (0.45 if ty == "P" else 0.55): return r.choice(s.V[ty])
        if ty == "P" and k < 0.55: return f"hp {s.par(s.e(d - 1))} {s.par(s.e(d - 1))}"
        if ty == "T" and s.V["P"] and k < 0.55: return f"({s.e(d)}, {r.choice(s.V['P'])})"
        return "(" + ", ".join(s.e(d) for _ in range(2 if ty == "P" else 3)) + ")"
    def nest(s):
        """a let whose value is a let (or match) with a match inside and a literal operand at its end: open in Lean until used"""
        r = s.r; s.n += 1; s.nested = True; j = f"k{s.n}"; m = "(" + s.mat(1, lambda: r.choice(s.us()) if r.random() < 0.7 else s.num()) + ")"
        end = s.under([(j, "U")], lambda: r.choice([f"{j} {r.choice('+-*')} {s.num()}"] * 2 + [f"{s.num()} {r.choice('+-*')} {j}", j, f"{j} + {r.choice(s.us())}"]))
        return r.choice([f"(let {j} := {m}; {end})"] * 3 + [f"{m} + {s.num()}", f"(if {s.cond(0)} then {m} else {s.num()})"])
    def e(s, d):
        r = s.r; k = r.random()
        if d <= 0 or k < 0.22: return s.num() if r.random() < 0.6 else r.choice(s.us())
        o = lambda: s.par(s.e(d - 1))
        if k < 0.55:
            ops = ["+", "-", "-", "*", "<<<", ">>>", "&&&", "|||", "^^^", "/", "%"]; out = f"{o()} {r.choice(ops)} {o()}"
            return out if r.random() < 0.8 else out + f" {r.choice(ops)} {o()}"
        if k < 0.66: return f"if {s.cond(d - 1)} then {s.e(d - 1)} else {s.e(d - 1)}"
        if k < 0.75: return "(" + s.let(d - 1, lambda: s.e(d - 1)) + ")"
        if k < 0.83: return "(" + s.mat(d - 1, lambda: s.e(d - 1)) + ")"
        if k < 0.88: return f"h {o()}"
        if k < 0.91: return f"lp {r.choice('0135')} {o()} {o()}"
        if k < 0.94: return r.choice([f"h <| {s.e(d - 1)}", f"{o()} |> h", f"h $ {s.e(d - 1)}"])
        if k < 0.945: return f"({s.e(d - 1)} : UInt64)"
        return "(" + s.e(d - 1) + ")"
    def last(s):
        r = s.r; o = lambda: s.par(s.e(1)); k = r.random()
        if k < 0.3: return f"if {s.cond(1)} then 1 else 2"
        if k < 0.45: return f"{o()} >>> 60"
        if k < (0.8 if s.nested else 0.5): return f"({r.choice(s.us())} {r.choice(['>>>', '<<<'])} {s.num()}) + {r.choice(s.us())}"   # a shift, then a let's use
        if k < 0.6: return s.mat(2, lambda: s.e(1))
        return s.e(2)
    def lets(s, k): return s.last() if k == 0 else s.let(s.r.choice([0, 1, 1, 2]), lambda: s.lets(k - 1), s.r.choice([";\n  ", ";\n  ", "\n  "]))
    def program(s):
        r = s.r; body = s.lets(r.choice([0, 1, 1, 2, 3])); U = "UInt64"
        head = r.choice([f"def f (a b : {U}) (p : {U} × {U}) : {U} :=\n  "] * 3 + [f"def f (a b : {U}) : {U} × {U} → {U} := fun p =>\n  ",
                         f"def f : {U} → {U} → {U} × {U} → {U} := fun a b p =>\n  "])
        return (RD + f"def h (a : {U}) : {U} := a * 3 - 1\ndef hp (a b : {U}) : {U} × {U} := (b - a, a)\n"
                f"def lp : Nat → {U} → {U} → {U}\n  | 0, _, s => s\n  | n + 1, a, s => lp n (a + 1) (s * 3 - a)\n"
                + head + body + "\n" + WR("o").replace("(x : List UInt8)", "(x : List UInt8) (o : List UInt8)") + "def m (x : List UInt8) : List UInt8 := w x (w x (w x [] (f (r x 0) (r x 8) (r x 8, r x 16))) (f 0 1 (r x 16, 0))) (f 64 (r x 0) (2, 1))\n"), "m"

REDRAW = os.path.getsize(f"{D}/{TARGETS[0][3]}") > 0   # expr/terms.py takes only the generators and gives empty compilers: mix is drawn once there
def accepts(src):   # by the native compiler when there is one: about 40 compiles a program
    _, qe, sh, cc = next((x for x in TARGETS if x[0] == "x86"), TARGETS[0])
    return bool(run(qe, f"{D}/{sh}", f"{D}/{cc}", src.encode(), mb=1900)[0])
def drawn(j): return program(random.Random(f"{SEED}/{j[0]}/{j[1]}"), j[0])
AGAIN = ("mix", "cmp", "prop", "trivia", "nam", "lit", "match", "asc", "fun")   # sets of which nano rejected about half or more: a rejected program tests nothing
def program(rng, feat):
    """(source text, the Lean name of the entry m).  The sets in AGAIN: a def (then the main def, then the trivia) that nano rejects is drawn again,
    up to 40 times; mix takes the longest of 4 accepted ones (the first is mostly a short one).  A program is accepted only when every def is: 1 in 20
    of mix without this.  So these sets depend on the compiler; every other feature draws once."""
    def take(mk, whole):
        if feat not in AGAIN or not REDRAW: return mk()
        ok = []
        for _ in range(40):
            d = mk()
            if accepts(whole(d)): ok.append(d)
            if len(ok) == (4 if feat == "mix" else 1): break
        return max(ok, key=lambda d: len(whole(d))) if ok else d
    use = "def m (x : List UInt8) : List UInt8 := w x (r x 0)\n"
    alone = lambda d: "\n".join(defs + [d, WR("[]"), use])
    if feat == "dense": return Dense(rng).program()
    F = set(ALLF) - {"base", "mix", "u32", "lit"} if feat == "mix" else {"lit", "cmp", "prop", "match", "pipe", "uop", "nam", "fun"} if feat == "lit" else {"cmp", "prop"} if feat == "prop" else {feat}
    ty = "UInt32" if feat == "u32" else "UInt64"
    g = Gen(rng, F, ty); r = rng; defs = [RD]
    assert feat != "mix" or not REDRAW or accepts(alone("")), "mix: nano rejects the plain frame"
    D0 = r.choice([2, 3, 3, 4]) if feat != "lit" else r.choice([1, 1, 2, 2])
    for j in range(r.choice([0, 1, 1, 2]) if feat != "lit" else r.choice([0, 0, 1])):
        ar = r.choice([1, 2]); ps = ["a", "b"][:ar]; h = f"h{j + 1}"
        defs.append(take(lambda: g.define(h, ps, D0 - 1), alone)); g.helpers.append((h, ar))
    def scalar_loop():
        z, s1 = ("| 0, _, s => s", "| n + 1, a, s") if g.on("fuel", 0.5) else ("| 0, a, s => s", "| n + 1, a, s")
        if g.on("fuel", 0.15): s1 = r.choice(["| n+1, a, s", "| .succ n, a, s", "| Nat.succ n, a, s", "| (n + 1), a, s"])
        if g.on("fuel", 0.15): z = r.choice(["| 0, _, _ => 7", "| _, _, s => s", "| 0, a, _ => a", "| 0, _, s => s + 1"])
        step = f"{s1} => f1 n (a + 1) {g.term(D0 - 1, ['a', 's'])}"
        if g.on("fuel", 0.2): step = r.choice([f"| _ + 1, a, s => {g.term(D0 - 1, ['a', 's'])}", f"| _ + 1, _, s => s", f"| n + 1, _, s => f1 n 3 {g.term(D0 - 1, ['s'])}",
                                               f"| n + 1, _, _ => f1 n 3 4", f"| _ + 1, _, _ => 9"])
        cl = [z, step] if not g.on("fuel", 0.4) else [step, z]
        return f"def f1 : Nat → {ty} → {ty} → {ty}\n  {cl[0]}\n  {cl[1]}\n"
    if r.random() < 0.3: defs.append(take(scalar_loop, alone)); g.loop = "f1"
    defs.append(take(lambda: g.define("g", ["a", "b", "c"], D0), alone))
    if "nn" in F: defs = [d.replace("→", r.choice(["->", "->", "→"])) for d in defs]
    up = U32P and r.random() < 0.9
    cv = (lambda e: f"({e})") if ty != "UInt32" else (lambda e: f"(toU32 ({e}))") if up else (lambda e: f"({e}).toUInt32")
    c = cv("r x 16")
    def byte_loop():
        fuel = "len' x"
        if g.on("fuel", 0.3): fuel = r.choice(["len' x + 1", "len' x * 2", "2 + len' x", "x.length", "len' x - 1", "(len' x)", "len' x + len' x", "5"])
        st = g.term(D0 - 1, ["s", "i", "(rd x i)"]) if ty == "UInt64" else "(s + rd x i * (i + 1))"
        cl = ["| 0, _, _, s => s" if g.on("fuel", 0.6) else "| 0, x, i, s => s", f"| n + 1, x, i, s => f2 n x (i + 1) {st}"]
        if g.on("fuel", 0.4): cl.reverse()
        d = f"def f2 : Nat → List UInt8 → UInt64 → UInt64 → UInt64\n  {cl[0]}\n  {cl[1]}\n".replace("→", "->" if g.on("nn", 0.7) else "→")
        fl = fuel if re.fullmatch(r"\d+|\(.*\)", fuel) else f"({fuel})"
        return d, cv(f"f2 {fl} x 0 (r x 16)")
    if r.random() < 0.3:
        d, c = take(byte_loop, lambda dc: "\n".join(defs + [dc[0], WR("[]"), f"def m (x : List UInt8) : List UInt8 := w x (g (r x 0) (r x 8) {dc[1]})\n"]))
        defs.append(d)
    defs.append(take(lambda: WR("([] : List UInt8)" if g.on("asc", 0.1) else "[]"), lambda d: "\n".join(defs + [d, use])))
    call = f"g {cv('r x 0')} {cv('r x 8')} {c}"
    def main_def():
        e = call
        if ty == "UInt32": e = f"(toU64 ({call}))" if up else f"({call}).toUInt64"; wc = f"w x {e}"
        else: wc = f"w x ({e})"
        if g.on("pipe", 0.6): wc = r.choice([f"w x <| {e}", f"w x $ {e}", f"{e} |> w x"])
        return f"def m (x : List UInt8) : List UInt8 := {wc}\n"
    mdef = take(main_def, lambda d: "\n".join(defs + [d]))
    if "trivia" not in F: return "\n".join(defs + [mdef]), "m"
    return take(lambda: dress(r, defs, mdef), lambda p: p[0])
def dress(r, defs, mdef):
    """comments, sections, namespaces and attributes around the defs: (source text, the Lean name of m)"""
    out, open_, ns, path = [], [], [], "m"
    wrap = r.choice(["", "", "section", "section S1", "namespace N1", "namespace Ab2"])   # around the whole program
    if wrap: out.append(wrap); ns += wrap.split()[1:] if wrap.startswith("namespace") else []
    for dd in defs + [mdef]:
        while r.random() < (0.3 if not wrap else 0.15):
            t = r.choice(TRIV)
            if (wrap or r.random() < 0.7) and t.startswith(("section", "namespace")): continue
            if t.startswith("section"): open_.append(t.split()[1] if " " in t else "")
            if t.startswith("namespace"):
                if "N1" in ns: continue
                open_.append("N1"); ns.append("N1")
            out.append(t)
        if dd is mdef: path = ".".join(ns + ["m"])
        if r.random() < 0.4: dd = r.choice(ATTR) + dd
        if r.random() < 0.2: dd = dd.rstrip("\n") + "  -- trailing\n"
        out.append(dd)
        while open_ and r.random() < 0.3:
            n_ = open_.pop(); out.append(f"end {n_}".rstrip())
            if n_ in ns: ns.remove(n_)
    while open_: out.append(f"end {open_.pop()}".rstrip())
    if wrap: out.append(("end " + " ".join(wrap.split()[1:])).rstrip())
    return "\n".join(out) + "\n", path

# ------------------------------------------------------------------ mutants (strictness)
TOK = re.compile(r"\s+|[A-Za-z_][A-Za-z0-9_'.]*|\d+|<<<|>>>|~~~|&&&|\|\|\||\^\^\^|<\||\|>|:=|=>|==|!=|<=|>=|&&|\|\||.", re.S)
POOL = ["~~~", "-", ";", "|", "=>", "fun", "λ", "↦", "→", ":=", "(", ")", ",", "then", "else", "with", "if", "let", "match", "!", "&&", "||", "<|", "|>", "$", "<=", ">=", "!=", "==", "<", ">",
        "_", "0", "64", "18446744073709551616", "≤", "≠", "≥", "+", "-", "*", "<<<", ">>>", "/", "%", "&&&", "^^^", "a", "b", "x", "1", "fun", "=", ":", "UInt64",
        "UInt32", "Nat", "[]", "¬", "∧", "∨", "true", "@", "#", ".", "..", "←", "do", "in", "where", "·", "end", "--", "/-", "-/", "\t", "\r\n", "\r", "!!", "not"]
OPSW = ["=", "≠", "≤", "≥", "∧", "∨", "+", "-", "*", "/", "%", "&&&", "|||", "^^^", "<<<", ">>>", "==", "!=", "<", ">", "<=", ">=", "&&", "||", "<|", "|>", "$"]
def mutate(rng, src):
    r = rng; t = TOK.findall(src); nw = [i for i, x in enumerate(t) if not x.isspace()]
    ws = [i for i, x in enumerate(t) if x.isspace()]
    k = r.random()
    if k < 0.10: i = r.choice(nw); del t[i]
    elif k < 0.16: i = r.choice(nw); t.insert(i, t[i] + " ")
    elif k < 0.22:
        j = r.randrange(len(nw) - 1); a, b = nw[j], nw[j + 1]; t[a], t[b] = t[b], t[a]
    elif k < 0.34: t[r.choice(nw)] = r.choice(POOL)
    elif k < 0.44: i = r.choice(nw); t.insert(i, r.choice(POOL) + r.choice([" ", ""]))
    elif k < 0.52:
        ops = [i for i in nw if t[i] in OPSW]
        if ops: t[r.choice(ops)] = r.choice(OPSW)
        else: t[r.choice(nw)] = r.choice(POOL)
    elif k < 0.66:   # the indentation of one line
        ls = "".join(t).split("\n"); c = [i for i, l in enumerate(ls) if l.strip()]; i = r.choice(c)
        l = ls[i].lstrip(" "); n = len(ls[i]) - len(l)
        ls[i] = " " * r.choice([0, max(0, n - 1), max(0, n - 2), n + 1, n + 2, n + 4, max(0, n - 4), 1]) + l
        return "\n".join(ls)
    elif k < 0.74:   # join a line with the next
        nl = [i for i in ws if "\n" in t[i]]; t[r.choice(nl)] = " "
    elif k < 0.84:   # break a line at a space
        sp = [i for i in ws if "\n" not in t[i]]; t[r.choice(sp)] = "\n" + " " * r.choice([0, 1, 2, 2, 3, 4, 4, 6, 8])
    elif k < 0.90:   # glue two tokens; half of the time an operator to its neighbours (`a!=b`: Lean reads the identifier `a!`)
        sp = [i for i in ws if "\n" not in t[i]]
        ops = [i for i in nw if not t[i][0].isalnum() and t[i] not in "()[],_" and 0 < i < len(t) - 1]
        if ops and r.random() < 0.5:
            i = r.choice(ops); side = r.choice([(-1,), (1,), (-1, 1)])
            for d in side:
                if t[i + d].isspace() and "\n" not in t[i + d]: t[i + d] = ""
        else: t[r.choice(sp)] = ""
    elif k < 0.94:   # a space inside a multi-character token
        mc = [i for i in nw if len(t[i]) > 1 and not t[i][0].isalnum()]
        if mc: i = r.choice(mc); j = r.randrange(1, len(t[i])); t[i] = t[i][:j] + " " + t[i][j:]
        else: del t[r.choice(nw)]
    elif k < 0.97:   # `;` <-> newline
        sc = [i for i in nw if t[i] == ";"]
        if sc and r.random() < 0.6: t[r.choice(sc)] = ""
        else:
            nl = [i for i in ws if "\n" in t[i]]; i = r.choice(nl); t[i] = ";" + t[i]
    else: i = r.choice(ws); t[i] = t[i] + r.choice(["-- c\n", "/- c -/ ", "/- c\n-/", "\t", "/-- d -/ "])
    return "".join(t)

# ------------------------------------------------------------------ running
def q(cmd, inp, to=120):
    try: p = subprocess.run(cmd, input=inp, capture_output=True, timeout=to)
    except subprocess.TimeoutExpired: return None, "timeout"
    return p.stdout, p.stderr.decode(errors="replace")
def run(qe, sh, code, inp, to=120, mb=512):
    """the output bytes and the log (a status line) of the machine code file `code` on inp"""
    if not NANORUN: return q(qe + [sh, code], inp, to)
    b = f"{T}/{os.getpid()}"; open(b + ".in", "wb").write(inp); open(b + ".out", "wb").close()
    o, err = q([NANORUN, code, b + ".in", b + ".out", str(mb)], b"", to)
    return (None if o is None else open(b + ".out", "rb").read()), (err or "").replace("a0 =", "status")
def nano(job):
    """job (tag, src, ins) -> {target: None (rejected) | [output byte list | "status ..."]}"""
    tag, src, ins = job[:3]; res = {}
    for t, qe, sh, cc in TARGETS:
        if len(job) > 3 and job[3] and t not in job[3]: continue
        code, err = run(qe, f"{D}/{sh}", f"{D}/{cc}", src.encode(), mb=1900)   # 512 MB is not enough for the compiler
        if code is None: res[t] = "compile timeout"; continue
        m = re.search(r"status (-?\d+)", err)
        if not m: raise RC.Crash(f"{cc} on {tag}: no status line: {err[-300:]}")
        if RC.verdict(int(m[1]), code, (cc, tag)) is None: res[t] = None; continue
        fn = f"{T}/{tag}.{t}.bin"; open(fn, "wb").write(code); outs = []
        for i in ins:
            o, err = run(qe, f"{D}/{sh}", fn, bytes(i), 60)
            m = re.search(r"status (-?\d+)", err or "")
            outs.append(list(o) if o is not None and m and m[1] in ("0", "1") else f"status {m[1] if m else err[-60:]}")
        os.remove(fn); res[t] = outs
    return res
def evals(tag, mp, ins): return "".join(f'#eval IO.println ("R {tag} {k} " ++ toString ({mp} {i}))\n' for k, i in enumerate(ins))
def lean_file(fn, body):
    open(fn, "w", newline="").write(PRE + "\n" + body)
    try: p = subprocess.run([LEAN, "-M", "3000", "-DmaxErrors=100000", fn], capture_output=True, text=True, timeout=300)
    except subprocess.TimeoutExpired: return "killed", {}, "timeout"
    if p.returncode < 0: return "killed", {}, f"signal {-p.returncode}"   # out of memory (a huge fuel): no verdict
    out = p.stdout + p.stderr
    if "excessive memory" in out: return "killed", {}, "memory cap"   # -M (MB): one def with @[simp] took all 16 GB; no verdict
    got = {(m[1], int(m[2])): [int(v) for v in re.findall(r"\d+", m[3])] for m in re.finditer(r"^R (\S+) (\d+) \[([0-9, ]*)\]$", out, re.M)}
    return (": error" in out or p.returncode != 0), got, out
def lean_one(job):
    """alone, exactly Prelude ++ program (no namespace): None = Lean rejects, else the outputs"""
    tag, src, mp, ins = job
    bad, got, out = lean_file(f"{T}/{tag}.lean", src + "\n" + evals(tag, mp, ins))
    if bad == "killed": return "KILLED"
    if bad or len(got) != len(ins): return None
    return [got[(tag, k)] for k in range(len(ins))]
def lean_batch(job):
    """items (tag, src, entry, inputs, nano accepted).  One file, a namespace per program.  A program whose lines have no
    error and whose outputs are all there is Lean-valid.  When the batch has any error, every program nano accepted is
    checked again alone (exactly Prelude ++ program); for the others the batch verdict is a statistic only."""
    bi, items = job
    ln = PRE.count("\n") + 2; rng = []; body = ""
    for tag, src, mp, ins, acc in items:
        blk = f"namespace Q{tag}\n{src}\n{evals(tag, mp, ins)}end Q{tag}\n"; n = blk.count("\n"); rng.append((ln, ln + n)); ln += n; body += blk
    bad, got, out = lean_file(f"{T}/batch{bi}.lean", body)
    if bad == "killed": return {it[0]: lean_one(it[:4]) for it in items}
    errl = [int(m[1]) for m in re.finditer(r"\.lean:(\d+):\d+: error", out)]
    assert not bad or errl, out[-2000:]
    res = {}
    for (a, b), (tag, src, mp, ins, acc) in zip(rng, items):
        ok = not any(a <= l < b for l in errl) and all((tag, k) in got for k in range(len(ins)))
        if bad and acc: res[tag] = lean_one((tag, src, mp, ins))
        else: res[tag] = [got[(tag, k)] for k in range(len(ins))] if ok else None
    return res

def verdict(nres, lres):
    """None (fine) | "skip" | ("STRICT" | "VALUE" | "TARGETS" | "RESOURCE", detail)"""
    acc = {t: v is not None for t, v in nres.items()}
    if not any(acc.values()): return "skip"
    if not all(acc.values()): return ("TARGETS", f"accept: {acc}")
    if lres == "KILLED": return ("RESOURCE", "Lean ran out of time or memory: no verdict")
    if lres is None: return ("STRICT", "nano accepts, Lean rejects")
    for t, outs in nres.items():
        if isinstance(outs, str): return ("RESOURCE", f"{t}: {outs}")
        for k, o in enumerate(outs):
            if isinstance(o, str): return ("RESOURCE", f"{t} input {k}: {o}")
            if o != lres[k]: return ("VALUE", f"{t} input {k}: nano {o} lean {lres[k]}")
    return None
def check_one(src, mp, ins, tag="shr", only=None):
    n = nano((tag, src, ins, only))
    if not any(v is not None for v in n.values()): return "skip"
    return verdict(n, lean_one((tag, src, mp, ins)))
def shrink(src, mp, ins, kind, only=None):
    """greedy: drop lines while the same kind of finding stays"""
    keep = lambda s: (lambda v: isinstance(v, tuple) and v[0] == kind)(check_one(s, mp, ins, only=only))
    budget = [120]
    def reduce(parts, join):
        i = 0
        while i < len(parts) and budget[0] > 0:
            c = parts[:i] + parts[i + 1:]; budget[0] -= 1
            if keep(join(c)): parts = c
            else: i += 1
        return parts
    t = "\n".join(reduce(src.split("\n"), "\n".join))
    # rewrite the new syntax to the base spelling where the finding stays: a finding base shows on the result is pre-existing
    for f in [lambda t: re.sub(r"(?m)^(def m .*:=).*g \(r x 0\) \(r x 8\) \(r x 16\).*$", r"\1 w x (g (r x 0) (r x 8) (r x 16))", t),
              lambda t: re.sub(r"\bhave ", "let ", t), lambda t: t.replace("->", "→"), lambda t: t.replace(" : UInt64 :=", " :="),
              lambda t: re.sub(r"(?m)^(\s*let \w+ := .*[^;\s])$", r"\1;", t)]:
        u = f(t)
        if u != t and budget[0] > -10 and keep(u): t = u
    return t
BASE = os.environ.get("BASE")   # a directory with the base compiler (B2.bin, shim_rv): a finding base shows too is pre-existing
def on_base(src, ins, kind):
    """the base compiler accepts src too (STRICT), and its code gives the same outputs as this compiler's (VALUE)"""
    if not BASE or kind == "TARGETS": return False
    code = RC.compiled(["qemu-riscv64", f"{BASE}/shim_rv", f"{BASE}/B2.bin"], src.encode())
    if not code: return False
    if kind == "STRICT": return True
    fn = f"{T}/base.bin"; open(fn, "wb").write(code)
    return [list(q(["qemu-riscv64", f"{BASE}/shim_rv", fn], bytes(i), 60)[0] or b"") for i in ins] == nano(("b", src, ins, ["rv"]))["rv"]

if __name__ == "__main__":
    assert REDRAW, "empty compiler"
    summary, findings = {}, []
    pool = Pool(JOBS)
    for feat in FEATS:
        rng = random.Random(f"{SEED}/{feat}")
        ins = inputs(rng, feat)
        progs = [(f"{feat}{i}",) + p for i, p in enumerate(pool.map(drawn, [(feat, i) for i in range(N)], 1) if feat in AGAIN else [program(rng, feat) for _ in range(N)])]
        nres = pool.map(nano, [(tag, src, ins) for tag, src, mp in progs])
        items = [(tag, src, mp, ins, any(v is not None for v in n.values())) for (tag, src, mp), n in zip(progs, nres)]
        lres = {}
        if feat == "dense": items = [it for it in items if it[4]]   # nearly every rejected one is wrong in Lean too
        for d in pool.map(lean_batch, [(f"{feat}{j}", items[j:j + 20]) for j in range(0, len(items), 20)]): lres.update(d)
        st = dict(gen=N, lean_ok=sum(1 for v in lres.values() if v is not None and v != "KILLED"), nano_acc=0, skipped=0, mismatch=0, resource=0,
                  mut=0, mut_acc=0, strict=0, base_mismatch=0, base_strict=0, narrow=0)
        accepted = []
        nsh = {False: 0, True: 0}
        def record(tag, src, mp, v, mut, n):
            if v == "skip":
                if not mut: st["skipped"] += 1; st["narrow"] += lres.get(tag) not in (None, "KILLED")
                return
            st["mut_acc" if mut else "nano_acc"] += 1
            if v is None:
                if not mut: accepted.append((src, mp))
                return
            if v[0] == "RESOURCE": st["resource"] += 1; print(f"RESOURCE {tag}: {v[1]}"); return
            old = on_base(src, ins, v[0])
            only = None if v[0] == "TARGETS" else [next(t for t, o in n.items() if v[0] == "STRICT" or v[1].startswith(t))]
            nsh[old] += 1
            small = shrink(src, mp, ins, v[0], only) if nsh[old] <= (2 if old else 12) else src
            old = old or on_base(small, ins, v[0])
            st[("base_" if old else "") + ("strict" if v[0] == "STRICT" else "mismatch")] += 1
            fn = f"{D}/findings/{SEED}_{tag}_{v[0]}{'_base' if old else ''}"
            open(fn + ".lean", "w", newline="").write(src); open(fn + ".min.lean", "w", newline="").write(small)
            det = check_one(small, mp, ins, only=only)
            findings.append(dict(tag=tag, feat=feat, kind=v[0], detail=v[1], min=small, min_detail=str(det), inputs=ins, entry=mp, mutant=mut, on_base=old))
            print(f"FINDING {v[0]}{' (also on BASE: pre-existing)' if old else ''} {tag} ({'mutant' if mut else 'valid'}): {v[1]}\n--- minimal ({det}):\n{small}\n---", flush=True)
        for (tag, src, mp), n in zip(progs, nres): record(tag, src, mp, verdict(n, lres.get(tag)), False, n)
        # strictness: mutants of the accepted programs (of all generated ones when nano accepts none: still must be rejected or agree)
        srcs = accepted or [(src, mp) for _, src, mp in progs]
        muts = []
        for i in range(NMUT):
            src, mp = rng.choice(srcs); ms = mutate(rng, src)
            for _ in range(rng.choice([0, 0, 0, 1, 2])): ms = mutate(rng, ms)
            if ms != src: muts.append((f"{feat}m{i}", ms, mp))
        mres = pool.map(nano, [(tag, src, ins) for tag, src, mp in muts])
        macc = [(m, n) for m, n in zip(muts, mres) if any(v is not None for v in n.values())]
        ml = pool.map(lean_one, [(tag, src, mp, ins) for (tag, src, mp), n in macc])
        st["mut"] = len(muts)
        for ((tag, src, mp), n), l in zip(macc, ml): record(tag, src, mp, verdict(n, l), True, n)
        summary[feat] = st
        print(f"feat {feat:6}: gen {st['gen']}, Lean ok {st['lean_ok']}, nano accepts {st['nano_acc']} (skipped {st['skipped']}, of them Lean-valid {st['narrow']}), mismatches {st['mismatch']}; "
              f"mutants {st['mut']}, nano accepts {st['mut_acc']}, strictness violations {st['strict']}; on base too: {st['base_mismatch']} + {st['base_strict']}; resource {st['resource']}" + (": REJECT-ONLY, no output compared" if not st["nano_acc"] else ""), flush=True)
        assert feat in ("u32", "dense") or N < 10 or 2 * st["nano_acc"] >= N, f"{feat}: nano accepts {st['nano_acc']} of {N}, under half: the set tests little"
    tot = {k: sum(s[k] for s in summary.values()) for k in next(iter(summary.values()))}
    json.dump(dict(seed=SEED, n=N, targets=[t[0] for t in TARGETS], feats=summary, total=tot, findings=findings), open(f"{D}/feat_{SEED}.json", "w"), indent=1)
    print(f"feat_fuzz: targets {' '.join(t[0] for t in TARGETS)}; programs {tot['gen'] + tot['mut']} (valid {tot['gen']}, mutants {tot['mut']}), "
          f"nano accepts {tot['nano_acc']} + {tot['mut_acc']}, mismatches {tot['mismatch']}, strictness violations {tot['strict']}, "
          f"pre-existing (base shows them too) {tot['base_mismatch']} + {tot['base_strict']}")
    unres = [f for f, s in summary.items() if 100 * s["resource"] > s["gen"] + s["mut"]]   # no verdict is not a pass
    if unres: print(f"UNRESOLVED: more than 1 % of the programs without a verdict in {unres}")
    sys.exit(1 if unres or tot["mismatch"] + tot["strict"] + (0 if BASE else tot["base_mismatch"] + tot["base_strict"]) else 0)
