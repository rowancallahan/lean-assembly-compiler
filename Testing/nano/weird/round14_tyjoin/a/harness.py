#!/usr/bin/env python3
"""Ty.join audit harness for Nano/Parser/ParSpec.lean, sites: operator (binTy, lines ~144-145),
comparison operands (line ~233), if-branches (line ~239).  Not project test glue - throwaway script."""
import os, re, subprocess, sys, json

H = os.path.dirname(os.path.abspath(__file__))
BIN = os.path.join(H, "bin")
NANORUN = os.path.join(BIN, "nanorun")
B2 = os.path.join(BIN, "B2.bin")
NANO_DIR = os.path.join(H, "nano")
LEAN_DIR = os.path.join(H, "lean")
os.makedirs(NANO_DIR, exist_ok=True)
os.makedirs(LEAN_DIR, exist_ok=True)

ELAN_LEAN = os.path.expanduser("~/.elan/bin/lean")

CATS = ["uw", "b8", "nt", "lit", "big"]

# ---- exact transcription of Ty.join / isU / isNum from Nano/Parser/ParSpec.lean ----
def join(a, b):
    pairs_uw = {("lit", "uw"), ("uw", "lit"), ("big", "uw"), ("uw", "big")}
    pairs_nt = {("lit", "nt"), ("nt", "lit"), ("big", "nt"), ("nt", "big")}
    pairs_b8 = {("lit", "b8"), ("b8", "lit")}
    pairs_big = {("lit", "big"), ("big", "lit")}
    if (a, b) in pairs_uw: return "uw"
    if (a, b) in pairs_nt: return "nt"
    if (a, b) in pairs_b8: return "b8"
    if (a, b) in pairs_big: return "big"
    if a == b: return a
    return None

def isU(t): return t in ("uw", "lit", "big")
def isNum(t): return t in ("nt", "b8") or isU(t)  # true for all 5 of our categories

def predict_op(ta, tb):
    """binTy with op = '+' (opcode 1): valid in all three branches (isU-branch .bin, byteOp, natNd prim 11)."""
    if isU(ta) and isU(tb):
        return True, "uw", "isU-shortcut"
    j = join(ta, tb)
    if j == "b8":
        return True, "b8", "byteOp(join=b8)"
    if isNum(tb) and j == "nt":
        return True, "nt", "natNd(join=nt)"
    return False, None, "none"

def predict_cmp(ta, tb):
    """isNum tb && (ta.join tb).isSome -- isNum is true for all 5 cats, so this is a pure join test."""
    j = join(ta, tb)
    return j is not None, j, "join"

def predict_ite(tt, te):
    """tt.join te -- pure join test."""
    j = join(tt, te)
    return j is not None, j, "join"

# ---- concrete values per category, distinct left/right so ordering bugs would show ----
LEFT = {"uw": 37, "b8": 53, "nt": 41, "lit": 5, "big": 300}
RIGHT = {"uw": 137, "b8": 157, "nt": 149, "lit": 9, "big": 1000}

def atom(cat, side):
    v = (LEFT if side == "left" else RIGHT)[cat]
    if cat == "uw": return f"({v} : UInt64)", v
    if cat == "b8": return f"({v} : UInt8)", v
    if cat == "nt": return f"({v} : Nat)", v
    if cat == "lit": return f"{v}", v
    if cat == "big": return f"{v}", v
    raise ValueError(cat)

W8 = "def w8 : Nat -> List UInt8 -> UInt64 -> List UInt8 -> List UInt8\n  | 0, x, v, o => o\n  | n + 1, x, v, o => w8 n x (v >>> 8) (put o v)\n".replace("->", "\u2192")
ONOFN = "def on : Nat -> Nat -> UInt64 -> UInt64 -> UInt64\n  | 0, _, _, r => r\n  | i + 1, n, w, r => on i (n / 2) (w * 2) (if n % 2 == 1 then r + w else r)\ndef ofN (n : Nat) : UInt64 := on 64 n 1 0\n".replace("->", "\u2192")

PRELUDE_FOR_LEAN = None  # filled in main() from the repo's Prelude.lean

def wrap_expr(expr, cat):
    """cat: predicted result category ('uw','b8','nt'). Returns (helper_defs, m_body)."""
    if cat == "uw":
        return W8, f"w8 8 x ({expr}) []"
    if cat == "b8":
        return "", f"[{expr}]"
    if cat == "nt":
        return ONOFN + W8, f"w8 8 x (ofN ({expr})) []"
    raise ValueError(cat)

def build_op_case(ca, cb):
    accept, rescat, why = predict_op(ca, cb)
    ea, va = atom(ca, "left"); eb, vb = atom(cb, "right")
    expr = f"({ea} + {eb})"
    helpers, body = wrap_expr(expr, rescat or "uw")
    src = f"{helpers}def m (x : List UInt8) : List UInt8 := {body}\n"
    return dict(site="op", ca=ca, cb=cb, accept=accept, rescat=rescat, why=why, src=src, expr=expr)

def build_cmp_case(ca, cb):
    accept, rescat, why = predict_cmp(ca, cb)
    ea, va = atom(ca, "left"); eb, vb = atom(cb, "right")
    src = f"def m (x : List UInt8) : List UInt8 := if {ea} < {eb} then [1] else [2]\n"
    return dict(site="cmp", ca=ca, cb=cb, accept=accept, rescat=rescat, why=why, src=src, expr=f"if {ea} < {eb} then 1 else 2")

def build_ite_case(ca, cb, cond_true=True):
    accept, rescat, why = predict_ite(ca, cb)
    ea, va = atom(ca, "left"); eb, vb = atom(cb, "right")
    cond = "(0 : UInt64) < 1" if cond_true else "(1 : UInt64) < 0"
    helpers = ""
    if rescat in ("uw", "nt", "lit", "big"):
        helpers, _ = wrap_expr("0", "uw" if rescat in ("uw", "lit", "big") else "nt")
    if rescat in ("uw", "lit", "big"):
        # .lit / .s .big feed into a UInt64 parameter slot fine per tyMatch, so the same w8 wrapper works
        body = f"w8 8 x (if {cond} then {ea} else {eb}) []"
    elif rescat == "b8":
        body = f"[(if {cond} then {ea} else {eb})]"
    elif rescat == "nt":
        body = f"w8 8 x (ofN (if {cond} then {ea} else {eb})) []"
    else:
        # predicted refuse: the if itself must still appear (so any refusal is attributable to the
        # branch-type mismatch), its value just isn't used for output.
        helpers = W8
        body = f"w8 8 x (0 : UInt64) []"
        src_if_probe = f"if {cond} then {ea} else {eb}"
        return dict(site="ite", ca=ca, cb=cb, accept=accept, rescat=rescat, why=why,
                    src=f"{helpers}def m (x : List UInt8) : List UInt8 := (let _r := {src_if_probe}; {body})\n",
                    expr=f"if {cond} then {ea} else {eb}")
    src = f"{helpers}def m (x : List UInt8) : List UInt8 := {body}\n"
    return dict(site="ite", ca=ca, cb=cb, accept=accept, rescat=rescat, why=why, src=src, expr=f"if {cond} then {ea} else {eb}")

# ---- nano run ----
def nanorun_step(cmd, timeout=60):
    p = subprocess.run(cmd, capture_output=True, timeout=timeout)
    return p.returncode, p.stdout, p.stderr.decode(errors="replace")

def nano_compile_run(src_text, tag):
    srcf = os.path.join(NANO_DIR, f"{tag}.lean")
    codef = os.path.join(NANO_DIR, f"{tag}.bin")
    outf = os.path.join(NANO_DIR, f"{tag}.out")
    inf = os.path.join(NANO_DIR, f"{tag}.in")
    open(srcf, "w").write(src_text)
    if not os.path.exists(inf): open(inf, "wb").write(b"")
    rc, _, err = nanorun_step([NANORUN, B2, srcf, codef])
    if rc == 4:
        return dict(accepted=False, reason="refused-compile")
    if rc != 0:
        return dict(accepted=False, reason=f"compile-exit-{rc}:{err[-200:]}")
    rc2, _, err2 = nanorun_step([NANORUN, codef, inf, outf])
    m = re.search(r"status (-?\d+)", err2)
    status = int(m.group(1)) if m else None
    if rc2 == 0 and status == 0:
        data = open(outf, "rb").read()
        return dict(accepted=True, status=0, bytes=list(data))
    return dict(accepted=True, status=status, bytes=None, reason=f"run-exit-{rc2}:{err2[-200:]}")

# ---- real Lean verification ----
def lean_check_eval(src_text, tag):
    f = os.path.join(LEAN_DIR, f"{tag}.lean")
    body = PRELUDE_FOR_LEAN + "\n" + src_text + "\n#eval ((m []).map UInt8.toNat)\n"
    open(f, "w").write(body)
    try:
        p = subprocess.run([ELAN_LEAN, f], capture_output=True, text=True, timeout=60)
    except subprocess.TimeoutExpired:
        return dict(accepted=None, reason="timeout")
    if p.returncode != 0 or "error" in p.stdout + p.stderr:
        errs = [l for l in (p.stdout + p.stderr).splitlines() if "error" in l.lower()]
        return dict(accepted=False, reason="; ".join(errs[:3])[:300])
    out = p.stdout.strip()
    m = re.search(r"\[(.*?)\]", out)
    vals = [int(x) for x in m.group(1).split(",")] if m and m.group(1).strip() else []
    return dict(accepted=True, vals=vals, raw=out[-200:])

def bytes_to_u64(bs):
    v = 0
    for i, b in enumerate(bs):
        v |= (b & 0xff) << (8 * i)
    return v

def main():
    global PRELUDE_FOR_LEAN
    repo = sys.argv[1] if len(sys.argv) > 1 else "/tmp/claude-0/s/768440520462/scratchpad/wt-join-a"
    prelude_txt = open(os.path.join(repo, "Nano/Main/Prelude.lean")).read()
    prelude_txt = "set_option linter.all false\n" + prelude_txt[prelude_txt.index("def rd"):]
    PRELUDE_FOR_LEAN = prelude_txt

    builders = [("op", build_op_case), ("cmp", build_cmp_case), ("ite", build_ite_case),
                ("ite_else", lambda ca, cb: build_ite_case(ca, cb, cond_true=False))]
    results = []
    i = 0
    total = len(CATS) ** 2 * len(builders)
    for site, builder in builders:
        for ca in CATS:
            for cb in CATS:
                i += 1
                case = builder(ca, cb)
                tag = f"{site}_{ca}_{cb}"
                nano_res = nano_compile_run(case["src"], tag)
                lean_res = lean_check_eval(case["src"], tag)
                case["tag"] = tag
                case["nano"] = nano_res
                case["lean"] = lean_res
                results.append(case)
                print(f"[{i:3}/{total}] {tag:16} predicted accept={case['accept']!s:5} rescat={str(case['rescat']):4} "
                      f"| nano accepted={nano_res['accepted']!s:5} | lean accepted={lean_res['accepted']!s:5}", flush=True)
    json.dump(results, open(os.path.join(H, "results.json"), "w"), indent=1)
    print("DONE", len(results))

if __name__ == "__main__":
    main()
