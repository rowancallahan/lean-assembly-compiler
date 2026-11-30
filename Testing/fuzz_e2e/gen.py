"""gen.py: random typed nano-fragment programs (Lean-valid by construction, apart from rare numeral-typing cases).
Types: U=UInt64, L=List UInt8, B=Buf, P=(U,U) pairs, nested (U,(U,U)); Nat only as fuel and literal-only comparisons.
UNPROVEN test glue."""
import random
EDGE = [0,1,2,3,7,8,9,10,15,16,31,32,33,63,64,65,127,128,255,256,257,65535,65536,2**31,2**32-1,2**32,2**63-1,2**63,2**63+1,2**64-2,2**64-1]
BIN = ["+","-","*","&&&","|||"]
class G:
    def __init__(s, R, hdefs):
        s.R = R; s.n = 0; s.hdefs = hdefs   # hdefs: list of (name, [param types], ret type 'U'|'P')
    def fresh(s, p="v"): s.n += 1; return f"{p}{s.n}"
    def lit(s):
        R = s.R; v = R.choice(EDGE) if R.random() < .6 else R.randrange(0, 300)
        return str(v)
    # --- U expressions: returns (text, anchored)
    def U(s, env, d, L=True):
        R = s.R; vs = [v for v, t in env if t == "U"]
        if d <= 0 or R.random() < .18:
            r = R.random()
            if vs and r < .45: return R.choice(vs), True
            if r < .75: return f"rd x {s.lit_small() if R.random()<.7 else '(' + s.UA(env, 0) + ')'}", True
            if r < .82: return "len x", True
            return s.lit(), False
        r = R.random()
        if r < .40:
            a, aa = s.U(env, d-1, False); b, ba = s.U(env, d-1, False)
            if not (aa or ba): b = s.anchor(env)
            return f"({a} {R.choice(BIN)} {b})", True
        if r < .46:
            a = s.UA(env, d-1, False); return f"({a} {R.choice(['<<<','>>>'])} {R.choice([0,1,2,7,8,31,32,63,64,65,100,128])})", True
        if r < .60:
            c = s.cond(env, d-1); a, aa = s.U(env, d-1, L); b, ba = s.U(env, d-1, L)
            return f"(if {c} then {a} else {b})", aa or ba
        if r < .72 and L:
            v = s.fresh(); e = s.UA(env, d-1); b, ba = s.U([(v, "U")] + env, d-1); return f"(let {v} := {e}; {b})", ba
        if r < .80 and L: return s.pairlet(env, d, "U")
        if r < .86:
            i = s.UA(env, d-1); return f"(rd x ({i}))", True
        bv = [v for v, t in env if t == "B"]
        if r < .91 and bv: return f"(bget {R.choice(bv)} ({s.UA(env, d-1)}))", True
        if r < .93 and bv: return f"(bsize {R.choice(bv)})", True
        c = s.call("U", env, d)
        return (c, True) if c else (s.lit(), False)
    def lit_small(s): return str(s.R.choice([0,1,2,3,4,5,6,7,100,255,2**64-1]))
    def anchor(s, env):
        vs = [v for v, t in env if t == "U"]
        return s.R.choice(vs) if vs and s.R.random() < .5 else f"rd x {s.lit_small()}"
    def UA(s, env, d, L=True):  # anchored U expression
        for _ in range(4):
            e, a = s.U(env, d, L)
            if a: return e
        return s.anchor(env)
    def natlit(s):
        R = s.R
        return s.lit()
    def cond(s, env, d):
        R = s.R; op = R.choice(["==", "<"])
        if R.random() < .15: return f"{s.natlit()} {op} {s.natlit()}"          # Nat literal-only comparison
        return f"{s.UA(env, d, False)} {op} {s.U(env, d, False)[0]}"
    def pairexp(s, env, d, nested=False):
        R = s.R; pv = [v for v, t in env if t == "P"]
        r = R.random()
        if pv and r < .2: return R.choice(pv), True
        if d > 0 and r < .45:
            c = s.cond(env, d-1); a, _ = s.pairexp(env, d-1); b, _ = s.pairexp(env, d-1)
            return f"(if {c} then {a} else {b})", True
        if d > 0 and r < .6:
            c = s.call("P", env, d)
            if c: return c, True
        if nested and r < .8: return f"({s.UA(env, d-1)}, ({s.UA(env, d-1)}, {s.UA(env, d-1)}))", False
        return f"({s.UA(env, d-1)}, {s.UA(env, d-1)})", True
    def pairlet(s, env, d, ty):
        a, b, c = s.fresh("a"), s.fresh("b"), s.fresh("c")
        if s.R.random() < .3:   # nested: let (a, bc) := (e, (e, e)); let (b, c) := bc; body
            bc = s.fresh("q"); e = f"({s.UA(env, d-1)}, ({s.UA(env, d-1)}, {s.UA(env, d-1)}))"
            body, ba = s.U([(a,"U"),(b,"U"),(c,"U")] + env, d-1)
            return f"(let ({a}, {bc}) := {e}; let ({b}, {c}) := {bc}; {body})", ba
        e, _ = s.pairexp(env, d-1)
        body, ba = s.U([(a,"U"),(b,"U")] + env, d-1)
        return f"(let ({a}, {b}) := {e}; {body})", ba
    def call(s, ty, env, d):
        c = [h for h in s.hdefs if h[2] == ty]
        if not c: return None
        nm, ps, _ = s.R.choice(c)
        args = " ".join(["x"] + [f"({s.UA(env, d-1)})" for _ in ps])
        return f"({nm} {args})"
    # --- List / Buf
    def L(s, env, d):
        R = s.R; lv = [v for v, t in env if t == "L"]
        r = R.random()
        if d <= 0 or r < .15: return R.choice(lv) if lv and R.random() < .6 else "[]"
        if r < .65: return f"(put {s.L(env, d-1)} ({s.UA(env, d-1)}))"
        if r < .8: return f"(if {s.cond(env, d-1)} then {s.L(env, d-1)} else {s.L(env, d-1)})"
        v = s.fresh("o"); return f"(let {v} := {s.L(env, d-1)}; {s.L([(v,'L')] + env, d-1)})"
    def B(s, env, d):
        R = s.R; bv = [v for v, t in env if t == "B"]
        r = R.random()
        if d <= 0 or r < .2: return R.choice(bv) if bv and R.random() < .6 else "bnew"
        if r < .65: return f"(bpush {s.B(env, d-1)} ({s.UA(env, d-1)}))"
        if r < .9: return f"(bset {s.B(env, d-1)} ({s.UA(env, d-1)}) ({s.UA(env, d-1)}))"
        v = s.fresh("w"); return f"(let {v} := {s.B(env, d-1)}; {s.B([(v,'B')] + env, d-1)})"

def helper(R, g, k):
    nm = f"h{k}"; ps = [R.choice("UUUP") for _ in range(R.randrange(0, 3))]
    # params: U only (pair params unsupported in sigs here); keep U
    ps = ["U" for _ in ps]
    names = [f"p{j}" for j in range(len(ps))]
    env = [(n, "U") for n in names]
    ret = R.choice(["U", "U", "P"])
    body = g.pairexp(env, 3)[0] if ret == "P" else g.UA(env, R.randrange(2, 4))
    sig = "".join(f" ({n} : UInt64)" for n in names)
    g.hdefs.append((nm, ps, ret))
    return f"def {nm} (x : List UInt8){sig} : {'UInt64 × UInt64' if ret == 'P' else 'UInt64'} := {body}\n"

def loop(R, g):
    useb = R.random() < .35; retU = R.random() < .4
    st = "Nat → List UInt8 → UInt64 → UInt64 → " + ("Buf → " if useb else "") + "List UInt8 → " + ("UInt64" if retU else "List UInt8")
    pn = "x, i, a, " + ("b, " if useb else "") + "o"
    env = [("i","U"),("a","U"),("o","L")] + ([("b","B")] if useb else [])
    base = g.UA(env, 2) if retU else g.L(env, 2)
    def tail(env2, d):
        r = R.random()
        if d <= 0 or r < .4:
            i2 = g.UA(env2, 2) if R.random() < .5 else "i + 1"
            a2 = g.UA(env2, 2); o2 = f"(put o ({g.UA(env2, 2)}))"
            b2 = (f" ({'(bpush b (' + g.UA(env2,2) + '))' if R.random()<.6 else '(bset b (' + g.UA(env2,2) + ') (' + g.UA(env2,2) + '))'})" if useb else "")
            return f"f n x ({i2}) ({a2}){b2} {o2}"
        if r < .7:
            return f"if {g.cond(env2, 2)} then {tail(env2, d-1)} else {tail(env2, d-1)}"
        if r < .85:
            v = g.fresh(); e = g.UA(env2, 2); return f"let {v} := {e}; {tail([(v,'U')] + env2, d-1)}"
        a, b = g.fresh("a"), g.fresh("b"); e, _ = g.pairexp(env2, 2)
        return f"let ({a}, {b}) := {e}; {tail([(a,'U'),(b,'U')] + env2, d-1)}"
    body = tail(env, R.randrange(1, 4))
    d = (f"def f : {st}\n  | 0, {pn} => {base}\n  | n + 1, {pn} => {body}\n")
    fuel = R.choice(["(len' x)", "(len' x)", "0", "1", "3", "7", "255", "100000"])
    init = f"({g.lit()})"
    args = f"{fuel} x 0 {init}" + (" bnew" if useb else "") + " []"
    call = f"f {args}"
    m = f"def m (x : List UInt8) : List UInt8 := " + (f"put [] ({call})" if retU else call) + "\n"
    return d + m

def expr_prog(R, g):
    env = []
    k = R.random()
    if k < .3: body = f"put [] ({g.UA(env, R.randrange(1, 5))})"
    elif k < .5: body = f"put (put [] ({g.UA(env, 3)})) ({g.UA(env, 3)})"
    elif k < .65: body = g.L(env, 3)
    elif k < .8:
        bb = g.B([], 3); body = f"put [] (bget {bb} ({g.UA(env, 2)}))" if R.random() < .6 else f"put [] (bsize {bb})"
    else:
        a, b = "a", "b"; e, _ = g.pairexp(env, 3, nested=False)
        body = f"let ({a}, {b}) := {e}; put (put [] {a}) {b}"
    return "def m (x : List UInt8) : List UInt8 := " + body + "\n"

def program(seed):
    R = random.Random(seed); g = G(R, [])
    out = "".join(helper(R, g, k) for k in range(R.randrange(0, 3)))
    return out + (loop(R, g) if R.random() < .45 else expr_prog(R, g))

def rinput(R):
    r = R.random()
    if r < .1: return b""
    if r < .2: return bytes([255] * R.randrange(1, 12))
    return bytes(R.choice([0,1,2,3,97,127,128,255,R.randrange(256)]) for _ in range(R.randrange(1, 10)))
