"""buffuzz.py SEED N : random programs whose structures have `Buf` and `List UInt8` fields.  Variables are used again on purpose (an old copy after a write, one buffer in
two fields, one structure twice in a call, an old copy as a second loop state, `match` arms of which one writes): the ownership check must refuse, or the program gives Lean's value.  Lean accepts every program here; `chk.run` compares
the values.  Run build.sh first.  Test glue, proves nothing."""
import random, sys, collections, chk
chk.OWN = True
H = """structure Out where
  buf : Buf
  n : UInt64
inductive Op where
  | keep | write | swp
deriving DecidableEq
structure Two where
  k : UInt64
  a : Buf
  b : Buf
structure Txt where
  o : List UInt8
  c : UInt64
structure Nest where
  out : Out
  z : UInt64
  two : Two
def op (a : UInt64) : Op := if a < 2 then .keep else if a < 4 then .write else .swp
def push1 (o : Out) (v : UInt64) : Out := { o with buf := bpush o.buf v, n := o.n + 1 }
def sn1 (o : Out) (v : UInt64) : Out := { o with n := v }
def get1 (o : Out) (i : UInt64) : UInt64 := if i < bsize o.buf then bget o.buf i else o.n
def rdb1 (b : Buf) (i : UInt64) : UInt64 := if i < bsize b then bget b i else 77
def swap1 (t : Two) : Two := ⟨t.k + 1, t.b, t.a⟩
def join1 (p q : Out) : Two := ⟨p.n, p.buf, q.buf⟩
def both1 (p : Out) (q : Buf) : UInt64 := let c := bpush p.buf 1000; bsize c * 100 + bsize q
def pop1 (o : Out) : Buf × UInt64 := (o.buf, o.n)
def add1 (t : Txt) (v : UInt64) : Txt := { t with o := put t.o v, c := t.c + 1 }
"""
H += "".join(f"def id{t} (k : UInt64) (x : {T}) : {T} := x\n" for t, T in [("B", "Buf"), ("O", "Out"), ("T", "Two"), ("X", "Txt")])
H += "def idL (p : UInt64 × List UInt8) : List UInt8 := let (a, x) := p; x\n"   # nano takes a list only in a pair (or as the input)
F = {"U": {}, "B": {}, "L": {}, "O": {"buf": "B", "n": "U"}, "T": {"k": "U", "a": "B", "b": "B"}, "X": {"o": "L", "c": "U"}, "N": {"out": "O", "z": "U", "two": "T"}}
TY = {"U": "UInt64", "B": "Buf", "L": "List UInt8", "O": "Out", "T": "Two", "X": "Txt", "N": "Nest"}
class G:
    def __init__(s, r, reuse): s.r = r; s.env = []; s.k = 0; s.used = set(); s.reuse = reuse; s.depth = 0
    def paths(s, t):
        out = []
        def go(p, ty):
            if ty == t: out.append(p)
            for f, u in F[ty].items(): go(p + "." + f, u)
        for v, ty in s.env: go(v, ty)
        return out
    def bufs(s, p, t):
        """the buffers of the value p of type t"""
        return [p] if t in "BL" else [b for f, u in F[t].items() for b in s.bufs(p + "." + f, u)]
    def var(s, t, take=True):
        P = [p for p in s.paths(t) if s.r.random() < s.reuse or not (set(s.bufs(p, t)) & s.used)]
        if not P: return None
        p = s.r.choice(P[-6:]); s.used |= set(s.bufs(p, t)) if take else set(); return p
    def u(s, d=2):
        r = s.r; k = r.randrange(8 if d else 3)
        if k == 0: return str(r.randrange(9)) if r.random() < .3 else "a"
        if k in (1, 2, 3): return s.var("U") or "a"
        if k == 4: return f"({s.u(d - 1)} {r.choice(['+', '*', '-'])} {s.u(0)})"
        b = s.var("B", False)
        if k == 5 and b: return f"(bsize {b})"
        if b: return f"(rdb1 {b} {r.randrange(3)})"
        return "a"
    def e(s, t, d=2):
        r = s.r; v = s.var(t) if r.random() < .55 else None
        if v: return v
        if t == "U": return s.u()
        q = r.randrange(4)
        if t == "B":
            if d and q < 3: return f"(bpush {s.e('B', d - 1)} {s.u(1)})" if q else f"(bset {s.e('B', d - 1)} 0 {s.u(1)})"
            return "(bpush bnew %s)" % s.u(1)
        if t == "L": return f"(put {s.e('L', d - 1)} {s.u(1)})" if d and q else "(put [] %s)" % s.u(1)
        if d and q == 0 and t == "O": return r.choice([f"(push1 {s.e('O', d - 1)} {s.u(1)})", f"(sn1 {s.e('O', d - 1)} {s.u(1)})"])
        if d and q == 0 and t == "T": return r.choice([f"(swap1 {s.e('T', d - 1)})", f"(join1 {s.e('O', d - 1)} {s.e('O', d - 1)})"])
        if d and q == 0 and t == "X": return f"(add1 {s.e('X', d - 1)} {s.u(1)})"
        w = s.var(t) if q < 3 else None
        if w:
            fs = [f for f in F[t] if r.random() < .5] or [r.choice(list(F[t]))]
            s.used -= {b for f in fs for b in s.bufs(w + "." + f, F[t][f])}   # what `with` replaces is still there for the new values
            return "{ %s with %s }" % (w, ", ".join(f"{f} := {s.e(F[t][f], max(d - 1, 0))}" for f in fs))
        return "⟨" + ", ".join(s.e(u, max(d - 1, 0)) for u in F[t].values()) + "⟩"
    def let(s):
        r = s.r; t = r.choice("UBLOOOTTXN"); s.k += 1; x = f"v{s.k}"
        if r.random() < .08 and (v := s.var("O")): s.env += [(x, "B"), (x + "n", "U")]; return f"let ({x}, {x}n) := pop1 {v}"
        if r.random() < .3 and t in "BLOTX":   # a match whose arms use the same old values; often only one arm writes; in an argument, nano has none as the value of a `let`
            u0 = set(s.used); A = []; u1 = set(u0); num = r.random() < .5
            for _ in range(3): s.used = set(u0); A.append((s.e(t) if r.random() < .5 else None) or s.e(t, 0)); u1 |= s.used
            s.used = u1; p = ("0", "1", "_") if num else (".keep", ".write", ".swp")
            o = f"id{t} {'(0, ' if t == 'L' else '0 '}(match {s.u(0) if num else 'op ' + r.choice(['a', '1', '3', '7'])} with " + " ".join(f"| {q} => {x}" for q, x in zip(p, A)) + ("))" if t == "L" else ")")
        elif r.random() < .15 and t in "OTX":
            u0 = set(s.used); a = s.e(t); u1 = s.used; s.used = set(u0); b = s.e(t); s.used |= u1; o = f"if {s.u(0)} < {r.randrange(1, 9)} then {a} else {b}"
        else: o = s.e(t)
        if r.random() < .25 and s.env: x = r.choice([v for v, u in s.env if u == t] or [x])
        s.env = [(v, u) for v, u in s.env if v != x] + [(x, t)]; s.used = {b for b in s.used if b.split(".")[0] != x}
        return f"let {x}{'' if t in 'UBL' else ' : ' + TY[t]} := {o}"
    def end(s):
        o = []
        for v, t in s.env:
            for b in s.bufs(v, t) if t in "BOTN" else []:
                if s.r.random() < s.reuse or b not in s.used: o += [f"rdb1 {b} 0 * 3", f"bsize {b}", f"rdb1 {b} 1"]
            if t == "U": o.append(v)
            elif t != "B" and t != "L": o.append(v + {"O": ".n", "T": ".k", "X": ".c", "N": ".z"}[t])
        s.r.shuffle(o); return " + ".join(o[:8] or ["a"])
def prog2(seed):
    """two loop states of one type: `s` is written, `q` keeps an old copy (or a part of one) from some step on"""
    r = random.Random(seed); g = G(r, r.choice([0, 0, .2])); t = r.choice("OOTX"); T = TY[t]; g.env = [("s", t), ("q", t), ("a", "U")]
    L = "; ".join(g.let() for _ in range(r.randrange(0, 2))); par = lambda x: x if x[0] in "({⟨" or " " not in x else f"({x})"
    old = r.choice(["s", "q", None]) ; x = par(g.e(t)); y = old or par(g.e(t))
    if r.random() < .3: x, y = y, x
    s = H + f"def lp : Nat → {T} → {T} → UInt64 → UInt64\n  | 0, s, q, a => "
    k = G(r, .5); k.env = [("s", t), ("q", t), ("a", "U")]; s += k.end() + f"\n  | j + 1, s, q, a => {L + '; ' if L else ''}lp j {x} {y} (a + 1)\n"
    g = G(r, r.choice([0, 0, .3])); g.env = [("a", "U")]; b = "; ".join(g.let() for _ in range(r.randrange(1, 4))); i = par(g.e(t)); j = r.choice([i, par(g.e(t))])
    return s + f"def f (a : UInt64) : UInt64 := {b}; lp {r.randrange(5)} {i} {j} a\ndef m (i : List UInt8) : List UInt8 := put [] (f (rd i 0))\n"
def prog(seed):
    r = random.Random(seed); g = G(r, r.choice([0, 0, 0, .1, .4])); t = r.choice("OOTXN"); s = H
    g.env = [("s", t), ("a", "U")]; L = "; ".join(g.let() for _ in range(r.randrange(0, 3))); nx = g.e(t); nx = nx if nx[0] in "({⟨" or " " not in nx else f"({nx})"
    s += f"def lp : Nat → {TY[t]} → UInt64 → {TY[t]}\n  | 0, s, a => s\n  | j + 1, s, a => {L + '; ' if L else ''}lp j {nx} (a + 1)\n"
    g.env = [("a", "U")]; g.used = set(); b = "; ".join(g.let() for _ in range(r.randrange(2, 7)))
    i = g.e(t); i = i if i[0] in "({⟨" or " " not in i else f"({i})"; g.env.append(("w", t)); b += f"; let w := lp {r.randrange(4)} {i} a; " + "; ".join(g.let() for _ in range(r.randrange(1, 3)))
    s += f"def f (a : UInt64) : UInt64 := {b}; {g.end()}\n"; x = g.var("L")
    return s + "def m (i : List UInt8) : List UInt8 := put [] (f (rd i 0))\n"
if __name__ == "__main__":
    seed, n = int(sys.argv[1]), int(sys.argv[2]); C = [(f"b{k}", (prog if k % 2 else prog2)(seed + k)) for k in range(n)]
    v = chk.run(chk.S + "/buffuzz", C, verbose=False); print(collections.Counter(v.values())); assert sum(x == "ACCEPT" for x in v.values()) > n // 20
