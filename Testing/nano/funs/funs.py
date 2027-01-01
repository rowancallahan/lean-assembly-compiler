#!/usr/bin/env python3
"""funs.py FILE: a prototype of two stages in front of nano (Testing/notes/FUNS.md); outside of the compiler, trusted by nobody.
1. Functions given to functions: one copy of the def for each function that is given; what the function has caught becomes ordinary parameters.
2. Operators of the user's own instances become calls of ordinary defs.
It reads a small part of Lean: structures of numbers, defs with written types, instances. Everything else stops it (AssertionError or No).
Prints the program without functions as values, in nano's words. `lemmas` gives for each new def the statement that it equals what the user wrote."""
import re, sys
class No(Exception): """the program is refused, with the reason"""
def no(s): raise No(s)
# ---- reading. A tree is a tuple: ('v', name) ('n', number) ('call', head, args) ('fun', names, body) ('let', name, type, value, body) ('if', c, a, b) ('op', sign, a, b) ('get', e, field) ('mk', items) ('ty', e, type) ('dot', name, args)
TOK = re.compile(r"\s+|/-.*?-/|--[^\n]*|(0x[0-9a-fA-F]+|\d+|[A-Za-z_α-ωΑ-Ω][\w']*(?:\.[A-Za-z_]\w*)*|\.[A-Za-z_]\w*|:=|=>|->|→|×|@&|\^\^\^|&&&|\|\|\||<<<|>>>|==|!=|<=|>=|≤|≥|≠|&&|\|\||[-+*/%<>(){}⟨⟩,:;|·!=\[\]])", re.S)
def tokens(s):
    out = []; i = 0; line = 0
    while i < len(s):
        m = TOK.match(s, i); assert m, s[i:i + 30]
        if m[1]: k = s.rfind("\n", 0, i) + 1; out.append((m[1], s.count("\n", 0, i), i - k))
        i = m.end()
    return out + [("", -1, 0)]
PREC = {"||": 30, "&&": 35, "==": 50, "!=": 50, "=": 50, "<": 50, ">": 50, "≤": 50, "≥": 50, "<=": 50, ">=": 50, "|||": 55, "^^^": 58, "&&&": 60, "+": 65, "-": 65, "*": 70, "/": 70, "%": 70, "<<<": 75, ">>>": 75}
KEY = {"namespace", "end", "abbrev", "def", "structure", "instance", "where", "let", "fun", "if", "then", "else", "deriving"}
class Read:
    def __init__(s, text): s.t = tokens(text); s.i = 0; s.fresh = 0; s.ns = []; s.abbr = {}; s.known = set(); s.names = set()
    def full(s, n):
        """the type that n means here: innermost namespace first"""
        for k in range(len(s.ns), -1, -1):
            q = ".".join(s.ns[:k] + [n])
            if q in s.abbr: return s.abbr[q]
            if q in s.known: return q
        assert n in BASE, f"type {n}"; return n
    def p(s, k=0): return s.t[s.i + k][0]
    def eat(s, x=None): w = s.p(); assert x is None or w == x, (x, s.t[s.i:s.i + 6]); s.i += 1; return w
    def name(s): w = s.eat(); assert re.match(r"[^\W\d]", w) and w not in KEY, w; return w
    def type(s):
        while s.p() == "@&": s.eat()
        if s.p() == "(":
            i = 1
            while re.match(r"[^\W\d]", s.p(i)): i += 1
            if i > 1 and s.p(i) == ":":  # a named arrow: (n m : Nat) → ..
                s.i += i + 1; a = s.type(); s.eat(")"); assert s.p() in ("→", "->"); s.eat(); b = s.type(); a = [a] * (i - 1); return ("→", a + b[1], b[2]) if isinstance(b, tuple) else ("→", a, b)
            s.eat(); a = s.type(); s.eat(")")
        else: a = s.name(); a = "List UInt8" if a == "List" and s.eat("UInt8") else s.full(a)
        if s.p() == "×":  # only a × b × c of plain types
            s.eat(); b = s.type(); r = b[1] if isinstance(b, tuple) else []; f = b[1][0] if r else b; assert not isinstance(a, tuple) and not isinstance(f, tuple); t = f"{a} × {f}"; TUP[t] = (a, f); return ("→", [t] + r[1:], b[2]) if r else t
        if s.p() in ("→", "->"): s.eat(); b = s.type(); return ("→", [a] + b[1], b[2]) if isinstance(b, tuple) else ("→", [a], b)
        return a
    def binders(s):
        out = []
        while s.p() == "(":
            s.eat(); ns = [s.name()]
            while s.p() != ":": ns.append(s.name())
            s.eat(); ty = s.type(); s.eat(")"); out += [(n, ty) for n in ns]
        return out
    def expr(s, q=0):
        w = s.p()
        if w == "fun":
            s.eat(); ns = []
            while s.p() != "=>": ns.append(s.name())
            s.eat(); return ("fun", ns, s.expr())
        if w == "let":
            s.eat()
            if s.p() == "(":
                s.eat(); n = [s.eat()]
                while s.p() == ",": s.eat(); n.append(s.eat())
                s.eat(")"); s.eat(":="); a = s.expr()
                if s.p() == ";": s.eat()
                return ("lett", tuple(n), a, s.expr())
            n = s.name(); ty = None
            if s.p() == ":": s.eat(); ty = s.type()
            s.eat(":="); a = s.expr()
            if s.p() == ";": s.eat()
            return ("let", n, ty, a, s.expr())
        if w == "if": s.eat(); c = s.expr(); s.eat("then"); a = s.expr(); s.eat("else"); return ("if", c, a, s.expr())
        a = s.app()
        while s.p() in PREC and PREC[s.p()] >= q: o = s.eat(); a = ("op", o, a, s.expr(PREC[o] + 1))
        return a
    def app(s):
        h = s.atom(); args = []; line = s.t[s.i - 1][1]; col = min(s.t[k][2] for k in range(s.i) if s.t[k][1] == line)
        while (s.p() in ("(", "⟨", "fun", "[") or re.match(r"\w", s.p()) and s.p() not in KEY) and (s.t[s.i][1] == line or s.t[s.i][2] > col): args.append(s.expr() if s.p() == "fun" else s.atom())
        if not args: return h if h[0] != "get" else ("dot", h, [])
        return ("dot", h, args) if h[0] == "get" else ("call", h, args)
    def atom(s):
        w = s.eat()
        if w == "(":
            k = s.fresh; s.fresh = 0; e = s.expr()
            if s.p() == ":": s.eat(); e = ("ty", e, s.type())
            if s.p() == ",":
                l = [e]
                while s.p() == ",": s.eat(); l.append(s.expr())
                e = ("tup", l)
            s.eat(")")
            if s.fresh: e = ("fun", [f"dot'{j}" for j in range(1, s.fresh + 1)], e)
            s.fresh = k
        elif w == "·": s.fresh += 1; e = ("v", f"dot'{s.fresh}")
        elif w == "⟨":
            l = [s.expr()]
            while s.p() == ",": s.eat(); l.append(s.expr())
            s.eat("⟩"); e = ("mk", l)
        elif w == "[": s.eat("]"); e = ("v", "[]")
        elif re.match(r"\d", w): e = ("n", int(w, 0))
        else:
            assert re.match(r"[^\W\d]", w) and w not in KEY, (w, s.t[s.i - 3:s.i + 4]); e = ("v", w)
        while s.p().startswith("."): e = ("get", e, s.eat()[1:])
        return e
    def program(s):
        P = {"structs": {}, "defs": {}, "inst": []}
        while s.p():
            w = s.eat()
            here = lambda n: ".".join(s.ns + [n])
            if w == "namespace": s.ns += s.name().split(".")
            elif w == "end": n = s.name().split("."); assert s.ns[-len(n):] == n; del s.ns[-len(n):]
            elif w == "abbrev": n = here(s.name()); s.eat(":="); s.abbr[n] = s.type()
            elif w == "structure":
                n = here(s.name()); s.eat("where"); f = []
                while s.p() and s.p() not in KEY:
                    ns = [s.name()]
                    while s.p() != ":": ns.append(s.name())
                    s.eat(); ty = s.type(); f += [(x, ty) for x in ns]
                P["structs"][n] = f; s.known.add(n)
                if s.p() == "deriving": s.eat(); s.derive(P, n)
            elif w == "deriving":  # deriving instance BEq for W
                s.eat("instance"); c = s.name(); assert s.eat() == "for"; s.one(P, c, s.type())
            elif w == "instance":
                if s.p() == "(": no("an instance with a priority or with parameters")
                own = s.name() if s.p() != ":" else None
                s.eat(":"); c = s.name(); c in METHOD or no(f"an instance of {c}")  # HAdd, OfNat, .. would win over Add and Zero
                t = s.type(); t in P["structs"] or no(f"an instance for {t}: it would change what the operators mean there")
                k = len(P["inst"]); n = f"inst{c}{t}'{k}"  # Lean: instAddW, instAddW_1
                if s.p() == ":=": s.eat(); s.eat("⟨"); body = s.expr(); s.eat("⟩")
                else:
                    s.eat("where"); f = s.name(); assert f == METHOD[c], f; bs = []
                    while s.p() != ":=": bs.append(s.name())
                    s.eat(); body = s.expr(); body = ("fun", bs, body) if bs else body
                r = "Bool" if c == "BEq" else t; zero = c == "Zero"
                if not zero: assert body[0] in ("fun", "v"); ns = body[1] if body[0] == "fun" else ["x", "y"]; body = body[2] if body[0] == "fun" else ("call", body, [("v", "x"), ("v", "y")]); assert len(ns) == 2
                P["defs"][n] = {"params": [] if zero else [(q, t) for q in ns], "ret": r, "body": body, "inst": c, "at": k, "ns": s.ns[:], "lean": s.auto(c, t, own)}; P["inst"].append((c, t, n))
            else:
                assert w == "def", (w, s.t[s.i - 2:s.i + 3]); n = here(s.name()); assert n not in P["defs"]; ns0 = s.ns; s.ns = n.split(".")[:-1]; ps = s.binders(); s.eat(":"); ty = s.type()  # inside of `def W.f` a name means W.k first, as inside of `namespace W`
                if s.p() == ":=": s.eat(); d = {"params": ps, "ret": ty, "body": s.expr()}
                else:  # the loop: | 0, .. => e | n + 1, .. => e
                    a = ty[1]; lst = a[0] == "Buf"; assert lst or a[0] == "Nat"; rows = []; head = None  # or over a list: | [], .. => e | c :: t, .. => e
                    for k in (0, 1):
                        s.eat("|")
                        if lst and k: head = s.name(); s.eat(":"); s.eat(":"); ns = [s.name()]
                        elif lst: s.eat("["); s.eat("]"); ns = [None]
                        else: z = s.eat(); ns = [None if k == 0 and z == "0" else z]
                        if k and not lst: s.eat("+"); s.eat("1")
                        while s.p() == ",": s.eat(); ns.append(s.eat())
                        s.eat("=>"); rows.append((ns, s.expr())); assert len(ns) == len(a)
                    d = {"params": ps, "loop": rows, "cols": a, "ret": ty[2], "head": head}
                d["at"] = len(P["inst"]); d["ns"] = s.ns; s.ns = ns0; P["defs"][n] = d
        return P
    def auto(s, c, t, own):
        """the name that Lean gives to an instance; only the lemmas need it"""
        n = ".".join(s.ns + [own or f"inst{c}{'' if t == '.'.join(s.ns) else t.split('.')[-1]}"]); k = 0
        while n + (f"_{k}" if k else "") in s.names: k += 1
        n += f"_{k}" if k else ""; s.names.add(n); return n
    def derive(s, P, t):
        while True:
            s.one(P, s.name(), t)
            if s.p() != ",": return
            s.eat()
    def one(s, P, c, t):
        """what Lean derives; DecidableEq gives `==` too, but every BEq comes before it"""
        assert c in ("BEq", "DecidableEq", "Repr", "Inhabited"), c
        if c in ("BEq", "DecidableEq"): k = len(P["inst"]); n = f"inst{c}{t}'{k}"; P["defs"][n] = {"params": [("x", t), ("y", t)], "ret": "Bool", "fields": t, "inst": c, "at": k, "ns": s.ns[:], "lean": s.auto(c, t, None)}; P["inst"].append((c, t, n))
BASE = {"UInt64", "UInt8", "Nat", "Bool", "Buf"}; TO = {("UInt64", "toUInt8"): "UInt8", ("UInt8", "toUInt64"): "UInt64", ("Nat", "toUInt64"): "UInt64", ("Nat", "toUInt8"): "UInt8"}
METHOD = {"Add": "add", "Sub": "sub", "Mul": "mul", "XorOp": "xor", "AndOp": "and", "OrOp": "or", "BEq": "beq", "Zero": "zero"}
CLASS = {"+": "Add", "-": "Sub", "*": "Mul", "^^^": "XorOp", "&&&": "AndOp", "|||": "OrOp", "==": "BEq", "!=": "BEq"}
TUP = {}  # the two halves of a tuple type
PRE = {"min": (["UInt64", "UInt64"], "UInt64"), "max": (["UInt64", "UInt64"], "UInt64"), "rd": (["List UInt8", "UInt64"], "UInt64"), "len": (["List UInt8"], "UInt64"), "len'": (["List UInt8"], "Nat"), "put": (["List UInt8", "UInt64"], "List UInt8"), "bget": (["Buf", "UInt64"], "UInt64"), "bset": (["Buf", "UInt64", "UInt64"], "Buf"), "bpush": (["Buf", "UInt64"], "Buf"), "bsize": (["Buf"], "UInt64"), "bnew": ([], "Buf"), "[]": ([], "List UInt8")}
LIB = """def Buf.mapGo (f : UInt64 → UInt64) : Buf → Buf → Buf
  | [], o => o
  | c :: t, o => Buf.mapGo f t (bpush o (f c))
def Buf.foldGo (f : UInt64 → UInt64 → UInt64) : Buf → UInt64 → UInt64
  | [], a => a
  | c :: t, a => Buf.foldGo f t (f a c)
def Buf.map (f : UInt64 → UInt64) (b : Buf) : Buf := Buf.mapGo f b bnew
def Buf.foldl (f : UInt64 → UInt64 → UInt64) (a : UInt64) (b : Buf) : UInt64 := Buf.foldGo f b a
"""  # `b.map f` and `b.foldl f a` of Lean's lists; that they are equal for every list is one theorem (maps.lean). No loop count: behind it the result would silently be another. nano refuses `c :: t` on a Buf until it can compile it
isf = lambda t: isinstance(t, tuple)
class Stage:
    """One pass over the defs that `m` needs. A value of a function type is (head, caught): head a def of the output, caught a list of (expression, type); its first parameters are the caught ones."""
    def __init__(s, text):
        s.P = Read(text).program(); lib = Read(LIB).program()["defs"]; assert not set(lib) & set(s.P["defs"])
        s.D = {**lib, **s.P["defs"]}; s.out = {}; s.order = []; s.busy = []; s.k = 0; s.nm = {}; s.lem = []; s.given = {}; s.at = 10 ** 9; s.ns = []
    def res(s, n):
        """the def that n means in the namespace of the def under work"""
        for k in range(len(s.ns), -1, -1):
            q = ".".join(s.ns[:k] + [n])
            if q in s.D: return q
        return n
    def str(s, n): return next((q for q in (".".join(s.ns[:k] + [n]) for k in range(len(s.ns), -1, -1)) if q in s.P["structs"]), None)
    def new(s, base): s.k += 1; return f"{base.replace(chr(39), '')}'{s.k}"  # a name with ' that no other name of the program has: checked in `run`
    def typed(s, e, t, want): assert want is None or t == want, (e, t, want); return e, t
    # -- expressions: env: name -> (new name, type) or ('F', head, caught, type); returns (tree, type); pre: the lets that must stand in front (caught values, computed once)
    def ex(s, e, env, want=None):
        k = e[0]
        if k == "n":
            if want in s.P["structs"]: assert e[1] == 0; n = s.inst("Zero", want, False); d = s.D[n]; old = s.at, s.ns; s.at, s.ns = d["at"], d["ns"]; r = s.ex(d["body"], {}, want); s.at, s.ns = old; return r  # its value itself: nano refuses `c.a` for a constant c
            return e, want or "UInt64"
        if k == "ty": return s.ex(e[1], env, e[2])
        if k == "if": c = s.cond(e[1], env); a, t = s.ex(e[2], env, want); b, t = s.ex(e[3], env, t); return ("if", c, a, b), t
        if k == "let": return s.let(e, env, want)
        if k == "tup":
            q = [s.ex(x, env) for x in e[1]]; t = q[-1][1]
            for _, u in reversed(q[:-1]): t, h = f"{u} × {t}", (u, t); TUP[t] = h
            return s.typed(("tup", [x for x, _ in q]), t, want)
        if k == "lett":
            x, t = s.ex(e[2], env); N = []; env2 = dict(env)
            for i, n in enumerate(e[1]):
                if i < len(e[1]) - 1: u, t = TUP.get(t) or no("a pattern with too many names")
                else: u = t
                q = "_" if n == "_" else s.new(n); N.append(q)
                if n != "_": env2[n] = (q, u)
            r, t = s.ex(e[3], env2, want); return ("lett", tuple(N), x, r), t
        if k == "mk":
            f = s.P["structs"].get(want) or no(f"⟨ ⟩ without a known type"); assert len(f) == len(e[1]); return ("mk", [s.ex(x, env, t)[0] for x, (_, t) in zip(e[1], f)], want), want
        if k == "op":
            if e[1] in ("&&", "||", "=", "<", ">", "≤", "≥", "<=", ">="): return s.cond(e, env), "Bool"
            t = want if want and e[1] not in ("==", "!=") else s.ex(e[3] if e[2][0] == "n" else e[2], env)[1]; a, _ = s.ex(e[2], env, t); b, _ = s.ex(e[3], env, "UInt64" if e[1] in ("<<<", ">>>") else t)
            if t in s.P["structs"]:
                n = s.inst(CLASS.get(e[1]) or no(f"no class for {e[1]}"), t); c = ("call", ("v", n), [a, b])
                return s.typed(("not", c) if e[1] == "!=" else c, "Bool" if e[1] in ("==", "!=") else t, want)
            return ("op", e[1], a, b), "Bool" if e[1] in ("==", "!=") else t
        if k == "v" and e[1] in env:
            v = env[e[1]]
            if v[0] == "F": no(f"the function {e[1]} is used as a value") if not isf(want) else None
            return s.typed(("v", v[0]), v[1], want)
        if k == "v" and "." in e[1] and e[1].split(".")[0] in env:  # w.a.b, or w.f
            p = e[1].split("."); return s.ex(s.gets(("v", p[0]), p[1:]), env, want)
        if k == "v": return s.call(e, [], env, want)
        if k == "dot" or k == "get":
            g, args = (e[1], e[2]) if k == "dot" else (e, []); r, t = s.ex(g[1], env); f = dict(s.P["structs"].get(t, []))
            if (t, g[2]) in TO and not args: return s.typed(("get", r, g[2]), TO[t, g[2]], want)
            if g[2] in f and not args: return s.typed(("get", r, g[2]), f[g[2]], want)
            n = f"{t}.{g[2]}"; d = s.D.get(n) or no(f"{n} is not known"); at = [x for _, x in d["params"]].index(t); return s.call(("v", n), args[:at] + [("done", r, t)] + args[at:], env, want)
        if k == "done": return s.typed(e[1], e[2], want)
        if k == "call":
            if e[1][0] == "v" and "." in e[1][1] and e[1][1].split(".")[0] in env: p = e[1][1].split("."); return s.ex(("dot", ("get", s.gets(("v", p[0]), p[1:-1]), p[-1]), e[2]), env, want)
            if e[1][0] == "fun":  # applied on the spot
                f = e[1]; assert len(f[1]) == len(e[2]); b = f[2]
                T = [s.ex(a, env) for a in e[2]]; env2 = dict(env); L = []
                for n, (a, t) in zip(f[1], T): q = s.new(n); L.append((q, a, t)); env2[n] = (q, t)
                r, t = s.ex(b, env2, want)
                for q, a, ty in reversed(L): r = ("let", q, ty, a, r)
                return r, t
            return s.call(e[1], e[2], env, want)
        no(f"a function stands where a value of type {want} is needed" if k == "fun" else f"form {k}")
    def gets(s, e, p):
        for f in p: e = ("get", e, f)
        return e
    def cond(s, e, env):
        if e[0] == "op" and e[1] in ("&&", "||"): return ("op", e[1], s.cond(e[2], env), s.cond(e[3], env))
        if e[0] == "op" and e[1] in PREC and PREC[e[1]] == 50 and e[1] not in ("==", "!="):
            _, t = s.ex(e[3], env) if e[2][0] == "n" else s.ex(e[2], env); return ("op", e[1], s.ex(e[2], env, t)[0], s.ex(e[3], env, t)[0])
        c, t = s.ex(e, env); assert t == "Bool", (e, t); return c
    def let(s, e, env, want):
        _, n, ty, a, b = e; F = s.isfun(a, env, ty)
        if F:  # a name for a function: what it catches is computed here
            pre = []; v = s.fn(a, F, env, pre); env2 = {**env, n: v}; r, t = s.ex(b, env2, want)
            for q, x, t1 in reversed(pre): r = ("let", q, t1, x, r)
            return r, t
        x, t1 = s.ex(a, env, ty); q = s.new(n); r, t = s.ex(b, {**env, n: (q, t1)}, want); return ("let", q, t1, x, r), t
    def isfun(s, a, env, ty):
        """the type, if this is a function"""
        if isf(ty): return ty
        if a[0] == "ty": return a[2] if isf(a[2]) else None
        if a[0] == "fun": no("`let f := fun ..` needs a written type")
        h, n = (a[1], len(a[2])) if a[0] == "call" else (a, 0); h = ("v", s.res(h[1])) if h[0] == "v" and h[1] not in env else h
        if h[0] == "v" and h[1] in env and env[h[1]][0] == "F": t = env[h[1]][3]; return ("→", t[1][n:], t[2]) if n < len(t[1]) else None
        if h[0] == "v" and h[1] in s.D and h[1] not in env: p = s.pars(h[1]); r = s.D[h[1]]["ret"]; return ("→", p[n:], r) if n < len(p) else None
    def pars(s, n): d = s.D[n]; return [t for _, t in d["params"]] + d.get("cols", [])
    # -- a function that is given: (‘F’, head, caught, type)
    def fn(s, a, ty, env, pre):
        if a[0] == "ty": assert a[2] == ty; a = a[1]
        if a[0] == "if": no("which function is given is chosen at run time")
        h, args = (a[1], a[2]) if a[0] == "call" else (a, []); h = ("v", s.res(h[1])) if h[0] == "v" and h[1] not in env else h
        if h[0] == "v" and h[1] in env and env[h[1]][0] == "F":
            v = env[h[1]]
            if not args: assert v[3] == ty, (v[3], ty); return v
            more = [s.keep(x, t, env, pre) for x, t in zip(args, v[3][1])]; return ("F", v[1], v[2] + more, ("→", v[3][1][len(args):], v[3][2]))
        if h[0] == "v" and h[1] not in env and (h[1] in s.D or h[1] in PRE):
            T = s.pars(h[1]) if h[1] in s.D else PRE[h[1]][0]; r = s.D[h[1]]["ret"] if h[1] in s.D else PRE[h[1]][1]; n = len(args)
            if ("→", T[n:], r) != ty: no(f"{h[1]} has another type than the parameter")
            if any(isf(t) for t in T[n:]): no("a function that itself takes a function is given")
            if h[1] in s.D and "loop" in s.D[h[1]]:  # its fuel comes first in our text: a `fun` around it puts the caught values in front
                env2 = {}
                for i, (x, t) in enumerate(zip(args, T)):
                    if isf(t): env2[f"t'{i}"] = s.fn(x, t, env, pre)
                    else: q = s.new("c"); pre.append((q, s.ex(x, env, t)[0], t)); env2[f"t'{i}"] = (q, t)
                N = [f"t'{i}" for i in range(len(T))]; return s.fn(("fun", N[n:], ("call", h, [("v", x) for x in N])), ty, env2, pre)
            fs = []; caught = []
            for x, t in zip(args, T):
                if isf(t): fs.append(s.fn(x, t, env, pre)); caught += fs[-1][2]
                else: caught.append(s.keep(x, t, env, pre))
            w = s.copy(h[1], fs) if fs else h[1] if h[1] in PRE else s.need(h[1]); s.given.setdefault(w, set()).add(len(caught)); return ("F", w, caught, ty)
        if a[0] == "fun":
            if len(a[1]) != len(ty[1]): no("`fun` with more or fewer names than the type has arrows")
            free = [n for n in s.free(a[2], set(a[1])) if n in env]; env2 = {}; caught = []; P = []; K = []
            for n in free:
                if env[n][0] == "F":
                    _, h1, c1, t1 = env[n]; K.append(h1); q = [(s.new("c"), t) for _, t in c1]; P += q; caught += c1; env2[n] = ("F", h1, [(("v", x), t) for x, t in q], t1)
                else: q = s.new(n); P.append((q, env[n][1])); caught.append((("v", env[n][0]), env[n][1])); env2[n] = (q, env[n][1])
            B = [(s.new(n), t) for n, t in zip(a[1], ty[1])]; env2.update({n: b for n, b in zip(a[1], B)}); key = ("fun", repr(a), repr(ty), s.at, tuple(s.ns), tuple(sorted((n, repr(env[n][1]) if env[n][0] != "F" else env[n][1]) for n in free)))
            if key in s.nm: return ("F", s.nm[key], caught, ty)
            name = s.new("fun"); s.nm[key] = name; body, _ = s.ex(a[2], env2, ty[2]); s.emit(name, {"params": P + B, "ret": ty[2], "body": body}, (None, len(P), None)); return ("F", name, caught, ty)
        no("a function that is itself computed" if a[0] in ("call", "let") else f"no function: {a[0]}")
    def keep(s, x, t, env, pre):
        """a caught value: computed once, where the function is made"""
        if isf(t): no("a function caught by a partial application")
        e, t = s.ex(x, env, t)
        if e[0] in ("v", "n"): return e, t
        q = s.new("c"); pre.append((q, e, t)); return ("v", q), t
    def free(s, e, bound):
        out = []
        def go(e, b):
            if not isinstance(e, tuple): return
            k = e[0]
            if k == "v": n = e[1].split(".")[0]; out.append(n) if n not in b and n not in out else None
            elif k == "fun": go(e[2], b | set(e[1]))
            elif k == "let": go(e[3], b); go(e[4], b | {e[1]})
            elif k == "lett": go(e[2], b); go(e[3], b | set(e[1]))
            elif k == "tup": [go(x, b) for x in e[1]]
            elif k == "op": go(e[2], b); go(e[3], b)
            elif k in ("call", "dot"): go(e[1], b); [go(x, b) for x in e[2]]
            elif k == "mk": [go(x, b) for x in e[1]]
            elif k in ("get", "ty"): go(e[1], b)
            elif k == "if": [go(x, b) for x in e[1:]]
        go(e, frozenset(bound)); return out
    def call(s, h, args, env, want):
        assert h[0] == "v", h; n = h[1] if h[1] in env else s.res(h[1])
        if n in env:
            v = env[n]; assert v[0] == "F", f"{n} is no function"; _, head, caught, ty = v
            if len(args) < len(ty[1]): no(f"{n} gets too few arguments: the result would be a function")
            assert len(args) == len(ty[1]); return s.typed(("call", ("v", head), [c for c, _ in caught] + [s.ex(x, env, t)[0] for x, t in zip(args, ty[1])]), ty[2], want)
        if n in PRE: T, r = PRE[n]; assert len(T) == len(args), n; return s.typed(("call", h, [s.ex(x, env, t)[0] for x, t in zip(args, T)]), r, want)
        if n not in s.D and n.endswith(".mk") and len(args) == len(s.P["structs"].get(s.str(n[:-3]), ())): return s.typed(*s.ex(("mk", args), env, s.str(n[:-3])), want)
        if n not in s.D: no(f"{n} is not known")
        T = s.pars(n); r = s.D[n]["ret"]
        if isf(r): no(f"{n} returns a function")
        if len(args) < len(T): no(f"{n} gets too few arguments: the result would be a function")
        assert len(args) == len(T), n
        pre = []; fs = []; A = []
        for x, t in zip(args, T):
            if isf(t): fs.append(s.fn(x, t, env, pre)); A.append([c for c, _ in fs[-1][2]])
            else: A.append([s.ex(x, env, t)[0]])
        if "loop" in s.D[n]: A.insert(0, A.pop(len(s.D[n]["params"])))  # nano wants the fuel first
        e = ("call", ("v", s.copy(n, fs) if fs else s.need(n)), sum(A, []))
        for q, x, t in reversed(pre): e = ("let", q, t, x, e)
        return s.typed(e, r, want)
    # -- defs
    def inst(s, c, t, make=True):
        """Lean takes the last instance that stands before the place where the operator is written"""
        L = [n for k, (d, u, n) in enumerate(s.P["inst"]) if k < s.at and (d, u) == (c, t)] or [n for k, (d, u, n) in enumerate(s.P["inst"]) if k < s.at and c == "BEq" and (d, u) == ("DecidableEq", t)] or no(f"no instance {c} {t} here")
        return s.need(L[-1]) if make else L[-1]
    def need(s, n):
        if n not in s.out and n not in s.busy: s.make(n, n, [])
        return n
    def copy(s, n, fs):
        """the copy of n for these functions: one for each kind of head and caught types"""
        key = (n, repr([(f[1], [t for _, t in f[2]]) for f in fs]))
        if key in s.nm: return s.nm[key]
        if any(b[0] == n for b in s.busy if isinstance(b, tuple)): no(f"{n} calls itself with another function: there could be endless copies")
        if s.k > 5000: no("too many copies")
        s.nm[key] = name = s.new(n); s.make(n, name, fs); return name
    def make(s, n, name, fs):
        d = s.D[n]; old = s.at, s.ns; s.at, s.ns = d["at"], d["ns"]
        if "fields" in d and "body" not in d:  # derived: field by field
            b = None
            for x, _ in s.P["structs"][d["fields"]]: q = ("op", "==", ("get", ("v", "x"), x), ("get", ("v", "y"), x)); b = q if b is None else ("op", "&&", b, q)
            d["body"] = b
        s.busy.append((n, name) if fs else n); T = s.pars(n); it = iter(fs); sig = [("F", f[1], [t for _, t in f[2]]) if isf(t) else ("v", t) for t in T for f in [next(it) if isf(t) else None]]
        def bind(names, types, sig):
            P = []; env = {}
            for x, t, g in zip(names, types, sig):
                if g[0] == "F": q = [(s.new("c"), u) for u in g[2]]; P.append(q); env[x] = ("F", g[1], [(("v", y), u) for y, u in q], t)
                else: y = "_" if x in (None, "_") else s.new(x); P.append([(y, t)]); env[x] = (y, t)
            return P, env
        k = len(d["params"]); P, e0 = bind([x for x, _ in d["params"]], T[:k], sig[:k])
        if "loop" in d:
            rows = []; hd = None
            for r, (ns, body) in enumerate(d["loop"]):
                Q, e1 = bind(ns, T[k:], sig[k:])
                if r and d["head"]: hd = s.new(d["head"]); e1 = {d["head"]: (hd, "UInt64"), **e1}
                rows.append((Q[0] + sum(P + Q[1:], []), s.ex(body, {**e0, **e1}, d["ret"])[0]))
            new = {"rows": rows, "ret": d["ret"], "head": hd}; sig = [sig[k]] + sig[:k] + sig[k + 1:]
        else: new = {"params": sum(P, []), "ret": d["ret"], "body": s.ex(d["body"], e0, d["ret"])[0]}
        s.busy.pop(); s.at, s.ns = old; s.emit(name, new, (n, sig, k))
    def emit(s, name, d, of): s.out[name] = d; s.order.append(name); s.lem.append((name, of)) if of else None
    def nil(s, t):
        if t in s.P["structs"]: return ("mk", [s.nil(u) for _, u in s.P["structs"][t]], t)
        return ("v", "true") if t == "Bool" else ("v", "bnew") if t == "Buf" else ("v", "[]") if t.startswith("List") else ("tup", [s.nil(u) for u in TUP[t]]) if t in TUP else ("n", 0)
    def run(s, text=None):
        assert "m" in s.D; s.need("m"); copied = lambda n: any(k[0] == n for k in s.nm)
        for n, d in s.P["defs"].items():  # also what nobody calls: nano must see it, since Lean checks it
            if n != "m" and "fields" not in d and not any(isf(t) for t in s.pars(n)): s.need(n)
        for n in s.P["defs"]:  # one that takes functions and is never called: a copy with stand-ins, only so that it is checked
            if any(isf(t) for t in s.pars(n)) and not copied(n):
                fs = []
                for t in s.pars(n):
                    if isf(t): q = s.new("any"); s.emit(q, {"params": [(s.new("c"), u) for u in t[1]], "ret": t[2], "body": s.nil(t[2])}, None); fs.append(("F", q, [], t))
                s.copy(n, fs)
        s.order.remove("m"); s.order.append("m")
        return s
def front(e):
    """the lets inside of e, and e without them; those in a branch of an `if` stay there. All names are different, so nothing is caught"""
    k = e[0]
    if k == "let": L, a = front(e[3]); M, b = front(e[4]); return L + [(e[1], e[2], a)] + M, b
    if k == "lett": L, a = front(e[2]); M, b = front(e[3]); return L + [(e[1], None, a)] + M, b
    if k == "tup": Q = [front(x) for x in e[1]]; return sum([q for q, _ in Q], []), ("tup", [x for _, x in Q])
    if k == "if": L, c = front(e[1]); return L, ("if", c, flat(e[2]), flat(e[3]))
    if k in ("op", "call", "mk", "get", "not"):
        if k == "get" and e[1][0] == "mk":
            x = e[1][1][FIELDS[e[1][2]].index(e[2])]
            if x[0] != "n": return front(x)
            LEAN.append(0); return [(f"n'{len(LEAN)}", "UInt64", x)], ("v", f"n'{len(LEAN)}")  # a name, so that its type is written
        L = []; f = lambda x: (lambda q: (L.extend(q[0]), q[1])[1])(front(x))
        return (L, ("op", e[1], f(e[2]), f(e[3]))) if k == "op" else (L, ("call", e[1], [f(x) for x in e[2]])) if k == "call" else (L, ("mk", [f(x) for x in e[1]], e[2])) if k == "mk" else (L, (k, f(e[1])) + e[2:])
    return [], e
def flat(e):
    L, b = front(e)
    for q, t, a in reversed(L): b = ("let", q, t, a, b) if isinstance(q, str) else ("lett", q, a, b)
    return b
FIELDS = {}; LEAN = [False]  # for Lean the type stands behind each { }
def show(e, nano=True, low=False):
    k = e[0]; g = lambda x: show(x, nano, True); w = lambda t: f"({t})" if low else t; N = lambda n: name(n) if nano else n
    if k == "v": return N(e[1])
    if k == "tup": return "(" + ", ".join(show(x, nano) for x in e[1]) + ")"
    if k == "lett": return w(f"let ({', '.join('_' if n == '_' else N(n) for n in e[1])}) := {show(e[2], nano)}; {show(e[3], nano)}")
    if k == "n": return str(e[1])
    if k == "op": return w(f"{g(e[2])} {e[1]} {g(e[3])}")
    if k == "not": return w(f"!{g(e[1])}")
    if k == "call": return w(N(e[1][1]) + "".join(" " + g(a) for a in e[2])) if e[2] else N(e[1][1])
    if k == "get": return f"{g(e[1])}.{e[2]}"
    if k == "mk": return "(" * LEAN[0] + "{ " + ", ".join(f"{f} := {show(x, nano)}" for f, x in zip(FIELDS[e[2]], e[1])) + " }" + (f" : {e[2]})" if LEAN[0] else "")
    if k == "if": return w(f"if {show(e[1], nano)} then {show(e[2], nano)} else {show(e[3], nano)}")
    if k == "let": return w(f"let {N(e[1])}{' : ' + tn(e[2]) if e[3][0] in ('mk', 'n', 'if') or e[2] in ('UInt64', 'Bool') else ''} := {show(e[3], nano)}; {show(e[4], nano)}")
    assert 0, k
tn = lambda t: t if LEAN[0] else t.replace(".", "_")
def name(n): return re.sub('^inst', 'on', n).replace('.', '_').replace("'", '_')  # nano refuses names such as instAddWord: Lean makes them
def text(s, structs=True):
    """the program without functions as values"""
    out = []; LEAN[:] = [not structs]; FIELDS.update({n: [x for x, _ in f] for n, f in s.P["structs"].items()})
    if structs:
        for n, f in s.P["structs"].items(): out.append(f"structure {tn(n)} where\n" + "".join(f"  {x} : {tn(t)}\n" for x, t in f))
    for n in s.order:
        d = s.out[n]
        if "rows" in d:
            out.append(f"def {name(n)} : {' → '.join(tn(t) for _, t in d['rows'][0][0])} → {tn(d['ret'])}\n")
            for k, (Q, b) in enumerate(d["rows"]): out.append(f"  | {('[]' if d['head'] else '0') if k == 0 else name(d['head']) + ' :: ' + name(Q[0][0]) if d['head'] else name(Q[0][0]) + ' + 1'}{''.join(', ' + name(x) for x, _ in Q[1:])} => {show(flat(b))}\n")
        else: out.append(f"def {name(n)}{''.join(f' ({name(x)} : {tn(t)})' for x, t in d['params'])} : {tn(d['ret'])} := {show(flat(d['body']))}\n")
    r = "".join(out); assert len(set(map(name, s.order))) == len(s.order); return r
HEAD = {**{c: f"@H{h}.h{h} _ _ _ (@{i} _ {{}})" for c, h, i in (("Add", "Add", "instHAdd"), ("Sub", "Sub", "instHSub"), ("Mul", "Mul", "instHMul"), ("XorOp", "Xor", "instHXorOfXorOp"), ("AndOp", "And", "instHAndOfAndOp"), ("OrOp", "Or", "instHOrOfOrOp"))}, "BEq": "@BEq.beq _ {}", "Zero": "@Zero.zero _ {}", "DecidableEq": "@BEq.beq _ (@instBEqOfDecidableEq _ {})"}
def lemmas(s):
    """for Lean, behind the user's program and `namespace Out` with ours: each new def is what the user wrote, at the functions that were given"""
    out = ["attribute [irreducible] " + " ".join(f"_root_.{n}" for n, d in s.D.items() if "loop" in d) + "\n"]; done = []
    for nm, (n, sig, k) in s.lem:
        if n is None:  # a `fun`: opened, so that what is inside can be rewritten too
            d = s.out[nm]; w = name(nm); P = d["params"][:sig]; A = d["params"][sig:]
            out.append(f"theorem {w}_eq{''.join(f' ({name(x)} : {t})' for x, t in P)} : {' '.join([w] + [name(x) for x, _ in P])} = fun {' '.join(name(x) for x, _ in A)} => {show(d['body'])} := rfl\n"); done.append(w + "_eq"); continue
        d = s.D[n]; loop = "loop" in d; P = []; left = []; right = []
        for i, g in enumerate(sig):
            if g[0] == "v": P.append((f"a{i}", g[1])); left.append(f"a{i}"); right.append(f"a{i}")
            else: q = [(f"a{i}_{j}", t) for j, t in enumerate(g[2])]; P += q; left += [x for x, _ in q]; right.append("(" + " ".join([name(g[1])] + [x for x, _ in q]) + ")")
        if loop: right.insert(k, right.pop(0))
        c = d.get("inst"); w = name(nm); user = f"_root_.{n}" if c is None else HEAD[c].format(f"_root_.{d['lean']}")
        R = " ".join([user] + right); L = " ".join([w] + left); B = "".join(f" ({x} : {t})" for x, t in P); S = ", ".join(done); U = f", _root_.{n}" if c is None else ""
        rest = " ".join(x for x, _ in P[1:]); h = f"theorem {w}_eq{B} : {L} = {R} := by\n"
        if loop: out.append(h + f"  induction a0 generalizing {rest} with\n  | {("nil" if d["head"] else "zero")} => first | (simp only [{w}{U}{', ' * bool(S)}{S}]; done) | (simp only [{w}{U}{', ' * bool(S)}{S}]; rfl) | rfl\n  | {("cons c t ih" if d["head"] else "succ n ih")} => first | (simp only [{w}{U}, ih{', ' * bool(S)}{S}]; done) | (simp only [{w}{U}, ih{', ' * bool(S)}{S}]; rfl)\n")
        elif c == "DecidableEq": out.append(h + f"  simp only [{w}]; rw [Bool.eq_iff_iff]; cases a0; cases a1; simp{' [' + S + ']' if S else ''}\n")
        else: out.append(h + f"  first | (simp only [{w}{', ' * bool(S)}{S}]; rfl) | rfl | (simp only [{w}{U}{', ' * bool(S)}{S}]; done) | (simp only [{w}{U}{', ' * bool(S)}{S}]; rfl)\n")
        done.append(w + "_eq"); out.append(f"attribute [irreducible] {w}\n" if loop else "")  # so that no `rfl` runs a loop
        for j in s.given.get(nm, ()):  # given with j caught values
            out.append(f"theorem {w}_fn{j}{''.join(f' ({x} : {t})' for x, t in P[:j])} : {' '.join([w] + left[:j])} = fun {' '.join(left[j:])} => {R} := by\n  {'funext ' + ' '.join(left[j:]) + '; '}exact {w}_eq {' '.join(left)}\n"); done.append(f"{w}_fn{j}")
    return "".join(out)
if __name__ == "__main__":
    try: print(text(Stage(open(sys.argv[1]).read()).run()), end="")
    except No as e: print("refused:", e); sys.exit(1)
