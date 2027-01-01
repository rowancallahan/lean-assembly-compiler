#!/usr/bin/env python3
"""names.py FILE: a prototype of a stage in front of nano (Testing/notes/FORMS.md, 4): namespaces inside of each other, names with dots, and `x.f a` for a def `T.f` of the user's. Prints the text with plain names only
(`AES.Word.map` becomes `AES_Word_map`), or stops with the reason (No). It knows no types but those written at parameters; where it would have to guess, it refuses, and nano's types check the result."""
import re, sys
from forms import No, read, DECL
KEY = {"def", "abbrev", "structure", "inductive", "instance", "where", "let", "fun", "if", "then", "else", "match", "with", "deriving", "private", "have", "in", "Type"}; WORD = re.compile(r"[A-Za-z_α-ωΑ-Ω]"); OPEN = {"(": ")", "⟨": "⟩", "[": "]", "{": "}"}
CORE = {"Nat", "UInt8", "UInt16", "UInt32", "UInt64", "Bool", "Int", "List", "Buf", "Bytes", "Option", "Array", "Prod", "Type"}
class Names:
    def __init__(s, t): s.t = t; s.T = read(t); s.G = {}; s.F = {}; s.me = None; s.edit = []; s.n = 0; s.words = {x.w for x in s.T}
    def no(s, k, w): raise No(f"line {s.T[k].line}: {w}")
    def put(s, k, new): s.edit.append((s.T[k].a, s.T[k].b, new))
    word = lambda s, k: bool(WORD.match(s.T[k].w)) and s.T[k].w not in KEY
    touch = lambda s, k: s.T[k - 1].b == s.T[k].a  # nothing stands between this token and the one before
    def out(s, full): return full.replace(".", "_")
    def new(s, k, full, kind, **d):
        if any(p in CORE for p in full.split(".")): s.no(k, f"`{full}`: a name of Lean's own")
        if full in s.G: s.no(k, f"`{full}` is declared twice")
        o = s.out(full)
        if o != full and o in s.words or o in [s.out(g) for g in s.G]: s.no(k, f"`{full}` and `{o}` cannot both be there")
        s.n += 1; s.G[full] = {"kind": kind, "at": s.n, **d}
    def find(s, n, ns):
        """Lean: the longest beginning of n that is a name, and for it the innermost namespace. Returns (full name, the rest)"""
        p = n.split(".")
        for j in range(len(p), 0, -1):  # the definition's own name comes before all others, whichever namespace completes it
            if s.me and any(".".join(ns[:i] + p[:j]) == s.me for i in range(len(ns) + 1)):
                if j < len(p): raise No(f"in `{s.me}`: `{n}` begins with the definition's own name")
                return s.me, []
        for j in range(len(p), 0, -1):
            for i in range(len(ns), -1, -1):
                q = ".".join(ns[:i] + p[:j])
                if q in s.G: return q, p[j:]
        return None, p
    def run(s):
        T = s.T; k = 0; stack = []
        while T[k].w:
            w = T[k].w; ns = [x for kind, n in stack if kind == "namespace" for x in n]
            if w in ("namespace", "section"):
                if T[k].col: s.no(k, f"`{w}` starts in column 0")
                n = T[k + 1].w.split(".") if s.word(k + 1) and T[k + 1].line == T[k].line else []
                if w == "namespace" and not n: s.no(k, "`namespace` without a name")
                stack += [(w, [x]) for x in n] or [(w, [])]; s.cut(k, k + (len(n) > 0)); k += 1 + (len(n) > 0)
            elif w == "end":
                n = T[k + 1].w.split(".") if s.word(k + 1) and T[k + 1].line == T[k].line else []
                if not stack: s.no(k, "`end` without a beginning")
                for x in reversed(n) if n else [None]:
                    if not stack or stack[-1][1] != ([x] if x else []): s.no(k, f"`end`: expected {'the name ' + stack[-1][1][0] if stack and stack[-1][1] else 'no name'}")
                    stack.pop()
                s.cut(k, k + (len(n) > 0)); k += 1 + (len(n) > 0)
            elif w in ("def", "abbrev", "structure", "inductive", "instance"):
                e = k + 1
                while T[e].w and not (T[e].w in ("def", "abbrev", "structure", "inductive", "instance", "private", "@", "namespace", "section", "end", "theorem", "open") or T[e].w == "/--" and s.closes(e)): e += 1
                s.decl(k, e, ns); k = e
            elif w in ("open", "theorem"): s.no(k, f"`{w}`")
            else: k += 1
        o = s.t
        for a, b, n in sorted(s.edit, key=lambda x: (x[0], x[1]), reverse=True): o = o[:a] + n + o[b:]
        return o
    def closes(s, e):  # a doc comment in front of a declaration, not of a field
        return s.T[e + 1].w in DECL
    def cut(s, a, b): s.edit.append((s.T[a].a, s.T[b].b, ""))
    def decl(s, k, e, ns):
        T = s.T; w = T[k].w; me = None
        if w != "instance":
            n = T[k + 1].w
            if not s.word(k + 1) or n.startswith("_root_"): s.no(k, "this name is not supported")
            me = ".".join(ns + [n]); ns = me.split(".")[:-1]
        s.me = me  # also for its type, where Lean does not do it: then we refuse too much
        if w in ("structure", "inductive"):  # its name is known inside; then fields and constructors
            s.new(k, me, "type"); f = {}
            if T[k + 2].w != "where": s.no(k, f"`{w} {n} where` is expected")
            for j in range(k + 3, e):
                if w == "structure" and s.word(j) and T[j + 1].w == ":": f[T[j].w] = T[j + 2].w if s.word(j + 2) and (j + 3 == e or T[j + 3].line > T[j + 2].line) else None
                if w == "inductive" and T[j].w == "|": c = j + 1 + (T[j + 1].w == "/--"); s.new(c, f"{me}.{T[c].w}", "ctor")
            for x, t in f.items(): s.new(k, f"{me}.{x}", "field"); f[x] = s.find(t, ns)[0] if t else None
            if w == "structure": s.new(k, f"{me}.mk", "ctor")
            s.F[me] = f; s.put(k + 1, s.out(me)); s.body(k + 3, e, ns, {}, None, skip=w); return
        L = s.binders(k + 1 if w == "instance" else k + 2, e, ns); P = []; loop = False
        if w != "instance":
            j = k + 2; P = []
            while T[j].w == "(":
                c = s.close(j); m = next(i for i in range(j, c) if T[i].w == ":"); P += [s.type(m + 1, c, ns)] * (m - j - 1); j = c + 1
            if T[j].w == ":":
                a = i = j + 1; d = 0
                while i < e and not (d == 0 and T[i].w in (":=", "|")):
                    if d == 0 and T[i].w in ("→", "->"): P.append(s.type(a, i, ns)); a = i + 1
                    d += T[i].w in OPEN; d -= T[i].w in OPEN.values(); i += 1
                loop = T[i].w == "|"
        if me: s.new(k, me, "alias" if w == "abbrev" else "def", pars=P, loop=loop, to=s.type(k + 3, e, ns) if w == "abbrev" else None)  # its own name is known inside, and wins over an outer one
        s.body(k + 1 if me is None else k + 2, e, ns, L, me)
        if me: s.put(k + 1, s.out(me))
    def close(s, j):
        d = 0
        while True:
            d += s.T[j].w in OPEN; d -= s.T[j].w in OPEN.values()
            if d == 0: return j
            if not s.T[j].w: s.no(j, "a bracket is not closed")
            j += 1
    def type(s, a, b, ns):
        """the structure or enum that a type written as one name means, else None"""
        while s.T[a].w == "(" and s.close(a) == b - 1: a += 1; b -= 1
        if b != a + 1 or not s.word(a): return None
        q = s.find(s.T[a].w, ns)[0]
        while q in s.G and s.G[q]["kind"] == "alias": q = s.G[q]["to"]
        return q if q in s.G and s.G[q]["kind"] == "type" else None
    def binders(s, a, e, ns):
        """every name that is bound somewhere in this declaration, with its type if that is written; two types: None"""
        T = s.T; L = {}
        def add(j, t=None):
            if "." in T[j].w: s.no(j, f"`{T[j].w}`: a name that is bound has no dots")
            L[T[j].w] = t if L.get(T[j].w, t) == t and (T[j].w not in L or t) else None
        for j in range(a, e):
            w = T[j].w
            if w == "(":
                i = j + 1
                while s.word(i) and "." not in T[i].w: i += 1
                if i > j + 1 and T[i].w == ":" and T[j - 1].w not in ("(",) and (T[i - 1].w != T[j + 1].w or s.param(j, a)):
                    t = s.type(i + 1, s.close(j), ns); [add(q, t) for q in range(j + 1, i)]
            elif w == "fun":
                i = j + 1
                while s.word(i): add(i); i += 1
            elif w == "let":
                i = j + 1
                if T[i].w in ("(", "⟨"): [add(q) for q in range(i, s.close(i)) if s.word(q)]
                elif s.word(i):
                    f = i + 2 if T[i + 1].w == ":" else None; z = f
                    while z and T[z].w != ":=" and z < e: z += 1
                    add(i, s.type(f, z, ns) if f else None)
            elif w == "|" and s.arm(j):
                i = j + 1
                while i < e and T[i].w != "=>":
                    if s.word(i) and not (T[i - 1].w == "." and s.touch(i)) and not s.ctor(T[i].w, ns): add(i)
                    i += 1
        return L
    def param(s, j, a):  # a group of parameters `(x : T)` stands behind the name of a def, a `let` name or `fun`; elsewhere `(x : T)` is a value with its type
        T = s.T
        while T[j - 1].w == ")":
            d = 0; j -= 1
            while True:
                d += T[j].w in OPEN.values(); d -= T[j].w in OPEN
                if d == 0: break
                j -= 1
        return T[j - 1].w == "fun" or j == a or s.word(j - 1) and T[j - 2].w == "let"
    def ctor(s, n, ns): q, r = s.find(n, ns); return q in s.G and not r and s.G[q]["kind"] == "ctor"
    def arm(s, j): T = s.T; return not (T[j + 1].w in ("|", ">") and s.touch(j + 1)) and not (T[j - 1].w in ("|", "<") and s.touch(j))
    def body(s, a, e, ns, L, me, skip=None):
        T = s.T
        for j in range(a, e):
            w = T[j].w
            if not s.word(j) or T[j - 1].w == "." and s.touch(j) and not (T[j - 2].w == ")" and s.touch(j - 1)): continue
            if T[j - 1].w == "." and s.touch(j): s.dot(j, a, e, ns, me); continue  # (..).f
            if T[j + 1].w == ":=" and T[j - 1].w in ("{", ",", "with", "(") or skip == "structure" and T[j + 1].w == ":" or skip == "inductive" and T[j - 1].w in ("|", "/--"): continue  # the name of a field or constructor
            p = w.split(".")
            if p[0] in L:
                q, r = s.find(p[0], ns)
                if q and s.G[q]["kind"] != "field": s.no(j, f"`{p[0]}` is a local name here and `{q}` is defined too")
                if len(p) > 1: s.chain(j, p[0], L[p[0]], p[1:], a, e, ns, me)
                continue
            q, r = s.find(w, ns)
            if q is None: continue  # nano's own name, or an unknown one: nano says so
            if q == me and not s.G[q]["loop"]: s.no(j, f"`{w}` is this definition itself")
            g = s.G[q]; o = s.out(q) if g["kind"] not in ("field", "ctor") else s.out(q.rsplit(".", 1)[0]) + "." + q.rsplit(".", 1)[1]
            if r: s.chain(j, o, None, r, a, e, ns, me)
            elif o != w: s.put(j, o)
    def method(s, j, c, t, me):
        """the def that `x.c` means, x of type t (None: not known); None: a field, or something of Lean's own"""
        field = [T for T in s.F if c in s.F[T]]; M = [T for T in s.F if f"{T}.{c}" in s.G and s.G[f"{T}.{c}"]["kind"] in ("def", "alias")]
        if t: return f"{t}.{c}" if t in M else None if t in field else s.no(j, f"`{t}` has no `{c}`")
        if not M or field and not M: return None
        if field or len(M) > 1: s.no(j, f"`.{c}`: which one, depends on the type: write `{M[0]}.{c}`")
        return f"{M[0]}.{c}"
    def chain(s, j, x, t, R, a, e, ns, me):
        """x.r1.r2 ..: fields stay, methods become calls"""
        o = x; plain = True
        for i, c in enumerate(R):
            m = s.method(j, c, t, me)
            if m is None: o += "." + c; t = s.F[t].get(c) if t else None; plain = False if not plain else True; continue
            pos = s.place(j, m); last = i == len(R) - 1; nx = s.atoms(j, e)
            if pos and not (last and not s.isarg(j, a) and nx >= pos): s.no(j, f"`.{c}`: `{x}` is not the first argument: write `{m} ..`")
            if pos:
                s.put(j, s.out(m)); k = s.skip(j + 1, pos); s.edit.append((s.T[k - 1].b, s.T[k - 1].b, " " + o)); return
            o = f"{s.out(m)} {o}"; t = None; plain = False
            if not last or s.isarg(j, a): o = f"({o})"
        if o != s.T[j].w: s.put(j, o)
    def place(s, j, m):
        P = s.G[m].get("pars", []); T = m.rsplit(".", 1)[0]
        if T not in P: s.no(j, f"`{m}` has no parameter of type `{T}`")
        return P.index(T)
    def dot(s, j, a, e, ns, me):
        T = s.T; c = T[j].w.split(".")
        if len(c) > 1 and any(s.method(j, x, None, me) for x in c): s.no(j, "two names behind a bracket")
        m = s.method(j, c[0], None, me)
        if m is None: return
        if s.place(j, m): s.no(j, f"`.{c[0]}`: write `{m} ..`")
        i = j - 2; d = 0
        while True:
            d += T[i].w in OPEN.values(); d -= T[i].w in OPEN
            if d == 0: break
            i -= 1
        arg = s.isarg(i, a); s.edit.append((T[i].a, T[i].a, ("(" if arg else "") + s.out(m) + " ")); s.edit.append((T[j - 1].a, T[j].b, ")" if arg else ""))
    def isarg(s, j, a):
        """is this an argument of what stands before it? On a new line it is one if it stands further right than that line begins"""
        T = s.T; p = T[j - 1]
        if j - 1 < a or not (s.word(j - 1) or p.w[0].isdigit() or p.w in OPEN.values()) or s.touch(j): return False
        return p.line == T[j].line or T[j].col > next(x.col for x in T if x.line == p.line)
    def skip(s, i, n):
        for _ in range(n): i = s.close(i) + 1 if s.T[i].w in OPEN else i + 1
        return i
    def atoms(s, j, e):
        n = 0; i = j + 1
        while i < e and (s.word(i) or s.T[i].w[0].isdigit() or s.T[i].w in OPEN) and (s.T[i].line == s.T[j].line or s.T[i].col > next(x.col for x in s.T if x.line == s.T[j].line)):
            i = s.skip(i, 1); n += 1
            if s.T[i].w == "." and s.touch(i): s.no(i, "a dot behind an argument here")
        return n
def names(t): return Names(t).run()
if __name__ == "__main__":
    try: print(names(open(sys.argv[1]).read()), end="")
    except No as e: print("refused:", e); sys.exit(1)
