#!/usr/bin/env python3
"""forms.py FILE: a prototype of three small stages in front of nano (Testing/notes/FORMS.md): a name for a type (`abbrev`), comments with /-- in front of a field or a constructor, `deriving` behind a structure or an enum.
Prints the text without them, or stops with the reason (No). What it does not know it leaves to nano, so nano's own rules (layout, names, types) still hold for the result."""
import re, sys
class No(Exception): pass
W = r"[A-Za-z_α-ωΑ-Ω][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*"
TOK = re.compile(rf"({W})|(\d\w*)|(:=|=>|->|→|×|::|\S)")
DECL = {"def", "abbrev", "structure", "inductive", "instance", "private", "@", "theorem", "namespace", "section", "end", "open"}
CLASS = {"DecidableEq", "BEq", "Repr", "Inhabited", "Hashable", "Ord", "Nonempty"}; INSTEAD = {"BEq": "DecidableEq", "Nonempty": "Inhabited"}  # an inner type with the second class serves too
class Tok:
    def __init__(s, w, a, b, line, col): s.w, s.a, s.b, s.line, s.col = w, a, b, line, col
def read(t):
    """tokens; a doc comment is one token `/--`; other comments are left out. """
    out = []; i = 0; line = 1; start = 0
    def skip(i):
        d = 1
        while d:
            if i >= len(t): raise No("a comment without an end")
            two = t[i:i + 2]; d += (two == "/-") - (two == "-/"); i += 2 if two in ("/-", "-/") else 1
        return i
    def white(i):  # behind the opening of a doc comment Lean skips blanks, `--` lines and plain comments, before it looks for the end (`docWs` in Lex2Spec.lean)
        while True:
            if t[i:i + 1] in (" ", "\n"): i += 1
            elif t.startswith("--", i): i = t.find("\n", i); i = len(t) if i < 0 else i
            elif t.startswith("/-", i) and t[i + 2:i + 3] not in ("-", "!"): i = skip(i + 2)
            else: return i
    while i < len(t):
        j = i
        if t[i] in " \n": i += 1
        elif t.startswith("--", i): i = (t.find("\n", i) + 1 or len(t) + 1) - 1
        elif t.startswith("/-", i):
            doc = t.startswith("/--", i); i = skip(white(i + 3) if doc or t.startswith("/-!", i) else i + 2)
            if doc: out.append(Tok("/--", j, i, line, j - start))
        else:
            m = TOK.match(t, i); assert m, (line, t[i:i + 20]); i = m.end(); out.append(Tok(m[0], j, i, line, j - start))
        n = t.count("\n", j, i)
        if n: line += n; start = t.rfind("\n", 0, i) + 1
    return out + [Tok("", len(t), len(t), line + 1, 0)]
class Forms:
    def __init__(s, t): s.t = t; s.T = read(t); s.edit = []; s.types = {}; s.names = set(); s.cls = {}
    def no(s, k, w): raise No(f"line {s.T[k].line}: {w}")
    def cut(s, a, b, new=""): s.edit.append((a, b, new))
    def drop(s, k):  # a doc comment, or an own line of it
        s.cut(s.T[k].a, s.T[k].b, "\n" * s.t.count("\n", s.T[k].a, s.T[k].b) if s.T[k + 1].line != s.lastline(k) else "")
    def lastline(s, k): return s.T[k].line + s.t.count("\n", s.T[k].a, s.T[k].b)
    def run(s):
        k = 0; T = s.T
        while T[k].w:
            w = T[k].w
            if w == "/--" and T[k + 1].w not in ("def", "abbrev", "structure", "inductive", "instance", "private", "@", "theorem"): s.no(k, "a /-- comment stands in front of a declaration")  # nano's lexer knows this too, but a later stage may drop the comment
            if w == "abbrev": k = s.abbrev(k)
            elif w in ("structure", "inductive") and T[k + 2].w == "where": k = s.block(k)
            else:
                if w == "def": s.names.add(T[k + 1].w)
                if w == "deriving": s.no(k, "`deriving` stands behind a structure or an enum only")
                k += 1
        s.uses(); out = s.t
        for a, b, n in sorted(s.edit, reverse=True): out = out[:a] + n + out[b:]
        return out
    # -- 1. a name for a type
    def abbrev(s, k):
        T = s.T; n = T[k + 1].w; j = k + 2
        if not re.fullmatch(r"[A-Za-z_]\w*", n): s.no(k, "this is no plain name for a type")
        if T[j].w == ":":
            if T[j + 1].w != "Type": s.no(k, f"`{n}` is no name for a type: write `def`")
            j += 2
        if T[j].w != ":=": s.no(k, "a name for a type has no parameters")
        e = j + 1
        while T[e].w and T[e].w not in DECL and T[e].w != "/--": e += 1
        if e == j + 1: s.no(k, "no type behind `:=`")
        for x in T[j + 1:e]:
            if x.w not in ("(", ")", "×", "List") and x.w not in ("UInt64", "UInt8", "Nat", "Int", "Bool", "Buf") and x.w not in s.types and x.w not in s.cls: s.no(j, f"`{x.w}` is no type that is known here")
            if x.line > T[j].line and x.col == 0: s.no(j, "the type starts in column 0")
        if n in s.types or n in s.names or n in s.cls: s.no(k, f"`{n}` is declared twice")
        body = " ".join(s.types.get(x.w, (x.w,))[0] for x in T[j + 1:e]); 
        while re.fullmatch(r"\( ([\w ]+) \)", body): body = body[2:-2]
        s.types[n] = (body if re.fullmatch(r"\w+|List UInt8", body) else f"({body})", e)
        s.cut(T[k].a, T[e - 1].b, f"def {n} (x : UInt64) : UInt64 := x")  # so that nano judges the name as that of a def: reserved, core, twice
        return e
    def uses(s):
        """behind its declaration the name counts as the type, where a type stands. Anywhere else (a parameter, a field, a value of that name) the program is refused: Lean would take the nearer one"""
        T = s.T
        for k, x in enumerate(T):
            if x.w not in s.types or T[k - 1].w == "abbrev": continue
            b, e = s.types[x.w]
            if k < e: s.no(k, f"`{x.w}` is used before it is declared")
            if any(y.w == "end" for y in T[e:k]): s.no(k, f"`{x.w}` was declared in a namespace or section that has ended")
            if T[k - 1].w not in (":", "→", "->", "×", "(", "List") or T[k - 1].w == "(" and T[k + 1].w not in ("×", ")", "→", "->"):
                if any(a <= x.a < c for a, c, _ in s.edit): continue  # inside of another abbrev
                s.no(k, f"`{x.w}` is the name of a type: nothing else can have it")
            if T[k - 1].w == "List" and b != "UInt8" and not re.fullmatch(r"\w+", b): s.no(k, "a list of this type")
            if not any(a <= x.a < c for a, c, _ in s.edit): s.cut(x.a, x.b, b)
    # -- 2. and 3.
    def block(s, k):
        T = s.T; kind = T[k].w; n = T[k + 1].w; j = k + 3; col = None; used = []; docs = []
        while True:
            x = T[j]; d = None
            if x.w == "/--":
                d = j; y = T[j + 1]
                if y.w in DECL or y.w == "": break  # it belongs to what follows; at the end nano and Lean both refuse it
                if y.w == "deriving": s.no(j, "a /-- comment in front of `deriving`")
                j += 1
            y = T[j]; at = T[d] if d is not None else y  # the comment is the beginning of the field
            if kind == "structure":
                if not (re.fullmatch(W, y.w) and T[j + 1].w == ":" and y.w not in DECL and y.w != "deriving"):  # `instance :` is no field
                    if d is not None: s.no(d, "a /-- comment stands in front of one field `name : type`")
                    break
                if d is not None:
                    before = T[d - 1]
                    if before.line == at.line: s.no(d, "a /-- comment starts a line")
                    if y.line == s.lastline(d): s.cut(at.a, y.a, "\n" * s.t.count("\n", at.a, at.b) + " " * at.col if s.t.count("\n", at.a, at.b) else "")  # the field moves to where the comment started
                    else: s.drop(d)
                if col is None: col = at.col
                elif at.col != col: s.no(j, "all fields start in the same column, counted from the /-- comment if there is one")
                j += 2
            else:
                if y.w != "|":
                    if d is not None: s.no(d, "a /-- comment stands in front of a constructor")
                    break
                if d is not None: s.cut(at.a, y.a, "\n" * s.t.count("\n", at.a, y.a) + " " * y.col if y.line > at.line else "") if T[d - 1].line != at.line or y.line == at.line else s.no(d, "a /-- comment behind a constructor")
                j += 1
                if T[j].w == "/--":
                    if d is not None: s.no(j, "two /-- comments for one constructor")
                    s.cut(T[j].a, T[j].b); T[j + 1].line == s.lastline(j) or s.no(j, "the constructor stands in the same line as its comment"); j += 1
                j += 1
            while T[j].w and T[j].w not in DECL and T[j].w not in ("/--", "|", "deriving") and not (kind == "structure" and T[j + 1].w == ":" and T[j - 1].w != "("): used.append(T[j].w); j += 1
        got = set()
        if T[j].w == "deriving":
            a = T[j].a; j += 1
            if T[j].w == "instance": s.no(j, "`deriving instance`: write `deriving` behind the type")
            while True:
                c = T[j].w
                if c not in CLASS: s.no(j, f"`{c}` is no class that nano can leave out here")
                got.add(c); j += 1
                if T[j].w != ",": break
                j += 1
            if T[j].w and T[j].w not in DECL and T[j].w != "/--": s.no(j, "a new definition is expected behind `deriving`")
            inner = {s.types[u][0] if u in s.types else u for u in used}
            for u in sorted(x for t in inner for x in re.findall(W, t)):
                for c in got:
                    if u in s.cls and c not in s.cls[u] and INSTEAD.get(c) not in s.cls[u]: s.no(j - 1, f"`{u}` in it has no `{c}`")
            if kind == "structure" or used: s.cut(a, T[j - 1].b)  # an enum's stays: nano reads it, and needs it for ==
            elif got - {"DecidableEq", "BEq", "Repr", "Inhabited"}: keep = [c for c in ("DecidableEq", "BEq", "Repr", "Inhabited") if c in got]; s.cut(a, T[j - 1].b, "deriving " + ", ".join(keep) if keep else "")
        s.names.add(n); s.cls[n] = got; return j
def forms(t): return Forms(t).run()
if __name__ == "__main__":
    try: print(forms(open(sys.argv[1]).read()), end="")
    except No as e: print("refused:", e); sys.exit(1)
