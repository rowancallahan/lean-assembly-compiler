#!/usr/bin/env python3
"""numbers_.py FILE: a prototype of a stage in front of nano (Testing/notes/FORMS.md, 5): equations by number. `| 0 => A | 1 => B | j + 2 => .. f (j + 1) ..` becomes `| 0 => A | n + 1 => if n == 0 then B else .. f n ..`.
Prints the text, or stops with the reason (No)."""
import re, sys
from forms import No, read, DECL
WORD = re.compile(r"[A-Za-z_α-ωΑ-Ω][\w'!?]*$"); KEY = {"let", "fun", "if", "then", "else", "match", "with", "in", "have", "where"}
def numbers(t):
    T = read(t); edit = []; names = {x.w for x in T}; k = 0
    def no(j, w): raise No(f"line {T[j].line}: {w}")
    def new(b):
        i = 1
        while f"{b}{i}" in names: i += 1
        names.add(f"{b}{i}"); return f"{b}{i}"
    while T[k].w:
        if T[k].w != "def": k += 1; continue
        e = k + 1
        while T[e].w and not (T[e].w in DECL or T[e].w == "/--"): e += 1
        d = 0; j = k + 1
        while j < e and not (d == 0 and T[j].w in (":=", "|")): d += T[j].w in ("(", "{", "⟨"); d -= T[j].w in (")", "}", "⟩"); j += 1
        k0, k = k, e
        if j >= e or T[j].w != "|": continue
        single = lambda i: not (T[i + 1].w in ("|", ">") and T[i].b == T[i + 1].a) and not (T[i - 1].w in ("|", "<") and T[i - 1].b == T[i].a)
        A = [i for i in range(j, e) if T[i].w == "|" and single(i) and T[i].col == T[j].col and (i == j or T[i - 1].line < T[i].line)]; arms = []
        for a, z in zip(A, A[1:] + [e]):
            g = a + 1
            while T[g].w != "=>": g += 1; g < z or no(a, "`=>` is missing")
            P = [[]]; 
            for i in range(a + 1, g): P.append([]) if T[i].w == "," else P[-1].append(T[i].w)
            if P[0][:1] == ["("] and P[0][-1] == ")": P[0] = P[0][1:-1]
            arms.append((a, z, g + 1, P))
        first = [p[3][0] for p in arms]; num = lambda p: len(p) == 1 and p[0].isalnum() and p[0][0].isdigit(); step = lambda p: len(p) == 3 and WORD.match(p[0]) and p[1] == "+" and p[2].isdigit()
        if not any(num(p) and int(p[0], 0) > 0 or step(p) and int(p[2]) > 1 for p in first): continue  # nothing to do here
        for a, z, g, P in arms:
            if len(P) != len(arms[0][3]): no(a, "more or fewer patterns than in the first equation")
            if not num(P[0]) and not step(P[0]): no(a, "in these equations the first pattern is a number or `n + k`")
            if any(len(p) != 1 or not WORD.match(p[0]) for p in P[1:]): no(a, "another pattern than a name behind the first column")
            for i in range(g, z):
                if T[i].w == "match" and T[next(q for q in range(i, e + 1) if q == e or T[q].w == "|" and single(q))].col <= T[j].col: no(i, "a `match` inside whose cases do not stand further right: Lean gives it the equations that follow")
            if any(T[i].w == "|" and single(i) and i not in A for i in range(g, z)) and not any(T[i].w == "match" for i in range(g, z)): no(a, "each equation starts a line, in the same column")
        seen = {}; st = None
        for n, (a, z, g, P) in enumerate(arms):
            if num(P[0]):
                v = int(P[0][0], 0)
                if v in seen or st is not None and v >= int(arms[st][3][0][2]): no(a, "this equation can never be reached")
                seen[v] = n
            elif st is not None: no(a, "two equations with `+`")
            else: st = n
        if st is None: no(j, "the equation `n + k` is missing")
        K = int(arms[st][3][0][2]); miss = [v for v in range(K) if v not in seen]
        if miss or K == 0: no(j, f"no equation for {miss[0] if miss else 0}")
        cols = len(arms[0][3]) - 1; n = new("n"); C = [new("c") for _ in range(cols)]
        def text(m, minus):
            """the right side of arm m with the common names; every occurrence of a name is renamed alike, also where it is bound again"""
            a, z, g, P = arms[m]; ren = {p[0]: c for p, c in zip(P[1:], C) if p[0] != "_"}; out = []; at = T[g].a; i = g; J = P[0][0] if minus is not None else None; used = False
            if len(set(ren)) < sum(p[0] != "_" for p in P[1:]) or J in ren: no(a, "a name twice")
            while i < z:
                w = T[i].w; h = w.split(".")[0]; field = T[i - 1].w == "." and T[i - 1].b == T[i].a or T[i + 1].w == ":=" and T[i - 1].w in ("{", ",", "with"); r = None; l = 1
                if J and h == J and not field:
                    if T[i - 1].w in ("let", "fun", "|", ",") and T[i + 1].w in (":=", "=>", ":", ",") or T[i + 1].w == ":" and T[i - 1].w == "(": no(i, f"`{J}` is bound again")
                    if w == J and T[i - 1].w == "(" and T[i + 1].w == "+" and T[i + 2].w.isdigit() and T[i + 3].w == ")" and int(T[i + 2].w) >= minus: q = int(T[i + 2].w) - minus; r = n if q == 0 else f"({n} + {q})"; l = 4
                    elif minus == 0: r = n + w[len(J):]
                    else: used = True
                elif h in ren and not field: r = ren[h] + w[len(h):]
                if r is not None: out += [t[at:T[i - (l == 4)].a], r]; at = T[i + l - 1].b
                i += l
            s = "\n" + " " * T[g].col + "".join(out) + t[at:T[z - 1].b]; return ("\n" + " " * T[g].col + f"let {J} : Nat := {n} - {minus}" if used else "") + s
        z0 = arms[seen[0]]; col = " " * T[j].col; o = t[T[z0[0]].a:T[z0[1] - 1].b] + f"\n{col}| {n} + 1{''.join(', ' + c for c in C)} =>\n{col}  "
        for v in sorted(seen):
            if v: o += f"if {n} == {v - 1} then" + text(seen[v], None) + f"\n{col}  else "
        edit.append((T[A[0]].a, T[e - 1].b, o + text(st, K - 1)))
    for a, b, o in reversed(edit): t = t[:a] + o + t[b:]
    return t
if __name__ == "__main__":
    try: print(numbers(open(sys.argv[1]).read()), end="")
    except No as e: print("refused:", e); sys.exit(1)
