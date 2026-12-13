#!/usr/bin/env python3
"""dups.py [--scope PREFIX] [--min N] [--summary] : duplicate theorem/lemma/def statements (text only, no elaboration).

Two declarations are in one group when their statements are equal after
  * comments removed, whitespace collapsed,
  * binders split to one name each, binder names (and ∀/∃/fun names) renamed in order of appearance,
    a leading `∀ x, ` of the statement counted as a binder,
  * the binder KIND ignored ( (x : T) = {x : T} ; a group whose copies differ in kind is marked `kind≠`),
  * namespace prefixes dropped from identifiers (prefixes that are `namespace` names somewhere in the tree),
  * the active `variable` lines counted as leading binders.
theorem/lemma: the statement only. def/abbrev: statement and body. `instance`, `example`, generated files are skipped.
So a group is a CANDIDATE: identifiers that read the same in two namespaces can still mean different things
(`Q` in OwnWF / ParSerLen); the build decides.

Per copy: file:line, full name, `private`, and USES = occurrences of the short name in the copy's own file and (if not
private) in every file that imports it, declarations themselves excluded (an upper bound when a name is reused).
Per group: `home=FILE` when one copy's file is imported by all the others (delete the others, keep that one),
else `no-home` (needs a shared file below all copies). Tags: SPEC (a copy under Spec/), SRC (a copy in a
compiler-source / generator-input file, generated.sha256 `:in` rows), OUT (a copy outside --scope).

--scope PREFIX  count/print only groups with at least two copies under PREFIX (default: Nano/)
--min N         only statements with at least N tokens (default 6)
--summary       the count lines only
Exit code 0 always: a report, not a gate."""
import os, re, sys, subprocess
from collections import defaultdict

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
ROOTS = ["", "bridge/", "Arm/apc/", "Testing/x86/", "Main/"]   # module roots, from the five lakefiles
TREES = ("Nano/", "Spec/", "bridge/", "Arm/apc/", "Main/", "Testing/x86/X86K/")
TOK = re.compile(r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*|\.\d+)*|\d+|\S")
DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?((?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*)"
                  r"(theorem|lemma|def|abbrev)\s+([^\s:({\[⦃]+)")
STOP = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|scoped|local)\s+)*"
                  r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|namespace|section|end|open|"
                  r"variable|mutual|attribute|set_option|macro|syntax|notation|infix|infixl|infixr|prefix|postfix|"
                  r"deriving|universe|import|axiom|opaque|elab|declare_syntax_cat|macro_rules|termination_by|"
                  r"decreasing_by|#\w+)\b")
OPEN, CLOSE = "({[⦃", ")}]⦄"


def sh(*a):
    return subprocess.run(a, cwd=R, capture_output=True, text=True, check=True).stdout


def strip_comments(s):
    """comments -> spaces, newlines kept (line numbers stay right); strings kept"""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        c = s[i]
        if depth:
            if s.startswith("/-", i): depth += 1; out.append("  "); i += 2
            elif s.startswith("-/", i): depth -= 1; out.append("  "); i += 2
            else: out.append("\n" if c == "\n" else " "); i += 1
        elif s.startswith("/-", i): depth = 1; out.append("  "); i += 2
        elif s.startswith("--", i):
            j = s.find("\n", i); j = n if j < 0 else j; i = j
        elif c == '"':
            j = i + 1
            while j < n and s[j] != '"': j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1]); i = j + 1
        else: out.append(c); i += 1
    return "".join(out)


def split_stmt(toks):
    """(statement tokens, body tokens): cut at the first depth-0 `:=`, `where` or `|` (not the `:=` of a `let` in the statement)"""
    d = lets = 0
    for i, t in enumerate(toks):
        if t in OPEN or t == "⟨": d += 1
        elif t in CLOSE or t == "⟩": d -= 1
        elif d == 0 and t == "let": lets += 1
        elif d == 0 and (t == "|" or t == "where" or (t == ":" and i + 1 < len(toks) and toks[i + 1] == "=")):
            if t == ":" and lets: lets -= 1; continue
            return toks[:i], toks[i:]
    return toks, []


def binders(toks):
    """leading binder groups -> ([(kind, name, type tokens)], rest)"""
    out, i = [], 0
    while i < len(toks) and toks[i] in OPEN:
        d, j = 0, i
        while True:
            if toks[j] in OPEN: d += 1
            elif toks[j] in CLOSE: d -= 1
            if d == 0: break
            j += 1
            assert j < len(toks), toks[:40]
        inner = toks[i + 1:j]
        if ":" in inner and toks[i] != "[":
            k = inner.index(":")
            for nm in inner[:k]: out.append((toks[i], nm, inner[k + 1:]))
        else:
            out.append((toks[i], None, inner))
        i = j + 1
    return out, toks[i:]


def normalize(sig, body, NS):
    bs, rest = binders(sig)
    while rest[:2] == [":", "∀"]:   # `: ∀ (x : T) y, P` states the same as binders `(x : T) (y) : P`
        d, j = 0, 2
        while j < len(rest) and not (rest[j] == "," and d == 0):
            d += (rest[j] in OPEN) - (rest[j] in CLOSE); j += 1
        q = rest[2:j]
        if j == len(rest): break
        if not any(t in OPEN for t in q):   # bare `x y : T` or `x y` (not `x ∈ l`, `x ≤ n`)
            if not all(re.fullmatch(r"[^\W\d][\w']*", t) for t in (q[:q.index(":")] if ":" in q else q)): break
            q = ["("] + q + [")"] if ":" in q else [t for nm in q for t in ("(", nm, ":", "_", ")")]
        elif q[0] not in OPEN: break
        more, left = binders(q)
        if left: break
        bs, rest = bs + more, [":"] + rest[j + 1:]
    ren, kinds, flat = {}, [], []
    for kind, nm, ty in bs:
        kinds.append(kind)
        if nm is not None and nm != "_": ren.setdefault(nm, f"«{len(ren)}»")
        flat += ["(", nm or "_", ":"] + ty + [")"]
    flat += rest + body
    i = 0
    while i < len(flat):   # ∀ x y, / ∃ (x : T) y, / fun x => : the names bound before the first other symbol
        if flat[i] in ("∀", "∃", "fun", "λ", "∃!"):
            j, d = i + 1, 0
            while j < len(flat):
                t = flat[j]
                if t in OPEN: d += 1
                elif t in CLOSE and d: d -= 1
                elif t == ":" and d:   # skip the type, up to the group's close
                    while j + 1 < len(flat) and not (flat[j + 1] in CLOSE and d == 1):
                        j += 1; d += (flat[j] in OPEN) - (flat[j] in CLOSE)
                elif re.match(r"[^\W\d]", t) and "." not in t: ren.setdefault(t, f"«{len(ren)}»")
                else: break
                j += 1
        i += 1
    out = []
    for t in flat:
        if re.match(r"[^\W\d]", t):
            p = t.split(".")
            if p[0] in ren: t = ".".join([ren[p[0]]] + p[1:])
            else:
                while len(p) > 1 and (p[0] in NS or p[0] == "_root_"): p = p[1:]
                t = ".".join(p)
        out.append(t)
    return " ".join(out), "".join(kinds)


def scan(minlen=6):
    """the tables: files, comment-free text, import closure and its reverse, declarations, name counts"""
    gen_out, gen_in = set(), set()
    for ln in open(os.path.join(R, "Testing/scripts/generated.sha256")):
        _, tag, path = ln.split()
        (gen_out if tag.endswith(":out") else gen_in).add(path)
    files = [f for f in sh("git", "ls-files", "*.lean").split("\n")
             if f.startswith(TREES) and f not in gen_out and os.path.exists(os.path.join(R, f))]
    text = {f: strip_comments(open(os.path.join(R, f), encoding="utf-8").read()) for f in files}
    NS = {p for s in text.values() for m in re.finditer(r"^\s*namespace\s+(\S+)", s, re.M) for p in m.group(1).split(".")}

    mod = {}
    for f in files:
        for r in sorted(ROOTS, key=len, reverse=True):
            if f.startswith(r): mod.setdefault(f[len(r):-5].replace("/", "."), f); break
    imps = {f: {mod[m] for m in re.findall(r"^\s*(?:public\s+)?import\s+(\S+)", text[f], re.M) if m in mod} for f in files}
    clo = {}
    def closure(f):
        if f not in clo:
            clo[f] = set()
            for g in imps[f]: clo[f] |= {g} | closure(g)
        return clo[f]
    sys.setrecursionlimit(100000)
    for f in files: closure(f)
    rev = defaultdict(set)
    for f in files:
        for g in clo[f]: rev[g].add(f)

    decls, occ = [], {}
    for f in files:
        lines = text[f].split("\n")
        cnt = defaultdict(int)
        for t in TOK.findall(text[f]):
            if re.match(r"[^\W\d]", t): cnt[t.split(".")[-1]] += 1
        occ[f] = cnt
        ns, var, i = [], [[]], 0   # namespace stack entries: (name, is_namespace)
        while i < len(lines):
            ln = lines[i]
            m = re.match(r"^\s*(?:noncomputable\s+)?(namespace|section|mutual)\b\s*(\S*)", ln)
            if m: ns.append((m.group(2), m.group(1) == "namespace")); var.append([]); i += 1; continue
            if re.match(r"^\s*end\b", ln) and ns: ns.pop(); var.pop(); i += 1; continue
            m = DECL.match(ln) or re.match(r"^\s*(variable)\b", ln)
            if not m: i += 1; continue
            j = i + 1
            while j < len(lines) and not STOP.match(lines[j]): j += 1
            block = " ".join(lines[i:j])
            if m.group(1) == "variable":
                var[-1] += TOK.findall(block[block.index("variable") + 8:]); i = j; continue
            mods, kind, name = m.group(1), m.group(2), m.group(3)
            toks = TOK.findall(block[m.end():])
            sig, body = split_stmt(toks)
            if kind in ("theorem", "lemma"): body = []
            sig = [t for vs in var for t in vs] + sig
            key, kinds = normalize(sig, body, NS)
            full = name[7:] if name.startswith("_root_.") else ".".join([n for n, isns in ns if isns and n] + [name])
            if len(sig) + len(body) >= minlen:
                decls.append(dict(f=f, line=i + 1, end=j, name=name, full=full, private="private" in mods,
                                  key=("T:" if not body and kind in ("theorem", "lemma") else "D:") + key, kinds=kinds))
            i = j
    return dict(files=files, text=text, clo=clo, rev=rev, decls=decls, occ=occ, gen_in=gen_in)


def main():
    a = sys.argv[1:]
    scope = a[a.index("--scope") + 1] if "--scope" in a else "Nano/"
    minlen = int(a[a.index("--min") + 1]) if "--min" in a else 6
    T = scan(minlen)
    files, clo, rev, decls, occ, gen_in = T["files"], T["clo"], T["rev"], T["decls"], T["occ"], T["gen_in"]
    ndecl = defaultdict(lambda: defaultdict(int))
    for d in decls: ndecl[d["f"]][d["name"].split(".")[-1]] += 1

    def uses(d):
        s = d["name"].split(".")[-1]
        fs = {d["f"]} | (set() if d["private"] else rev[d["f"]])
        return sum(occ[g][s] - ndecl[g][s] for g in fs)

    groups = defaultdict(list)
    for d in decls: groups[d["key"]].append(d)
    rows = []
    for key, ds in groups.items():
        if sum(d["f"].startswith(scope) for d in ds) < 2: continue
        fs = {d["f"] for d in ds}
        home = [f for f in fs if all(g == f or f in clo[g] for g in fs)]
        tags = []
        if any(f.startswith("Spec/") for f in fs): tags.append("SPEC")
        if any(f in gen_in for f in fs): tags.append("SRC")
        if any(not f.startswith(scope) for f in fs): tags.append("OUT")
        if len({d["kinds"] for d in ds}) > 1: tags.append("kind≠")
        rows.append((key, ds, home[0] if home else None, tags))
    rows.sort(key=lambda r: (-sum(uses(d) for d in r[1]), r[0]))
    if "--summary" not in a:
        for key, ds, home, tags in rows:
            print(f"== {len(ds)} copies  {'home=' + home if home else 'no-home'}  {' '.join(tags)}")
            print("   " + key[:230])
            for d in sorted(ds, key=lambda d: (d["f"], d["line"])):
                print(f"   {d['f']}:{d['line']}  {d['full']}{'  private' if d['private'] else ''}  uses={uses(d)}")
    n = len(rows)
    print(f"dups.py --scope {scope} --min {minlen}: {len(files)} files, {len(decls)} declarations, {n} groups, "
          f"{sum(len(r[1]) - 1 for r in rows)} surplus copies")
    print(f"  home (one copy imported by the rest): {sum(1 for r in rows if r[2])}   no-home: {sum(1 for r in rows if not r[2])}")
    print(f"  with a Spec/ copy: {sum(1 for r in rows if 'SPEC' in r[3])}   with a compiler-source copy: "
          f"{sum(1 for r in rows if 'SRC' in r[3])}   with a copy outside {scope}: {sum(1 for r in rows if 'OUT' in r[3])}")


if __name__ == "__main__":
    main()
