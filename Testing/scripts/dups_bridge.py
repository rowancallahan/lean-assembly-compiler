#!/usr/bin/env python3
"""dups_bridge.py [--md] [--names]: duplicate declarations under bridge/Bridge.

A declaration is normalised: comments and whitespace dropped, binder names replaced by their position, namespace
prefixes dropped. Groups:
  A  same statement and same body (theorem or def)
  B  same statement, other proof (theorem only)
  N  (--names) same last name component, other statement: candidates to read, not counted
Per copy: file:line, full name, `private`, and `trusted` when the file is a statement/spec/pinned file or the
declaration is in the headline's trusted read (Testing/notes/TRUST_READ.md): never edit those.
Per group: uses (word occurrences of the name in bridge/, Main/, Testing/denotes_real/, minus the declarations),
the import relation between the copies' modules, and the largest module every copy imports (a host for one copy).
Last line: `groups A=<n> B=<n> total=<n> copies=<n>`.
"""
import re, sys, collections, pathlib

R = pathlib.Path(__file__).resolve().parents[2]
SRC = R / "bridge" / "Bridge"
USE_DIRS = [R / "bridge", R / "Main", R / "Testing" / "denotes_real"]
TRUSTED = {"Real/Tr.lean", "Gen/Prog.lean", "Close/Rename.lean", "Close/Gen.lean", "Close/Final.lean",
           "Close/Prelude.lean", "Close/PreludeX.lean", "Close/PreNames.lean"}
# the definitions the headline statement reaches (Testing/notes/TRUST_READ.md): not to be renamed or merged either
TRUSTED_DECLS = set(re.findall(r"^\|\s*\d+\s*\|\s*`([^`]+)`", (R / "Testing/notes/TRUST_READ.md").read_text(), re.M))
CMD = r"(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|namespace|end|section|open|variable|" \
      r"set_option|attribute|mutual|import|universe|macro|syntax|notation|elab|local|scoped|#\w+|deriving instance)\b"
MODS = r"(?:(?:private|protected|noncomputable|unsafe|partial|nonrec)\s+)*"
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(" + MODS + r")(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)")
IDENT = re.compile(r"[A-Za-z_α-ωΑ-Ω][\w'!?₀-₉]*(?:\.[A-Za-z_][\w'!?]*)*")
KEYWORDS = set("fun by at with from have show exact intro intros match if then else do let in where forall exists "
               "Type Prop Sort true false simp rw cases induction".split())


def strip_comments(s):
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        if depth:
            if s.startswith("/-", i): depth += 1; i += 2
            elif s.startswith("-/", i): depth -= 1; i += 2
            else:
                if s[i] == "\n": out.append("\n")
                i += 1
        elif s.startswith("/-", i): depth = 1; i += 2
        elif s.startswith("--", i):
            while i < n and s[i] != "\n": i += 1
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"': j += 2 if s[j] == "\\" else 1
            out.append(s[i:j + 1]); i = j + 1
        else: out.append(s[i]); i += 1
    return "".join(out)


def split_stmt(text):
    """statement = up to the first `:=` (or first `\\n  |` of a pattern-matching declaration) at bracket depth 0"""
    depth, i, n = 0, 0, len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            i += 1
            while i < n and text[i] != '"': i += 2 if text[i] == "\\" else 1
        elif ch in "([{⟨": depth += 1
        elif ch in ")]}⟩": depth -= 1
        elif depth == 0 and text.startswith(":=", i): return text[:i], text[i + 2:]
        elif depth == 0 and ch == "\n" and re.match(r"\n\s*\|", text[i:]): return text[:i], text[i:]
        i += 1
    return text, ""


def binders(stmt):
    names = []
    for m in re.finditer(r"[({\[⦃]([^()\[\]{}⦃⦄:]*?):", stmt):
        names += m.group(1).split()
    for m in re.finditer(r"(?:∀|∃|fun|λ)\s+([^,(){}\[\]:=]*?)\s*(?:,|:|=>)", stmt):
        for x in m.group(1).split():           # `∀ a ∈ l,` binds `a` only
            if not re.fullmatch(r"[A-Za-z_\u03b1-\u03c9][\w']*", x): break
            names.append(x)
    seen = []
    for x in names:
        if re.fullmatch(r"[A-Za-z_α-ω][\w']*", x) and x not in seen: seen.append(x)
    return seen


def normalise(text, bmap, nss):
    def sub(m):
        parts = m.group(0).split(".")
        if parts[0] in bmap: return ".".join([bmap[parts[0]]] + parts[1:])
        while len(parts) > 1 and parts[0] in nss: parts = parts[1:]
        return ".".join(parts)
    pieces = re.split(r'("(?:[^"\\]|\\.)*")', text)
    for k in range(0, len(pieces), 2): pieces[k] = IDENT.sub(sub, pieces[k])
    return re.sub(r"\s+", "", "".join(pieces))


def parse(path):
    lines = strip_comments(path.read_text()).split("\n")
    rel = str(path.relative_to(SRC))
    stack, decls, imports, i = [], [], [], 0
    while i < len(lines):
        ln = lines[i]
        m = re.match(r"^import\s+(\S+)", ln)
        if m: imports.append(m.group(1))
        m = re.match(r"^(namespace|section)\b\s*(\S*)", ln)
        if m: stack.append((m.group(1), m.group(2)))
        if re.match(r"^end\b", ln) and stack: stack.pop()
        j = i
        if re.match(r"^@\[[^\]]*\]\s*$", ln) and i + 1 < len(lines): j = i + 1
        m = DECL.match(lines[j]) if j == i else DECL.match(ln.strip() + " " + lines[j])
        if not m: i += 1; continue
        k = j + 1
        while k < len(lines) and not re.match(r"^(?:@\[|" + MODS + CMD + ")", lines[k]): k += 1
        text = "\n".join(lines[j:k])
        text = text[text.index(m.group(3), text.index(m.group(2))) + len(m.group(3)):]
        ns = ".".join(x for kind, x in stack if kind == "namespace" and x)
        decls.append(dict(file=rel, line=i + 1, kind="theorem" if m.group(2) in ("theorem", "lemma") else "def",
                          private="private" in m.group(1), name=m.group(3), full=(ns + "." if ns else "") + m.group(3),
                          text=text))
        i = k
    return rel, imports, decls


def main():
    md, names_mode = "--md" in sys.argv, "--names" in sys.argv
    files = sorted(SRC.rglob("*.lean"))
    mods, decls = {}, []
    for f in files:
        rel, imps, ds = parse(f)
        mods["Bridge." + rel[:-5].replace("/", ".")] = imps
        decls += ds
    nss = {"Bridge"} | {c for d in decls for c in d["full"].split(".")[:-1]} | {c for m in mods for c in m.split(".")}
    closure = {}

    def clo(m):
        if m not in closure:
            closure[m] = set()
            for x in mods.get(m, []):
                closure[m] |= {x} | (clo(x) if x in mods else set())
        return closure[m]
    for m in mods: clo(m)
    modof = lambda d: "Bridge." + d["file"][:-5].replace("/", ".")

    for d in decls:
        stmt, body = split_stmt(d["text"])
        bmap = {b: f"§{n}" for n, b in enumerate(binders(stmt))}
        short = d["name"].split(".")[-1]
        selfsub = lambda t: re.sub(r"(?<![\w.'])(?:[\w']+\.)*" + re.escape(short) + r"(?![\w'])", "§self", t)
        d["short"] = short
        d["kstmt"] = normalise(selfsub(stmt), bmap, nss)
        d["kbody"] = normalise(selfsub(body), bmap, nss)

    alltext = {}
    for dd in USE_DIRS:
        for f in dd.rglob("*.lean"):
            if ".lake" not in f.parts: alltext[f] = strip_comments(f.read_text())
    ndecl = collections.Counter(d["short"] for d in decls)

    def uses(short):
        pat = re.compile(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])")
        return sum(len(pat.findall(t)) for t in alltext.values()) - ndecl[short]

    A, B = collections.defaultdict(list), collections.defaultdict(list)
    for d in decls: A[(d["kind"], d["kstmt"], d["kbody"])].append(d)
    exact = {k: g for k, g in A.items() if len(g) > 1}
    for d in decls:
        if d["kind"] == "theorem": B[d["kstmt"]].append(d)
    groups = [("A", g) for g in exact.values()]
    inA = {id(d) for g in exact.values() for d in g}
    for k, g in B.items():                     # a B group replaces the A groups inside it
        if len(g) > 1 and len({d["kbody"] for d in g}) > 1:
            groups = [(t, h) for t, h in groups if not all(any(x is d for d in g) for x in h)]
            groups.append(("B", g))
    groups.sort(key=lambda t: (t[1][0]["file"], t[1][0]["line"]))

    def relation(g):
        ms = [modof(d) for d in g]
        if len(set(ms)) == 1: return "same file"
        base = [m for m in set(ms) if all(m == x or m in closure[x] for x in ms)]
        return ("all import " + base[0]) if base else "no copy imports all others"

    def host(g):
        common = set.intersection(*[closure[modof(d)] | {modof(d)} for d in g])
        common = [m for m in common if m in mods]
        return max(common, key=lambda m: len(closure[m]), default="-")

    def show(tag, g):
        names = sorted({d["short"] for d in g})
        u = sum(uses(n) for n in names)
        print(f"{'### ' if md else ''}{tag} {' / '.join(names)}  x{len(g)}  uses={u}  [{relation(g)}; host {host(g)}]")
        for d in g:
            flags = "".join([" private" if d["private"] else "", " trusted" if d["file"] in TRUSTED or d["full"] in TRUSTED_DECLS else ""])
            print(f"{'- ' if md else '    '}{d['file']}:{d['line']}  {d['full']}  ({d['kind']}){flags}")
    for tag, g in groups: show(tag, g)
    if names_mode:
        byname = collections.defaultdict(list)
        for d in decls:
            if d["kind"] == "theorem": byname[d["short"]].append(d)
        grouped = {id(d) for _, g in groups for d in g}
        for n, g in sorted(byname.items()):
            if len(g) > 1 and len({d["kstmt"] for d in g}) > 1 and not all(id(d) in grouped for d in g): show("N", g)
    na = sum(1 for t, _ in groups if t == "A")
    print(f"groups A={na} B={len(groups) - na} total={len(groups)} copies={sum(len(g) for _, g in groups)}")


main()
