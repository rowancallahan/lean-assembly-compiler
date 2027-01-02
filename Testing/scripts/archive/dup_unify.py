#!/usr/bin/env python3
"""dup_unify.py SPEC.py [--dry] : the scripted rename behind Testing/notes/DUP_NANO.md (one-off; kept for the record).

SPEC.py defines GROUPS = [(canonical full name, canonical file, [old, ...]), ...] with old = "FILE:FULLNAME[:OP]".
For every old that is not the canonical itself: its declaration is deleted and every reference that resolves to it
(short, partly qualified or full name; resolution by import closure + the file's `namespace`/`open` lines, from
dups.scan) is rewritten to the canonical name, in the shortest form the file can see; `import` of the canonical's file
is added where missing. OP adapts explicit arguments when the binder kinds differ:
  drop=a,b   the old copy takes a, b explicitly, the canonical implicitly: `_` is removed, any other argument x
             becomes the named argument `(a := x)` (same elaboration)
  hole=K     the canonical has K more leading explicit arguments: K `_` are inserted
All copies of a group must have the same dups.py statement key (the script stops otherwise; `!` after the full name
waives it for a copy whose statement was checked by hand). Ambiguous references are printed and left alone."""
import os, re, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import dups

R = dups.R
ID = r"[\w'.!?«»]"
KW = {"at", "with", "using", "from", "then", "else", "in", "by", "fun", "do", "have", "show", "exact", "this", "generalizing"}


def file_ns(stripped):
    ns = {""}
    for m in re.finditer(r"^\s*namespace\s+(\S+)", stripped, re.M):
        p = m.group(1).split(".")
        ns |= {".".join(p[:i]) for i in range(1, len(p) + 1)}
    for m in re.finditer(r"\bopen\s+([^\n]*)", stripped):
        for w in re.split(r"\s+", re.split(r"\(|\bhiding\b|\bin\b|\brenaming\b", m.group(1))[0].strip()):
            if re.fullmatch(r"[\w.']+", w or ""): ns.add(w)
    return ns


def forms(full, ns):
    p = full.split(".")
    return {".".join(p[k:]) for k in range(len(p)) if ".".join(p[:k]) in ns} | {full}


def arg_at(s, i):
    """the application argument starting at/after s[i] (spaces skipped): (start, end) or None"""
    j = i
    while j < len(s) and s[j] == " ": j += 1
    if j >= len(s): return None
    if s[j] in "(⟨":
        o, c = s[j], {"(": ")", "⟨": "⟩"}[s[j]]
        d, k = 0, j
        while k < len(s):
            d += (s[k] == o) - (s[k] == c)
            k += 1
            if d == 0: return (j, k)
        return None
    m = re.compile(ID + "+").match(s, j)
    if not m or m.group(0) in KW or m.group(0).startswith("."): return None
    return (j, m.end())


def main():
    spec = {}
    exec(open(sys.argv[1]).read(), spec)
    dry = "--dry" in sys.argv
    T = dups.scan(0)
    files, text, clo, decls = T["files"], T["text"], T["clo"], T["decls"]
    by = {}
    for d in decls: by.setdefault((d["f"], d["full"]), []).append(d)
    nsof = {f: file_ns(text[f]) for f in files}
    ren, dead = [], set()   # (old decl, canonical full, canonical file, op)
    for canon, cfile, olds in spec["GROUPS"]:
        assert (cfile, canon) in by, f"canonical {canon} not found in {cfile}"
        ckey = by[(cfile, canon)][0]["key"]
        for o in olds:
            f, full, *op = o.split(":")
            waive = full.endswith("!"); full = full.rstrip("!")
            assert (f, full) in by, f"old {full} not found in {f}"
            assert len(by[(f, full)]) == 1, f"{full} declared twice in {f}"
            d = by[(f, full)][0]
            assert waive or d["key"] == ckey, f"statement differs: {full} ({f})\n  {d['key']}\n  {ckey}"
            assert f not in T["gen_in"] and not f.startswith("Spec/"), f"{f}: compiler source / Spec"
            if (f, full) == (cfile, canon): continue
            ren.append((d, canon, cfile, op[0] if op else "")); dead.add(id(d))
    raw = {f: open(os.path.join(R, f), encoding="utf-8").read().split("\n") for f in files}
    # 1. delete the old declarations (with a doc comment right above; trailing comment/blank lines stay)
    cut = {}
    for d, *_ in ren:
        st, a, b = text[d["f"]].split("\n"), d["line"] - 1, d["end"]
        while b > a + 1 and not st[b - 1].strip(): b -= 1
        if "@[" in raw[d["f"]][a]: print(f"ATTR  {d['f']}:{a + 1}  {raw[d['f']][a].strip()[:60]}")
        k = a
        while k > 0 and raw[d["f"]][k - 1].strip() and not st[k - 1].strip(): k -= 1
        if k < a and raw[d["f"]][k].lstrip().startswith("/--"): a = k
        cut.setdefault(d["f"], []).append((a, b))
    for f, cs in cut.items():
        for a, b in sorted(cs, reverse=True):
            del raw[f][a:b]
            if 0 < a < len(raw[f]) and not raw[f][a].strip() and not raw[f][a - 1].strip(): del raw[f][a]
    # 2. rewrite the references
    stats = {}
    for g in files:
        vis = [d for d in decls if (d["f"] == g or (d["f"] in clo[g] and not d["private"]))]
        src, nrep, need = "\n".join(raw[g]), 0, set()
        todo = [(d, c, cf, op) for d, c, cf, op in ren if d["f"] == g or (d["f"] in clo[g] and not d["private"])]
        if not todo: continue
        group_of = {id(d): c for d, c, cf, op in ren}
        for d, c, cf, op in sorted(todo, key=lambda t: -len(t[0]["full"])):
            fs = forms(d["full"], nsof[g])
            for fm in sorted(fs, key=len, reverse=True):
                rivals = [x for x in vis if x is not d and group_of.get(id(x)) != c and x["full"] != c
                          and fm in forms(x["full"], nsof[g])]
                pat = re.compile(r"(?<![\w'.!?«])" + re.escape(fm) + r"(?![\w'!?»])")
                if not pat.search(src): continue
                if rivals and not (".".join(d["full"].split(".")[:-len(fm.split("."))]) in
                                   {m.group(1) for m in re.finditer(r"^\s*namespace\s+(\S+)", text[g], re.M)}
                                   and all(x["full"].count(".") < d["full"].count(".") for x in rivals)):
                    print(f"AMBIG {g}: `{fm}` = {d['full']} or {[x['full'] + ' @' + x['f'] for x in rivals]}; left alone")
                    continue
                live = [x for x in vis if id(x) not in dead and x["full"] != c]
                new = min((s for s in forms(c, nsof[g]) if not any(s in forms(x["full"], nsof[g]) for x in live)), key=len)
                out, pos = [], 0
                for m in pat.finditer(src):
                    out.append(src[pos:m.start()]); pos = m.end(); nrep += 1
                    e = src.find("\n", pos); line_end = len(src) if e < 0 else e
                    rest = src[pos:line_end]
                    if op.startswith("hole=") and src[m.start() - 1:m.start()] != "@":
                        out.append(new + " _" * int(op[5:])); continue
                    out.append(new)
                    if op.startswith("drop=") and src[m.start() - 1:m.start()] != "@":
                        i, buf = 0, ""
                        for nm in op[5:].split(","):
                            a = arg_at(rest, i)
                            if not a: break
                            arg = rest[a[0]:a[1]]
                            buf += "" if arg == "_" else f" ({nm} := {arg[1:-1] if arg[0] == '(' else arg})"
                            i = a[1]
                        out.append(buf); pos += i
                out.append(src[pos:]); src = "".join(out)
                if cf != g and cf not in clo[g]: need.add(cf)
        if need:
            L = src.split("\n")
            last = max(i for i, l in enumerate(L) if re.match(r"\s*import\s", l))
            for cf in sorted(need):
                assert g not in clo[cf], f"import cycle: {g} <-> {cf}"
                L.insert(last + 1, "import " + cf[:-5].replace("/", ".")); last += 1
            src = "\n".join(L)
        if nrep or g in cut:
            stats[g] = nrep
            if not g.startswith("Nano/"): print(f"OUTSIDE Nano/: {g} ({nrep} references rewritten)")
            raw[g] = src.split("\n")
    for f in set(cut) | set(stats):
        if not dry: open(os.path.join(R, f), "w", encoding="utf-8").write("\n".join(raw[f]))
    print(f"{len(ren)} declarations deleted in {len(cut)} files; {sum(stats.values())} references rewritten in "
          f"{sum(1 for n in stats.values() if n)} files")
    # 3. names that still occur outside the scanned trees (scripts, generators, notes are not rewritten)
    shorts = sorted({d["name"].split(".")[-1] for d, *_ in ren})
    if shorts:
        import subprocess
        out = subprocess.run(["git", "grep", "-nwE", "|".join(re.escape(s) for s in shorts), "--", "Testing", "*.py", "*.sh",
                              "*.toml", ":!Testing/notes", ":!Testing/x86/X86K", ":!Testing/scripts/archive"],
                             cwd=R, capture_output=True, text=True).stdout
        print("occurrences outside the Lean trees (check by hand):\n" + out[:3000])


main()
