# Plan D sizing: for an export P ++ S (P = the first NP lines, the fixed tinyg prelude), the lines of P that S
# reaches: S's expr/name/level references, every constant named there, and (transitively) those constants'
# declarations: types always, values of defs too (delta may unfold them); theorem/opaque values are not followed;
# an inductive block brings its whole record.  Prints the closure's size in bytes.  usage: closure.py FILE NP
import json, sys
L = open(sys.argv[1], "rb").read().split(b"\n"); NP = int(sys.argv[2]); L = [l for l in L if l]
ie, inn, il, decl = {}, {}, {}, {}
J = [json.loads(l) for l in L]
for k, o in enumerate(J):
    if "ie" in o: ie[o["ie"]] = k
    elif "in" in o: inn[o["in"]] = k
    elif "il" in o: il[o["il"]] = k
    else:
        for key in ("def", "thm", "axiom", "opaque", "quot"):
            if key in o: decl[o[key]["name"]] = k
        if "inductive" in o:
            for grp in ("types", "ctors", "recs"):
                for d in o["inductive"][grp]: decl[d["name"]] = k
need = set(); todo = list(range(NP, len(J)))
def refs(o):
    if "ie" in o:
        (kind, v), = [(a, b) for a, b in o.items() if a != "ie"]
        if kind == "bvar": return []
        if kind == "sort": return [("l", v)]
        if kind == "const": return [("n", v["name"]), ("c", v["name"])] + [("l", u) for u in v["us"]]
        if kind == "app": return [("e", v["fn"]), ("e", v["arg"])]
        if kind in ("lam", "forallE"): return [("e", v["type"]), ("e", v["body"]), ("n", v["name"])]
        if kind == "letE": return [("e", v["type"]), ("e", v["value"]), ("e", v["body"]), ("n", v["name"])]
        if kind == "proj": return [("e", v["struct"]), ("n", v["typeName"]), ("c", v["typeName"])]
        return []
    if "in" in o:
        v = o.get("str") or o.get("num"); return [("n", v["pre"])]
    if "il" in o:
        (kind, v), = [(a, b) for a, b in o.items() if a != "il"]
        return [("n", v)] if kind == "param" else [("l", u) for u in (v if isinstance(v, list) else [v])]
    out = []
    for key in ("def", "thm", "axiom", "opaque", "quot"):
        if key in o:
            d = o[key]; out += [("n", d["name"]), ("e", d["type"])] + [("n", p) for p in d["levelParams"]]
            if key == "def": out.append(("e", d["value"]))
            if NP <= J.index(o) if False else False: pass
    if "inductive" in o:
        for grp in ("types", "ctors", "recs"):
            for d in o["inductive"][grp]:
                out += [("n", d["name"]), ("e", d["type"])] + [("n", p) for p in d["levelParams"]]
                for r in d.get("rules", []): out.append(("e", r["rhs"]))
    return out
for k in range(NP, len(J)):           # S's own declarations: follow their values too
    for key in ("thm", "opaque"):
        if key in J[k]: todo.append(("e", J[k][key]["value"]))
seen = set()
while todo:
    t = todo.pop()
    if isinstance(t, int): k = t
    else:
        tab = {"e": ie, "n": inn, "l": il, "c": decl}[t[0]]
        if t[1] not in tab: continue
        k = tab[t[1]]
    if k in seen: continue
    seen.add(k); todo += refs(J[k])
inP = [k for k in seen if k < NP]
print(f"{sys.argv[1].split('/')[-1]}: S {len(J)-NP} lines {sum(len(L[k])+1 for k in range(NP,len(J)))} B; closure in P: {len(inP)} of {NP} lines, {sum(len(L[k])+1 for k in inP)} bytes")
