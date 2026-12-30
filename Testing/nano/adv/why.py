#!/usr/bin/env python3
"""why.py REACH.tsv COVER.json OUT.tsv : the checks that no program reaches, each with the class of its reason (why nobody can notice, or `open`: nobody has looked).  The classes are explained in Testing/notes/ATTACKS.md.  A reason is an argument read off the source, not a proof."""
import collections, json, re, sys
R = [l.rstrip("\n").split("\t") for l in open(sys.argv[1])]; C = json.load(open(sys.argv[2])); A = [l.rstrip("\n").split("\t") for l in open("cmall_before.tsv")]; K = collections.defaultdict(list)
for i, x in enumerate(A): K[tuple(x[:4])].append(f"{i // 2} {x[3]}")   # cover.py names a check by its number in the source; two on one line with the same text come in order
N = [r for r in R if r[-1] == "never" and K[tuple(r[:4])].pop(0) not in C] if all(tuple(r[:4]) in K for r in R) else 1 / 0; assert 400 < len(N) < 700
FORM = {"t1", "t2", "t3", "t4", "t98", "t312", "t313", "t256", "t97", "t126", "t149", "s5", "s21", "t377", "t320", "t322"}   # the lexer always writes tokens like that
MORE = {"j4", "t14", "s20", "s3", "s86", "s87", "s88", "t245", "t217"}
EARLY = {"t64", "t62", "t9", "t25", "t72", "t93", "t94", "t95", "t154", "t144", "t341", "t362", "t169", "t135", "t267", "t380", "t253", "t22", "t8", "t60", "t71", "t101", "t125", "t163", "t161", "t346", "s22", "s24", "t221"}
def cls(r):
    line, d, test, w = r[:4]; a, op, b = re.fullmatch(r"if (.*) (==|<|≤|!=) (.*) then", test).groups(); n = lambda x: int(x) if x.isdigit() else -1
    if d[0] in "yvogu": return "code"
    if d[0] == "k": return "self-check"
    if max(n(a), n(b)) >= 1 << 20 and op == "<": return "size"
    if op == "<" and re.match(r"(bsize|len) ", b) and w == "true": return "end"
    if op == "<" and re.match(r"(bsize|len) ", b): return "end"
    if d == "t217" and a == "f": return "earlier"   # a structure without fields
    if d in MORE and (d != "s3" or w == "true"): return "refuses more"
    if (d, b, w) in (("t30", "2", "true"), ("t50", "2", "true")): return "error value"
    if b == "0" and op == "==" and w == "false": return "error value"
    if d in FORM: return "form"
    if d in EARLY: return "earlier"
    return "open"
Z = {tuple(l.split("\t")[:4]) for l in open("cmall_after.tsv") if l.rstrip("\n").split("\t")[4] not in ("UNNOTICED", "more")}   # reach.py ran with fewer programs: what the final ones notice has no place here
O = [(*r[:4], cls(r)) for r in N if tuple(r[:4]) not in Z]; open(sys.argv[3], "w").write("".join("\t".join(o) + "\n" for o in O)); print(len(O), collections.Counter(o[4] for o in O)); print([o[:4] for o in O if o[4] == "open"])
