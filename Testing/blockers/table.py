import json,csv,collections,os
L=os.environ["BLW"]+"/"; os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)),"../.."))
P={}
def a(f,*n):
    for x in n: P.setdefault(x,[]).append(f)
n=lambda s:["p"+x for x in s.split()]
a("written types (in progress)",*n("029 030 031 084 187 246 273 274"))
a("fuel loop written `match n with`",*n("238 239 240 419 421 422"))
a("fuel pattern `Nat.succ` `.zero`",*n("220 237 410 421"))
a("fuel expression",*n("222 223 224 225 367 361"),"rle_dec_fuel")
a("named operators (in progress)",*n("224 361"),"rle_dec_fuel","base64_table","histogram_array","kadane_int","fnv1a_fold")
a("fuel parameter not first",*n("240"))
a("parentheses or binder names in a fuel loop",*n("236 322 323 409 423 424"))
a("number rule",*n("088 089 090 256"))
a("`if` / `match` as operand without parentheses",*n("071 343 257"))
a("input list used as a value",*n("189 206"))
a("def after `m`",*n("198"))
a("`= true`, `∧` in conditions",*n("065 066"))
a("`match h :`, `(0)`, list literal",*n("264 266 268"))
a("`match` on a tuple",*n("270"))
a("commands (`set_option`, `open in`, `#eval`, `example`)",*n("176 388 390 391"))
a("`partial`, `termination_by`",*n("381 411")); a("def without a type",*n("412")); a("numeral >= 2^64",*n("040")); a("non-ASCII name",*n("123"))
a("`g(` without a space",*n("163")); a("namespace between defs",*n("177")); a("do (in progress)",*n("426"))
a("applied `fun`","p249","fun_lambda"); a("Nat","match_nat_succ"); a("type classes","class_inst"); a("polymorphism","poly")
a("structures (in progress)","structure"); a("enums (in progress)","inductive")
a("String/Char","base64_table"); a("Array","base64_table","histogram_array"); a("function values","fnv1a_fold"); a("Int","kadane_int"); a("Nat","kadane_int")
a("buffer parameter named like the input","fnv1a_out_param"); a("tuples of three","xorshift_triple"); a("List","fnv1a_fold")
R=json.load(open(L+"bl/res.json")); rej={}
for r in R:
    if r["set"] in("probeset","natural") and r["lean"] and not r["nano"] and "/book/" not in r["name"]: rej[r["name"].split("/")[-1]]=r["set"]
assert set(rej)==set(P),(set(rej)-set(P),set(P)-set(rej))
B=json.load(open(L+"bk/book.json"))
rows=[("book",k,v) for k,v in B.items() if v]+[(rej[k],k,v) for k,v in P.items()]
with open("Testing/blockers/blockers.csv","w",newline="") as f:
    w=csv.writer(f); w.writerow(["set","program","blockers"]); [w.writerow([s,k,"; ".join(v)]) for s,k,v in rows]
c=collections.Counter(); al=collections.Counter()
for k,v in P.items():
    v=[x for x in v if "in progress" not in x]
    for x in v: c[x]+=1
    if len(v)==1: al[v[0]]+=1
print(len(P),"left after in-progress",sum(any("in progress" not in x for x in v) for v in P.values())); [print(f"{x:55}{k:4}{al[x]:4}") for x,k in c.most_common()]
fu={x for x in c if "fuel" in x}; print("any fuel form",sum(bool(set(v)&fu) for v in P.values()),"only fuel forms",sum(all(x in fu or "progress" in x for x in v) and bool(set(v)&fu) for v in P.values()))
