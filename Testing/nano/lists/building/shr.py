import sys,random,re,collections,json
sys.argv=["b","2","1"]; exec(open("bfuzz.py").read().split("T=[]\nfor i")[0]); R.seed(77)
CH=S+"bpk/.lake/build/bin/check"
def ev(T): return [(a is None and b is not None,w) for (a,w),(b,e) in zip(both.nano(CH,S+"lay/sw",T),both.lean(S+"lay/sw",T))]
P=[]
while len(P)<130:
    T=[prog() for _ in range(300)]; P+=[t for t,(g,w) in zip(T,ev(T)) if g]
P=P[:130]
def cands(t):
    c=[]; ps=[]; st=[]
    for i,x in enumerate(t):
        if x=="(": st.append(i)
        elif x==")" and st: a=st.pop(); ps.append((a,i+1))
    for a,b in ps:
        g=t[a:b]
        if " : " in g: continue
        c+= [t[:a]+r+t[b:] for r in ("[]","1","r","x","t","("+"[1]"+")")]+[t[:a]+g[1:-1]+t[b:]]
    for m in re.finditer(r"let \w+( : UInt64)? := [^;]*; ",t): c.append(t[:m.start()]+t[m.end():])
    for m in re.finditer(r"if [^\n]*? then ([^\n]*?) else ([^\n)]*)",t): c+=[t[:m.start()]+m[1]+t[m.end():],t[:m.start()]+m[2]+t[m.end():]]
    for m in re.finditer(r"[\w.()]+ :: |[^\s=]+ \+\+ | \+\+ \S+",t): c.append(t[:m.start()]+t[m.end():])
    for m in re.finditer(r"(=>|:=) ([^\n]+)\n",t):
        if not m[2].startswith("match"): c+=[t[:m.start(2)]+r+"\n"+t[m.end():] for r in ("[1]","[]") if m[2]!=r]
    L=re.split(r"(?=^def )",t,flags=re.M); L=[l for l in L if l]
    for i in range(len(L)-1): c.append("".join(L[:i]+L[i+1:]))
    pat=lambda q: re.findall(r"\| [^\n]*? =>",q); keep=set(pat(t))
    return [x for x in dict.fromkeys(c) if len(x)<len(t) and set(pat(x))<=keep]
for rnd in range(14):
    C=[]; 
    for i,t in enumerate(P):
        q=cands(t); R.shuffle(q); C+=[(i,x) for x in q[:7]]
    E=ev([x for _,x in C]); n=0
    for (i,x),(g,w) in zip(C,E):
        if g and len(x)<len(P[i]): P[i]=x; n+=1
    if n==0: break
F=ev(P); K=collections.Counter()
for t,(g,w) in zip(P,F): K[(w," / ".join(l.strip() for l in t.split("\n") if l.strip()))]+=1
json.dump([[k[0],k[1],v] for k,v in K.most_common()],open("shr.json","w"))

def kind(w,t):
    B=[l.split("=>",1)[1] if l.startswith("|") else l.split(":=",1)[1] if ":=" in l else "" for l in t.split(" / ")]; b=" ; ".join(B); u=re.sub(r"\s+"," ",b)
    if re.search(r"\(\d+( [-+*^<>|&]+ \d+)*\)\.toUInt8",u): return "element from numbers only: (5 + 3).toUInt8"
    if re.search(r"\d+ (>>>|<<<|\^\^\^|[-+*]) \d+",u): return "arithmetic on numbers only"
    if re.search(r"\]?\) \+\+",u) and "(" in u and re.search(r"\([^()]*(\+\+|::)[^()]*\) \+\+|\(\[\w*\]\) \+\+|::.*\) \+\+",u): return "(A ++ B) ++ C, (e :: A) ++ B"
    if w=="parse" and re.search(r"(:=|then|else|;)? ?x( |$|;)",u): return "the input x as a result, a let value or a Bytes argument, no building word near it"
    if "let" in u and w=="desugar": return "let"
    if re.search(r"\b[fg]\b.* (t|x) ",u): return "t or x as a Bytes argument"
    return "other "+w
Q=collections.defaultdict(list)
for (w,t),n in K.items(): Q[kind(w,t)]+=[t]*n
for k,l in sorted(Q.items(),key=lambda e:-len(e[1])):
    print("##",len(l),k)
    for t in sorted(set(l),key=len)[:7]: print("     ",t[:210])
