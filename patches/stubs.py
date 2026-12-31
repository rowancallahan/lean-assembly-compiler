import re,glob,sys
d,used=sys.argv[1],set()
for f in glob.glob(d+"/*.lean"):
    t=open(f).read(); used|=set(re.findall(r"\b(__f[a-z0-9_]+)",t))
defd=set()
for f in glob.glob(d+"/*.lean"): defd|=set(re.findall(r"^(?:noncomputable )?(?:def|opaque) (__[a-z0-9_]+)",open(f).read(),re.M))
v={}
for f in glob.glob("r/model/*.sail"):
    for m in re.finditer(r"^val (__\w+)\s*(?:=[^:]*)?:\s*(.*?)(?=^\s*(?:val|function|//|\$|/\*|type|struct|enum|overload)\b|\n\n|^//)",open(f).read(),re.M|re.S): v[m[1]]=" ".join(m[2].split())
B={"dword":32,"qword":64,"word":16,"byte":8,"dqword":128}
def ty(s):
    s=s.strip()
    if s in B: return f"BitVec {B[s]}"
    if m:=re.fullmatch(r"bits\((\d+)\)",s): return f"BitVec {m[1]}"
    if s=="bool": return "Bool"
    if s=="unit": return "Unit"
    if s=="bit": return "BitVec 1"
    if s.startswith("("): return "("+" × ".join(ty(x) for x in split(s[1:-1]))+")"
    return s
def split(s):
    o,k,c=[],0,""
    for ch in s:
        k+=(ch=="(")-(ch==")")
        if ch=="," and k==0:o.append(c);c=""
        else:c+=ch
    return o+[c]
out=[];res=set()
for n in sorted(used-defd):
    if n not in v: print("no val",n);continue
    a,r=v[n].split("->"); a=a.strip()
    A=[ty(x) for x in split(a[1:-1])] if a.startswith("(") else [ty(a)]
    out.append(f"opaque {n} : "+" → ".join(x if " " not in x or x[0]=="(" else f"({x})" for x in A+[ty(r)])); 
    if re.fullmatch(r"\w+",ty(r)): res.add(ty(r))
print(len(out),res-{"Bool","Unit"})
e=d+"/Extern.lean"; t=open(e).read(); mk="/- STUBS: decimal arithmetic, unknown functions -/"
assert mk not in t
i=re.search(r"^(noncomputable def|def|/-- Type)",t,re.M).start()
t=t[:i]+mk+"\n"+"".join(f"deriving instance Inhabited for {x}\n" for x in sorted(res-{"Bool","Unit"}))+"\n".join(out)+"\n\n"+t[i:]
open(e,"w").write(t)
m=d+"/MemInterface.lean"; t=open(m).read(); assert t.count("| .Ok () => (pure ())")==1; open(m,"w").write(t.replace("| .Ok () => (pure ())","| .Ok _ => (pure ())"))
