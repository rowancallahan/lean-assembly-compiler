import re,glob,sys
n=0
for f in glob.glob(sys.argv[1]+"/*.lean"):
    t=open(f).read(); o=[];i=0
    for m in re.finditer(r"\{ [^{}\n]*\bwith ",t):
        if m.start()<i: continue
        k=0;j=m.start()
        while True:
            k+=(t[j]=="{")-(t[j]=="}"); j+=1
            if k==0:break
        b=t[m.start():j]
        if "\n" in b and not re.search(r"\b(do|match|let|fun)\b",b): b=re.sub(r"\n\s+"," ",b); n+=1
        o.append(t[i:m.start()]+b); i=j
    u="".join(o)+t[i:]
    if u!=t: open(f,"w").write(u)
print(n)
