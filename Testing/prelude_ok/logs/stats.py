import re
ok={}; canc={}; fail={}
for f in ['/tmp/t8_0.out','/tmp/t8_1.out','/tmp/t8_2.out','/tmp/t8_C.out','/tmp/t8_R1.out','/tmp/t8_R2.out']:
    try: L=open(f).read().split('\n')
    except: continue
    for l in L:
        m=re.match(r'(\d+) (.*?): env (\d+) \+\d+, (.*)',l)
        if not m: continue
        i=int(m.group(1)); r=m.group(4)
        k=re.match(r'KERNEL (\d+) ms(?:, rss (\d+) MB)?',r)
        if k: ok[i]=(int(k.group(1)), int(k.group(2) or 0), m.group(2)); canc.pop(i,None)
        elif r.startswith('CANCELLED'): 
            if i not in ok: canc[i]=m.group(2)
        elif 'FAIL' in r: fail[i]=m.group(2)
names={}
for l in open('/tmp/dprime.names'):
    i,n=l.rstrip('\n').split(' ',1); names[int(i)]=n
pins=[i for i,n in names.items() if n.split(' ')[0] in ('Nat.div','Nat.mod','Nat.gcd','Nat.land','Nat.lor','Nat.xor','Nat.shiftLeft','Nat.shiftRight')]
ts=sorted(v[0] for v in ok.values())
n=len(ts)
print('D\' records',len(names),'pins',len(pins),[names[i] for i in pins])
print('kernel OK',n,'sum s',sum(ts)/1000,'mean',sum(ts)/n/1000,'median',ts[n//2],'p90',ts[int(n*.9)],'p99',ts[int(n*.99)],'max',ts[-1])
print('>10s',sum(1 for t in ts if t>10000),'>30s',sum(1 for t in ts if t>30000),'<1s',sum(1 for t in ts if t<1000))
print('cancelled',len(canc),sorted(canc.items()))
print('fail',sorted(fail.items()))
miss=[i for i in names if i not in ok and i not in canc and i not in fail and i not in pins]
print('not attempted',len(miss),miss[:10],'...',miss[-3:] if miss else '')
for lo,hi in [(0,300),(300,600),(600,900),(900,1140)]:
    v=[ok[i][0] for i in ok if lo<=i<hi]
    print(f'records {lo}-{hi}: n {len(v)} sum {sum(v)/1000:.0f}s mean {sum(v)/max(1,len(v))/1000:.2f}s max {max(v)/1000:.1f}s')
top=sorted(ok.items(), key=lambda kv:-kv[1][0])[:8]
for i,(t,r,nm) in top: print('  ',i,nm[:70],t,'ms rss',r)
