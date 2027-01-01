# the open functions of the Sail model (axioms in the export) become `opaque` with our sample values OpenValues.v*: then a checker that allows only Lean's three axioms can read the file.
import sys,json
src,dst,names=sys.argv[1:4]; names=open(names).read().split()
nm={0:''}; full={}; maxe=0; lv={}; kept=0; filled=[]
with open(src) as f, open(dst,'w') as o:
    lines=f.readlines()
    for l in lines:
        if l.startswith('{"in"'):
            d=json.loads(l); p=d.get('str') or d.get('num'); nm[d['in']]=(nm[p['pre']]+'.' if p['pre'] else '')+str(p.get('str',p.get('i')))
        elif '"ie":' in l[-24:] or l.startswith('{"ie"'): maxe=max(maxe,json.loads(l)['ie'])
        elif l.startswith('{"il"'):
            d=json.loads(l)
            if 'param' in d: lv[d['param']]=d['il']
    val={n:f'OpenValues.v{i}' for i,n in enumerate(names)}; idx={s:i for i,s in nm.items()}; seen=set()
    for l in lines:
        if l.startswith('{"def"'): seen.add(json.loads(l)['def']['name'])
        if l.startswith('{"axiom"'):
            a=json.loads(l)['axiom']; n=nm[a['name']]
            if n in val:
                v=idx[val[n]]; assert v in seen,(n,'value comes later'); maxe+=1
                o.write(json.dumps({"const":{"name":v,"us":[lv[p] for p in a['levelParams']]},"ie":maxe},separators=(',',':'))+'\n')
                o.write(json.dumps({"opaque":{"all":[a['name']],"isUnsafe":False,"levelParams":a['levelParams'],"name":a['name'],"type":a['type'],"value":maxe}},separators=(',',':'))+'\n'); filled.append(n); continue
            kept+=1; print('kept axiom',n)
        o.write(l)
assert sorted(filled)==sorted(names),set(names)^set(filled); print('filled',len(filled),'kept',kept)
