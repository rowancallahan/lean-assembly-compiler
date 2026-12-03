# usage: hoist.py FILE DEF 'expr=>var' ...   : in def DEF's `| n + 1, ... =>` arm, insert `let var := expr;` at the top
# and replace every `(expr)` / bare `expr` (as a parenthesized argument) in the arm by `var`.
import sys,re
f,dn=sys.argv[1],sys.argv[2]; pairs=[a.split('=>') for a in sys.argv[3:]]
t=open(f).read()
i=t.index(f'def {dn} :')
j=t.find('\ndef ',i+1); j=len(t) if j<0 else j
k=t.find('\n-- nk',i+1)
if 0<k<j: j=k
body=t[i:j]
m=re.search(r'\n  \| n \+ 1,[^\n]*=>\n',body)
assert m, 'no succ arm'
head,arm=body[:m.end()],body[m.end():]
ind=re.match(r' *',arm).group(0)
used=[]
for e,v in pairs:
    n0=arm.count('('+e+')')+arm.count('('+e+' ')
    if n0==0: print(dn,e,'unused, skipped'); continue
    arm=arm.replace('('+e+')',v).replace('('+e+' ','('+v+' ')
    used.append((e,v))
    print(dn,e,'->',v,n0,'sites')
lets=''.join(f'{ind}let {v} := {e};\n' for e,v in used)
t=t[:i]+head+lets+arm+t[j:]
open(f,'w').write(t)
