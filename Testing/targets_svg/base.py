"""load(p): rows of dump.lean -> (rows by name, names reached from `main`, the units: reached, and written by a person).  Rebuilt on 2027-01-01, the first one was not committed."""
import json
DER = {'default', 'beq', 'ctorIdx', 'repr', 'hash', 'decEq', 'toCtorIdx', 'ofNat'}
def load(p):
    R = {r['n']: r for r in map(json.loads, open(p)) if 'type' not in r and 'skip' not in r}; seen = set(); st = ['main']
    while st:
        x = st.pop()
        if x not in seen: seen.add(x); st += [c for c in R[x]['calls'] if c in R]
    gen = lambda n: R[n]['inst'] or (n.split('.')[-1] in DER and n.split('.')[-2:-1] and n.split('.')[-2].startswith('inst')) or n.split('.')[-1] == 'ctorIdx'
    return R, seen, {n: R[n] for n in seen if not gen(n)}
