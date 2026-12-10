#!/usr/bin/env python3
"""trust_report.py OUT.json A.tsv [B.tsv ...] [--md OUT.md] : merge trust_closure.lean outputs (a union of closures), bucket the
constants by module, and for OUR modules sum declaration lines per file (union of declaration ranges, so nested or
auxiliary declarations are not counted twice). Prints a summary; writes the per-file / per-declaration data as JSON."""
import json, os, sys, collections

R = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
BUCKETS = [('core', ('Init', 'Std', 'Lean')), ('con-leche', ('ConLeche',)), ('sail-rv', ('LeanRV64D', 'Sail')),
           ('deepmind', ('Arm64',)),
           ('ours', ('Nano', 'Spec', 'Bridge', 'Joint', 'JointCloseDM', 'Arm', 'Blocks', 'Apc'))]

def bucket(mod):
    for b, ps in BUCKETS:
        if any(mod == p or mod.startswith(p + '.') for p in ps): return b
    raise SystemExit(f'unbucketed module {mod}')   # fail loudly: a new prefix must be classified

def path(mod):
    rel = mod.replace('.', '/') + '.lean'
    for base in ('', 'bridge/', 'Main/', 'Arm/apc/'):
        if os.path.exists(os.path.join(R, base + rel)): return base + rel
    raise SystemExit(f'no file for {mod}')

def main():
    args = sys.argv[1:]
    mdout = None
    if '--md' in args:
        i = args.index('--md'); mdout = args[i + 1]; del args[i:i + 2]
    out, tsvs = args[0], args[1:]
    rows = {}
    for f in tsvs:
        for l in open(f):
            c = l.rstrip('\n').split('\t')
            assert len(c) == 7, l
            n, kind, mod, l0, l1, via, par = c
            old = rows.get(n)
            if old is None or (old['via'] == 'v' and via == 't'):
                rows[n] = dict(name=n, kind=kind, mod=mod, l0=int(l0), l1=int(l1), via=via, parent=par)
    cnt = collections.Counter(bucket(r['mod']) for r in rows.values())
    files = collections.defaultdict(list)
    for r in rows.values():
        if bucket(r['mod']) == 'ours': files[path(r['mod'])].append(r)
    fl = {}
    for p, rs in files.items():
        iv = sorted((r['l0'], r['l1']) for r in rs if r['l0'] > 0)
        tot, cur = 0, None
        for a, b in iv:
            if cur and a <= cur[1]: cur = (cur[0], max(cur[1], b))
            else:
                if cur: tot += cur[1] - cur[0] + 1
                cur = (a, b)
        if cur: tot += cur[1] - cur[0] + 1
        flen = sum(1 for _ in open(os.path.join(R, p)))
        fl[p] = dict(lines=tot, file_lines=flen, decls=sorted(rs, key=lambda r: (r['l0'], r['name'])))
    json.dump(dict(buckets=cnt, files=fl), open(out, 'w'), indent=1)
    if mdout: open(mdout, 'w').write(md(rows, fl))
    print('constants per bucket:', dict(sorted(cnt.items())), 'total', sum(cnt.values()))
    print(f'ours: {len(fl)} files, {sum(v["lines"] for v in fl.values())} declaration lines')
    for p, v in sorted(fl.items(), key=lambda kv: -kv[1]['lines'])[:15]:
        print(f'  {v["lines"]:6} / {v["file_lines"]:6}  {p}')

def doc(p, l0):
    """first sentence of the declaration's docstring (Lean's declaration range starts at the `/--`), else ''"""
    ls = open(os.path.join(R, p)).read().split('\n')
    k = l0 - 1
    while k < len(ls) and ls[k].strip().startswith('@['): k += 1
    if k >= len(ls) or not ls[k].lstrip().startswith('/--'): return ''
    j = k
    while '-/' not in ls[j]: j += 1
    t = ' '.join(x.strip() for x in ls[k:j + 1]).replace('/--', '').replace('-/', '').strip()
    return (t[:110] + '…') if len(t) > 110 else t

def md(rows, fl):
    """reading list: files ordered by the smallest depth (parent-chain length from a root) of their declarations;
    within a file, source order; only declarations with a source range that is not inside another listed one"""
    depth = {}
    def dep(n):
        seen = []
        while n not in depth and n in rows and rows[n]['parent'] != '-' and n not in seen:
            seen.append(n); n = rows[n]['parent']
        d0 = depth.get(n, 0)
        for m in reversed(seen): d0 += 1; depth[m] = d0
        return depth.get(seen[0], 0) if seen else depth.setdefault(n, 0)
    order = sorted(fl, key=lambda p: (min(dep(r['name']) for r in fl[p]['decls']), p))
    o = []
    for p in order:
        v = fl[p]; o.append(f'\n#### {p} — {v["lines"]} of {v["file_lines"]} lines\n')
        o.append('| line | declaration | kind | lines | role (docstring) |\n|---:|---|---|---:|---|')
        last = 0
        for r in v['decls']:
            if r['l0'] == 0 or r['l1'] <= last: continue
            last = r['l1']
            o.append(f"| {r['l0']} | `{r['name']}` | {r['kind']} | {r['l1'] - r['l0'] + 1} | {doc(p, r['l0']).replace('|', '\\|')} |")
    return '\n'.join(o) + '\n'

if __name__ == '__main__':
    main()
