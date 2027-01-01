#!/usr/bin/env python3
"""run.py CODE.bin WORK_MB HEXINPUT..: runs on nanorun, prints status, instructions, output (nr.sh builds nanorun)"""
import re, subprocess, sys, os, tempfile
S = os.path.dirname(os.path.abspath(__file__)) + '/.lake'
def run(code, inp, mb=16):
    with tempfile.TemporaryDirectory() as d:
        open(d + '/i', 'wb').write(inp)
        r = subprocess.run([S + '/nanorun', code, d + '/i', d + '/o', str(mb)], capture_output=True, text=True, timeout=60)      # wrong code may never stop
        out = open(d + '/o', 'rb').read() if os.path.exists(d + '/o') else None
        m = re.search(r'^nanorun: status (-?\d+) .* (\d+) instructions$', r.stderr, re.M); assert m, r.stderr
        st = int(m[1]); n = int(m[2]); assert st in (0, -12) and (out is None) == (st != 0), r.stderr
        return st, n, out
if __name__ == '__main__':
    for h in sys.argv[3:]:
        h = '' if h == '-' else h
        st, n, out = run(sys.argv[1], bytes.fromhex(h), int(sys.argv[2]))
        print(f'in {h or "(empty)"}: status {st}, {n} instructions, output {out.hex(" ") if out is not None else "NONE (no file written)"}')
