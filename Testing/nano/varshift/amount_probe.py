#!/usr/bin/env python3
"""amount_probe.py [WORKDIR] [STEP]: nano vs Lean on the FORMS a shift amount can take (Testing/notes/VAR_SHIFT.md; UNPROVEN glue).

Every combination of a left operand, an amount (numerals, variables, operator trees, `if`, `let`, tuple `let`, `match`,
calls, nested shifts, slots bound to numerals or typed late) and a context (def body, operand, `let` value, comparison,
`if` branch, call argument, tuple field, the amount of another shift) is one program.  Each is compiled by B2
(RISC-V, qemu-riscv64 + shim_rv) and elaborated by Lean (Prelude.lean + the same text).  Strict subset rule: when nano
accepts, Lean must accept and `#eval m` must equal the QEMU output on every input.  Prints the counts (also: Lean
accepts, nano rejects; allowed, the subset is strict) and exits 1 on any violation.  STEP k (default 1): every k-th
program only (the gate's light run).
Not a context here: a numeral tuple field next to a shift field, `let (p, q) := (1, c <<< 3); p + q`.  nano accepts
it and Lean rejects it (HAdd Nat UInt64), with a numeral amount and on the compiler before VAR_SHIFT too: a gap of
NumSpec that is older than this change (VAR_SHIFT.md, "Found on the way")."""
import itertools, os, re, shutil, subprocess, sys, tempfile
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../v2self/run")); import runcode as RC   # accept / reject / crash
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
V = os.path.join(ROOT, 'Testing', 'nano', 'v2self')
W = sys.argv[1] if len(sys.argv) > 1 else tempfile.mkdtemp()
STEP = int(sys.argv[2]) if len(sys.argv) > 2 else 1
os.makedirs(W, exist_ok=True)
PRE = open(os.path.join(ROOT, 'Nano', 'Main', 'Prelude.lean')).read()
LEAN = os.path.expanduser('~/.elan/bin/lean') if os.path.exists(os.path.expanduser('~/.elan/bin/lean')) else 'lean'
QRV = shutil.which('qemu-riscv64') or shutil.which('qemu-riscv64-static')
assert QRV, 'amount_probe: no qemu-riscv64 on PATH'
SHIM = os.path.join(W, 'shim_rv')
subprocess.run(['riscv64-linux-gnu-gcc', '-O2', '-static', os.path.join(V, 'run', 'shim', 'shim_rv.c'), '-o', SHIM], check=True)

LEFT = ['c', '(c + 1)', '(g c)', '(c ||| i)']
AMT = ['3', '64', '0x41', '18446744073709551615', 'i', '(i + 1)', '(1 + i)', '(1 + 2)', '(i <<< 1)', '(i >>> c)', '(1 + (i <<< 1))',
       '((i <<< 1) + 1)', '(g i)', '(g 3)', '(i * 0 + 5)',
       '(if c < i then 1 else 2)', '(if c < i then i else 2)', '(if c < i then 2 else i)', '(if c < i then 1 else (i >>> 1))',
       '(if c < i then (i >>> 1) else 1)', '(if 1 < 2 then i else c)', '(if c < i then 1 else (let k := i; k))',
       '(if c < i then (let k := i; k) else 1)', '(let k := 3; k)', '(let k := i; k)', '(let k := i; 3)', '(let k := 3; i)',
       '(let (p, q) := (i, c); p)', '(let (p, q) := (1, 2); p)', '(match i with | 0 => 1 | _ => 2)',
       '(match i with | 0 => 1 | _ => i)', '(match i with | 0 => i | _ => 1)']
PRE_AMT = [('let k := 3; ', ['k', '(k + 1)', '(k + i)', '(1 + k)']),
           ('let k := 3; let j := k; ', ['j', 'k', '(j + k)']),
           ('let k := (let (p, q) := (c, c); p ||| 5); ', ['k', '(k + 1)']),
           ('let k := i; ', ['k', '(k + 1)']),
           ('let k := 3; let u := c + k; ', ['k', 'u']),
           ('let k := (if c == 0 then 5 else i); ', ['k']),
           ('let k := (if c == 0 then i else 5); ', ['k']),
           ('let k := (if c == 0 then 5 else 6); ', ['k', '(k + 1)']),
           ('let (k, j) := (3, i); ', ['k', 'j', '(k + j)']),
           ('let (k, j) := (3, 4); ', ['k', '(k + j)']),
           ('let k := 3; let t := (if k < 5 then c else i); ', ['k', 't']),
           ('let k := 1 + 2; ', ['k']),
           ('let k := (match c with | 0 => 1 | _ => 2); ', ['k'])]
CTX = ['S', 'S + 1', '1 + S', 'S + c', 'c + S', '(S) * 2', '2 * (S)', 'let t := S; t', 'let t := S; t + 1', 'let t := S; 1 + t',
       'if S < c then 1 else 2', 'if c < S then c else i', 'if 1 < S then c else i', 'if c == 0 then S else 1',
       'if c == 0 then 1 else S', 'g (S)', 'let (p, q) := (S, 1); p + q', 'let (p, q) := (c, S); p + q', 'S <<< 1', 'c >>> (S)',
       '(if c == 0 then S else 7) + 1', 'let t := (if c == 0 then 7 else S); t']
OPS = ['<<<', '>>>']
INS = [(0, 0), (1, 3), (200, 65), (255, 255), (7, 64)]

TPL = ('def w8 : Nat → List UInt8 → UInt64 → List UInt8 → List UInt8\n  | 0, x, r, o => o\n  | n + 1, x, r, o => w8 n x (r >>> 8) (put o r)\n'
       'def g (c : UInt64) : UInt64 := c * 3 + 1\n'
       'def h (c i : UInt64) : UInt64 := BODY\n'
       'def m (x : List UInt8) : List UInt8 := w8 8 x (h (rd x 0) (rd x 1)) []\n')

progs = []
n = 0
for l, a, c in itertools.product(LEFT, AMT, CTX):
    progs.append(TPL.replace('BODY', c.replace('S', '%s %s %s' % (l, OPS[n % 2], a)))); n += 1
for (p, amts), l, c in itertools.product(PRE_AMT, LEFT[:2], CTX):
    for a in amts:
        progs.append(TPL.replace('BODY', p + c.replace('S', '%s %s %s' % (l, OPS[n % 2], a)))); n += 1
for p, amts in PRE_AMT:   # a slot as the LEFT operand and as the amount
    for a in amts:
        progs.append(TPL.replace('BODY', p + 'c + (%s <<< %s)' % (a, a)))
        progs.append(TPL.replace('BODY', p + '(c >>> %s) + %s' % (a, a)))
        progs.append(TPL.replace('BODY', p + 'if %s < c then c <<< %s else i' % (a, a)))
progs = progs[::STEP]


def nano(k):
    d = os.path.join(W, 'p%d' % (k % 8)); os.makedirs(d, exist_ok=True)
    code = RC.compiled([QRV, SHIM, os.path.join(V, 'B2.bin')], progs[k].encode())
    if code is None:
        return None
    f = os.path.join(d, 'c%d.bin' % k); open(f, 'wb').write(code)
    outs = []
    for i in INS:
        outs.append(RC.output([QRV, SHIM, f], bytes(i)).hex())
    os.remove(f)
    return outs


def lean(b):
    ks = list(range(b * 100, min(len(progs), b * 100 + 100)))
    t = 'set_option linter.unusedVariables false\n' + PRE + '\ndef hexs (l : List UInt8) : String := String.join (l.map fun b => String.ofList ((Nat.toDigits 16 (b.toNat + 256)).drop 1))\n'
    for k in ks:
        t += 'namespace N%d\n%s#eval IO.println ("R %d " ++ %s)\nend N%d\n' % (
            k, progs[k], k, ' ++ " " ++ '.join('hexs (m [%d, %d])' % i for i in INS), k)
    f = os.path.join(W, 'b%d.lean' % b); open(f, 'w').write(t)
    o = subprocess.run([LEAN, '-DmaxErrors=1000000', f], capture_output=True, text=True).stdout
    lines = t.split('\n'); start = {}
    for j, l in enumerate(lines):
        mm = re.match(r'namespace N(\d+)$', l)
        if mm: start[j + 1] = int(mm.group(1))
    errs, cur = set(), sorted(start)
    for mm in re.finditer(r'^[^\n:]*:(\d+):\d+: error', o, re.M):
        ln = int(mm.group(1)); errs.add(start[max(s for s in cur if s <= ln)])
    vals = {int(mm.group(1)): mm.group(2).split() for mm in re.finditer(r'^R (\d+) (.*)$', o, re.M)}
    return {k: (None if k in errs else vals.get(k)) for k in ks}


if __name__ == '__main__':
    with Pool(os.cpu_count()) as p:
        nres = p.map(nano, range(len(progs)), chunksize=8)
        lres = {}
        for d in p.map(lean, range((len(progs) + 99) // 100)):
            lres.update(d)
    both = nonly = lonly = neither = bad = 0
    for k in range(len(progs)):
        a, b = nres[k], lres[k]
        if a is None and b is None: neither += 1
        elif a is None: lonly += 1
        elif b is None:
            nonly += 1; bad += 1
            print('VIOLATION nano accepts, Lean rejects:', progs[k].split('\n')[4])
        elif a != b:
            bad += 1
            print('VIOLATION values differ:', progs[k].split('\n')[4], a, b)
        else: both += 1
    print('amount_probe: %d programs; both accept with equal outputs on %d inputs %d, both reject %d, Lean accepts and nano rejects %d '
          '(allowed), violations %d: %s' % (len(progs), len(INS), both, neither, lonly, bad, 'OK' if bad == 0 else 'FAIL'))
    assert 4 * both >= len(progs), f'nano accepts {both} of {len(progs)} programs, under a quarter: the test covers little'
    sys.exit(1 if bad else 0)
