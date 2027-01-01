#!/usr/bin/env python3
"""TRIAL: why.py TEXT.nano NANORUN CACHE: why does nano's compiler (B2.bin) give no code for a text? One line. The compiler itself only answers with an
empty output. Its own source with another `m`, compiled by B2, prints what every stage returns. Diagnosis only; nothing here is part of a proof."""
import hashlib, os, re, subprocess, sys
V = os.path.dirname(os.path.abspath(__file__)) + '/../nano/v2self'
DRIVER = '''def dgsz (b : Buf) : UInt64 := if bsize b == 0 then 0 else 1

def dgall : Nat → List UInt8 → Buf → UInt64 → List UInt8 → List UInt8
  | 0, x, b, i, o => o
  | n + 1, x, b, i, o => if i < bsize b then (let v := bget b i; dgall n x b (i + 1) (put (put (put o (v >>> 16)) (v >>> 8)) v)) else o

def m (x : List UInt8) : List UInt8 :=
  let a := s10 x; let a0 := dgsz a;
  let b := t10 a; let b0 := dgsz b;
  let c := y16 b; let c0 := dgsz c;
  let d := u10 c; let d0 := dgsz d;
  let e := o41 d; let e0 := dgsz e;
  dgall 16777216 x e 0 (put (put (put (put (put (put [] (l10 x)) a0) b0) c0) d0) e0)
'''
STAGES = ['the layout check', 'the lexer', 'the desugarer, the check of the names or the parser', 'the resolver', 'the parameter check', 'the ownership check (a `Buf` or list used twice)']
def run(nr, code, inp, out):
    if os.path.exists(out): os.remove(out)
    r = subprocess.run([nr, code, inp, out, '1024'], capture_output=True, text=True); k = re.search(r'status (-?\d+)', r.stderr); assert k or 'nano: program refused' in r.stderr, r.stderr
    if k is None: assert r.returncode == 4 and os.path.getsize(out) == 0, (r.returncode, r.stderr); return 'refused', b''      # the compiler refuses the text: no status
    return int(k[1]), open(out, 'rb').read() if os.path.exists(out) else b''
def names(text): return re.findall(r"^(?:private )?def ([^\s(:]+)", open(text).read(), re.M)
def bad_names(text):
    """defs whose name nano refuses: a root name of Lean's library, or, only in the compiler, `inst` + a capital letter or a name with the hash of a root name (Nano/Lexer/NameTab, NameC.j4)"""
    L = V + '/../../../Nano/Lexer/'; root = {bytes(map(int, m.split(', '))).decode() for m in re.findall(r'(?m)^  \[([\d, ]+)\] ::', open(L + 'NameData.lean').read())}; assert len(root) > 1900, len(root)
    tab = {int(k) >> s & 2097151 for k in re.findall(r'\b\d{16,}\b', ''.join(l for l in open(L + 'NameTab.lean') if '(j6 g' in l)) for s in (0, 21, 42)}; assert len(tab) > 1000, len(tab)
    out = []
    for n in names(text):
        h = 0
        for c in n.encode(): h = (h * 257 + c) % 2 ** 64
        g = h * 647329329676988717 % 2 ** 64 >> 43
        if n in root: out.append(f"`{n}` (Lean's library has this name)")
        elif re.match('inst[A-Z]', n): out.append(f'`{n}` (`inst` + a capital letter is kept for the names of Lean instances)')
        elif g in tab: out.append(f"`{n}` (a harmless name, but its hash is that of a name in Lean's library, and the compiler compares only hashes)")
    return out
def why(text, nr, cache):
    src = open(V + '/self_S_input.txt').read(); i = src.rindex('def m (x'); src = src[:i] + DRIVER
    d = f'{cache}/diag_{hashlib.sha256(src.encode() + open(V + "/B2.bin", "rb").read()).hexdigest()[:16]}'
    if not os.path.exists(d + '.bin'):
        open(d + '.nano', 'w').write(src); st, _ = run(nr, V + '/B2.bin', d + '.nano', d + '.tmp'); assert st == 0, 'the diagnosis program does not compile'
        os.rename(d + '.tmp', d + '.bin')
    st, code = run(nr, V + '/B2.bin', text, text + '.whycode')
    if os.path.exists(text + '.whycode'): os.remove(text + '.whycode')
    if st == -12: return 'the compiler ran out of work memory (1 GB)'
    if st == -105: return 'the compiler reached its buffer capacity'
    if code: return 'it does give code'
    bad = bad_names(text)
    if bad: return 'a def may not have this name: ' + ', '.join(bad) + '. Rename it'
    _, b = run(nr, d + '.bin', text, text + '.why'); os.remove(text + '.why')
    for k, n in enumerate(STAGES):
        if b[k] == 0: return f'{n} refuses the text'
    w = [int.from_bytes(b[k:k + 3], 'big') for k in range(6, len(b), 3)]; f = []
    for j in range(len(w) - 5):       # a def's header: 20, its number, parameter words, frame words, _, result words
        if w[j] == 20 and w[j + 1] == len(f) and w[j + 2] <= w[j + 3]: f.append(w[j + 3])
    ns = names(text); assert len(ns) == len(f), (ns, f)
    big = [f'`{n}` needs {k}' for n, k in zip(ns, f) if k > 250]
    if big: return 'the code generator allows a def 250 words for its parameters and local variables together: ' + ', '.join(big) + '. Split the def, or keep fewer values at a time'
    return 'the code generator refuses it, for another reason than the 250 words per def (a branch over more than 1 MB of code, or code over 1 MB)'
if __name__ == '__main__': print(why(*sys.argv[1:]))
