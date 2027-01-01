"""TRIAL: nanoc.sh's last step: writes report.txt, runs the code files against Lean's `m`, and writes and prints the report again with the results.
usage: report.py HERE OUT NAME CACHE USER INPUTS WHY (WHY: the reason why there is no code, or empty)"""
import io, os, random, re, shutil, subprocess, sys
H, O, n, B, U, K, WHY = sys.argv[1:]; K = int(K); os.chdir(O); random.seed(20261226)
log = open('prove.log').read(); ok = re.search(r'nano_prove ok: ([^;]*); m = ([^;]*); (\d+) defs, (\d+) bytes;.*?axioms \[(.*?)\]', log, re.S); assert ok
thm, m, defs, size, ax = ok.groups(); ax = [a.strip() for a in ax.split(',')]; full = thm.endswith('.correct'); nat = '; MODE nat' in log
st = dict(re.findall(r'^STATEMENT (\S+)\n(.*?)\nEND$', log, re.S | re.M)); assert thm in st
short = lambda s: re.sub(r'\b(Proven\.Top\.Alloc|Proven\.Top|NanoMain|ExprSpec|Trial|NatTrial)\.', '', s)
def report(res):
  R = io.StringIO(); say = print
  def print_(s): say(s, file=R)
  print_(f'''nanoc report for {os.path.basename(U)}

WHAT WAS MADE (in {O})
  {n}.nano  the program in nano's language: {defs} defs, {size} bytes''')
  if WHY: print_(f'  NO CODE. Nano\'s compiler refuses the text: {WHY}.')
  for name, ext, how in res: print_(f'  {n}.{ext}.bin  {name} code, {os.path.getsize(f"{n}.{ext}.bin")} bytes; {how}')
  print_(f'''  P_{n}.lean  the Lean file with your program and the theorem; P_{n}.olean its compiled form

WHAT IS PROVED (checked by Lean's kernel; axioms: {', '.join(ax)})
{short(st[thm])}

  and the same for machines whose loader must map the memory blocks (the form of the ARM and x86-64 theorems):

{short(st[thm.replace('.correct', '.correct_loaded')])}

IN WORDS
  `{m}` is your Lean function, unchanged. `nano.src` is the content of {n}.nano, byte by byte.
  For a compiler proved correct in this repo: if it turns that text into code, then on every input the code ends with `{m} input` in the
  output block, if it was started as `StartCorrect` says, has enough work memory, stays under nano's capacity (`NoCap`), computes no `Nat` of 2^64 or more (`NoBig`, asked only of a text with `+` or `*` on `Nat`s), and the result
  fits the output block. Nothing is said about running time.
  Compilers with such a proof (each in its own Lean package; this report does not build them):
    RISC-V   NanoMain.C_correctLO                                (Nano/Main/RvTop.lean)
    ARM      Proven.Apc.Blocks.C_correct_native_release_armDM    (Arm/apc/Blocks/ArmDMRelease.lean)
    x86-64   X86K.C_correct_release_x86K                         (Testing/x86/X86K/XRelease.lean)''')
  if nat: print_(f'''
THIS PROGRAM COMPUTES WITH `Nat` / `Int`, OR RECURSES IN A WAY NANO HAS NO LOOP FOR
  Each number is one 64-bit word. If a result does not fit, or a recursion takes 2^64 steps, the program stops with status -12 and no output: it fills a list until the work memory is full.
  The second part of the theorem says: a correctly started run stops with -12 (too little work memory), or stops with -75 (`NoBig` fails), or stops with -105 (`NoCap` fails), or ends
  with exactly `{m} input` (if that fits the output block). So an output is never wrong.
  NOT PROVED: that it stops only when a number does not fit. A program that always stops would satisfy the theorem too.''')
  if not full: print_(f'''
NOT PROVED: THE TEXT CHECK
  The theorem above has a hypothesis `text_is_read_as_table`: that nano's front end reads {n}.nano as the program the proof is about.
  It was only checked by running the front end, not by the kernel.''')
  if WHY: print_('\nThere is no program: the theorem only speaks of a compiler that accepts the text, and nano\'s compiler does not.')
  else: print_(f'''
NOT PROVED, ONLY TESTED
  The three .bin files were made by running nano's compiler, compiled by itself (B2.bin), on an interpreter written in C. That these files
  are what the proved compile function returns for {n}.nano is not a theorem here; the inputs above are the test of it.
  Trusted: Lean's kernel, the machine models, and the statement itself (Testing/notes/TRUST.md).''')
  open('report.txt', 'w').write(R.getvalue()); return R.getvalue()
if WHY: print(report([])); sys.exit()
ins = [[], [0], [7], [255] * 9, list(range(40))] + [[random.randrange(256) for _ in range(random.randrange(1, 60))] for _ in range(K - 5)]
open('ev.lean', 'w').write(f'import P_{n}\n' + ''.join(f'#eval IO.println s!"OUT {{{m} {i}}}"\n' for i in ins))
prefix = subprocess.run(['lean', '--print-prefix'], capture_output=True, text=True, check=True).stdout.strip()
r = subprocess.run(['lean', 'ev.lean'], capture_output=True, text=True, env=dict(os.environ, LEAN_PATH=f'.:{H}/.lake/build/lib/lean:{prefix}/lib/lean')); assert r.returncode == 0, r.stdout
want = [eval(x) for x in re.findall(r'^OUT (\[[^\]]*\])', r.stdout, re.M)]; assert len(want) == len(ins)
def rv(i):
    open('in', 'wb').write(bytes(i))
    if os.path.exists('out'): os.remove('out')
    st = int(re.search(r'status (-?\d+)', subprocess.run([B + '/nanorun', n + '.rv64.bin', 'in', 'out', '16'], capture_output=True, text=True, timeout=300).stderr)[1])
    return st, list(open('out', 'rb').read()) if os.path.exists('out') else []
def shim(cmd):
    def f(i): r = subprocess.run(cmd, input=bytes(i), capture_output=True); return int(re.search(rb'status (-?\d+)', r.stderr)[1]), list(r.stdout)
    return f
qemu = shutil.which('qemu-aarch64') or shutil.which('qemu-aarch64-static')
runs = [('RISC-V (RV64)', 'rv64', 'the C interpreter nanorun', rv),
        ('ARM (AArch64)', 'arm64', 'qemu-aarch64', shim([qemu, B + '/shim_arm', n + '.arm64.bin']) if qemu and os.path.exists(B + '/shim_arm') else None),
        ('x86-64', 'x86_64', 'this machine', shim([B + '/shim_x86', n + '.x86_64.bin']) if os.path.exists(B + '/shim_x86') else None)]
res = []; report([(a, b, 'made; the run against Lean has not finished') for a, b, _, _ in runs])      # so that a failed run leaves no empty report
for name, ext, how, f in runs:
    if f is None: res.append((name, ext, 'code made, NOT RUN: this host has no emulator, or no C compiler, for it')); continue
    stops = 0
    for i, w in zip(ins, want):
        status, got = f(i)
        if status == -12: assert nat and not got, f'STOP, {name}: input {i}, Lean {w}'; stops += 1; continue
        assert status >= 0 and got == w, f'WRONG OUTPUT, {name}: input {i}, status {status}, code {got}, Lean {w}'
    res.append((name, ext, f'run on {how}: equal to Lean\'s `{m}` on {len(ins) - stops} of {len(ins)} inputs' + (f', a clean stop (-12, no output) on {stops}' if nat else '')))
print(report(res))
